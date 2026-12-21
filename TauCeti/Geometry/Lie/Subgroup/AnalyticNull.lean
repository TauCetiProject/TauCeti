/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Analytic.ZeroSet.Lines
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Avoiding algebraic sets under left translation

For `g` outside an algebraic set `S`, almost every exponential translation
`linearExp ρ (B u) * g` stays outside `S`. The image of `B` must lie in the
tangent space of a closed subgroup. This allows a transverse return
argument to choose a small correction outside the exceptional set.
-/

public section

open TauCeti
open Set Filter Topology Metric NormedSpace MeasureTheory MvPolynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {k : ℕ} {G ι : Type*}

variable [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) {N : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] Matrix ι ι ℝ}

include hρ in
/-- Almost every left translation along a linear family of tangent vectors
keeps a point outside an algebraic set. -/
theorem ae_mul_notMem_algebraic (hN : IsClosed (N : Set G))
    (hB : ∀ u, B u ∈ linearTangent ρ N) {S : Set G}
    (hS : IsAlgebraicSet (matrixCoordinates ρ) S) {g : G} (hg : g ∉ S) :
    ∀ᵐ u ∂volume, linearExp ρ (B u) * g ∉ S := by
  let := hρ.isInducing.isTopologicalGroup ρ
  obtain ⟨p, hp, hn⟩ := not_forall.mp (mt (isAlgebraicSet_iff.mp hS g) hg) |>.imp fun _ ↦ not_imp.mp
  let F (u) := matrixCoordinates ρ (linearExp ρ (B u) * g)
  have hmap (u) := TauCeti.map_linearExp hρ hN (hB u)
  have hcont : Continuous (fun u ↦ linearExp ρ (B u)) := by
    rw [hρ.isEmbedding.continuous_iff]
    simp only [Function.comp_def, hmap]
    exact TauCeti.continuous_expUnit.comp B.continuous
  have hc : Continuous F :=
    (continuous_matrixCoordinates hρ.continuous).comp (hcont.mul_const _)
  have he : eval (F 0) p ≠ 0 := by simpa [F, linearExp_zero hρ.injective] using hn
  have ha (u) (t : ℝ) (_ : t ∈ univ) :
      AnalyticAt ℝ (fun r : ℝ ↦ eval (F (r • u)) p) t := by
    refine AnalyticAt.aeval_mvPolynomial (f := fun r : ℝ ↦ F (r • u)) ?_ p
    rintro ⟨i, j⟩
    have hb : AnalyticAt ℝ (fun r : ℝ ↦ r • B u) t := analyticAt_id.smul analyticAt_const
    have hd : AnalyticAt ℝ (fun r : ℝ ↦ exp (r • B u) * (ρ g).val) t :=
      ((exp_analytic _).comp hb).mul analyticAt_const
    have hm (r : ℝ) : F (r • u) (i, j) =
        (Matrix.entryLinearMap ℝ ℝ i j) (exp (r • B u) * (ρ g).val) := by
      unfold F
      rw [matrixCoordinates_apply, map_mul]
      rw [hmap, Units.val_mul, TauCeti.expUnit_coe, map_smul]
      rw [Matrix.entryLinearMap_apply]
      -- The operator norm and the matrix ring give definitionally equal products.
      rfl
    simp only [hm]
    exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.analyticAt _).comp hd
  have hm := (isClosed_eq ((continuous_eval p).comp hc) (continuous_const (y := 0))).measurableSet
  filter_upwards [ae_ne_zero_of_analytic_lines (μ := volume) hm he ha]
    with u hu hmem
  exact hu (hp _ hmem)

end Subgroup
