/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Analytic.ZeroSet.Lines
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Avoiding algebraic sets under left translation

For `g` outside an algebraic set `S`, almost every exponential translation
`linearExp ρ (B u) * g` stays outside `S`. The image of `B` must lie in the
tangent space of a subgroup. This allows a transverse return
argument to choose a small correction outside the exceptional set.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
  This section gives the transverse return argument. The nullity proof here uses analytic
  functions on lines.
-/

public section

open Subgroup
open Set Filter Topology Metric NormedSpace MeasureTheory MvPolynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

variable {E G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable [Group G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {N : Subgroup G} {B : E →L[ℝ] Matrix ι ι ℝ}

/-- Almost every left translation along a linear family of tangent vectors
keeps a point outside an algebraic set, for any additive Haar measure on the parameters. -/
theorem ae_linearExp_mul_notMem_of_isAlgebraicSet
    (hB : ∀ u, B u ∈ linearTangent ρ N) {S : Set G}
    (hS : IsAlgebraicSet (matrixCoordinates ρ) S) {g : G} (hg : g ∉ S) :
    ∀ᵐ u ∂μ, linearExp ρ (B u) * g ∉ S := by
  obtain ⟨p, hp, hn⟩ := not_forall.mp (mt (isAlgebraicSet_iff.mp hS g) hg) |>.imp fun _ ↦ not_imp.mp
  let F (u) := matrixCoordinates ρ (linearExp ρ (B u) * g)
  have hentry (u : E) (i j : ι) : F u (i, j) =
      (Matrix.entryLinearMap ℝ ℝ i j) (exp (B u) * (ρ g).val) := by
    unfold F
    rw [matrixCoordinates_apply, map_mul, TauCeti.map_linearExp (hB u),
      Units.val_mul, TauCeti.expUnit_coe, Matrix.entryLinearMap_apply]
    rfl
  have hc : Continuous F := by
    apply continuous_pi
    rintro ⟨i, j⟩
    simp only [hentry]
    exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
      ((exp_continuous.comp B.continuous).mul_const (ρ g).val)
  have hzero : F 0 = matrixCoordinates ρ g := by
    funext ⟨i, j⟩
    rw [hentry, map_zero, exp_zero, one_mul, Matrix.entryLinearMap_apply, matrixCoordinates_apply]
  have he : eval (F 0) p ≠ 0 := by rwa [hzero]
  have ha (u) (t : ℝ) (_ : t ∈ univ) :
      AnalyticAt ℝ (fun r : ℝ ↦ eval (F (r • u)) p) t := by
    refine AnalyticAt.aeval_mvPolynomial (f := fun r : ℝ ↦ F (r • u)) ?_ p
    rintro ⟨i, j⟩
    have hb : AnalyticAt ℝ (fun r : ℝ ↦ r • B u) t := analyticAt_id.smul analyticAt_const
    have hd : AnalyticAt ℝ (fun r : ℝ ↦ exp (r • B u) * (ρ g).val) t :=
      ((exp_analytic _).comp hb).mul analyticAt_const
    simp only [hentry, map_smul]
    exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.analyticAt _).comp hd
  have hm := (isClosed_eq ((continuous_eval p).comp hc) (continuous_const (y := 0))).measurableSet
  filter_upwards [ae_ne_zero_of_analytic_lines (μ := μ) hm he ha]
    with u hu hmem
  exact hu (hp _ hmem)

end TauCeti
