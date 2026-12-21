/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.Distribution.Flow
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The anchor distribution of a Lie algebroid and its invariance under flows

The anchor of a Lie algebroid `A` over `M` maps each fibre `A_x` onto a subspace `ρ(A_x)` of the
tangent space at `x`. These subspaces form the **anchor distribution**
`TauCeti.LieAlgebroid.anchorDistribution`, whose dimension may vary with `x`. It is the whole
tangent bundle for the tangent algebroid (`TauCeti.LieAlgebroid.anchorDistribution_tangent`) and
zero exactly where the anchor vanishes (`TauCeti.LieAlgebroid.anchorDistribution_eq_bot_iff`).

The maximal flow `φ` of the anchor `ρ(a)` of a smooth section `a` preserves the anchor
distribution: wherever the time-`t` map is defined, `dφₜ (ρ(A_x)) = ρ(A_{φₜ x})`
(`TauCeti.LieAlgebroid.map_mfderiv_flowOf_anchorField`). In particular the rank of the anchor is
constant along these flows (`TauCeti.LieAlgebroid.finrank_anchorDistribution_flowOf_anchorField`).
Near every point the anchors `ρ(eᵢ)` of a local frame of `A` span the anchor distribution, and
since the anchor intertwines brackets, `[ρ(a), ρ(eᵢ)] = ρ([a, eᵢ]) = ∑ₖ cᵢₖ ρ(eₖ)` with smooth
coefficients `cᵢₖ`. So this is an instance of the invariance of distributions spanned by vector
fields, `TauCeti.map_mfderiv_flowOf_eq_of_mlieBracket_eq_sum`. It is the first step of the orbit
theorem for Lie algebroids.

## Main definitions

* `TauCeti.LieAlgebroid.anchorDistribution`: the image `ρ(A_x)` of the anchor at each point.

## Main results

* `TauCeti.LieAlgebroid.map_mfderiv_flowOf_anchorField`: flows of anchors of sections preserve
  the anchor distribution.
* `TauCeti.LieAlgebroid.finrank_anchorDistribution_flowOf_anchorField`: the rank of the anchor is
  constant along them.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 4.1 and Lemma 4.2 (for Poisson
  manifolds).
* R. L. Fernandes, *Lie algebroids, holonomy and characteristic classes*, Adv. Math. 170 (2002),
  119–179, Section 1.
-/

public section

noncomputable section

open Bundle Manifold Module Set Filter VectorField
open scoped ContDiff Topology

namespace TauCeti

namespace LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : LieAlgebroid I F V)

/-- The **anchor distribution** of a Lie algebroid: at each point `x`, the image `ρ(A_x)` of the
anchor, a subspace of the tangent space at `x` whose dimension may vary with `x`. -/
def anchorDistribution (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.range (A.anchor x : V x →ₗ[ℝ] TangentSpace I x)

theorem mem_anchorDistribution {x : M} {v : TangentSpace I x} :
    v ∈ A.anchorDistribution x ↔ ∃ w : V x, A.anchor x w = v :=
  LinearMap.mem_range

@[simp]
theorem anchor_apply_mem_anchorDistribution (x : M) (w : V x) :
    A.anchor x w ∈ A.anchorDistribution x :=
  A.mem_anchorDistribution.2 ⟨w, rfl⟩

/-- The anchor of a section takes values in the anchor distribution. -/
@[simp]
theorem anchorField_apply_mem_anchorDistribution (a : Cₛ^∞⟮I; F, V⟯) (x : M) :
    A.anchorField a x ∈ A.anchorDistribution x := by
  rw [anchorField_apply]
  exact A.anchor_apply_mem_anchorDistribution x (a x)

/-- The anchor distribution vanishes at a point exactly when the anchor does. -/
theorem anchorDistribution_eq_bot_iff {x : M} : A.anchorDistribution x = ⊥ ↔ A.anchor x = 0 := by
  rw [anchorDistribution, LinearMap.range_eq_bot, ← ContinuousLinearMap.toLinearMap_zero,
    ContinuousLinearMap.coe_inj]

/-- A Lie algebroid with zero anchor has zero anchor distribution. -/
theorem anchorDistribution_eq_bot_of_anchor_eq_zero {A : LieAlgebroid I F V} (hA : A.anchor = 0)
    (x : M) : A.anchorDistribution x = ⊥ :=
  A.anchorDistribution_eq_bot_iff.2 (by rw [hA]; rfl)

/-- The anchor distribution of the tangent algebroid is the whole tangent bundle. -/
@[simp]
theorem anchorDistribution_tangent [CompleteSpace E] (x : M) :
    (tangent I M).anchorDistribution x = ⊤ :=
  eq_top_iff.2 fun v _ ↦ (tangent I M).mem_anchorDistribution.2 ⟨v, tangent_anchor_apply x v⟩

section Flow

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]

/-- **Flows of anchors of sections preserve the anchor distribution.** Let `a` be a smooth
section of a Lie algebroid `A` and `φ` the maximal flow of its anchor `ρ(a)`. Wherever the time-`t`
map is defined at `x`, its differential maps `ρ(A_x)` onto `ρ(A_{φₜ x})`. The vector field `ρ(a)`
need not be complete. -/
theorem map_mfderiv_flowOf_anchorField (a : Cₛ^∞⟮I; F, V⟯) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain (A.anchorField a)) :
    (A.anchorDistribution x).map
        (mfderiv I I (flowOf (A.anchorField a) t) x : TangentSpace I x →ₗ[ℝ] _) =
      A.anchorDistribution (flowOf (A.anchorField a) t x) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  refine map_mfderiv_flowOf_eq_of_mlieBracket_eq_sum ((A.anchorField a).contMDiff.of_le (by simp))
    (fun y ↦ ?_) ht
  -- Near `y`, global sections `fr i` agreeing with the frame of the trivialization at `y` span the
  -- fibres, so their anchors span the anchor distribution.
  let e := trivializationAt F V y
  let b := Module.finBasis ℝ F
  let fr : Fin (finrank ℝ F) → Cₛ^∞⟮I; F, V⟯ := fun i ↦ ContMDiffSection.liftModel I F V ∞ y (b i)
  let W : Set M := {y' | y' ∈ e.baseSet ∧ ∀ i, fr i y' = e.localFrame b i y'}
  have hW : W ∈ 𝓝 y := by
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V y),
      eventually_all.2 fun i ↦
        ContMDiffSection.liftModel_eventuallyEq (I := I) (V := V) (n := ∞) y (b i)]
      with y' hy' hfr
    refine ⟨hy', fun i ↦ (hfr i).trans ?_⟩
    rw [Trivialization.symmL_apply e hy', e.localFrame_apply_of_mem_baseSet b hy',
      Trivialization.basisAt, Basis.map_apply, Trivialization.linearEquivAt_symm_apply]
  refine ⟨W, hW, finrank ℝ F, fun i ↦ A.anchorField (fr i),
    fun i k y' ↦ e.localFrameCoeff I b k y' (A.bracket a (fr i) y'), fun i y' _ ↦
      (A.anchorField (fr i)).contMDiff.mdifferentiableAt (by simp), fun i k y' hy' ↦
      (contMDiffAt_localFrameCoeff b hy'.1 (A.bracket a (fr i)).contMDiff.contMDiffAt
        k).continuousAt.continuousWithinAt, fun y' hy' ↦ ?_, fun i y' hy' ↦ ?_⟩
  · -- The anchor distribution is the image of the span of the frame.
    have hspan : Submodule.span ℝ (range fun i ↦ fr i y') = ⊤ := by
      refine top_le_iff.1 (le_of_le_of_eq
        ((e.isLocalFrameOn_localFrame_baseSet I 1 b).generating hy'.1) ?_)
      congr 2
      exact funext fun i ↦ (hy'.2 i).symm
    rw [anchorDistribution, LinearMap.range_eq_map, ← hspan, Submodule.map_span, ← range_comp]
    congr 2
    exact funext fun i ↦ (A.anchorField_apply (fr i) y').symm
  · -- `[ρ(a), ρ(frᵢ)] = ρ([a, frᵢ])`, expanded in the frame.
    have hexp := Trivialization.eq_sum_localFrameCoeff_smul (I := I) (e := e) (b := b)
      (s := ⇑(A.bracket a (fr i))) hy'.1
    rw [← A.anchor_bracket, hexp, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [map_smul, anchorField_apply, hy'.2 k]

/-- **The rank of the anchor is constant along flows of anchors of sections.** -/
theorem finrank_anchorDistribution_flowOf_anchorField (a : Cₛ^∞⟮I; F, V⟯) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain (A.anchorField a)) :
    finrank ℝ (A.anchorDistribution (flowOf (A.anchorField a) t x)) =
      finrank ℝ (A.anchorDistribution x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  rw [← A.map_mfderiv_flowOf_anchorField a ht]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (isInvertible_mfderiv_flowOf ((A.anchorField a).contMDiff.of_le (by simp)) ht).injective
    _)).symm

end Flow

end LieAlgebroid

end TauCeti
