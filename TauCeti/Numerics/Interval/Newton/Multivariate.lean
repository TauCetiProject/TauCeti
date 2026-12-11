/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Numerics.Interval.Box
public import TauCeti.Numerics.Interval.Matrix

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Convex.KakutaniFixedPoint
import TauCeti.Numerics.Interval.MeanValue.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Interval Newton test for systems

Let `ι` be a finite index type, let `f : (ι → ℝ) → ι → ℝ`, let `K` be a convex set, let every
Jacobian entry `fderiv ℝ f y (Pi.single j 1) i` at every `y ∈ K` lie in the interval `J i j`, let
every real matrix of `J` be nonsingular, and let `x ∈ K`. The interval Newton set
`N = {x - M⁻¹ f x | M ∈ J}` encloses the zeros of `f` in `K`:
* every zero of `f` in `K` lies in `N`;
* if `N ⊆ K`, then `f` has exactly one zero in `K`;
* if `N` is disjoint from `K`, then `f` has no zero in `K`.

The first two are `Convex.mem_intervalNewtonSet_of_eq_zero` and
`Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset`, and the third follows from the
first. `TauCeti.intervalNewton` states all three for a box. Differentiability of `f` is not a
separate hypothesis, since a nonsingular interval Jacobian implies it
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`), and neither continuity of the
derivative nor compactness of `K` is needed.

The enclosure and the uniqueness follow from the interval mean value theorem. For existence, let
`y M = x - M⁻¹ f x` for `M ∈ J`. If `N ⊆ K`, the mean value theorem gives for every `M ∈ J` some
`M' ∈ J` with `f (y M) = f x + M' (y M - x)`. This is a linear equation for `M'` whose coefficients
depend continuously on `M`, and the matrices of `J` form a compact convex set, so by Kakutani's
fixed-point theorem (`IsCompact.exists_mem_apply_self_eq`) some `M ∈ J` satisfies
`f (y M) = f x + M (y M - x)`, and the right side is `0`.

## Main definitions

* `TauCeti.intervalNewtonSet`: the interval Newton set `{x - M⁻¹ f x | M ∈ J}`, with membership
  `TauCeti.mem_intervalNewtonSet`.

## Main results

* `Convex.mem_intervalNewtonSet_of_eq_zero`: zero enclosure on a convex set `K`, with `x ∈ K` and
  the Jacobian entries on `K` in an interval matrix all of whose matrices are nonsingular.
* `Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset`: under the same hypotheses, if the
  interval Newton set is contained in `K`, then `f` has exactly one zero in `K`.
* `TauCeti.intervalNewton`: for a box `X` in place of `K`, zero enclosure, existence and uniqueness
  under inclusion in `X`, and zero exclusion under disjointness from `X`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 13.2, p. 374.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalNewton.lean`,
  `ConvexAnalysis.exists_eq_zero_of_intervalNewton_subset`, Apache-2.0. Its existence proof
  applies Kakutani's fixed-point theorem to a correspondence on pairs of a point and a matrix.
  The existence proof here uses the same idea, with a correspondence on the matrices alone.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interval Newton set `{x - M⁻¹ f x | M ∈ matrixBox J}`. -/
noncomputable def intervalNewtonSet (f : (ι → ℝ) → ι → ℝ) (J : ι → ι → NonemptyInterval ℝ)
    (x : ι → ℝ) : Set (ι → ℝ) :=
  (fun M : Matrix ι ι ℝ ↦ x - M⁻¹ *ᵥ f x) '' matrixBox J

/-- The defining equation for the interval Newton set. -/
theorem intervalNewtonSet_def (f : (ι → ℝ) → ι → ℝ) (J : ι → ι → NonemptyInterval ℝ)
    (x : ι → ℝ) :
    intervalNewtonSet f J x = (fun M : Matrix ι ι ℝ ↦ x - M⁻¹ *ᵥ f x) '' matrixBox J := (rfl)

@[simp]
theorem mem_intervalNewtonSet {f : (ι → ℝ) → ι → ℝ} {J : ι → ι → NonemptyInterval ℝ}
    {x y : ι → ℝ} : y ∈ intervalNewtonSet f J x ↔ ∃ M ∈ matrixBox J, x - M⁻¹ *ᵥ f x = y :=
  Iff.rfl

/-- **Interval Newton enclosure of zeros.** Let `ι` be finite, let every Jacobian entry
`fderiv ℝ f y (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at every point `y` of a convex set `K` lie
in `J i j`, let every matrix of `matrixBox J` be nonsingular, and let `x ∈ K`. Then every zero of
`f` in `K` lies in `intervalNewtonSet f J x`. These hypotheses imply that `f` is differentiable at
every point of `K` (`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`). -/
theorem _root_.Convex.mem_intervalNewtonSet_of_eq_zero {f : (ι → ℝ) → ι → ℝ} {K : Set (ι → ℝ)}
    {J : ι → ι → NonemptyInterval ℝ} (hK : Convex ℝ K)
    (hJ : ∀ y ∈ K, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (hy0 : f y = 0) : y ∈ intervalNewtonSet f J x := by
  obtain ⟨M, hM, h⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK
    (fun z hz ↦ differentiableAt_of_forall_mem_matrixBox_det_ne_zero (hJ z hz) hJdet) J hJ hx hy
  rw [hy0, zero_add] at h
  let := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr (hJdet M hM))
  exact mem_intervalNewtonSet.mpr ⟨M, hM, by rw [inv_mulVec_eq_vec h, sub_sub_cancel]⟩

/-- **Interval Newton existence and uniqueness of a zero.** Let `ι` be finite, let every Jacobian
entry `fderiv ℝ f y (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at every point `y` of a convex set
`K` lie in `J i j`, let every matrix of `matrixBox J` be nonsingular, and let `x ∈ K`. If
`intervalNewtonSet f J x ⊆ K`, then `f` has exactly one zero in `K`. The set `K` need not be closed
or bounded. The hypotheses imply that `f` is differentiable at every point of `K`
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`). -/
theorem _root_.Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset {f : (ι → ℝ) → ι → ℝ}
    {K : Set (ι → ℝ)} {J : ι → ι → NonemptyInterval ℝ} (hK : Convex ℝ K)
    (hJ : ∀ y ∈ K, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x : ι → ℝ} (hx : x ∈ K)
    (hN : intervalNewtonSet f J x ⊆ K) : ∃! y, y ∈ K ∧ f y = 0 := by
  have hd (y : ι → ℝ) (hy : y ∈ K) : DifferentiableAt ℝ f y :=
    differentiableAt_of_forall_mem_matrixBox_det_ne_zero (hJ y hy) hJdet
  let y (M : Matrix ι ι ℝ) : ι → ℝ := x - M⁻¹ *ᵥ f x
  have hyK (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) : y M ∈ K :=
    hN (mem_intervalNewtonSet.mpr ⟨M, hM, rfl⟩)
  have hmul : Continuous fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have hinv : ContinuousOn (fun M : Matrix ι ι ℝ ↦ M⁻¹) (matrixBox J) := fun M hM ↦
    (continuousAt_id.matrix_inv (hJdet M hM)).continuousWithinAt
  -- `(_ :)` elaborates a composition before unifying it with the goal, which is slow otherwise.
  have hyc : ContinuousOn y (matrixBox J) :=
    continuousOn_const.sub (hmul.comp_continuousOn' (hinv.prodMk continuousOn_const) :)
  have hfc : ContinuousOn (fun M ↦ f (y M) - f x) (matrixBox J) := fun M hM ↦
    ((hd _ (hyK M hM)).continuousAt.comp_continuousWithinAt (hyc M hM)).sub continuousWithinAt_const
  -- The mean value theorem, as a linear equation for `M'`.
  have hmvt (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) :
      ∃ M' ∈ matrixBox J, (mulVecBilin ℝ ℝ).flip (y M - x) M' = f (y M) - f x := by
    obtain ⟨M', hM', h⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK hd J hJ (hyK M hM) hx
    exact ⟨M', hM', by rw [LinearMap.flip_apply, mulVecBilin_apply, h, add_sub_cancel_left]⟩
  have hL : ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦
      (mulVecBilin ℝ ℝ).flip (y p.1 - x) p.2) (matrixBox J ×ˢ matrixBox J) := by
    simp only [LinearMap.flip_apply, mulVecBilin_apply]
    exact (hmul.comp_continuousOn' (continuousOn_snd.prodMk
      ((hyc.comp continuousOn_fst Set.mapsTo_fst_prod).sub continuousOn_const)) :)
  have hne : (matrixBox J).Nonempty :=
    (exists_mem_matrixBox_eq_add_mulVec_of_convex f hK hd J hJ hx hx).imp fun _ h ↦ h.1
  obtain ⟨M, hM, h⟩ : ∃ M ∈ matrixBox J, (mulVecBilin ℝ ℝ).flip (y M - x) M = f (y M) - f x := by
    open scoped Matrix.Norms.Elementwise in
    exact (isCompact_matrixBox J).exists_mem_apply_self_eq (convex_matrixBox J) hne hL hfc hmvt
  have hy0 : f (y M) = 0 := by
    simpa [y, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hJdet M hM))] using h.symm
  exact ⟨y M, ⟨hyK M hM, hy0⟩, fun z ⟨hz, hz0⟩ ↦
    hK.injOn_of_forall_mem_matrixBox_det_ne_zero hJ hJdet hz (hyK M hM) (hz0.trans hy0.symm)⟩

/-- **Interval Newton test.** Let `ι` be finite, let every Jacobian entry
`fderiv ℝ f y (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at every point `y` of the box `X` lie in
`J i j`, let every matrix of `matrixBox J` be nonsingular, and let `x ∈ X`. With
`N = intervalNewtonSet f J x`: every zero of `f` in `X` lies in `N`; if `N ⊆ X`, then `f` has a
unique zero in `X`; and if `N` is disjoint from `X`, then `f` has no zero in `X`. The hypotheses
imply that `f` is differentiable at every point of `X`
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`). -/
theorem intervalNewton (f : (ι → ℝ) → ι → ℝ) (X : ι → NonemptyInterval ℝ)
    (J : ι → ι → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x : ι → ℝ} (hx : x ∈ box X) :
    {y ∈ box X | f y = 0} ⊆ intervalNewtonSet f J x ∧
      (intervalNewtonSet f J x ⊆ box X → ∃! y, y ∈ box X ∧ f y = 0) ∧
      (Disjoint (intervalNewtonSet f J x) (box X) → ∀ y ∈ box X, f y ≠ 0) := by
  have hzero {y : ι → ℝ} (hy : y ∈ box X) (hy0 : f y = 0) : y ∈ intervalNewtonSet f J x :=
    (convex_box X).mem_intervalNewtonSet_of_eq_zero hJ hJdet hx hy hy0
  exact ⟨fun y hy ↦ hzero hy.1 hy.2,
    (convex_box X).existsUnique_mem_eq_zero_of_intervalNewtonSet_subset hJ hJdet hx,
    fun hdisj y hy hy0 ↦ Set.disjoint_left.mp hdisj (hzero hy hy0) hy⟩

end TauCeti
