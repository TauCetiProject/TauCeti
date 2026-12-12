/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Numerics.Interval.Matrix

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Convex.KakutaniFixedPoint
import TauCeti.Numerics.Interval.MeanValue.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Interval Newton test for systems

Let `ι` be a finite index type, let `f : (ι → ℝ) → ι → ℝ` have the derivative `A y` within a convex
set `K` at every point `y ∈ K`, let every entry `A y (Pi.single j 1) i` at every `y ∈ K` lie in the
interval `J i j`, let every real matrix of `J` be nonsingular, and let `x ∈ K`. The interval Newton
set `N = {x - M⁻¹ f x | M ∈ J}` encloses the zeros of `f` in `K`:
* every zero of `f` in `K` lies in `N`;
* if `N ⊆ K`, then `f` has exactly one zero in `K`;
* if `N` is disjoint from `K`, then `f` has no zero in `K`.

The first two are `Convex.mem_intervalNewtonSet_of_eq_zero` and
`Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset`, and the third follows from the
first. Neither continuity of the derivative nor compactness of `K` is needed.
`TauCeti.intervalNewton` states all three for a box, with Lean's derivative `fderiv ℝ f y` as `A y`.
There differentiability of `f` is not a separate hypothesis, since a nonsingular interval Jacobian
implies it (`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`, in
`TauCeti.Numerics.Interval.MeanValue.Matrix`).

When every matrix of `J` is nonsingular, `N` is the solution set of the interval linear system: a
point `y` lies in `N` exactly when `M (x - y) = f x` for some `M ∈ J`. So an enclosure of the
solutions of that system, such as one computed by interval arithmetic, encloses `N`.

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

* `TauCeti.mem_intervalNewtonSet_iff_exists_mulVec_eq`: if every matrix of `J` is nonsingular,
  then `y` lies in the interval Newton set exactly when `M *ᵥ (x - y) = f x` for some `M ∈ J`.
* `TauCeti.intervalNewtonSet_mono`: entrywise containment of the interval matrices gives
  containment of the interval Newton sets.
* `Matrix.intervalNewtonSet_pointMatrix`: for the point interval matrix of a matrix `M`, the
  interval Newton set is `{x - M⁻¹ *ᵥ f x}`.
* `Convex.mem_intervalNewtonSet_of_eq_zero`: zero enclosure on a convex set `K`, with `x ∈ K` and
  derivatives of `f` within `K` at the points of `K` whose entries lie in an interval matrix all of
  whose matrices are nonsingular.
* `Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset`: under the same hypotheses, if the
  interval Newton set is contained in `K`, then `f` has exactly one zero in `K`.
* `TauCeti.intervalNewton`: for a box `X` in place of `K` and the entries of `fderiv ℝ f y`, without
  assuming differentiability, zero enclosure, existence and uniqueness under inclusion in `X`, and
  zero exclusion under disjointness from `X`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 13.2, p. 374.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalNewton.lean`,
  `ConvexAnalysis.exists_eq_zero_of_intervalNewton_subset`,
  `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset`,
  `ConvexAnalysis.mem_intervalNewton_of_eq_zero`,
  `ConvexAnalysis.ne_zero_of_intervalNewton_inter_eq_empty`, `ConvexAnalysis.mem_intervalNewton`
  and `ConvexAnalysis.intervalNewton_mono`, Apache-2.0. Its existence proof applies Kakutani's
  fixed-point theorem to a correspondence on pairs of a point and a matrix. The existence proof
  here uses the same idea, with a correspondence on the matrices alone.
  `ConvexAnalysis.mem_intervalNewton_of_eq_zero` and
  `ConvexAnalysis.ne_zero_of_intervalNewton_inter_eq_empty` are zero enclosure and zero exclusion
  on any set, for any set of matrices that encloses the slopes of `f` at the base point, and
  `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset` is existence and uniqueness on a
  box, for a compact convex set of invertible matrices that encloses the slopes of `f`.
  `Convex.mem_intervalNewtonSet_of_eq_zero`,
  `Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset` and `TauCeti.intervalNewton` assume
  instead that the entries of derivatives lie in an interval matrix, from which the interval mean
  value theorem gives the slopes, and existence and uniqueness hold here on any convex set. Its
  interval Newton operator `ConvexAnalysis.intervalNewton` is defined as the solution set
  `{z | ∃ A ∈ 𝒜, A *ᵥ (x₀ - z) = f x₀}` for any set `𝒜` of matrices, with membership
  `ConvexAnalysis.mem_intervalNewton`; here the set is defined by the inverses, and
  `TauCeti.mem_intervalNewtonSet_iff_exists_mulVec_eq` gives that description when every matrix
  is nonsingular. `ConvexAnalysis.intervalNewton_mono` is monotonicity under inclusion of the sets
  of matrices, and `TauCeti.intervalNewtonSet_mono` under entrywise inclusion of interval
  matrices.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interval Newton set `{x - M⁻¹ f x | M ∈ matrixBox J}`. For a singular matrix `M`,
Mathlib's inverse `M⁻¹` is `0`, so `M` contributes the base point `x`. -/
noncomputable def intervalNewtonSet (f : (ι → ℝ) → ι → ℝ) (J : ι → ι → NonemptyInterval ℝ)
    (x : ι → ℝ) : Set (ι → ℝ) :=
  (fun M : Matrix ι ι ℝ ↦ x - M⁻¹ *ᵥ f x) '' matrixBox J

/-- The defining equation for the interval Newton set. -/
theorem intervalNewtonSet_def (f : (ι → ℝ) → ι → ℝ) (J : ι → ι → NonemptyInterval ℝ)
    (x : ι → ℝ) :
    intervalNewtonSet f J x = (fun M : Matrix ι ι ℝ ↦ x - M⁻¹ *ᵥ f x) '' matrixBox J := (rfl)

/-- Membership in the interval Newton set: `y ∈ intervalNewtonSet f J x` if and only if
`x - M⁻¹ *ᵥ f x = y` for some matrix `M` of `matrixBox J`. The witness may be any matrix of
`matrixBox J`, singular or not; a singular one gives `y = x`. -/
@[simp, grind =]
theorem mem_intervalNewtonSet {f : (ι → ℝ) → ι → ℝ} {J : ι → ι → NonemptyInterval ℝ}
    {x y : ι → ℝ} : y ∈ intervalNewtonSet f J x ↔ ∃ M ∈ matrixBox J, x - M⁻¹ *ᵥ f x = y := by
  rw [intervalNewtonSet_def, Set.mem_image]

/-- **The interval Newton set as a solution set.** If every matrix of `matrixBox J` is
nonsingular, then `y ∈ intervalNewtonSet f J x` if and only if `M *ᵥ (x - y) = f x` for some
`M ∈ matrixBox J`. -/
theorem mem_intervalNewtonSet_iff_exists_mulVec_eq {f : (ι → ℝ) → ι → ℝ}
    {J : ι → ι → NonemptyInterval ℝ} (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x y : ι → ℝ} :
    y ∈ intervalNewtonSet f J x ↔ ∃ M ∈ matrixBox J, M *ᵥ (x - y) = f x := by
  rw [mem_intervalNewtonSet]
  refine exists_congr fun M ↦ and_congr_right fun hM ↦ ?_
  have hMu := isUnit_iff_ne_zero.mpr (hJdet M hM)
  constructor
  · rintro rfl
    rw [sub_sub_cancel, mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec, sub_sub_cancel]

/-- **Monotonicity of the interval Newton set.** If `J i j ≤ J' i j` for all `i` and `j`, then
`intervalNewtonSet f J x ⊆ intervalNewtonSet f J' x`. -/
theorem intervalNewtonSet_mono {f : (ι → ℝ) → ι → ℝ} {J J' : ι → ι → NonemptyInterval ℝ}
    {x : ι → ℝ} (hJ : ∀ i j, J i j ≤ J' i j) :
    intervalNewtonSet f J x ⊆ intervalNewtonSet f J' x := by
  rw [intervalNewtonSet_def, intervalNewtonSet_def]
  exact Set.image_mono (matrixBox_mono hJ)

/-- **The interval Newton set of a point matrix.** For the point interval matrix of a matrix `M`,
the interval Newton set is the single Newton update `x - M⁻¹ *ᵥ f x`. -/
@[simp]
theorem _root_.Matrix.intervalNewtonSet_pointMatrix (M : Matrix ι ι ℝ) (f : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) : intervalNewtonSet f (pointMatrix M) x = {x - M⁻¹ *ᵥ f x} := by
  ext y
  rw [mem_intervalNewtonSet, Set.mem_singleton_iff, eq_comm]
  simp only [mem_matrixBox_pointMatrix, exists_eq_left]

/-- **Interval Newton enclosure of zeros.** Let `ι` be finite, let `f : (ι → ℝ) → ι → ℝ` have the
derivative `A y` within a convex set `K` at every `y ∈ K`, with `A y (Pi.single j 1) i ∈ J i j` for
every `y ∈ K` and all `i`, `j`, let every matrix of `matrixBox J` be nonsingular, and let `x ∈ K`.
Then every zero of `f` in `K` lies in `intervalNewtonSet f J x`. -/
theorem _root_.Convex.mem_intervalNewtonSet_of_eq_zero {f : (ι → ℝ) → ι → ℝ}
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {K : Set (ι → ℝ)} {J : ι → ι → NonemptyInterval ℝ}
    (hK : Convex ℝ K) (hf : ∀ y ∈ K, HasFDerivWithinAt f (A y) K y)
    (hJ : ∀ y ∈ K, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (hy0 : f y = 0) : y ∈ intervalNewtonSet f J x := by
  obtain ⟨M, hM, h⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK hf J hJ hx hy
  rw [hy0, zero_add] at h
  exact (mem_intervalNewtonSet_iff_exists_mulVec_eq hJdet).mpr ⟨M, hM, h.symm⟩

/-- **Interval Newton existence and uniqueness of a zero.** Let `ι` be finite, let
`f : (ι → ℝ) → ι → ℝ` have the derivative `A y` within a convex set `K` at every `y ∈ K`, with
`A y (Pi.single j 1) i ∈ J i j` for every `y ∈ K` and all `i`, `j`, let every matrix of
`matrixBox J` be nonsingular, and let `x ∈ K`. If `intervalNewtonSet f J x ⊆ K`, then `f` has
exactly one zero in `K`. The set `K` need not be closed or bounded. -/
theorem _root_.Convex.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset {f : (ι → ℝ) → ι → ℝ}
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {K : Set (ι → ℝ)} {J : ι → ι → NonemptyInterval ℝ}
    (hK : Convex ℝ K) (hf : ∀ y ∈ K, HasFDerivWithinAt f (A y) K y)
    (hJ : ∀ y ∈ K, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) {x : ι → ℝ} (hx : x ∈ K)
    (hN : intervalNewtonSet f J x ⊆ K) : ∃! y, y ∈ K ∧ f y = 0 := by
  let y (M : Matrix ι ι ℝ) : ι → ℝ := x - M⁻¹ *ᵥ f x
  have hyK (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) : y M ∈ K :=
    hN (mem_intervalNewtonSet.mpr ⟨M, hM, rfl⟩)
  have hinv : ContinuousOn (fun M : Matrix ι ι ℝ ↦ M⁻¹) (matrixBox J) := fun M hM ↦
    (continuousAt_id.matrix_inv (hJdet M hM)).continuousWithinAt
  have hyc : ContinuousOn y (matrixBox J) := by
    have h : ContinuousOn (fun M : Matrix ι ι ℝ ↦ M⁻¹ • f x) (matrixBox J) :=
      hinv.smul continuousOn_const
    simp only [smul_eq_mulVec] at h
    exact continuousOn_const.sub h
  have hfK : ContinuousOn f K := fun z hz ↦ (hf z hz).continuousWithinAt
  have hfc : ContinuousOn (fun M ↦ f (y M) - f x) (matrixBox J) :=
    (hfK.comp hyc fun M hM ↦ hyK M hM).sub continuousOn_const
  -- The mean value theorem, as a linear equation for `M'`.
  have hmvt (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) :
      ∃ M' ∈ matrixBox J, (mulVecBilin ℝ ℝ).flip (y M - x) M' = f (y M) - f x := by
    obtain ⟨M', hM', h⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK hf J hJ (hyK M hM) hx
    exact ⟨M', hM', by rw [LinearMap.flip_apply, mulVecBilin_apply, h, add_sub_cancel_left]⟩
  have hL : ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦
      (mulVecBilin ℝ ℝ).flip (y p.1 - x) p.2) (matrixBox J ×ˢ matrixBox J) := by
    have h : ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.2 • (y p.1 - x))
        (matrixBox J ×ˢ matrixBox J) :=
      continuousOn_snd.smul ((hyc.comp continuousOn_fst Set.mapsTo_fst_prod).sub
        continuousOn_const)
    simpa only [LinearMap.flip_apply, mulVecBilin_apply, smul_eq_mulVec] using h
  obtain ⟨M, hM, h⟩ : ∃ M ∈ matrixBox J, (mulVecBilin ℝ ℝ).flip (y M - x) M = f (y M) - f x := by
    open scoped Matrix.Norms.Elementwise in
    exact (isCompact_matrixBox J).exists_mem_apply_self_eq (convex_matrixBox J)
      (matrixBox_nonempty J) hL hfc hmvt
  -- At Kakutani's fixed point `M`, the left side of the equation is `-f x`, so `f (y M) = 0`.
  have hMy : M *ᵥ (y M - x) = -f x := by
    simp only [y, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hJdet M hM)), one_mulVec]
  rw [LinearMap.flip_apply, mulVecBilin_apply, hMy, eq_sub_iff_add_eq, neg_add_cancel] at h
  exact ⟨y M, ⟨hyK M hM, h.symm⟩, fun z ⟨hz, hz0⟩ ↦
    hK.injOn_of_forall_mem_matrixBox_det_ne_zero hf hJ hJdet hz (hyK M hM) (hz0.trans h)⟩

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
  have hf (y : ι → ℝ) (hy : y ∈ box X) : HasFDerivWithinAt f (fderiv ℝ f y) (box X) y :=
    (differentiableAt_of_forall_mem_matrixBox_det_ne_zero (hJ y hy)
      hJdet).hasFDerivAt.hasFDerivWithinAt
  have hzero {y : ι → ℝ} (hy : y ∈ box X) (hy0 : f y = 0) : y ∈ intervalNewtonSet f J x :=
    (convex_box X).mem_intervalNewtonSet_of_eq_zero hf hJ hJdet hx hy hy0
  exact ⟨fun y hy ↦ hzero hy.1 hy.2,
    (convex_box X).existsUnique_mem_eq_zero_of_intervalNewtonSet_subset hf hJ hJdet hx,
    fun hdisj y hy hy0 ↦ Set.disjoint_left.mp hdisj (hzero hy hy0) hy⟩

end TauCeti
