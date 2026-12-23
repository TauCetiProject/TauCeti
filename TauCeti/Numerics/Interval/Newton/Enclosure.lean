/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Numerics.Interval.Newton.Multivariate
public import TauCeti.Numerics.Interval.VerifiedLinearSystem

import TauCeti.Numerics.Interval.MeanValue.Matrix

/-!
# Computing an enclosure of the interval Newton set

The interval Newton test of `TauCeti.Numerics.Interval.Newton.Multivariate` is stated for the set
`N = {x - M⁻¹ f x | M ∈ J}`, which is not computed directly. This file replaces `N` by a box that
interval operations compute, using the verified solution of interval linear systems of
`TauCeti.Numerics.Interval.VerifiedLinearSystem`.

Let `J` be a square interval matrix, `b` an interval vector with `f x ∈ box b` (an enclosure of the
computed value of `f`), `R` a real matrix (in applications an approximate inverse of a matrix of
`J`), `y` a real vector (an approximate solution of `M y = f x`), and `E` a family of nonempty
compact intervals. If the interval residual `Y = R (b - J y) + (I - R J) E` has its box in the
interior of `box E`, then every real matrix of `J` is nonsingular and `N` lies in the box of
`x - y - Y`, the interval vector `TauCeti.newtonEnclosure J b R x y E`. In the interval Newton test
this box can take the place of `N`:
* it contains every zero of `f` in the domain;
* if it lies in the domain, then `f` has exactly one zero in the domain;
* if it is disjoint from the domain, then `f` has no zero in the domain.

The nonsingularity of the matrices of `J`, a hypothesis of the test for `N`, is here a conclusion.
If some interval of `E` is a single point, the interior of `box E` is empty and the hypothesis on
the interval residual fails.

## Main definitions

* `TauCeti.newtonEnclosure J b R x y E`: the interval vector `x - y - Y`, where `Y` is the interval
  residual `TauCeti.linearResidual J b R y E`.

## Main results

* `TauCeti.mem_box_newtonEnclosure`: `z` lies in the box of the enclosure exactly when `x - z - y`
  lies in the box of the interval residual.
* `TauCeti.intervalNewtonSet_subset_box_newtonEnclosure`: the enclosure of the interval Newton set.
* `Convex.intervalNewton_of_linearResidual`: the computed interval Newton test on a convex set `K`,
  for a map with derivatives within `K`.
* `TauCeti.intervalNewton_of_linearResidual`: the computed interval Newton test on a box, for the
  entries of `fderiv ℝ f`, without assuming differentiability.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 10.8, p. 344, and Theorem 13.2, p. 374.
-/

public section

open Matrix

namespace TauCeti

section Definition

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Mul α] [One α] [AddCommGroup α]
  [Lattice α] [IsOrderedAddMonoid α]

/-- The interval vector `x - y - Y` for the interval residual `Y = R (b - J y) + (I - R J) E`. When
`f x ∈ box b` and `box Y` lies in the interior of `box E`, its box contains the interval Newton set
of `f` at `x` (`TauCeti.intervalNewtonSet_subset_box_newtonEnclosure`). -/
def newtonEnclosure (J : κ → ι → NonemptyInterval α) (b : κ → NonemptyInterval α)
    (R : Matrix ι κ α) (x y : ι → α) (E : ι → NonemptyInterval α) : ι → NonemptyInterval α :=
  fun i ↦ NonemptyInterval.pure (x i - y i) - linearResidual J b R y E i

/-- The coordinates of the enclosure. -/
theorem newtonEnclosure_apply (J : κ → ι → NonemptyInterval α) (b : κ → NonemptyInterval α)
    (R : Matrix ι κ α) (x y : ι → α) (E : ι → NonemptyInterval α) (i : ι) :
    newtonEnclosure J b R x y E i =
      NonemptyInterval.pure (x i - y i) - linearResidual J b R y E i := by
  rw [newtonEnclosure]

/-- A vector `z` lies in the box of the enclosure exactly when the correction `x - z` differs from
`y` by a vector of the box of the interval residual. -/
theorem mem_box_newtonEnclosure {J : κ → ι → NonemptyInterval α} {b : κ → NonemptyInterval α}
    {R : Matrix ι κ α} {x y z : ι → α} {E : ι → NonemptyInterval α} :
    z ∈ box (newtonEnclosure J b R x y E) ↔ x - z - y ∈ box (linearResidual J b R y E) := by
  rw [mem_box, mem_box]
  refine forall_congr' fun i ↦ ?_
  rw [newtonEnclosure_apply, NonemptyInterval.mem_def, NonemptyInterval.mem_def,
    NonemptyInterval.fst_sub, NonemptyInterval.snd_sub, NonemptyInterval.pure_fst,
    NonemptyInterval.pure_snd, Pi.sub_apply, Pi.sub_apply, sub_right_comm (x i) (z i)]
  exact and_comm.trans (and_congr le_sub_comm sub_le_comm)

end Definition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
  {J : ι → ι → NonemptyInterval ℝ} {b : ι → NonemptyInterval ℝ} {R : Matrix ι ι ℝ} {x y : ι → ℝ}
  {E : ι → NonemptyInterval ℝ}

/-- **Enclosure of the interval Newton set.** Let `f x ∈ box b`, and let the interval residual
`Y = R (b - J y) + (I - R J) E` have its box in the interior of `box E`. Then the interval Newton
set `{x - M⁻¹ f x | M ∈ J}` lies in the box of `x - y - Y`. -/
theorem intervalNewtonSet_subset_box_newtonEnclosure (hb : f x ∈ box b)
    (hE : box (linearResidual J b R y E) ⊆ interior (box E)) :
    intervalNewtonSet f J x ⊆ box (newtonEnclosure J b R x y E) := by
  intro z hz
  obtain ⟨M, hM, rfl⟩ := mem_intervalNewtonSet.1 hz
  rw [mem_box_newtonEnclosure, sub_sub_cancel]
  exact ((verified_linearSystem_of_fintype J b R y E hE).2 M hM).2 _ hb

/-- **Computed interval Newton test on a convex set.** Let `ι` be finite, let
`f : (ι → ℝ) → ι → ℝ` have the derivative `A z` within a convex set `K` at every `z ∈ K`, with
`A z (Pi.single j 1) i ∈ J i j` for all `i`, `j`, and let `x ∈ K` and `f x ∈ box b`. If the interval
residual `R (b - J y) + (I - R J) E` has its box in the interior of `box E`, then every matrix of
`matrixBox J` is nonsingular and, with `N = box (newtonEnclosure J b R x y E)`: every zero of `f`
in `K` lies in `N`; if `N ⊆ K`, then `f` has exactly one zero in `K`; and if `N` is disjoint from
`K`, then `f` has no zero in `K`. -/
theorem _root_.Convex.intervalNewton_of_linearResidual {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hf : ∀ z ∈ K, HasFDerivWithinAt f (A z) K z)
    (hJ : ∀ z ∈ K, ∀ i j, A z (Pi.single j 1) i ∈ J i j) (hx : x ∈ K) (hb : f x ∈ box b)
    (hE : box (linearResidual J b R y E) ⊆ interior (box E)) :
    (∀ M ∈ matrixBox J, M.det ≠ 0) ∧
      {z ∈ K | f z = 0} ⊆ box (newtonEnclosure J b R x y E) ∧
      (box (newtonEnclosure J b R x y E) ⊆ K → ∃! z, z ∈ K ∧ f z = 0) ∧
      (Disjoint (box (newtonEnclosure J b R x y E)) K → ∀ z ∈ K, f z ≠ 0) := by
  have hJdet (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) : M.det ≠ 0 :=
    ((verified_linearSystem_of_fintype J b R y E hE).2 M hM).1
  have hN := intervalNewtonSet_subset_box_newtonEnclosure hb hE
  have hzero : {z ∈ K | f z = 0} ⊆ box (newtonEnclosure J b R x y E) := fun z hz ↦
    hN (hK.mem_intervalNewtonSet_of_eq_zero hf hJ hJdet hx hz.1 hz.2)
  exact ⟨hJdet, hzero,
    fun h ↦ hK.existsUnique_mem_eq_zero_of_intervalNewtonSet_subset hf hJ hJdet hx (hN.trans h),
    fun h z hz hz0 ↦ Set.disjoint_left.1 h (hzero ⟨hz, hz0⟩) hz⟩

/-- **Computed interval Newton test on a box.** Let `ι` be finite, let every Jacobian entry
`fderiv ℝ f z (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at every point `z` of the box `X` lie in
`J i j`, and let `x ∈ box X` and `f x ∈ box b`. If the interval residual
`R (b - J y) + (I - R J) E` has its box in the interior of `box E`, then every matrix of
`matrixBox J` is nonsingular and, with `N = box (newtonEnclosure J b R x y E)`: every zero of `f`
in `box X` lies in `N`; if `N ⊆ box X`, then `f` has exactly one zero in `box X`; and if `N` is
disjoint from `box X`, then `f` has no zero in `box X`. -/
theorem intervalNewton_of_linearResidual {X : ι → NonemptyInterval ℝ}
    (hJ : ∀ z ∈ box X, ∀ i j, fderiv ℝ f z (Pi.single j 1) i ∈ J i j) (hx : x ∈ box X)
    (hb : f x ∈ box b) (hE : box (linearResidual J b R y E) ⊆ interior (box E)) :
    (∀ M ∈ matrixBox J, M.det ≠ 0) ∧
      {z ∈ box X | f z = 0} ⊆ box (newtonEnclosure J b R x y E) ∧
      (box (newtonEnclosure J b R x y E) ⊆ box X → ∃! z, z ∈ box X ∧ f z = 0) ∧
      (Disjoint (box (newtonEnclosure J b R x y E)) (box X) → ∀ z ∈ box X, f z ≠ 0) :=
  (convex_box X).intervalNewton_of_linearResidual (fun z hz ↦
    (differentiableAt_of_forall_mem_matrixBox_det_ne_zero (hJ z hz) fun M hM ↦
      ((verified_linearSystem_of_fintype J b R y E hE).2 M hM).1).hasFDerivAt.hasFDerivWithinAt)
    hJ hx hb hE

end TauCeti
