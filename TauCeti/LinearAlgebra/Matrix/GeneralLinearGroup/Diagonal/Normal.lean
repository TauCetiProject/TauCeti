/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Normal subgroups of `GLₙ` containing the diagonal matrices

Over a field with more than two elements, the diagonal matrices are contained in no proper normal
subgroup of `GLₙ`. The commutators of the diagonal matrices with the elementary matrices give all
the elementary matrices, and by Gaussian elimination these generate `GLₙ` together with the
diagonal matrices.

## Main results

* `TauCeti.elementarySubgroup_le_of_normal_of_diagonal_mem`: over any ring with a unit `a` such
  that `a - 1` is a unit, a normal subgroup containing the diagonal matrices contains the
  elementary matrices.
* `TauCeti.eq_top_of_normal_of_diagonal_mem`: over a field with more than two elements, a normal
  subgroup of `GLₙ` containing the diagonal matrices is all of `GLₙ`.

## References

* C. A. Weibel, *The K-book*, Chapter III, §1.
-/

public section

open Matrix

open scoped commutatorElement

namespace TauCeti

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- Over a ring with a unit `a` such that `a - 1` is a unit, a normal subgroup of `GLₙ` containing
the diagonal matrices contains the elementary subgroup. -/
theorem elementarySubgroup_le_of_normal_of_diagonal_mem {A : Type*} [Ring A]
    {N : Subgroup (GL n A)} [N.Normal] (a : Aˣ) (ha : IsUnit ((a : A) - 1))
    (hN : ∀ t : n → Aˣ, GeneralLinearGroup.diagonal t ∈ N) : elementarySubgroup n A ≤ N := by
  obtain ⟨u, hu⟩ := ha
  refine elementarySubgroup_le_iff.2 fun i j hij c ↦ ?_
  have hc : transvectionUnit hij c =
      ⁅GeneralLinearGroup.diagonal (Pi.mulSingle i a), transvectionUnit hij (↑u⁻¹ * c)⁆ := by
    rw [commutatorElement_diagGL_mulSingle_transvectionUnit, ← hu, Units.mul_inv_cancel_left]
  rw [hc, commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (transvectionUnit _ _)]
  exact mul_mem (hN _) (‹N.Normal›.conj_mem _ (inv_mem (hN _)) _)

/-- **Over a field with more than two elements, no proper normal subgroup of `GLₙ` contains the
diagonal matrices.** The hypothesis on the field is the existence of a unit `a ≠ 1`. -/
theorem eq_top_of_normal_of_diagonal_mem {K : Type*} [Field K] {N : Subgroup (GL n K)} [N.Normal]
    (a : Kˣ) (ha : a ≠ 1) (hN : ∀ t : n → Kˣ, GeneralLinearGroup.diagonal t ∈ N) : N = ⊤ := by
  have hE := elementarySubgroup_le_of_normal_of_diagonal_mem (N := N) a
    (sub_ne_zero.2 fun h ↦ ha (Units.ext h)).isUnit hN
  refine eq_top_iff.2 fun g _ ↦ ?_
  suffices h : ∀ h : (g : Matrix n n K).det ≠ 0,
      GeneralLinearGroup.mkOfDetNeZero (g : Matrix n n K) h ∈ N by
    convert h (GeneralLinearGroup.det_ne_zero g)
    exact Units.ext rfl
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M ↦ ∀ h : M.det ≠ 0, GeneralLinearGroup.mkOfDetNeZero M h ∈ N) g
    (GeneralLinearGroup.det_ne_zero g) ?_ ?_ ?_
  · intro D _ hD
    have hD' (i : n) : D i ≠ 0 := by
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      exact hD i (Finset.mem_univ i)
    convert hN fun i ↦ Units.mk0 (D i) (hD' i)
    refine Units.ext ?_
    ext i j
    rw [GeneralLinearGroup.coe_diagonal_apply]
    rfl
  · intro t ht
    convert hE (transvectionUnit_mem_elementarySubgroup t.hij t.c)
    refine Units.ext ?_
    rw [coe_transvectionUnit]
    rfl
  · intro A B hA hB hAN hBN hAB
    convert mul_mem (hAN hA) (hBN hB)
    exact Units.ext rfl

end TauCeti
