/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Matrix
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import TauCeti.Algebra.Regular.NatCast

/-!
# The image of the joint Taylor map: reference values

At precision one the absolute determinant `δ_1` is `1`. At precision three, with the rows and the
columns of `TauCeti.Examples.taylorMatrix_int_three`,

`M_3 = !![1, 0, 0; 1, 2, -2; 0, 1, 1]`, `δ_3 = 4` and `M_3^* = !![4, 0, 0; -1, 1, 2; 1, -1, 2]`.

So a vector `[a, b, c]` of jet coordinates over `ℤ`, with `a` the value in order one, `b` the value
in order two and `c` the first jet in order one, comes from the Habiro ring at precision three
exactly when `4` divides `-a + b + 2 c` and `a - b + 2 c`. The matrix `M_3^*` sends `[1, 0, 0]` to
`[4, -1, 1]`, so the Taylor collection that is `1` in order one and `0` in the other orders does not
come from an element of the Habiro ring, over `ℤ` or over `ℤ_2`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, Proposition 5.2 and its surrounding discussion, p. 63.
-/

public section

open Matrix TauCeti CycloCompletion TaylorProduct

namespace TauCeti.Examples

/-- At precision one the Taylor matrix is empty, and its absolute determinant is `1`. -/
example : taylorAbsDet 1 = 1 := by
  obtain ⟨e⟩ := nonempty_digitIndex_equiv_jetIndex 1
  have : IsEmpty (jetIndex 1) := e.symm.isEmpty_congr.2 (by simp)
  rw [taylorAbsDet_eq e, det_isEmpty, Int.natAbs_one]

/-- Over `ℤ` the adjugate identities hold without a coefficient change. -/
example (N : ℕ) : taylorMatrix ℤ N * taylorAdjugate N = (taylorAbsDet N : ℤ) • 1 := by
  have h : (taylorAdjugate N).map (Int.cast : ℤ → ℤ) = taylorAdjugate N := by
    ext
    simp
  rw [← h, taylorMatrix_mul_taylorAdjugate]

/-- At precision three the absolute determinant is `4`. -/
theorem taylorAbsDet_three : taylorAbsDet 3 = 4 := by
  let r := Equiv.ofBijective rowThree rowThree_bijective
  let c := Equiv.ofBijective colThree colThree_bijective
  have h : ((taylorMatrix ℤ 3).submatrix id (c.symm.trans r).symm).submatrix r r =
      !![1, 0, 0; 1, 2, -2; 0, 1, 1] := by
    rw [← taylorMatrix_int_three]
    ext
    simp [r, c]
  rw [taylorAbsDet_eq (c.symm.trans r), ← det_submatrix_equiv_self r, h, det_fin_three]
  simp

/-- **The signed adjugate at precision three.** -/
theorem taylorAdjugate_three :
    (taylorAdjugate 3).submatrix colThree rowThree = !![4, 0, 0; -1, 1, 2; 1, -1, 2] := by
  let r := Equiv.ofBijective rowThree rowThree_bijective
  let c := Equiv.ofBijective colThree colThree_bijective
  have h := (taylorMatrix ℤ 3).signedAdjugate_submatrix (c.symm.trans r) r c (Equiv.refl _)
  rw [← taylorAdjugate_eq] at h
  have hM : (taylorMatrix ℤ 3).submatrix r c = !![1, 0, 0; 1, 2, -2; 0, 1, 1] := by
    simpa [r, c] using taylorMatrix_int_three
  have hdet : (!![1, 0, 0; 1, 2, -2; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 4 := by
    rw [det_fin_three]
    simp
  rw [hM, signedAdjugate_refl, hdet, adjugate_fin_three_of] at h
  refine h.symm.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The congruences at precision three.** If `2` is not a zero divisor of `R`, a Taylor collection
over `R` with the values `a` and `b` in orders one and two and the first jet `c` in order one comes
from the completion at precision three exactly when `4` divides `-a + b + 2 c` and
`a - b + 2 c`. -/
theorem exists_sub_iota_mem_weightIdeal_three_iff {R : Type*} [CommRing R]
    (hR : IsLeftRegular (2 : R)) {f : TaylorProduct R} :
    (∃ x, f - iota R x ∈ weightIdeal R 3) ↔
      4 ∣ -coord 1 0 0 f + coord 2 0 0 f + 2 * coord 1 1 0 f ∧
        4 ∣ coord 1 0 0 f - coord 2 0 0 f + 2 * coord 1 1 0 f := by
  let r := Equiv.ofBijective rowThree rowThree_bijective
  have h : ((taylorAdjugate 3).map Int.cast *ᵥ jet 3 f) ∘ colThree =
      !![4, 0, 0; -1, 1, 2; 1, -1, 2].map (Int.cast : ℤ → R) *ᵥ (jet 3 f ∘ rowThree) := by
    have hr := submatrix_mulVec_equiv ((taylorAdjugate 3).map (Int.cast : ℤ → R))
      (jet 3 f ∘ r) colThree r
    rw [Function.comp_assoc, r.self_comp_symm, Function.comp_id, submatrix_map] at hr
    rw [← hr, ← taylorAdjugate_three, Equiv.coe_ofBijective]
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Function.comp_apply] at h0 h1 h2
  rw [exists_sub_iota_mem_weightIdeal_iff (by simpa using hR),
    colThree_bijective.surjective.forall, taylorAbsDet_three]
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2]
  simp [mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Let `R` be torsion-free as a `ℤ`-module, with `2` not a unit, for instance `ℤ` or `ℤ_2`. The
Taylor collection over `R` that is `1` in order one and `0` in the other orders is not the Taylor
collection of an element of the completion. -/
theorem single_one_notMem_range_iota {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]
    (hR : ¬IsUnit (2 : R)) : (Pi.single 1 1 : TaylorProduct R) ∉ Set.range (iota R) := by
  intro h
  have : HasUniqueDiv R := .of_isTorsionFree ℤ R
  have h2 : IsLeftRegular (2 : R) := by
    simpa using (isRegular_natCast_of_ne_zero (S := R) two_ne_zero).left
  have h4 := ((exists_sub_iota_mem_weightIdeal_three_iff h2).1
    (mem_range_iota_iff_forall_exists_sub_mem.1 h 3)).1
  have hc (m : ℕ+) (k : ℕ) : coord m k 0 (Pi.single 1 1 : TaylorProduct R) =
      if m = 1 ∧ k = 0 then 1 else 0 := by
    rcases eq_or_ne m 1 with rfl | hm
    · simpa [coord_apply] using coord_one (R := R) 1 k 0
    · simp [coord_apply, hm]
  rw [hc, hc, hc] at h4
  refine hR (isUnit_of_dvd_unit (dvd_trans ⟨2, by norm_num⟩ h4) ?_)
  simp

end TauCeti.Examples
