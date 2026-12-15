/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Generation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.SumRootGeneration
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant
import Mathlib.Order.Minimal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Generators of the integral symplectic group

The transvections along the standard basis vectors and along the sums
of adjacent upper basis vectors generate the full integral symplectic group.

First obtain the long and difference root subgroups. These supply paired
row operations. In each remaining column take a pivot of least nonzero
absolute value. Euclidean division shows that the pivot divides each entry
whose row index lies outside the set of fixed column indices. These entries
are still primitive, since the inverse fixes the same columns. Hence the
pivot is a unit. The alternating form forces the paired rows to stay fixed,
allowing reduction in any column order.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

variable {m : ℕ}

section

private abbrev ind (m : ℕ) := Fin (m + m)

private theorem flip_flip (i : ind m) : finAddFlip (finAddFlip i) = i := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]

private theorem flip_ne (i : ind m) : finAddFlip i ≠ i := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl j =>
    rw [finSumFinEquiv_apply_left, finAddFlip_apply_castAdd]
    exact Fin.finSumFinEquiv_inr_ne_inl j j
  | inr j =>
    rw [finSumFinEquiv_apply_right, finAddFlip_apply_natAdd]
    exact Fin.finSumFinEquiv_inl_ne_inr j j

private abbrev mat (g : GLSymplecticFin m ℤ) := g.val.val

private def sign (i : ind m) : ℤ :=
  Sum.elim (fun _ ↦ -1) (fun _ ↦ 1) (finSumFinEquiv.symm i)

private theorem sign_ne (i : ind m) : sign i ≠ 0 := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [sign, Equiv.symm_apply_apply]
  cases i <;> simp

private theorem J_entry (i j : ind m) :
    JFin m ℤ i j = if finAddFlip i = j then sign i else 0 := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [sign, Equiv.symm_apply_apply]
  cases i with
  | inl k =>
    have h := congrFun (single_inl_vecMul_JFin (R := ℤ) k) j
    simpa only [Matrix.single_one_vecMul, Matrix.row_apply, Pi.neg_apply, Pi.single_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd,
      Sum.elim_inl, neg_ite, neg_zero, eq_comm] using h
  | inr k =>
    have h := congrFun (single_inr_vecMul_JFin (R := ℤ) k) j
    simpa only [Matrix.single_one_vecMul, Matrix.row_apply, Pi.single_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_natAdd,
      Sum.elim_inr, eq_comm] using h

private theorem row_of_column {g : GLSymplecticFin m ℤ} {i : ind m}
    (hi : ∀ j, mat g j i = (1 : Matrix (ind m) (ind m) ℤ) j i) (j : ind m) :
    mat g (finAddFlip i) j = (1 : Matrix (ind m) (ind m) ℤ) (finAddFlip i) j := by
  have he : (mat g)ᵀ * JFin m ℤ * mat g = JFin m ℤ := mem_iff'.mp g.property
  have h := congrFun (congrFun he i) j
  rw [Matrix.mul_assoc, Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply, hi, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  apply mul_left_cancel₀ (sign_ne i)
  simpa only [Matrix.mul_apply, J_entry, Matrix.one_apply, ite_mul, mul_ite, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

/-- Row additions allowed to preserve the columns indexed by `s`. -/
private def CanAdd (H : Subgroup (GLSymplecticFin m ℤ)) (s : Set (ind m)) :=
  ∀ ⦃i j : ind m⦄, i ≠ j → j ∉ s → finAddFlip i ∉ s → ∀ c : ℤ, ∃ g ∈ H, ∃ d : ℤ,
    (i = finAddFlip j → d = 0) ∧
      mat g = 1 + Matrix.single i j c + Matrix.single (finAddFlip j) (finAddFlip i) d

private theorem canAdd_of_roots (H : Subgroup (GLSymplecticFin m ℤ))
    (hd : ∀ {i j : Fin m} (h : i ≠ j) (c : ℤ), differenceShortRootUnit h c ∈ H)
    (hu : ∀ (i : Fin m) (c : ℤ), positiveLongRootTransvectionUnit i c ∈ H)
    (hl : ∀ (i : Fin m) (c : ℤ), negativeLongRootTransvectionUnit i c ∈ H) :
    ∀ s, CanAdd H s := by
  intro _ i j h _ _ c
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · have hij : i ≠ j := fun e ↦ h (by rw [e])
    refine ⟨_, hd hij c, -c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_left j, finAddFlip_apply_castAdd]
      exact fun he ↦ (Fin.finSumFinEquiv_inl_ne_inr i j he).elim
    rw [mat, coe_differenceShortRootUnit_eq_one_add_single_sub_single,
      sub_eq_add_neg, Matrix.single_neg]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd]
  · by_cases hij : i = j
    · subst j
      refine ⟨_, hu i c, 0, fun _ ↦ rfl, ?_⟩
      rw [mat, coe_positiveLongRootTransvectionUnit, coe_transvectionUnit, Matrix.transvection,
        Matrix.single_zero, add_zero]
    refine ⟨_, positiveSumShortRootUnit_mem_of_difference_long H hij c
      (hd hij 1) (hu j c) (hu i c), c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_right j, finAddFlip_apply_natAdd]
      exact fun he ↦ (differenceShortRoot_first_indices_ne hij he).elim
    rw [mat, coe_positiveSumShortRootUnit, Units.val_mul, coe_transvectionUnit,
      coe_transvectionUnit, Matrix.transvection, Matrix.transvection,
      Matrix.one_add_single_mul_one_add_single_of_ne (Fin.finSumFinEquiv_inr_ne_inl j j)]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd,
      finAddFlip_apply_natAdd]
  · by_cases hij : i = j
    · subst j
      refine ⟨_, hl i c, 0, fun _ ↦ rfl, ?_⟩
      rw [mat, coe_negativeLongRootTransvectionUnit, coe_transvectionUnit, Matrix.transvection,
        Matrix.single_zero, add_zero]
    refine ⟨_, negativeSumShortRootUnit_mem_of_difference_long H hij c
      (hd hij 1) (hl i (-c)) (hl j (-c)), c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_left j, finAddFlip_apply_castAdd]
      exact fun he ↦ (differenceShortRoot_second_indices_ne (Ne.symm hij) he).elim
    rw [mat, coe_negativeSumShortRootUnit, Units.val_mul, coe_transvectionUnit,
      coe_transvectionUnit, Matrix.transvection, Matrix.transvection,
      Matrix.one_add_single_mul_one_add_single_of_ne (Fin.finSumFinEquiv_inl_ne_inr j j)]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd,
      finAddFlip_apply_natAdd]
  · have hji : j ≠ i := fun e ↦ h (by rw [e])
    refine ⟨_, hd hji (-c), -c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_right j, finAddFlip_apply_natAdd]
      exact fun he ↦ (Fin.finSumFinEquiv_inr_ne_inl i j he).elim
    rw [mat, coe_differenceShortRootUnit_eq_one_add_single_sub_single,
      sub_eq_add_neg, Matrix.single_neg, neg_neg, add_right_comm]
    simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finAddFlip_apply_natAdd]

variable {H : Subgroup (GLSymplecticFin m ℤ)} {s : Set (Fin (m + m))}
  {g A : GLSymplecticFin m ℤ}

/-- The current matrix `A` is in the left orbit of `g` under `H` and
already agrees with the identity in all columns indexed by `s`. -/
private def Reduced (H : Subgroup (GLSymplecticFin m ℤ)) (s : Set (ind m))
    (g A : GLSymplecticFin m ℤ) : Prop :=
  A * g⁻¹ ∈ H ∧ ∀ i ∈ s, ∀ j, mat A j i = (1 : Matrix (ind m) (ind m) ℤ) j i

private theorem fixed_row (hA : Reduced H s g A) {i : ind m} (hi : finAddFlip i ∈ s)
    (j : ind m) :
    mat A i j = (1 : Matrix (ind m) (ind m) ℤ) i j := by
  have h := row_of_column (hA.2 (finAddFlip i) hi) j
  rw [flip_flip] at h
  exact h

private theorem available (hA : Reduced H s g A) {p i : ind m}
    (hi : i ≠ p) (h : mat A i p ≠ 0) : finAddFlip i ∉ s := by
  intro hm
  exact h ((fixed_row hA hm p).trans (by rw [Matrix.one_apply_ne hi]))

private theorem row_add_formula (A : GLSymplecticFin m ℤ) (i j k l : ind m) (c d : ℤ)
    (r p : ind m) :
    ((1 + Matrix.single i j c + Matrix.single k l d) * mat A) r p =
      mat A r p + (if r = i then c * mat A j p else 0) +
        (if r = k then d * mat A l p else 0) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.single_mul_apply, Matrix.single_mul_apply]

/-- Add a multiple of row `j` to row `i` and compensate in the paired row.
The two excluded coordinates ensure that previously cleared columns stay fixed. -/
private theorem add_row (hH : CanAdd H s) (hA : Reduced H s g A)
    {i j : ind m} (hij : i ≠ j) (hj : j ∉ s) (hi : finAddFlip i ∉ s) (c : ℤ) (p : ind m) :
    ∃ B, Reduced H s g B ∧ mat B i p = mat A i p + c * mat A j p ∧
      ∀ r, r ≠ i → r ≠ finAddFlip j → mat B r p = mat A r p := by
  obtain ⟨u, hu, d, hd, hm⟩ := hH hij hj hi c
  have he (r q : ind m) : mat (u * A) r q = mat A r q +
      (if r = i then c * mat A j q else 0) +
      (if r = finAddFlip j then d * mat A (finAddFlip i) q else 0) := by
    change (mat u * mat A) r q = _
    rw [hm, row_add_formula]
  refine ⟨u * A, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mul_assoc]
    exact H.mul_mem hu hA.1
  · intro q hq r
    have hjq : j ≠ q := by rintro rfl; exact hj hq
    have hiq : finAddFlip i ≠ q := by rintro rfl; exact hi hq
    simp [he, hA.2 q hq, Matrix.one_apply, hjq, hiq]
  · rw [he, ite_eq_left rfl]
    by_cases h : i = finAddFlip j
    · rw [hd h, zero_mul, ite_self, add_zero]
    simp [h]
  · intro r hr hr'
    simp [he, hr, hr']


private theorem free_pivot (hA : Reduced H s g A) {p : ind m} (ha : mat A p p ≠ 1) :
    p ∉ s ∧ finAddFlip p ∉ s := by
  constructor
  · intro h
    exact ha ((hA.2 p h p).trans (Matrix.one_apply_eq _))
  · intro h
    exact ha ((fixed_row hA h p).trans (Matrix.one_apply_eq _))

/-- The entries in rows outside the set of fixed column indices are still
primitive. The fixed columns of the inverse contribute zero to this dot product. -/
private theorem column_dvd {a : ℤ} (hA : Reduced H s g A) {p : ind m} (hp : p ∉ s)
    (hd : ∀ i ∉ s, a ∣ mat A i p) : a ∣ 1 := by
  have he : mat A⁻¹ * mat A = 1 := by
    change mat (A⁻¹ * A) = _
    rw [inv_mul_cancel]
    rfl
  have h := congrFun (congrFun he p) p
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i ∈ s
  · have hpi : p ≠ i := by rintro rfl; exact hp hi
    have hz := congrFun (congrFun he p) i
    rw [Matrix.mul_apply, Matrix.one_apply_ne hpi] at hz
    simp only [hA.2 i hi, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
    rw [hz, zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (hd i hi) _

private theorem pivot_exists (hH : CanAdd H s) (hA : Reduced H s g A) (p : ind m) :
    ∃ B, Reduced H s g B ∧ mat B p p ≠ 0 := by
  by_cases ha : mat A p p = 0
  · obtain ⟨hp, hm⟩ := free_pivot hA (p := p) (by rw [ha]; exact zero_ne_one)
    have hn : ∃ i ∉ s, mat A i p ≠ 0 := by
      by_contra! h
      exact zero_ne_one (zero_dvd_iff.mp (column_dvd (a := 0) hA hp
        (fun i hi ↦ zero_dvd_iff.mpr (h i hi)))).symm
    obtain ⟨i, hi, hn⟩ := hn
    have hip : i ≠ p := by rintro rfl; exact hn ha
    obtain ⟨B, hB, he, _⟩ := add_row hH hA hip.symm hi hm 1 p
    refine ⟨B, hB, ?_⟩
    rwa [he, ha, zero_add, one_mul]
  exact ⟨A, hA, ha⟩

private theorem least_pivot (hH : CanAdd H s) (hA : Reduced H s g A) (p : ind m) :
    ∃ B, Reduced H s g B ∧ mat B p p ≠ 0 ∧
      ∀ C, Reduced H s g C → mat C p p ≠ 0 → (mat B p p).natAbs ≤ (mat C p p).natAbs := by
  obtain ⟨B, hB⟩ := exists_minimalFor_of_wellFoundedLT
    (fun C ↦ Reduced H s g C ∧ mat C p p ≠ 0) (fun C ↦ (mat C p p).natAbs)
    (pivot_exists hH hA p)
  exact ⟨B, hB.1.1, hB.1.2, fun _ hC hc ↦ hB.le ⟨hC, hc⟩⟩

private theorem remainder_step {a b : ℤ} (ha : a ≠ 0) (hd : ¬ a ∣ b) :
    ∃ c : ℤ, a + c * (b % a) ≠ 0 ∧ (a + c * (b % a)).natAbs < a.natAbs := by
  have hr : b % a ≠ 0 := mt Int.dvd_of_emod_eq_zero hd
  have hn := Int.emod_nonneg b ha
  have ht := Int.emod_lt_abs b ha
  rw [← Int.natCast_natAbs] at ht
  by_cases h : 0 < a
  · refine ⟨-1, ?_⟩
    rw [neg_one_mul]
    omega
  refine ⟨1, ?_⟩
  rw [one_mul]
  omega

/-- A nonzero remainder could be used to decrease the pivot by a second row addition. -/
private theorem least_dvd (hH : CanAdd H s) (hA : Reduced H s g A)
    {p : ind m} (ha : mat A p p ≠ 0)
    (hmin : ∀ C, Reduced H s g C → mat C p p ≠ 0 → (mat A p p).natAbs ≤ (mat C p p).natAbs) :
    mat A p p ∣ 1 := by
  by_cases hu : mat A p p = 1
  · rw [hu]
  obtain ⟨hp, hm⟩ := free_pivot hA hu
  apply column_dvd hA hp
  intro i hsi
  by_contra hd
  have hi : mat A i p ≠ 0 := fun h ↦ hd (h ▸ dvd_zero _)
  have hip : i ≠ p := by rintro rfl; exact hd (dvd_refl _)
  have hmi := available hA hip hi
  obtain ⟨B, hB, hbi, he⟩ := add_row hH hA hip hp hmi (-(mat A i p / mat A p p)) p
  rw [neg_mul, mul_comm (_ / _), ← sub_eq_add_neg, ← Int.emod_def] at hbi
  obtain ⟨c, hc, ht⟩ := remainder_step ha hd
  obtain ⟨C, hC, hcp, _⟩ :=
    add_row hH hB hip.symm hsi hm c p
  rw [he p hip.symm (flip_ne p).symm, hbi] at hcp
  rw [← hcp] at hc ht
  exact (hmin C hC hc).not_gt ht

private theorem unit_pivot (hH : CanAdd H s) (hA : Reduced H s g A) (p : ind m) :
    ∃ B, Reduced H s g B ∧ mat B p p = 1 := by
  obtain ⟨B, hB, hb, hmin⟩ := least_pivot hH hA p
  have hd := least_dvd hH hB hb hmin
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hd) with h | h
  · exact ⟨B, hB, h⟩
  obtain ⟨hp, hm⟩ := free_pivot hB (p := p) (by rw [h]; omega)
  obtain ⟨C, hC, hc, he⟩ :=
    add_row hH hB (flip_ne p) hp (by rwa [flip_flip]) (mat B (finAddFlip p) p + 1) p
  obtain ⟨D, hD, hd, _⟩ := add_row hH hC (flip_ne p).symm hm hm (-2) p
  refine ⟨D, hD, ?_⟩
  rw [hd, he p (flip_ne p).symm (flip_ne p).symm, hc, h]
  ring

/-- Clear all specified entries except the pivot and its partner. Compensating
for a row addition can change the partner, so clear that one last. -/
private theorem clear_rows (hH : CanAdd H s) (hA : Reduced H s g A)
    (p : ind m) (F : Finset (ind m)) :
    ∃ B, Reduced H s g B ∧ mat B p p = 1 ∧
      ∀ i ∈ F, i ≠ p → i ≠ finAddFlip p → mat B i p = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨B, hB, hb⟩ := unit_pivot hH hA p
    exact ⟨B, hB, hb, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨B, hB, hb, hz⟩ := ih
    by_cases h : i ≠ p ∧ i ≠ finAddFlip p ∧ mat B i p ≠ 0
    · obtain ⟨hip, _, hn⟩ := h
      have hp : p ∉ s := fun h ↦ hn ((hB.2 _ h i).trans (Matrix.one_apply_ne hip))
      have hmi := available hB hip hn
      obtain ⟨C, hC, hc, he⟩ := add_row hH hB hip hp hmi (-(mat B i p)) p
      refine ⟨C, hC, (he p hip.symm (flip_ne p).symm).trans hb, ?_⟩
      intro j hj hjp hjm
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hc, hb, mul_one, add_neg_cancel]
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      exact (he j hji hjm).trans (hz j hj hjp hjm)
    refine ⟨B, hB, hb, ?_⟩
    intro j hj hjp hjm
    rcases Finset.mem_insert.mp hj with rfl | hj
    · by_contra hn
      exact h ⟨hjp, hjm, hn⟩
    exact hz j hj hjp hjm

private theorem clear_column (hH : CanAdd H s) (hA : Reduced H s g A) (p : ind m) :
    ∃ B, Reduced H (insert p s) g B := by
  by_cases hp : p ∈ s
  · rw [Set.insert_eq_of_mem hp]
    exact ⟨A, hA⟩
  obtain ⟨B, hB, hb, hz⟩ := clear_rows hH hA p Finset.univ
  have hm : finAddFlip (finAddFlip p) ∉ s := by rwa [flip_flip]
  obtain ⟨C, hC, hc, he⟩ := add_row hH hB (flip_ne p) hp hm (-(mat B (finAddFlip p) p)) p
  refine ⟨C, hC.1, ?_⟩
  intro i hi j
  rcases Set.mem_insert_iff.mp hi with rfl | hi
  · by_cases hj : j = i
    · rw [hj, he _ (flip_ne _).symm (flip_ne _).symm, hb, Matrix.one_apply_eq]
    rw [Matrix.one_apply_ne hj]
    by_cases hm : j = finAddFlip i
    · rw [hm, hc, hb, mul_one, add_neg_cancel]
    rw [he _ hm hm, hz _ (Finset.mem_univ _) hj hm]
  exact hC.2 i hi j

private theorem mem_of_canAdd (hH : ∀ s, CanAdd H s) (g : GLSymplecticFin m ℤ) : g ∈ H := by
  have reduce (F : Finset (ind m)) : ∃ B, Reduced H (F : Set (ind m)) g B := by
    induction F using Finset.induction_on with
    | empty => exact ⟨g, by simp [Reduced]⟩
    | @insert p F _ ih =>
      obtain ⟨A, hA⟩ := ih
      rw [Finset.coe_insert]
      exact clear_column (hH _) hA p
  obtain ⟨A, hA, hs⟩ := reduce Finset.univ
  have he : A = 1 := by
    refine Subtype.ext (Units.ext (Matrix.ext ?_))
    intro i j
    exact hs j (Finset.mem_univ _) i
  rw [he, one_mul, H.inv_mem_iff] at hA
  exact hA

end

/-- The long and difference root subgroups generate the integral symplectic group.
The proof proceeds by Euclidean reduction by paired row operations. -/
theorem eq_top_of_difference_of_long_int (H : Subgroup (GLSymplecticFin m ℤ))
    (hd : ∀ {i j : Fin m} (h : i ≠ j) (c : ℤ), differenceShortRootUnit h c ∈ H)
    (hu : ∀ (i : Fin m) (c : ℤ), positiveLongRootTransvectionUnit i c ∈ H)
    (hl : ∀ (i : Fin m) (c : ℤ), negativeLongRootTransvectionUnit i c ∈ H) : H = ⊤ :=
  top_unique fun g _ ↦ mem_of_canAdd (canAdd_of_roots H hd hu hl) g

private theorem mem_of_parameter_one {H : Subgroup (GLSymplecticFin m ℤ)}
    {v : Fin (m + m) → ℤ} (h : symplecticTransvection v 1 ∈ H) (c : ℤ) :
    symplecticTransvection v c ∈ H := by
  have h₁ : symplecticTransvectionHom v (Multiplicative.ofAdd 1) ∈ H := by simpa using h
  have hp := H.zpow_mem h₁ c
  rw [← map_zpow, symplecticTransvectionHom_apply] at hp
  simpa using hp

private theorem upper_sum_to_mixed {i j : Fin m} (h : i ≠ j) :
    (positiveLongRootTransvectionUnit j (-1 : ℤ) *
        negativeLongRootTransvectionUnit j 1).val.val *ᵥ
      (Pi.single (finSumFinEquiv (Sum.inl i)) 1 + Pi.single (finSumFinEquiv (Sum.inl j)) 1) =
      Pi.single (finSumFinEquiv (Sum.inl i)) 1 + Pi.single (finSumFinEquiv (Sum.inr j)) 1 := by
  rw [Subgroup.coe_mul, Units.val_mul, coe_positiveLongRootTransvectionUnit,
    coe_negativeLongRootTransvectionUnit, coe_transvectionUnit, coe_transvectionUnit,
    ← Matrix.mulVec_mulVec, Matrix.transvection_mulVec, Matrix.transvection_mulVec]
  simp only [Pi.add_apply, Pi.single_eq_of_ne (differenceShortRoot_first_indices_ne h).symm,
    Pi.single_eq_of_ne (Fin.finSumFinEquiv_inr_ne_inl j i),
    Pi.single_eq_of_ne (Fin.finSumFinEquiv_inr_ne_inl j j), Pi.single_eq_same,
    zero_add, mul_one, Pi.single_neg]
  abel

/-- Transvections of parameter one along the coordinate vectors and the sums of
adjacent upper coordinate vectors generate the integral symplectic group.
The sign convention for `JFin` changes the signs of the parameters, which
does not affect generation since opposite parameters give inverse elements. -/
theorem eq_top_of_integral_symplecticTransvections (H : Subgroup (GLSymplecticFin m ℤ))
    (hcoord : ∀ i : Fin (m + m), symplecticTransvection (Pi.single i 1) 1 ∈ H)
    (hsum : ∀ i j : Fin m, i.val + 1 = j.val →
      symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
        Pi.single (finSumFinEquiv (Sum.inl j)) 1) 1 ∈ H) : H = ⊤ := by
  have hu (i : Fin m) (c : ℤ) : positiveLongRootTransvectionUnit i c ∈ H := by
    rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection]
    exact mem_of_parameter_one (hcoord _) _
  have hl (i : Fin m) (c : ℤ) : negativeLongRootTransvectionUnit i c ∈ H := by
    rw [negativeLongRootTransvectionUnit_eq_symplecticTransvection]
    exact mem_of_parameter_one (hcoord _) _
  refine eq_top_of_difference_of_long_int H ?_ hu hl
  refine fun {_ _} hij c ↦ differenceShortRootUnit_mem_of_adjacent H ?_ hij c
  intro i j hij c hadj
  have hs : symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
      Pi.single (finSumFinEquiv (Sum.inl j)) 1) 1 ∈ H := by
    rcases hadj with h | h
    · exact hsum i j h
    rw [add_comm (Pi.single _ _)]
    exact hsum j i h
  have hw := H.mul_mem (hu j (-1)) (hl j 1)
  have he := H.mul_mem (H.mul_mem hw (mem_of_parameter_one hs c)) (H.inv_mem hw)
  rw [mul_symplecticTransvection_mul_inv, upper_sum_to_mixed hij] at he
  rw [differenceShortRootUnit_eq_symplecticTransvection]
  exact H.mul_mem (H.mul_mem he (mem_of_parameter_one (hcoord _) _))
    (mem_of_parameter_one (hcoord _) _)

end TauCeti.GLSymplecticFin
