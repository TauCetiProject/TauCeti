/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.Modular.Generators
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.NumberTheory.Modular
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.NumberTheory.Modular.Abelianization
import TauCeti.NumberTheory.Modular.Stabilizer

/-!
# Torsion in the modular group

Every element of finite order of `PSL(2, ℤ)` is conjugate to exactly one of `1`, `S`, `R` and
`R²`, where `S = (0 -1; 1 0)` and `R = S T = (0 -1; 1 1)`. In the free-product picture
`PSL(2, ℤ) = ℤ/2 ∗ ℤ/3` these are the elements of the two factors, and the statement is the
classification of torsion in a free product. Here it is proved geometrically. A nontrivial element
of finite order has an elliptic representative, since hyperbolic and parabolic elements have
infinite order, so it fixes a point of the upper half-plane. Moving that point into the standard
fundamental domain, it becomes `i` or `ρ`, and the stabilisers of these two points are generated
by `S` and by `R`, respectively. Finally `R` and `R²` are not conjugate, because their images `4`
and `2` in the abelianization `ℤ/6` differ.

In particular the elements of order two are the conjugates of `S`, and those of order three the
conjugates of `R` or of `R² = R⁻¹`. These are the nontrivial elliptic elements of `PSL(2, ℤ)` (a
point of `ℍ` is elliptic for a subgroup `Γ'` only if its stabilizer in `Γ'` is nontrivial). Every
nontrivial finite-order element has nontrivial image in the abelianization, so the commutator
subgroup `[PSL(2, ℤ), PSL(2, ℤ)]` is torsion-free.

## Main declarations

* `TauCeti.ModularGroup.isOfFinOrder_iff_exists_smul_eq_self`: an element has finite order
  exactly when it fixes a point of the upper half-plane.
* `TauCeti.ModularGroup.isOfFinOrder_iff_eq_one_or_isConj`: an element has finite order exactly
  when it is `1` or conjugate to `S`, `R` or `R²`.
* `TauCeti.ModularGroup.isConj_coe_S_iff_orderOf_eq_two`: the elements of order two form the
  conjugacy class of `S`.
* `TauCeti.ModularGroup.orderOf_eq_three_iff_isConj`: the elements of order three form the
  conjugacy classes of `R` and `R²`.
* `TauCeti.ModularGroup.not_isConj_coe_R_coe_R_sq`: these two classes are distinct.
* `TauCeti.ModularGroup.orderOf_mem_of_isOfFinOrder`: every finite-order element has order `1`,
  `2`, or `3`.
* `TauCeti.ModularGroup.instIsMulTorsionFreeCommutator`: the commutator subgroup
  `[PSL(2, ℤ), PSL(2, ℤ)]` is torsion-free.
* `TauCeti.ModularGroup.sq_add_sq_eq_one_of_smul_eq_self`,
  `TauCeti.ModularGroup.im_smul_vadd_I`: the fixed-point identity
  `(γ₁₀ Re z + γ₁₁)² + (γ₁₀ Im z)² = 1` and the height formula
  `Im (γ • (x + i)) = 1 / ((γ₁₀ x + γ₁₁)² + γ₁₀²)` for `γ ∈ SL(2, ℤ)` acting through `PSL(2, ℤ)`.
* `TauCeti.ModularGroup.im_le_one_of_smul_eq_self`: a point of `ℍ` fixed by a nontrivial element
  of `PSL(2, ℤ)` has height at most `1`.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter I, §4.2.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, §2.3.
-/

public section

open scoped MatrixGroups
open UpperHalfPlane ModularGroup
open _root_.UpperHalfPlane (I)

namespace TauCeti.ModularGroup

/-- **Torsion elements of `PSL(2, ℤ)` are elliptic**: an element of finite order fixes a point
of the upper half-plane. -/
theorem exists_smul_eq_self_of_isOfFinOrder {g : PSL(2, ℤ)} (hg : IsOfFinOrder g) :
    ∃ z : ℍ, g • z = z := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  by_cases h1 : (γ : PSL(2, ℤ)) = 1
  · exact ⟨I, by rw [h1, one_smul]⟩
  have hell := Matrix.ProjectiveSpecialLinearGroup.isElliptic_of_isOfFinOrder_mk hg h1
  have hd : (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have hellR : (Matrix.SpecialLinearGroup.mapGL ℝ γ).IsElliptic := by
    rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    exact Matrix.IsElliptic.map_intCast hell
  refine ⟨fixedPt _ hellR, ?_⟩
  rw [pslMk_smul]
  exact (gl_smul_eq_self_iff_eq_fixedPt (by rw [hd]; norm_num) hellR).2 rfl

/-- **The elliptic elements of `PSL(2, ℤ)` are its torsion**: an element has finite order exactly
when it fixes a point of the upper half-plane. Point stabilisers are finite, of order at most
`3`. -/
theorem isOfFinOrder_iff_exists_smul_eq_self {g : PSL(2, ℤ)} :
    IsOfFinOrder g ↔ ∃ z : ℍ, g • z = z := by
  refine ⟨exists_smul_eq_self_of_isOfFinOrder, fun ⟨z, hz⟩ ↦ ?_⟩
  have hpos := ellipticOrder_pos (Quotient.mk'' z)
  rw [ellipticOrder_mk] at hpos
  have : Finite (MulAction.stabilizer PSL(2, ℤ) z) := Nat.finite_of_card_ne_zero hpos.ne'
  exact (MulAction.stabilizer PSL(2, ℤ) z).subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨g, hz⟩ : MulAction.stabilizer PSL(2, ℤ) z))

/-- A matrix fixing a point of `ℍ`, with nontrivial class in `PSL(2, ℤ)`, has a conjugate other
than `±1` fixing `i` or `ρ`: moving the point into the fundamental domain `𝒟`, it must be one of
the three points `i`, `ρ`, `ρ + 1` with nontrivial stabiliser, and `ρ + 1 = T ρ`. -/
private theorem exists_conj_smul_eq_I_or_eq_ρ {γ : SL(2, ℤ)} {z : ℍ} (hz : γ • z = z)
    (hγ : (γ : PSL(2, ℤ)) ≠ 1) : ∃ h : SL(2, ℤ), h * γ * h⁻¹ ≠ 1 ∧ h * γ * h⁻¹ ≠ -1 ∧
      ((h * γ * h⁻¹) • I = I ∨ (h * γ * h⁻¹) • ρ = ρ) := by
  have hfix (h : SL(2, ℤ)) : (h * γ * h⁻¹) • (h • z) = h • z := by
    rw [mul_smul, mul_smul, inv_smul_smul, hz]
  -- a conjugate of `γ` is not central, since its class in `PSL(2, ℤ)` is a conjugate of `γ ≠ 1`
  have hc (h : SL(2, ℤ)) : h * γ * h⁻¹ ∉ Subgroup.center SL(2, ℤ) := fun hc ↦ hγ <|
    (conj_eq_one_iff (a := (h : PSL(2, ℤ)))).1 <| by
      simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using
        (QuotientGroup.eq_one_iff (h * γ * h⁻¹)).2 hc
  have hne (h : SL(2, ℤ)) : h * γ * h⁻¹ ≠ 1 ∧ h * γ * h⁻¹ ≠ -1 := by
    simpa [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one, not_or] using hc h
  obtain ⟨h, hh⟩ := exists_smul_mem_fd z
  by_cases hI : h • z = I
  · exact ⟨h, (hne h).1, (hne h).2, Or.inl (hI ▸ hfix h)⟩
  by_cases hρ : h • z = ρ
  · exact ⟨h, (hne h).1, (hne h).2, Or.inr (hρ ▸ hfix h)⟩
  by_cases hρ' : h • z = (1 : ℝ) +ᵥ ρ
  · have hTρ : (T⁻¹ * h) • z = ρ := by
      rw [mul_smul, hρ', inv_smul_eq_iff, modular_T_smul]
    exact ⟨T⁻¹ * h, (hne _).1, (hne _).2, Or.inr (hTρ ▸ hfix _)⟩
  · refine (hc h ?_).elim
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    exact stabilizer_of_ne hh (hfix h) hI hρ hρ'

/-- A nontrivial element of finite order of `PSL(2, ℤ)` is conjugate to `S`, to `R` or to `R²`. -/
theorem isConj_of_isOfFinOrder {g : PSL(2, ℤ)} (hg : IsOfFinOrder g) (h1 : g ≠ 1) :
    IsConj g S ∨ IsConj g R ∨ IsConj g ((R : PSL(2, ℤ)) ^ 2) := by
  obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isOfFinOrder hg
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslMk_smul] at hz
  obtain ⟨h, hne1, hne2, hw⟩ := exists_conj_smul_eq_I_or_eq_ρ hz h1
  have hconj : IsConj (γ : PSL(2, ℤ)) ((h * γ * h⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) :=
    isConj_iff.2 ⟨h, by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
  rcases hw with hw | hw
  · have hS := stabilizer_I.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, false_or] at hS
    left
    rcases hS with hS | hS <;> rw [hS] at hconj
    · exact hconj
    · rwa [Matrix.ProjectiveSpecialLinearGroup.mk_neg] at hconj
  · have hR := stabilizer_ρ.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, false_or] at hR
    right
    rcases hR with hR | hR | hR | hR <;> rw [hR] at hconj
    · exact Or.inl (by rwa [← R_def] at hconj)
    · exact Or.inl (by rwa [Matrix.ProjectiveSpecialLinearGroup.mk_neg, ← R_def] at hconj)
    · exact Or.inr (by rwa [← R_sq, QuotientGroup.mk_pow] at hconj)
    · exact Or.inr (by
        rwa [Matrix.ProjectiveSpecialLinearGroup.mk_neg, ← R_sq, QuotientGroup.mk_pow] at hconj)

/-- **The torsion of `PSL(2, ℤ)`**: an element has finite order exactly when it is the identity
or conjugate to `S`, to `R` or to `R²`. -/
theorem isOfFinOrder_iff_eq_one_or_isConj {g : PSL(2, ℤ)} :
    IsOfFinOrder g ↔ g = 1 ∨ IsConj g S ∨ IsConj g R ∨ IsConj g ((R : PSL(2, ℤ)) ^ 2) := by
  refine ⟨fun hg ↦ (eq_or_ne g 1).imp_right (isConj_of_isOfFinOrder hg), ?_⟩
  rintro (rfl | h | h | h) <;> refine orderOf_pos_iff.1 ?_
  · simp
  · simp [h.orderOf_eq]
  · simp [h.orderOf_eq]
  · simp [h.orderOf_eq, coe_R_sq]

/-- **The elements of order two of `PSL(2, ℤ)`** are exactly the conjugates of `S`. -/
theorem isConj_coe_S_iff_orderOf_eq_two {g : PSL(2, ℤ)} : IsConj g S ↔ orderOf g = 2 := by
  refine ⟨fun h ↦ by rw [h.orderOf_eq, orderOf_coe_S], fun h ↦ ?_⟩
  have hg : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  have h1 : g ≠ 1 := by rintro rfl; simp at h
  rcases isConj_of_isOfFinOrder hg h1 with hS | hR | hR
  · exact hS
  · rw [hR.orderOf_eq, orderOf_coe_R] at h; omega
  · rw [hR.orderOf_eq, coe_R_sq, orderOf_inv, orderOf_coe_R] at h; omega

/-- **The elements of order three of `PSL(2, ℤ)`** are exactly the conjugates of `R` and of
`R² = R⁻¹`. -/
theorem orderOf_eq_three_iff_isConj {g : PSL(2, ℤ)} :
    orderOf g = 3 ↔ IsConj g R ∨ IsConj g ((R : PSL(2, ℤ)) ^ 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hg : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
    have h1 : g ≠ 1 := by rintro rfl; simp at h
    rcases isConj_of_isOfFinOrder hg h1 with hS | hR
    · rw [hS.orderOf_eq, orderOf_coe_S] at h; omega
    · exact hR
  · rintro (h | h)
    · rw [h.orderOf_eq, orderOf_coe_R]
    · rw [h.orderOf_eq, coe_R_sq, orderOf_inv, orderOf_coe_R]

/-- **`R` and `R²` are not conjugate in `PSL(2, ℤ)`**, although both have order three: their
classes in the abelianization `ℤ/6` are `4` and `2`. -/
@[simp high]
theorem not_isConj_coe_R_coe_R_sq : ¬ IsConj (R : PSL(2, ℤ)) ((R : PSL(2, ℤ)) ^ 2) := by
  intro h
  have h' := (abelianizationMulEquiv.toMonoidHom.comp Group.Abelianization.of).map_isConj h
  simp +decide [isConj_iff_eq, ← ofAdd_nsmul] at h'

/-- In `PSL(2, ℤ)`, `U` is not conjugate to `U²`. -/
@[simp high]
theorem not_isConj_coe_U_coe_U_sq : ¬ IsConj (U : PSL(2, ℤ)) ((U : PSL(2, ℤ)) ^ 2) :=
  fun h ↦ not_isConj_coe_R_coe_R_sq
    ((isConj_coe_R_coe_U_sq.trans h.symm).trans isConj_coe_U_coe_R_sq)

/-- In `PSL(2, ℤ)`, `R = S T` and `U = S T⁻¹` are not conjugate. -/
@[simp high]
theorem not_isConj_coe_R_coe_U : ¬ IsConj (R : PSL(2, ℤ)) (U : PSL(2, ℤ)) :=
  fun h ↦ not_isConj_coe_R_coe_R_sq (h.trans isConj_coe_U_coe_R_sq)

/-- Every finite-order element of `PSL(2, ℤ)` has order `1`, `2`, or `3`. -/
theorem orderOf_mem_of_isOfFinOrder {g : PSL(2, ℤ)} (hg : IsOfFinOrder g) :
    orderOf g ∈ ({1, 2, 3} : Set ℕ) := by
  rcases isOfFinOrder_iff_eq_one_or_isConj.mp hg with rfl | hc | hc | hc
  · simp
  · simp [hc.orderOf_eq]
  · simp [hc.orderOf_eq]
  · simp [hc.orderOf_eq, coe_R_sq]

/-- Every nonidentity finite-order element of `PSL(2, ℤ)` has nontrivial image in the
abelianization (`3`, `4`, or `2` in `ZMod 6`). -/
theorem abelianization_of_ne_one_of_isOfFinOrder {g : PSL(2, ℤ)} (hg : IsOfFinOrder g)
    (hne : g ≠ 1) : Group.Abelianization.of g ≠ 1 := by
  intro hab
  have h1 : abelianizationMulEquiv (Group.Abelianization.of g) = 1 := by simp [hab]
  rcases isOfFinOrder_iff_eq_one_or_isConj.mp hg with rfl | hc | hc | hc
  · exact hne rfl
  all_goals
    have heq := isConj_iff_eq.mp (Group.Abelianization.of.map_isConj hc)
    simp +decide [heq, ← ofAdd_nsmul] at h1

/-- **The commutator subgroup `[PSL(2, ℤ), PSL(2, ℤ)]` is torsion-free.** Together with
`index_commutator`, this shows the divisibility bound `6 ∣ Γ'.index`
(`Subgroup.six_dvd_index_of_isMulTorsionFree_psl2z`) is sharp. -/
instance instIsMulTorsionFreeCommutator : IsMulTorsionFree (commutator PSL(2, ℤ)) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun ⟨g, hg⟩ hne hfin ↦ by
    have hne' : g ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
    have hker : Group.Abelianization.of g = 1 :=
      MonoidHom.mem_ker.mp ((Group.Abelianization.ker_of PSL(2, ℤ)).symm ▸ hg)
    exact abelianization_of_ne_one_of_isOfFinOrder
      ((commutator PSL(2, ℤ)).subtype.isOfFinOrder hfin) hne' hker

/-! ### Heights of elliptic points -/

/-- At a point `z` fixed by the class of `γ ∈ SL(2, ℤ)` in `PSL(2, ℤ)`,
`(γ₁₀ Re z + γ₁₁)² + (γ₁₀ Im z)² = 1`: the integral form of
`Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_eq_self`. -/
theorem sq_add_sq_eq_one_of_smul_eq_self {γ : SL(2, ℤ)} {z : ℍ} (h : (γ : PSL(2, ℤ)) • z = z) :
    ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 = 1 := by
  have hsq := Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_eq_self
    (g := γ.map (Int.castRingHom ℝ)) (z := z)
    (by rwa [Matrix.SpecialLinearGroup.map_intCastRingHom_smul, ← pslMk_smul])
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom, Matrix.map_apply]
    using hsq

/-- The height formula at `x + i` for `γ ∈ SL(2, ℤ)` acting through `PSL(2, ℤ)`:
`Im (γ • (x + i)) = 1 / ((γ₁₀ x + γ₁₁)² + γ₁₀²)`, the integral form of
`Matrix.SpecialLinearGroup.im_smul_vadd_I`. -/
theorem im_smul_vadd_I (γ : SL(2, ℤ)) (x : ℝ) :
    ((γ : PSL(2, ℤ)) • (x +ᵥ I)).im = 1 / (((γ 1 0 : ℝ) * x + γ 1 1) ^ 2 + (γ 1 0 : ℝ) ^ 2) := by
  rw [pslMk_smul, ← Matrix.SpecialLinearGroup.map_intCastRingHom_smul,
    Matrix.SpecialLinearGroup.im_smul_vadd_I]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom, Matrix.map_apply]

/-- A representative of a nontrivial element of `PSL(2, ℤ)` with a fixed point in `ℍ` has nonzero
lower-left entry: a representative `± Tⁿ` fixing a point is trivial. -/
theorem apply_one_zero_ne_zero_of_smul_eq_self {γ : SL(2, ℤ)} {z : ℍ}
    (hγ : (γ : PSL(2, ℤ)) ≠ 1) (h : (γ : PSL(2, ℤ)) • z = z) : γ 1 0 ≠ 0 :=
  fun hc ↦ hγ (eq_one_of_mem_zpowers_T_of_smul_eq_self
    (coe_mem_zpowers_T_of_apply_one_zero_eq_zero hc) h)

/-- A representative `γ` of a nontrivial element of `PSL(2, ℤ)` with a fixed point in `ℍ`
satisfies `1 ≤ γ₁₀²`, the lower-left entry being a nonzero integer. -/
theorem one_le_sq_apply_one_zero_of_smul_eq_self {γ : SL(2, ℤ)} {z : ℍ}
    (hγ : (γ : PSL(2, ℤ)) ≠ 1) (h : (γ : PSL(2, ℤ)) • z = z) : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
  have := sq_pos_of_ne_zero (apply_one_zero_ne_zero_of_smul_eq_self hγ h)
  exact_mod_cast (show (1 : ℤ) ≤ γ 1 0 ^ 2 by omega)

/-- A point of `ℍ` fixed by a nontrivial element of `PSL(2, ℤ)` has height at most `1`. -/
theorem im_le_one_of_smul_eq_self {g : PSL(2, ℤ)} {z : ℍ} (hg : g ≠ 1) (h : g • z = z) :
    z.im ≤ 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hsq := sq_add_sq_eq_one_of_smul_eq_self h
  have hc1 := one_le_sq_apply_one_zero_of_smul_eq_self hg h
  have hy : z.im ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg z.im),
      sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]
  exact (pow_le_one_iff_of_nonneg z.im_pos.le two_ne_zero).1 hy

end TauCeti.ModularGroup
