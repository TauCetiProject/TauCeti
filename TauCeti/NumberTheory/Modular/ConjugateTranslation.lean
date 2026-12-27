/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.NumberTheory.Modular.Relations

/-!
# Conjugates of integral translations

For `γ = [a,b;c,d]` in `SL₂(ℤ)`, the conjugate `γ Tʲ γ⁻¹` depends only on the first
column `(a,c)`. Its lower-left entry is `-j c²`. This calculation describes the
translations fixing the rational cusp `γ ∞` and turns congruence-subgroup membership
into a divisibility condition on the translation exponent. An element of `SL₂(ℤ)` with
vanishing lower-left entry, that is one fixing `∞` itself, is a signed translation `±Tʲ`,
and so commutes with every translation. Its class in `PSL(2, ℤ)` is then a power of `T`
(`TauCeti.ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero`).

In `PSL(2, ℤ)`, distinct integer powers of `T` are pairwise non-conjugate
(`TauCeti.ModularGroup.eq_of_conj_coe_T_zpow_eq`), containment of a conjugate of `⟨T ^ a⟩` in
`⟨T ^ b⟩` forces `b ∣ a` (`TauCeti.ModularGroup.dvd_of_conj_zpowers_coe_T_zpow_le`), and every
cyclic translation subgroup `⟨T ^ k⟩` has infinite index
(`TauCeti.ModularGroup.index_zpowers_coe_T_zpow`).

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §2.4.
-/

public section

open Matrix
open scoped MatrixGroups Pointwise

namespace TauCeti

/-- Conjugating the translation `Tʲ` by `γ = [a,b;c,d]` gives
`[1-jac, ja²; -jc², 1+jac]`. -/
theorem _root_.Matrix.SpecialLinearGroup.coe_conj_T_zpow (γ : SL(2, ℤ)) (j : ℤ) :
    (↑(γ * ModularGroup.T ^ j * γ⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - j * γ 0 0 * γ 1 0, j * γ 0 0 ^ 2;
        -j * γ 1 0 ^ 2, 1 + j * γ 0 0 * γ 1 0] := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [det_fin_two] using γ.det_coe
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_T_zpow, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    grind

/-- An element of `SL₂(ℤ)` with vanishing lower-left entry fixes the cusp `∞`, so it is a
translation up to sign: `Tᵇ` when its diagonal entries are `1`, and `-T⁻ᵇ` when they are `-1`,
where `b` is its upper-right entry. Adapted from the proof of
`ModularGroup.exists_eq_T_zpow_of_c_eq_zero` in Mathlib. -/
theorem ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero {g : SL(2, ℤ)}
    (hc : g 1 0 = 0) :
    g = ModularGroup.T ^ g 0 1 ∨ g = -ModularGroup.T ^ (-g 0 1) := by
  have had : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, hc, mul_zero, sub_zero] using g.det_coe
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, ModularGroup.coe_T_zpow]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, ModularGroup.coe_T_zpow]

/-- An element of `SL(2, ℤ)` with vanishing lower-left entry is a power of `T` in `PSL(2, ℤ)`. -/
theorem ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero {g : SL(2, ℤ)} (hc : g 1 0 = 0) :
    ∃ n : ℤ, (g : PSL(2, ℤ)) = (_root_.ModularGroup.T : PSL(2, ℤ)) ^ n := by
  rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
  · exact ⟨g 0 1, by rw [← QuotientGroup.mk_zpow]; exact congrArg _ h⟩
  · refine ⟨-g 0 1, ?_⟩
    rw [← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    exact .inr (neg_eq_iff_eq_neg.mpr h).symm

/-- An element of `SL₂(ℤ)` with vanishing lower-left entry, being `±Tᵇ`, commutes with every
integral translation `Tʲ`. -/
theorem ModularGroup.mul_T_zpow_mul_inv_of_c_eq_zero {g : SL(2, ℤ)} (hc : g 1 0 = 0) (j : ℤ) :
    g * ModularGroup.T ^ j * g⁻¹ = ModularGroup.T ^ j := by
  have hcomm : Commute g (ModularGroup.T ^ j) := by
    rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h <;> rw [h]
    · exact Commute.zpow_zpow_self _ _ _
    · exact (Commute.zpow_zpow_self _ _ _).neg_left
  rw [hcomm.eq, mul_inv_cancel_right]

/-- Conjugating a translation by `h γ M`, for `M` fixing `∞`, is conjugating it by `γ` and then
by `h`: `M` commutes with the translations. -/
theorem ModularGroup.mul_mul_T_zpow_mul_inv_of_c_eq_zero (h γ : SL(2, ℤ)) {M : SL(2, ℤ)}
    (hM : M 1 0 = 0) (j : ℤ) :
    h * γ * M * ModularGroup.T ^ j * (h * γ * M)⁻¹ =
      h * (γ * ModularGroup.T ^ j * γ⁻¹) * h⁻¹ := by
  calc h * γ * M * ModularGroup.T ^ j * (h * γ * M)⁻¹ =
        h * γ * (M * ModularGroup.T ^ j * M⁻¹) * γ⁻¹ * h⁻¹ := by group
    _ = _ := by rw [ModularGroup.mul_T_zpow_mul_inv_of_c_eq_zero hM]; group

/-- Distinct integer powers of `T` are pairwise non-conjugate in `PSL(2, ℤ)`: since elements of
`SL(2, ℤ)` have determinant `+1`, any element conjugating a nontrivial power of `T` into `⟨T⟩`
fixes `∞` and hence centralizes `T`. -/
theorem ModularGroup.eq_of_conj_coe_T_zpow_eq {a c : ℤ} {g : PSL(2, ℤ)}
    (h : g * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ a * g⁻¹ =
      (_root_.ModularGroup.T : PSL(2, ℤ)) ^ c) :
    a = c := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zpow_zero, mul_one, mul_inv_cancel, eq_comm, ModularGroup.coe_T_zpow_eq_one_iff] at h
    exact h.symm
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hpsl : ((γ * _root_.ModularGroup.T ^ a * γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) =
      ((_root_.ModularGroup.T ^ c : SL(2, ℤ)) : PSL(2, ℤ)) := by
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow] using h
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hpsl with hmat | hmat <;>
  · have h00 := congrArg (· 0 0) hmat
    have h01 := congrArg (· 0 1) hmat
    have h10 := congrArg (· 1 0) hmat
    simp only [_root_.ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_neg,
      γ.coe_conj_T_zpow, Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one] at h00 h01 h10
    have hc0 : γ 1 0 = 0 := by simpa [ha] using h10
    have had : γ 0 0 * γ 1 1 = 1 := by
      simpa only [det_fin_two, hc0, mul_zero, sub_zero] using γ.det_coe
    grind [Int.isUnit_sq (.of_mul_eq_one _ had)]

/-- If a conjugate of `⟨T ^ a⟩` in `PSL(2, ℤ)` is contained in `⟨T ^ b⟩`, then `b ∣ a`. -/
theorem ModularGroup.dvd_of_conj_zpowers_coe_T_zpow_le {a b : ℤ} {g : ConjAct PSL(2, ℤ)}
    (h : g • Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ a) ≤
      Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ b)) : b ∣ a := by
  have hmem :
      ConjAct.ofConjAct g * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ a * (ConjAct.ofConjAct g)⁻¹ ∈
        Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ b) :=
    h ⟨(_root_.ModularGroup.T : PSL(2, ℤ)) ^ a, Subgroup.mem_zpowers _, ConjAct.smul_def _ _⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [← zpow_mul] at hk
  exact ⟨k, ModularGroup.eq_of_conj_coe_T_zpow_eq hk.symm⟩

/-- Every cyclic translation subgroup `⟨T ^ k⟩` has infinite index (`index = 0`) in `PSL(2, ℤ)`. -/
theorem ModularGroup.index_zpowers_coe_T_zpow (k : ℤ) :
    (Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ k)).index = 0 := by
  have : Infinite (PSL(2, ℤ) ⧸ Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ k)) := by
    refine Infinite.of_injective
      (fun j : ℕ ↦ (((_root_.ModularGroup.T ^ (j : ℤ) * _root_.ModularGroup.S : SL(2, ℤ)) :
        PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Subgroup.zpowers ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ k)))
      fun i j hij ↦ ?_
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hij)
    have hpsl : ((_root_.ModularGroup.S⁻¹ * _root_.ModularGroup.T ^ ((j : ℤ) - i) *
        (_root_.ModularGroup.S⁻¹)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) =
        ((_root_.ModularGroup.T ^ (k * m) : SL(2, ℤ)) : PSL(2, ℤ)) := by
      simp only [_root_.zpow_mul, QuotientGroup.mk_zpow, hm, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul]
      congr 1
      group
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hpsl with hmat | hmat <;>
    · have h10 := congrArg (· 1 0) hmat
      simp only [_root_.ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_neg,
        (_root_.ModularGroup.S⁻¹).coe_conj_T_zpow] at h10
      simp [_root_.ModularGroup.coe_S] at h10
      omega
  rw [Subgroup.index_eq_card]
  exact Nat.card_eq_zero_of_infinite

/-! ### Membership of conjugate negative translations -/

variable {Γ : Subgroup SL(2, ℤ)} {g : SL(2, ℤ)} {h : ℕ}

/-- Replacing `g` by `γ g` with `γ ∈ Γ` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_mul_left_iff {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    γ * g * -(ModularGroup.T ^ h) * (γ * g)⁻¹ ∈ Γ ↔ g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  have he : γ * g * -(ModularGroup.T ^ h) * (γ * g)⁻¹ =
      γ * (g * -(ModularGroup.T ^ h) * g⁻¹) * γ⁻¹ := by
    simp only [_root_.mul_inv_rev, mul_assoc]
  rw [he, Subgroup.mul_mem_cancel_right _ (inv_mem hγ), Subgroup.mul_mem_cancel_left _ hγ]

/-- Replacing `g` by `-g` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_neg_iff :
    -g * -(ModularGroup.T ^ h) * (-g)⁻¹ ∈ Γ ↔ g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  rw [inv_neg, neg_mul, neg_mul, mul_neg, neg_neg]

/-- Replacing `g` by `g Tʲ` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_mul_T_zpow_iff (j : ℤ) :
    g * ModularGroup.T ^ j * -(ModularGroup.T ^ h) * (g * ModularGroup.T ^ j)⁻¹ ∈ Γ ↔
      g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  have hc : ModularGroup.T ^ j * ModularGroup.T ^ h * (ModularGroup.T ^ j)⁻¹ =
      ModularGroup.T ^ h :=
    (((Commute.refl ModularGroup.T).zpow_left j).pow_right h).mul_inv_cancel
  have he : g * ModularGroup.T ^ j * -(ModularGroup.T ^ h) * (g * ModularGroup.T ^ j)⁻¹ =
      g * -(ModularGroup.T ^ j * ModularGroup.T ^ h * (ModularGroup.T ^ j)⁻¹) * g⁻¹ := by
    simp only [_root_.mul_inv_rev, mul_neg, neg_mul, mul_assoc]
  rw [he, hc]

end TauCeti
