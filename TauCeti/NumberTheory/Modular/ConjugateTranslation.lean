/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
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

On the upper half-plane `γ Tʲ γ⁻¹` is the translation by `j` in the coordinate `τ` of the cusp
`γ ∞`: it carries `γ τ` to `γ (τ + j)` (`Matrix.SpecialLinearGroup.conj_T_zpow_smul_smul`). Its
automorphy factor satisfies the cocycle relation also for principal complex powers
(`Matrix.SpecialLinearGroup.denom_conj_T_zpow_cpow_mul`).

In `PSL(2, ℤ)`, distinct integer powers of `T` are pairwise non-conjugate
(`TauCeti.ModularGroup.eq_of_conj_coe_T_zpow_eq`), containment of a conjugate of `⟨T ^ a⟩` in
`⟨T ^ b⟩` forces `b ∣ a` (`TauCeti.ModularGroup.dvd_of_conj_zpowers_coe_T_zpow_le`), and every
cyclic translation subgroup `⟨T ^ k⟩` has infinite index
(`TauCeti.ModularGroup.index_zpowers_coe_T_zpow`).

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §2.4.
-/

public section

open Matrix UpperHalfPlane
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

/-- The conjugate `σ Tⁿ σ⁻¹` carries `σ τ` to `σ (τ + n)`. -/
theorem _root_.Matrix.SpecialLinearGroup.conj_T_zpow_smul_smul (σ : SL(2, ℤ)) (n : ℤ) (τ : ℍ) :
    (σ * ModularGroup.T ^ n * σ⁻¹) • σ • τ = σ • ((n : ℝ) +ᵥ τ) := by
  rw [smul_smul, inv_mul_cancel_right, mul_smul, modular_T_zpow_smul]

/-- **Complex powers of the automorphy factor of a conjugate translation.** For `γ = σ Tⁿ σ⁻¹`, the
cocycle relation `j(γ, σ τ) j(σ, τ) = j(σ, τ + n)` for `j([a, b; c, d], τ) = c τ + d` also holds for
the principal branches of the `w`-th powers. For a general product of two matrices it holds only up
to a constant. -/
theorem _root_.Matrix.SpecialLinearGroup.denom_conj_T_zpow_cpow_mul (σ : SL(2, ℤ)) (n : ℤ)
    (w : ℂ) (τ : ℍ) :
    denom (σ * ModularGroup.T ^ n * σ⁻¹ : SL(2, ℤ)) (σ • τ : ℍ) ^ w * denom σ τ ^ w =
      denom σ ((n : ℝ) +ᵥ τ : ℍ) ^ w := by
  have hd : denom σ τ ≠ 0 := denom_ne_zero σ τ
  have hdw : denom σ τ ^ w ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hd]
  have hcoc : denom (σ * ModularGroup.T ^ n * σ⁻¹ : SL(2, ℤ)) (σ • τ : ℍ) =
      denom σ ((n : ℝ) +ᵥ τ : ℍ) / denom σ τ := by
    have h₁ := Matrix.SpecialLinearGroup.denom_mapGL_mul (σ * ModularGroup.T ^ n * σ⁻¹) σ τ
    have h₂ := Matrix.SpecialLinearGroup.denom_mapGL_mul σ (ModularGroup.T ^ n) τ
    have hT : denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ n)) τ = 1 := by
      rw [ModularGroup.denom_mapGL, ModularGroup.coe_T_zpow]
      simp
    rw [inv_mul_cancel_right, h₂, hT, mul_one, modular_T_zpow_smul] at h₁
    simp only [ModularGroup.denom_mapGL, ← ModularGroup.denom_apply] at h₁
    exact eq_div_of_mul_eq hd h₁.symm
  -- `c τ + d` and `c (τ + n) + d` lie on the same side of the real axis, or `c = 0`
  have him (z : ℍ) : (denom σ z).im = σ 1 0 * z.im := by simp [ModularGroup.denom_apply]
  rw [hcoc, ← eq_div_iff hdw]
  rcases lt_trichotomy (σ 1 0) 0 with hc | hc | hc
  · have h (z : ℍ) : (denom σ z).im < 0 := him z ▸ mul_neg_of_neg_of_pos (mod_cast hc) z.im_pos
    exact div_cpow_of_im_neg (h _) (h _) w
  · have h (z : ℍ) : denom σ z = σ 1 1 := by rw [ModularGroup.denom_apply]; simp [hc]
    rw [h ((n : ℝ) +ᵥ τ), ← h τ, div_self hd, div_self hdw, Complex.one_cpow]
  · have h (z : ℍ) : 0 < (denom σ z).im := him z ▸ mul_pos (mod_cast hc) z.im_pos
    exact div_cpow_of_im_pos (h _) (h _) w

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

/-- Two determinant-one completions with the same bottom row differ by a left translation. -/
theorem _root_.Matrix.SpecialLinearGroup.exists_eq_T_zpow_mul_of_bottom_row_eq
    (A B : SL(2, ℤ)) (h0 : A 1 0 = B 1 0) (h1 : A 1 1 = B 1 1) :
    ∃ n : ℤ, A = ModularGroup.T ^ n * B := by
  have hcol : ((B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).col 0 =
      ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).col 0 := by
    apply funext
    rw [Fin.forall_fin_two]
    simp only [Matrix.col_apply, Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_one_zero, h0, h1, and_self]
  obtain ⟨n, hn⟩ := Matrix.SpecialLinearGroup.exists_eq_mul_transvection_of_col_zero_eq hcol
  have hT : ModularGroup.T ^ n =
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) n := by
    rw [TauCeti.ModularGroup.T_eq_transvection, Matrix.SpecialLinearGroup.transvection_zpow]
    simp
  rw [← hT] at hn
  refine ⟨-n, ?_⟩
  simpa only [inv_inv, _root_.mul_inv_rev, _root_.zpow_neg] using congrArg Inv.inv hn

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
  rw [← _root_.zpow_mul] at hk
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

end TauCeti
