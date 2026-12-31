/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.End.PeriodicPoints
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.NumberTheory.Modular.DyadicReduction
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.CoeffBound
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative

/-!
# Coefficient growth of vector-valued modular forms

Let `ρ : SL₂(ℤ) → GL_ι(ℂ)` be a finite-dimensional representation, with no unitarity, finite-image
or congruence hypothesis, and let `F : ℍ → ℂ^ι` transform under `ρ` in integral weight `k`, that is
`F_j ∣[k] γ = (ρ(γ) F)_j`. Suppose that its components have complete expansions
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with positive integers `N_j`. There is a constant
`A ≥ 0` depending only on `ρ`, and not on `k`, `F` or the `N_j`, such that

* `a_j(n) = O(n^(k + 2A))`;
* `a_j(n) = O(n^(k/2 + A))` if every constant coefficient `a_j(0)` vanishes;
* `F = 0` if `k < -2A`.

Throughout, `‖·‖` is the sup norm on `ℂ^ι`. One can take any `A ≥ 0` with `‖ρ(Tⁿ S) v‖ ≤ 2^A ‖v‖`
for every integer `n` and every vector `v` for which `ρ(S) v` is fixed by a positive power of
`ρ(T)`; such an `A` exists, and all values `v = F(τ)` are of this kind. On the whole of `ℂ^ι` the
powers of `ρ(T)` may be unbounded.

The bounds for a single function `F` do not involve a representation. They hold for every `A ≥ 0`
with `‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, where `F ∣[k] γ` is the
vector of the `F_j ∣[k] γ`, and for real widths `N_j > 0`. The exponents are then `max(k, k/2) + A`,
and `k/2 + A` if every `a_j(0)` vanishes. If this hypothesis holds with `A = 0`, for instance if
`F` transforms by permutation matrices, they are the exponents `max(k, k/2)` and `k/2` familiar from
scalar modular forms.

## Main results

* `TauCeti.VectorValuedModularForm.im_smul_rpow_mul_norm_apply_smul`: the value of
  `(Im τ)^(k/2) ‖F(τ)‖` at `γτ`.
* `TauCeti.VectorValuedModularForm.mem_periodicPts_mulVec_apply`: the vectors `ρ(γ) F(τ)` are fixed
  by a positive power of `ρ(T)`.
* `TauCeti.VectorValuedModularForm.exists_forall_norm_T_zpow_mul_S_mulVec_le`: the constant `A` of a
  representation.
* `TauCeti.VectorValuedModularForm.norm_le_rpow_of_norm_le`,
  `TauCeti.VectorValuedModularForm.norm_le_rpow_of_im_rpow_mul_norm_le`: bounds for `F` near the
  real line.
* `TauCeti.VectorValuedModularForm.isBigO_coeff_of_norm_slash_le`,
  `TauCeti.VectorValuedModularForm.isBigO_coeff_of_norm_slash_le_of_coeff_zero`,
  `TauCeti.VectorValuedModularForm.eq_zero_of_norm_slash_le`: the three conclusions for one function
  and a given constant `A`.
* `TauCeti.VectorValuedModularForm.exists_isBigO_coeff`: one constant for all weights and forms.
* `TauCeti.VectorValuedModularForm.exists_norm_coeff_le`: the bounds for all `n ≥ 0`, with `1 + n`
  in place of `n`.

## References

* M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
  Acta Arith. 110 (2003), 117–124. The three conclusions are the integral-weight case of its
  coefficient theorem and of Lemma 4.1.
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane Complex Filter Topology Matrix ModularGroup ModularForm
  Asymptotics Function
open scoped MatrixGroups Manifold Real

namespace TauCeti.VectorValuedModularForm

variable {ι : Type*}

/-! ### The slash action on vectors and its norm -/

/-- The vector of the `(F_j ∣[k] γ)(τ)` is `(cτ + d)^(-k) F(γτ)`. -/
theorem slash_apply_eq_smul (k : ℤ) (F : ℍ → ι → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (fun j ↦ ((fun z ↦ F z j) ∣[k] γ) τ) = denom γ τ ^ (-k) • F (γ • τ) := by
  ext j
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

variable [Fintype ι]

/-- At `γτ`, the function `(Im τ)^(k/2) ‖F(τ)‖` takes the value `(Im τ)^(k/2) ‖(F ∣[k] γ)(τ)‖`, in
the sup norm. -/
theorem im_smul_rpow_mul_norm_apply_smul (k : ℤ) (F : ℍ → ι → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).im ^ (k / 2 : ℝ) * ‖F (γ • τ)‖ =
      τ.im ^ (k / 2 : ℝ) * ‖fun j ↦ ((fun z ↦ F z j) ∣[k] γ) τ‖ := by
  have hd : (‖denom γ τ‖ ^ 2) ^ (k / 2 : ℝ) = ‖denom γ τ‖ ^ k := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  calc (γ • τ).im ^ (k / 2 : ℝ) * ‖F (γ • τ)‖
      = τ.im ^ (k / 2 : ℝ) / ‖denom γ τ‖ ^ k * ‖F (γ • τ)‖ := by
        rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq,
          Real.div_rpow τ.im_pos.le (by positivity), hd]
    _ = τ.im ^ (k / 2 : ℝ) * ‖denom γ τ ^ (-k) • F (γ • τ)‖ := by
        rw [norm_smul, norm_zpow, _root_.zpow_neg, div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [slash_apply_eq_smul]

variable {k : ℤ} {F : ℍ → ι → ℂ}

/-! ### The growth constant of a representation -/

section Representation

variable [DecidableEq ι] {ρ : SL(2, ℤ) →* GL ι ℂ}

/-- A vector has period `n` under `ρ(γ)` exactly when `ρ(γ ^ n)` fixes it. -/
private lemma isPeriodicPt_mulVec_iff {γ : SL(2, ℤ)} {n : ℕ} {v : ι → ℂ} :
    IsPeriodicPt (ρ γ).val.mulVec n v ↔ (ρ (γ ^ n)).val *ᵥ v = v := by
  rw [map_pow, Units.val_pow_eq_pow_val, ← mulVec_iterate_apply, IsPeriodicPt, IsFixedPt]

/-- If `v` has period `N > 0` under `ρ(γ)`, then every vector `ρ(γ ^ n) v` with `n ∈ ℤ` is one of
the vectors `ρ(γ ^ r) v` with `0 ≤ r < N`. -/
private lemma exists_lt_mulVec_zpow_eq {γ : SL(2, ℤ)} {N : ℕ} (hN : 0 < N) {v : ι → ℂ}
    (hv : IsPeriodicPt (ρ γ).val.mulVec N v) (n : ℤ) :
    ∃ r < N, (ρ (γ ^ n)).val *ᵥ v = (ρ (γ ^ r)).val *ᵥ v := by
  -- reduce `n` modulo `N` for the action of `SL₂(ℤ)` on `ℂ^ι` through `ρ`
  let := MulAction.compHom (ι → ℂ) (GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
  have hsmul (g : SL(2, ℤ)) : (ρ g).val.mulVec = (g • ·) := by
    ext1 w
    simp [MulAction.compHom_smul_def, Units.smul_def]
  have h₀ := Int.emod_nonneg n (by lia : (N : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos n (by lia : (0 : ℤ) < N)
  refine ⟨(n % N).toNat, by lia, ?_⟩
  simp only [hsmul] at hv ⊢
  rw [← hv.zpow_emod_smul, ← zpow_natCast, Int.toNat_of_nonneg h₀]

/-- If `F` transforms under `ρ` and has a positive integral period, then every vector `ρ(γ) F(τ)` is
fixed by a positive power of `ρ(T)`. -/
theorem mem_periodicPts_mulVec_apply
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {M : ℕ} (hM : 0 < M) (hF : ∀ τ, F (T ^ M • τ) = F τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (ρ γ).val *ᵥ F τ ∈ periodicPts (ρ T).val.mulVec := by
  have hT (σ : ℍ) : (ρ (T ^ M)).val *ᵥ F σ = F σ := by
    ext j
    rw [← haut, ← hF σ, ← zpow_natCast, ModularForm.slash_T_zpow_apply, modular_T_zpow_smul]
  -- `ρ(γ) F(τ)` is a multiple of the value `F(γτ)`
  have hγ : (ρ γ).val *ᵥ F τ = denom γ τ ^ (-k) • F (γ • τ) := by
    rw [← slash_apply_eq_smul, funext (haut γ τ)]
  exact mk_mem_periodicPts hM (isPeriodicPt_mulVec_iff.mpr (by rw [hγ, mulVec_smul, hT]))

/-- **The growth constant of a representation.** For a representation `ρ : SL₂(ℤ) → GL_ι(ℂ)` there
is `A ≥ 0` with `‖ρ(Tⁿ S) v‖ ≤ 2^A ‖v‖`, in the sup norm, for every integer `n` and every vector `v`
for which `ρ(S) v` is fixed by a positive power of `ρ(T)`. -/
theorem exists_forall_norm_T_zpow_mul_S_mulVec_le (ρ : SL(2, ℤ) →* GL ι ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v, (ρ S).val *ᵥ v ∈ periodicPts (ρ T).val.mulVec →
      ∀ n : ℤ, ‖(ρ (T ^ n * S)).val *ᵥ v‖ ≤ 2 ^ A * ‖v‖ := by
  let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)
  obtain ⟨N, hN, hper⟩ := Module.End.exists_pos_forall_mem_periodicPts_isPeriodicPt
    (ρ T).val.mulVecLin
  simp only [coe_mulVecLin] at hper
  set C := ∑ r ∈ Finset.range N, ‖(ρ (T ^ r * S)).val‖
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Real.logb 2 (1 + C), Real.logb_nonneg one_lt_two (by linarith), fun v hv n ↦ ?_⟩
  rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
  obtain ⟨r, hr, hnr⟩ := exists_lt_mulVec_zpow_eq hN (hper _ hv) n
  have hle : ‖(ρ (T ^ r * S)).val‖ ≤ C := Finset.single_le_sum
    (f := fun r ↦ ‖(ρ (T ^ r * S)).val‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hr)
  calc ‖(ρ (T ^ n * S)).val *ᵥ v‖ = ‖(ρ (T ^ r * S)).val *ᵥ v‖ := by
        simpa only [map_mul, Units.val_mul, ← mulVec_mulVec] using congrArg norm hnr
    _ ≤ ‖(ρ (T ^ r * S)).val‖ * ‖v‖ := linfty_opNorm_mulVec _ _
    _ ≤ (1 + C) * ‖v‖ := by
        gcongr
        linarith

end Representation

/-! ### Bounds near the real line

In this and the next section `F` need not transform under a representation. The hypothesis on `F` is
`‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, in the sup norm. If `F`
transforms under `ρ`, it reads `‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`.
-/

/-- The growth estimate for `(Im τ)^(k/2) ‖F(τ)‖`, solved for `‖F(τ)‖`. -/
private lemma exists_half_le_im_and_norm_le {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ∃ τ' : ℍ, 1 / 2 ≤ τ'.im ∧ τ'.im ≤ τ.im⁻¹ ∧
      ‖F τ‖ ≤ τ.im ^ (-(k / 2 + A)) * (τ'.im ^ (k / 2 : ℝ) * ‖F τ'‖) := by
  obtain ⟨τ', h1, h2, h3⟩ := ModularGroup.exists_half_le_im_and_le_rpow_mul
    (u := fun τ ↦ τ.im ^ (k / 2 : ℝ) * ‖F τ‖) hA₀ (fun τ ↦ by positivity) (fun n τ ↦ by
      rw [← mul_smul, im_smul_rpow_mul_norm_apply_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA n τ) (by positivity)) hτ
  refine ⟨τ', h1, h2, ?_⟩
  rw [neg_add, Real.rpow_add τ.im_pos, mul_assoc, Real.rpow_neg τ.im_pos.le, ← div_eq_inv_mul,
    le_div_iff₀' (by positivity)]
  exact h3

/-- **Growth at the real line, with decay at the cusp.** Suppose that
`‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, with `A ≥ 0`. If
`(Im τ)^(k/2) ‖F(τ)‖ ≤ B` for `Im τ ≥ 1/2`, then `‖F(τ)‖ ≤ B (Im τ)^(-(k/2 + A))` for
`Im τ ≤ 1/2`. -/
theorem norm_le_rpow_of_im_rpow_mul_norm_le {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    {B : ℝ} (hB : ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ (k / 2 : ℝ) * ‖F τ‖ ≤ B)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) : ‖F τ‖ ≤ B * τ.im ^ (-(k / 2 + A)) := by
  obtain ⟨τ', h1, -, h3⟩ := exists_half_le_im_and_norm_le hA₀ hA hτ
  rw [mul_comm]
  exact h3.trans (mul_le_mul_of_nonneg_left (hB τ' h1) (by positivity))

/-- **Growth at the real line, with boundedness at the cusp.** Suppose that
`‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, with `A ≥ 0`. If `‖F(τ)‖ ≤ B`
for `Im τ ≥ 1/2`, then `‖F(τ)‖ ≤ 2^(|k|/2) B (Im τ)^(-(max(k, k/2) + A))` for `Im τ ≤ 1/2`. -/
theorem norm_le_rpow_of_norm_le {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    {B : ℝ} (hB : ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ B)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ‖F τ‖ ≤ 2 ^ (|(k : ℝ)| / 2) * B * τ.im ^ (-(max (k : ℝ) (k / 2) + A)) := by
  obtain ⟨τ', h1, h2, h3⟩ := exists_half_le_im_and_norm_le hA₀ hA hτ
  have hy := τ.im_pos
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB τ' h1)
  refine h3.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB τ' h1)
    (by positivity)) (by positivity)).trans ?_)
  rcases le_total (0 : ℝ) k with hk | hk
  · rw [max_eq_left (by linarith), abs_of_nonneg hk]
    have h4 : τ'.im ^ (k / 2 : ℝ) ≤ τ.im ^ (-(k / 2) : ℝ) := by
      rw [Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
      exact Real.rpow_le_rpow τ'.im_pos.le h2 (by linarith)
    calc _ ≤ τ.im ^ (-(k / 2 + A)) * (τ.im ^ (-(k / 2) : ℝ) * B) := by gcongr
      _ = 1 * B * τ.im ^ (-(k + A) : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hy, one_mul, mul_comm]
        ring_nf
      _ ≤ _ := by
        gcongr
        exact Real.one_le_rpow one_le_two (by linarith)
  · rw [max_eq_right (by linarith), abs_of_nonpos hk]
    have h4 : τ'.im ^ (k / 2 : ℝ) ≤ 2 ^ (-k / 2 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)).trans_eq ?_
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_div]
    calc _ ≤ τ.im ^ (-(k / 2 + A)) * (2 ^ (-k / 2 : ℝ) * B) := by gcongr
      _ = _ := by ring

/-! ### Coefficients -/

section Coefficients

variable {N : ι → ℝ} {a : ι → ℕ → ℂ}

private lemma exists_rpow_mul_norm_le_of_forall_apply {s : ℝ}
    (h : ∀ j, ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ s * ‖F τ j‖ ≤ B) :
    ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ s * ‖F τ‖ ≤ B := by
  choose B hB using h
  refine ⟨∑ j, |B j|, fun τ hτ ↦ ?_⟩
  rw [← le_div_iff₀' (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [le_div_iff₀' (by positivity)]
  exact ((hB j τ hτ).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j ↦ |B j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j))

private lemma exists_norm_le_of_hasSum_cexp (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j)) :
    ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ B := by
  simpa using exists_rpow_mul_norm_le_of_forall_apply (F := F) (s := 0) fun j ↦ ⟨_, fun τ hτ ↦ by
    simpa using norm_le_mul_exp_of_hasSum_cexp (m := 0) (hN j) (by simp) (hexp j) one_half_pos hτ⟩

private lemma exists_rpow_mul_norm_le_of_hasSum_cexp (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (s : ℝ) :
    ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ s * ‖F τ‖ ≤ B := by
  refine exists_rpow_mul_norm_le_of_forall_apply fun j ↦ ?_
  obtain ⟨C, -, hC⟩ :=
    exists_rpow_mul_exp_neg_mul_le_of_le s (div_pos Real.two_pi_pos (hN j)) one_half_pos
  refine ⟨Real.exp (2 * π * (1 : ℕ) * (1 / 2) / N j) *
    (∑' n : ℕ, ‖a j n‖ * Real.exp (-(2 * π * n * (1 / 2) / N j))) * C, fun τ hτ ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_le_mul_exp_of_hasSum_cexp (m := 1) (hN j)
    (by simpa using h0 j) (hexp j) one_half_pos hτ) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hC _ hτ)) (by positivity)
  congr 2
  push_cast
  ring

private lemma isBigO_comap_im {B e : ℝ}
    (hB : ∀ τ : ℍ, τ.im ≤ 1 / 2 → ‖F τ‖ ≤ B * τ.im ^ (-e)) (j : ι) :
    (fun τ ↦ F τ j) =O[comap UpperHalfPlane.im (𝓝 0)] fun τ ↦ τ.im ^ (-e) := by
  refine IsBigO.of_bound B ?_
  filter_upwards [(eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).comap _] with τ hτ
  rw [Real.norm_of_nonneg (by positivity)]
  exact (norm_le_pi_norm (F τ) j).trans (hB τ hτ)

/-- **Coefficient growth for a given constant.** Suppose that `‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for
all integers `n` and all `τ`, with `A ≥ 0`, and let the components of `F` have complete expansions
with coefficients `a_j(n)` and widths `N_j > 0`. Then `a_j(n) = O(n^(max(k, k/2) + A))`. -/
theorem isBigO_coeff_of_norm_slash_le {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (j : ι) : a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (max (k : ℝ) (k / 2) + A) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_hasSum_cexp hN hexp
  exact isBigO_coeff_of_hasSum_cexp (hN j) (hexp j)
    (isBigO_comap_im (fun τ hτ ↦ norm_le_rpow_of_norm_le hA₀ hA hB hτ) j)

/-- **Coefficient growth without constant terms, for a given constant.** Suppose that
`‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, with `A ≥ 0`, and let the
components of `F` have complete expansions with coefficients `a_j(n)` and widths `N_j > 0`. If every
`a_j(0)` vanishes, then `a_j(n) = O(n^(k/2 + A))`. -/
theorem isBigO_coeff_of_norm_slash_le_of_coeff_zero {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (j : ι) :
    a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2 + A) := by
  obtain ⟨B, hB⟩ := exists_rpow_mul_norm_le_of_hasSum_cexp hN hexp h0 (k / 2)
  exact isBigO_coeff_of_hasSum_cexp (hN j) (hexp j)
    (isBigO_comap_im (fun τ hτ ↦ norm_le_rpow_of_im_rpow_mul_norm_le hA₀ hA hB hτ) j)

/-- **Vanishing in low weight for a given constant.** Suppose that
`‖(F ∣[k] Tⁿ S)(τ)‖ ≤ 2^A ‖F(τ)‖` for all integers `n` and all `τ`, with `A ≥ 0`, and let the
components of `F` have complete expansions with widths `N_j > 0`. If `k < -2A`, then `F = 0`. -/
theorem eq_zero_of_norm_slash_le {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ (n : ℤ) τ, ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (hk : (k : ℝ) < -2 * A) : F = 0 := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_hasSum_cexp hN hexp
  have hbound {τ : ℍ} (hτ : τ.im ≤ 1 / 2) := norm_le_rpow_of_norm_le hA₀ hA hB hτ
  rw [max_eq_right (by linarith)] at hbound
  set C := 2 ^ (|(k : ℝ)| / 2) * B
  have ha (j : ι) (n : ℕ) : a j n = 0 := by
    have hlim : Tendsto (fun y : ℝ ↦ C * y ^ (-(k / 2 + A) : ℝ) *
        Real.exp (2 * π * n * y / N j)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun y : ℝ ↦ C * y ^ (-(k / 2 + A) : ℝ) *
          Real.exp (2 * π * n * y / N j)) 0 :=
        (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr (by linarith)))).mul
          (by fun_prop)
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.zero_rpow (by linarith), mul_zero, zero_mul] at h2
    refine norm_le_zero_iff.mp (ge_of_tendsto hlim ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hy'
    exact norm_coeff_le_of_hasSum_cexp (hN j) (hexp j) hy
      (fun z hz ↦ (norm_le_pi_norm (F z) j).trans (hz ▸ hbound (hz ▸ hy'))) n
  funext τ j
  exact (hexp j τ).unique (by simp [ha])

end Coefficients

/-! ### One exponent for all weights and forms -/

variable [DecidableEq ι]

/-- **Representation-dependent coefficient growth** (Knopp–Mason). For a representation
`ρ : SL₂(ℤ) → GL_ι(ℂ)` there is `A ≥ 0` such that, for every integral weight `k` and every
`F : ℍ → ℂ^ι` transforming under `ρ` in weight `k` whose components have complete expansions
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with positive integers `N_j`:

* `a_j(n) = O(n^(k + 2A))`;
* `a_j(n) = O(n^(k/2 + A))` if every `a_j(0)` vanishes;
* `F = 0` if `k < -2A`.

Holomorphy of `F` need not be assumed, since it follows from the expansions. -/
theorem exists_isBigO_coeff (ρ : SL(2, ℤ) →* GL ι ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℤ) (F : ℍ → ι → ℂ),
      (∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j) →
      ∀ N : ι → ℕ, (∀ j, 0 < N j) → ∀ a : ι → ℕ → ℂ,
      (∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j)) →
      (∀ j, a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) + 2 * A)) ∧
      ((∀ j, a j 0 = 0) → ∀ j, a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2 + A)) ∧
      ((k : ℝ) < -2 * A → F = 0) := by
  obtain ⟨A, hA₀, hA⟩ := exists_forall_norm_T_zpow_mul_S_mulVec_le ρ
  refine ⟨A, hA₀, fun k F haut N hN a hexp ↦ ?_⟩
  have hN' (j : ι) : (0 : ℝ) < N j := by exact_mod_cast hN j
  -- the product of the periods of the components is a period of `F`
  have hper (τ : ℍ) : F (T ^ (∏ j, N j) • τ) = F τ := by
    funext j
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
    have h := (periodic_comp_ofComplex_iff (f := fun τ ↦ F τ j) (c := N j)).mpr
      (apply_vadd_of_hasSum_cexp (hN' j).ne' (by simpa using hexp j)) |>.nat_mul c
    rw [← ofReal_natCast, ← ofReal_mul, periodic_comp_ofComplex_iff] at h
    rw [← zpow_natCast, modular_T_zpow_smul, hc, ← h τ]
    simp [mul_comm]
  have hAF (n : ℤ) (τ : ℍ) :
      ‖fun j ↦ ((fun z ↦ F z j) ∣[k] (T ^ n * S)) τ‖ ≤ 2 ^ A * ‖F τ‖ := by
    rw [funext (haut (T ^ n * S) τ)]
    exact hA (F τ) (mem_periodicPts_mulVec_apply haut (Finset.prod_pos fun j _ ↦ hN j) hper S τ) n
  have hzero (hk : (k : ℝ) < -2 * A) : F = 0 :=
    eq_zero_of_norm_slash_le hA₀ hAF hN' (by simpa using hexp) hk
  refine ⟨fun j ↦ ?_, isBigO_coeff_of_norm_slash_le_of_coeff_zero hA₀ hAF hN'
    (by simpa using hexp), hzero⟩
  rcases lt_or_ge (k : ℝ) (-2 * A) with hk | hk
  · -- a form of such low weight is zero, and so are its coefficients
    have ha (n : ℕ) : a j n = 0 := norm_le_zero_iff.mp <| by
      simpa using norm_coeff_le_of_hasSum_cexp (hN' j) (by simpa using hexp j) one_pos (C := 0)
        (by simp [hzero hk]) n
    simpa [funext ha] using isBigO_zero (E' := ℂ) (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) + 2 * A)) atTop
  · refine (isBigO_coeff_of_norm_slash_le hA₀ hAF hN' (by simpa using hexp) j).trans ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hn' ?_
    rcases max_cases (k : ℝ) (k / 2) with h | h <;> linarith

/-- **Representation-dependent coefficient growth in all degrees.** The bounds of
`exists_isBigO_coeff` hold for every `n ≥ 0`, including `n = 0`, in the form
`‖a_j(n)‖ ≤ C (1 + n)^(k + 2A)`, and `‖a_j(n)‖ ≤ C (1 + n)^(k/2 + A)` if every `a_j(0)` vanishes.
The constant `A ≥ 0` depends only on `ρ`, while `C` depends on the form and the component. -/
theorem exists_norm_coeff_le (ρ : SL(2, ℤ) →* GL ι ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℤ) (F : ℍ → ι → ℂ),
      (∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j) →
      ∀ N : ι → ℕ, (∀ j, 0 < N j) → ∀ a : ι → ℕ → ℂ,
      (∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j)) →
      (∀ j, ∃ C, ∀ n, ‖a j n‖ ≤ C * (1 + n : ℝ) ^ ((k : ℝ) + 2 * A)) ∧
      ((∀ j, a j 0 = 0) → ∀ j, ∃ C, ∀ n, ‖a j n‖ ≤ C * (1 + n : ℝ) ^ ((k : ℝ) / 2 + A)) := by
  obtain ⟨A, hA₀, hA⟩ := exists_isBigO_coeff ρ
  refine ⟨A, hA₀, fun k F haut N hN a hexp ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hA k F haut N hN a hexp
  exact ⟨fun j ↦ (h1 j).exists_norm_le_mul_one_add_rpow,
    fun h0 j ↦ (h2 h0 j).exists_norm_le_mul_one_add_rpow⟩

end TauCeti.VectorValuedModularForm
