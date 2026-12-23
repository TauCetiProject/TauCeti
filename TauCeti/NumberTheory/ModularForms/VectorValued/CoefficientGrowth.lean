/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.LinearAlgebra.End.PeriodicPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.NumberTheory.Modular.DyadicReduction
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

The values of `F` and of its transforms are fixed by a power of `ρ(T)`. On such vectors the powers
of `ρ(T)` are uniformly bounded, so `‖ρ(Tⁿ S) v‖ ≤ 2^A ‖v‖` for one constant `A` and all integers
`n`, although the powers of `ρ(T)` may be unbounded on the whole space. Hence the function
`(Im τ)^(k/2) ‖F(τ)‖`, which is `SL₂(ℤ)`-invariant when `ρ` is unitary, grows by at most the factor
`2^A` under each translate-and-invert step. Such a step at least doubles a height up to `1/2`, so
`‖F(τ)‖` is bounded by a power of `1 / Im τ`, and integrating over horizontal lines bounds the
coefficients. If `ρ(Tⁿ S)` does not increase the norm of the values of `F`, one can take `A = 0`,
which gives the exponents `max(k, k/2)` and `k/2` familiar from scalar modular forms.

## Main results

* `TauCeti.VectorValuedModularForm.im_smul_rpow_mul_norm_apply_smul`: the transformation of
  `(Im τ)^(k/2) ‖F(τ)‖`.
* `TauCeti.VectorValuedModularForm.exists_forall_norm_T_zpow_mul_mulVec_le`: the constant `A`.
* `TauCeti.VectorValuedModularForm.norm_le_rpow_of_norm_le`,
  `TauCeti.VectorValuedModularForm.norm_le_rpow_of_im_rpow_mul_norm_le`: bounds for `F` near the
  real line.
* `TauCeti.VectorValuedModularForm.isBigO_coeff_of_norm_mulVec_le`,
  `TauCeti.VectorValuedModularForm.isBigO_coeff_of_norm_mulVec_le_of_coeff_zero`,
  `TauCeti.VectorValuedModularForm.eq_zero_of_norm_mulVec_le`: the three conclusions for a form and
  a given constant `A`.
* `TauCeti.VectorValuedModularForm.exists_isBigO_coeff`: one constant for all weights and forms.
* `TauCeti.VectorValuedModularForm.exists_norm_coeff_le`: the bounds for all `n ≥ 0`, with `1 + n`
  in place of `n`.

## References

* M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
  Acta Arith. 110 (2003), 117–124. The three conclusions are the integral-weight case of its
  coefficient theorem and of Lemma 4.1. There the entries of `ρ(γ)` are bounded through a
  factorisation of `γ`; here the factorisation is replaced by the doubling of heights.
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane Complex Filter Topology Matrix ModularGroup ModularForm
  Asymptotics Function
open scoped MatrixGroups Manifold Real

namespace TauCeti.VectorValuedModularForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : SL(2, ℤ) →* GL ι ℂ} {k : ℤ} {F : ℍ → ι → ℂ}

/-! ### The transformation law and its norm -/

omit [DecidableEq ι] in
/-- If `F_j ∣[k] γ = (M F)_j` for every component, then `M F(τ) = (cτ + d)^(-k) F(γτ)`. -/
theorem mulVec_apply_eq_smul {γ : SL(2, ℤ)} {M : Matrix ι ι ℂ}
    (hγ : ∀ τ j, ((fun z ↦ F z j) ∣[k] γ) τ = (M *ᵥ F τ) j) (τ : ℍ) :
    M *ᵥ F τ = denom γ τ ^ (-k) • F (γ • τ) := by
  ext j
  rw [← hγ, SL_slash_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- If `F_j ∣[k] γ = (M F)_j` for every component, then the function `(Im τ)^(k/2) ‖F(τ)‖` takes the
value `(Im τ)^(k/2) ‖M F(τ)‖` at `γτ`. -/
theorem im_smul_rpow_mul_norm_apply_smul {γ : SL(2, ℤ)} {M : Matrix ι ι ℂ}
    (hγ : ∀ τ j, ((fun z ↦ F z j) ∣[k] γ) τ = (M *ᵥ F τ) j) (τ : ℍ) :
    (γ • τ).im ^ (k / 2 : ℝ) * ‖F (γ • τ)‖ = τ.im ^ (k / 2 : ℝ) * ‖M *ᵥ F τ‖ := by
  have hd : 0 < ‖denom γ τ‖ := norm_pos_iff.mpr (denom_ne_zero _ τ)
  have hd' : (‖denom γ τ‖ ^ 2) ^ (k / 2 : ℝ) = ‖denom γ τ‖ ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  rw [mulVec_apply_eq_smul hγ, norm_smul, norm_zpow, ModularGroup.im_smul_eq_div_normSq,
    Complex.normSq_eq_norm_sq, Real.div_rpow τ.im_pos.le (by positivity), hd', _root_.zpow_neg]
  ring

/-- If `F` transforms under `ρ` and has a positive integral period, then every vector `ρ(γ) F(τ)` is
fixed by a positive power of `ρ(T)`. -/
theorem mem_periodicPts_mulVec_apply
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {M : ℕ} (hM : 0 < M) (hF : ∀ τ, F (T ^ M • τ) = F τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (ρ γ).val *ᵥ F τ ∈ periodicPts (ρ T).val.mulVec := by
  refine ⟨M, hM, ?_⟩
  have hT : (ρ (T ^ M)).val *ᵥ F (γ • τ) = F (γ • τ) := by
    rw [mulVec_apply_eq_smul (haut _), hF, ModularGroup.denom_apply]
    have h := coe_T_zpow M
    rw [zpow_natCast] at h
    simp [h]
  rw [IsPeriodicPt, IsFixedPt, ← coe_mulVecLin, ← pow_apply_eq_iterate, ← mulVecLin_pow,
    mulVecLin_apply, mulVec_apply_eq_smul (haut γ), mulVec_smul,
    ← Units.val_pow_eq_pow_val, ← map_pow, hT]

/-- **The growth constant of a representation.** For a representation `ρ : SL₂(ℤ) → GL_ι(ℂ)` there
is `A ≥ 0` with `‖ρ(Tⁿ S) v‖ ≤ 2^A ‖v‖` for every integer `n` and every vector `v` for which
`ρ(S) v` is fixed by a positive power of `ρ(T)`. -/
theorem exists_forall_norm_T_zpow_mul_mulVec_le (ρ : SL(2, ℤ) →* GL ι ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v, (ρ S).val *ᵥ v ∈ periodicPts (ρ T).val.mulVec →
      ∀ n : ℤ, ‖(ρ (T ^ n * S)).val *ᵥ v‖ ≤ 2 ^ A * ‖v‖ := by
  let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)
  obtain ⟨N, hN, hper⟩ := Module.End.exists_pos_forall_mem_periodicPts_isPeriodicPt
    (ρ T).val.mulVecLin
  set C := ∑ r ∈ Finset.range N, ‖(ρ (T ^ r * S)).val‖
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Real.logb 2 (1 + C), Real.logb_nonneg one_lt_two (by linarith), fun v hv n ↦ ?_⟩
  rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
  have hfix : (ρ (T ^ N)).val *ᵥ ((ρ S).val *ᵥ v) = (ρ S).val *ᵥ v := by
    have h := hper _ hv
    rwa [IsPeriodicPt, IsFixedPt, ← pow_apply_eq_iterate, ← mulVecLin_pow, mulVecLin_apply,
      ← Units.val_pow_eq_pow_val, ← map_pow] at h
  have hfix_inv : (ρ (T ^ N)⁻¹).val *ᵥ ((ρ S).val *ᵥ v) = (ρ S).val *ᵥ v := by
    nth_rw 1 [← hfix]
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      one_mulVec]
  have hfix' (m : ℤ) : (ρ ((T ^ N) ^ m)).val *ᵥ ((ρ S).val *ᵥ v) = (ρ S).val *ᵥ v := by
    induction m with
    | zero => simp
    | succ m ih => rw [_root_.zpow_add_one, map_mul, Units.val_mul, ← mulVec_mulVec, hfix, ih]
    | pred m ih => rw [_root_.zpow_sub_one, map_mul, Units.val_mul, ← mulVec_mulVec, hfix_inv, ih]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = n % N := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia))⟩
  have hrN : r < N := by have := Int.emod_lt_of_pos n (by lia : (0 : ℤ) < N); lia
  have hmod : (ρ (T ^ n * S)).val *ᵥ v = (ρ (T ^ r * S)).val *ᵥ v := by
    have hn : T ^ n * S = T ^ r * ((T ^ N) ^ (n / N) * S) := by
      rw [← mul_assoc, ← zpow_natCast T r, ← zpow_natCast T N, ← _root_.zpow_mul,
        ← _root_.zpow_add, hr, Int.emod_add_mul_ediv]
    rw [hn, map_mul, map_mul, map_mul ρ (T ^ r) S, Units.val_mul, Units.val_mul, Units.val_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hfix']
  rw [hmod]
  refine (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  linarith [Finset.single_le_sum (f := fun r ↦ ‖(ρ (T ^ r * S)).val‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr hrN)]

/-! ### Bounds near the real line -/

/-- The translate-and-invert reduction for `(Im τ)^(k/2) ‖F(τ)‖`, solved for `‖F(τ)‖`. -/
private lemma exists_half_le_im_and_norm_le
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ∃ τ' : ℍ, 1 / 2 ≤ τ'.im ∧ τ'.im ≤ τ.im⁻¹ ∧
      ‖F τ‖ ≤ τ.im ^ (-(k / 2 + A)) * (τ'.im ^ (k / 2 : ℝ) * ‖F τ'‖) := by
  obtain ⟨τ', h1, h2, h3⟩ := ModularGroup.exists_half_le_im_and_le_rpow_mul
    (u := fun τ ↦ τ.im ^ (k / 2 : ℝ) * ‖F τ‖) hA₀ (fun τ ↦ by positivity) (fun n τ ↦ by
      rw [← mul_smul, im_smul_rpow_mul_norm_apply_smul (haut _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA n τ) (by positivity)) hτ
  refine ⟨τ', h1, h2, ?_⟩
  rw [neg_add, Real.rpow_add τ.im_pos, mul_assoc, Real.rpow_neg τ.im_pos.le, ← div_eq_inv_mul,
    le_div_iff₀' (by positivity)]
  exact h3

/-- **Growth at the real line, with decay at the cusp.** Let `F` transform under `ρ` in weight `k`
with `‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`. If `(Im τ)^(k/2) ‖F(τ)‖ ≤ B` for `Im τ ≥ 1/2`, then
`‖F(τ)‖ ≤ B (Im τ)^(-(k/2 + A))` for `Im τ ≤ 1/2`. -/
theorem norm_le_rpow_of_im_rpow_mul_norm_le
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    {B : ℝ} (hB : ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ (k / 2 : ℝ) * ‖F τ‖ ≤ B)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) : ‖F τ‖ ≤ B * τ.im ^ (-(k / 2 + A)) := by
  obtain ⟨τ', h1, -, h3⟩ := exists_half_le_im_and_norm_le haut hA₀ hA hτ
  rw [mul_comm]
  exact h3.trans (mul_le_mul_of_nonneg_left (hB τ' h1) (by positivity))

/-- **Growth at the real line, with boundedness at the cusp.** Let `F` transform under `ρ` in weight
`k` with `‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`. If `‖F(τ)‖ ≤ B` for `Im τ ≥ 1/2`, then
`‖F(τ)‖ ≤ 2^(|k|/2) B (Im τ)^(-(max(k, k/2) + A))` for `Im τ ≤ 1/2`. -/
theorem norm_le_rpow_of_norm_le
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    {B : ℝ} (hB : ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ B)
    {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ‖F τ‖ ≤ 2 ^ (|(k : ℝ)| / 2) * B * τ.im ^ (-(max (k : ℝ) (k / 2) + A)) := by
  obtain ⟨τ', h1, h2, h3⟩ := exists_half_le_im_and_norm_le haut hA₀ hA hτ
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

omit [DecidableEq ι] in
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

omit [DecidableEq ι] in
private lemma exists_norm_le_of_hasSum_cexp (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j)) :
    ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ B := by
  simpa using exists_rpow_mul_norm_le_of_forall_apply (F := F) (s := 0) fun j ↦ ⟨_, fun τ hτ ↦ by
    simpa using norm_le_mul_exp_of_hasSum_cexp (m := 0) (hN j) (by simp) (hexp j) one_half_pos hτ⟩

private lemma exists_rpow_mul_exp_neg_mul_le (s : ℝ) {c t₀ : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀) :
    ∃ C, ∀ t, t₀ ≤ t → t ^ s * Real.exp (-c * t) ≤ C := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ s * Real.exp (-c * t)) (Set.Ici t₀) :=
    (continuousOn_id.rpow_const fun t ht ↦ .inl (ht₀.trans_le ht).ne').mul (by fun_prop)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).eventually_le_const one_pos)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono fun t (ht : t ∈ Set.Icc t₀ T) ↦ ht.1)
  refine ⟨max C 1, fun t ht ↦ ?_⟩
  rcases le_total t T with h | h
  · exact ((le_abs_self _).trans (hC t ⟨ht, h⟩)).trans (le_max_left _ _)
  · exact (hT t h).trans (le_max_right _ _)

omit [DecidableEq ι] in
private lemma exists_rpow_mul_norm_le_of_hasSum_cexp (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (s : ℝ) :
    ∃ B, ∀ τ : ℍ, 1 / 2 ≤ τ.im → τ.im ^ s * ‖F τ‖ ≤ B := by
  refine exists_rpow_mul_norm_le_of_forall_apply fun j ↦ ?_
  obtain ⟨C, hC⟩ := exists_rpow_mul_exp_neg_mul_le s (div_pos Real.two_pi_pos (hN j)) one_half_pos
  refine ⟨Real.exp (2 * π * (1 : ℕ) * (1 / 2) / N j) *
    (∑' n : ℕ, ‖a j n‖ * Real.exp (-(2 * π * n * (1 / 2) / N j))) * C, fun τ hτ ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_le_mul_exp_of_hasSum_cexp (m := 1) (hN j)
    (by simpa using h0 j) (hexp j) one_half_pos hτ) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hC _ hτ)) (by positivity)
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
private lemma isBigO_comap_im {B e : ℝ}
    (hB : ∀ τ : ℍ, τ.im ≤ 1 / 2 → ‖F τ‖ ≤ B * τ.im ^ (-e)) (j : ι) :
    (fun τ ↦ F τ j) =O[comap UpperHalfPlane.im (𝓝 0)] fun τ ↦ τ.im ^ (-e) := by
  refine IsBigO.of_bound B ?_
  filter_upwards [(eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).comap _] with τ hτ
  rw [Real.norm_of_nonneg (by positivity)]
  exact (norm_le_pi_norm (F τ) j).trans (hB τ hτ)

/-- **Coefficient growth for a given constant.** Let `F` transform under `ρ` in weight `k` with
`‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`, and let its components have complete expansions with coefficients
`a_j(n)`. Then `a_j(n) = O(n^(max(k, k/2) + A))`. -/
theorem isBigO_coeff_of_norm_mulVec_le
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (j : ι) : a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (max (k : ℝ) (k / 2) + A) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_hasSum_cexp hN hexp
  exact isBigO_coeff_of_hasSum_cexp (hN j) (hexp j)
    (isBigO_comap_im (fun τ hτ ↦ norm_le_rpow_of_norm_le haut hA₀ hA hB hτ) j)

/-- **Coefficient growth of cuspidal forms for a given constant.** Let `F` transform under `ρ` in
weight `k` with `‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`, and let its components have complete expansions with
coefficients `a_j(n)`. If every `a_j(0)` vanishes, then `a_j(n) = O(n^(k/2 + A))`. -/
theorem isBigO_coeff_of_norm_mulVec_le_of_coeff_zero
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (j : ι) :
    a j =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2 + A) := by
  obtain ⟨B, hB⟩ := exists_rpow_mul_norm_le_of_hasSum_cexp hN hexp h0 (k / 2)
  exact isBigO_coeff_of_hasSum_cexp (hN j) (hexp j)
    (isBigO_comap_im (fun τ hτ ↦ norm_le_rpow_of_im_rpow_mul_norm_le haut hA₀ hA hB hτ) j)

/-- **Vanishing in low weight for a given constant.** Let `F` transform under `ρ` in weight `k` with
`‖ρ(Tⁿ S) F(τ)‖ ≤ 2^A ‖F(τ)‖`, and let its components have complete expansions. If `k < -2A`, then
`F = 0`. -/
theorem eq_zero_of_norm_mulVec_le
    (haut : ∀ (γ : SL(2, ℤ)) τ j, ((fun z ↦ F z j) ∣[k] γ) τ = ((ρ γ).val *ᵥ F τ) j)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ (n : ℤ) τ, ‖(ρ (T ^ n * S)).val *ᵥ F τ‖ ≤ 2 ^ A * ‖F τ‖)
    (hN : ∀ j, 0 < N j)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ a j n * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (hk : (k : ℝ) < -2 * A) : F = 0 := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_hasSum_cexp hN hexp
  have hbound {τ : ℍ} (hτ : τ.im ≤ 1 / 2) := norm_le_rpow_of_norm_le haut hA₀ hA hB hτ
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
  obtain ⟨A, hA₀, hA⟩ := exists_forall_norm_T_zpow_mul_mulVec_le ρ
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
  have hAF (n : ℤ) (τ : ℍ) := hA (F τ)
    (mem_periodicPts_mulVec_apply haut (Finset.prod_pos fun j _ ↦ hN j) hper S τ) n
  have hzero (hk : (k : ℝ) < -2 * A) : F = 0 :=
    eq_zero_of_norm_mulVec_le haut hA₀ hAF hN' (by simpa using hexp) hk
  refine ⟨fun j ↦ ?_, isBigO_coeff_of_norm_mulVec_le_of_coeff_zero haut hA₀ hAF hN'
    (by simpa using hexp), hzero⟩
  rcases lt_or_ge (k : ℝ) (-2 * A) with hk | hk
  · -- a form of such low weight is zero, and so are its coefficients
    have ha (n : ℕ) : a j n = 0 := norm_le_zero_iff.mp <| by
      simpa using norm_coeff_le_of_hasSum_cexp (hN' j) (by simpa using hexp j) one_pos (C := 0)
        (by simp [hzero hk]) n
    simpa [funext ha] using isBigO_zero (E' := ℂ) (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) + 2 * A)) atTop
  · refine (isBigO_coeff_of_norm_mulVec_le haut hA₀ hAF hN' (by simpa using hexp) j).trans ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hn' ?_
    rcases max_cases (k : ℝ) (k / 2) with h | h <;> linarith

/-- A bound `O(n^e)` at infinity is a bound by a multiple of `(1 + n)^e` for all `n ≥ 0`. -/
private lemma exists_norm_le_mul_one_add_rpow {b : ℕ → ℂ} {e : ℝ}
    (h : b =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e) : ∃ C, ∀ n : ℕ, ‖b n‖ ≤ C * (1 + n : ℝ) ^ e := by
  have h1 : (fun n : ℕ ↦ (n : ℝ) ^ e) =O[atTop] fun n : ℕ ↦ (1 + n : ℝ) ^ e :=
    ((isLittleO_const_id_atTop (1 : ℝ)).right_isTheta_add.rpow (r := e) (eventually_ge_atTop 0)
      ((eventually_ge_atTop 0).mono fun x hx ↦ add_nonneg zero_le_one hx)).isBigO.comp_tendsto
        tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := (isBigO_nat_atTop_iff fun n hn ↦
    absurd hn (by positivity : (1 + n : ℝ) ^ e ≠ 0)).mp (h.trans h1)
  exact ⟨C, fun n ↦ (hC n).trans_eq (by rw [Real.norm_of_nonneg (by positivity)])⟩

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
  exact ⟨fun j ↦ exists_norm_le_mul_one_add_rpow (h1 j),
    fun h0 j ↦ exists_norm_le_mul_one_add_rpow (h2 h0 j)⟩

end TauCeti.VectorValuedModularForm
