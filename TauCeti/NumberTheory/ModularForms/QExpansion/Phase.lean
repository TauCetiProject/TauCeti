/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Fourier expansions with a rational translation phase

If `f(z + h) = exp(2πi/m)^r f(z)` with `h > 0` and `0 ≤ r < m`, then `m * h` is a period and only
indices `m * n + r` can occur in the corresponding expansion. In the parameter of width `h`
these are precisely the shifted exponents `n + r/m`. For holomorphic functions, boundedness
is equivalent to existence of this expansion with `n ≥ 0`, and vanishing imposes a condition
on the first coefficient only when `r = 0`.

This applies in particular at cusps of half-integral weight forms, with `m = 4`.
The coefficient comparison uses Mathlib's `UpperHalfPlane.qExpansion_coeff_comp_vadd`.
-/

public section

open Complex Filter Function.Periodic UpperHalfPlane
open scoped Manifold Real Topology

namespace TauCeti.UpperHalfPlane

variable {f : ℍ → ℂ} {h : ℝ} {m r : ℕ}

/-- A translation multiplier killed by `m` gives period `m * h`. -/
theorem periodic_comp_ofComplex_of_vadd_mul {ζ : ℂ} (hζ : ζ ^ m = 1)
    (hf : ∀ z, f (h +ᵥ z) = ζ * f z) :
    Function.Periodic (f ∘ ofComplex) ((m * h : ℝ) : ℂ) := by
  have hshift (n : ℕ) (z : ℍ) : f ((n * h : ℝ) +ᵥ z) = ζ ^ n * f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, add_vadd, hf, ih, pow_succ', mul_assoc]
  exact periodic_comp_ofComplex fun z ↦ by rw [hshift, hζ, one_mul]

/-- A translation phase `r/m` forces the nonzero coefficients at width `m * h` into
residue class `r` modulo `m`. -/
theorem mod_eq_of_qExpansion_coeff_ne_zero_of_vadd (hh : 0 < h) (hr : r < m)
    (hf : ∀ z, f (h +ᵥ z) = cexp (2 * π * I / m) ^ r * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hb : IsBoundedAtImInfty f)
    {n : ℕ} (hn : (qExpansion (m * h) f).coeff n ≠ 0) : n % m = r := by
  have hm : 0 < m := by omega
  have hmh : 0 < (m : ℝ) * h := by positivity
  have hζ := isPrimitiveRoot_exp m hm.ne'
  have hp := periodic_comp_ofComplex_of_vadd_mul (m := m)
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]) hf
  have hq : qParam (m * h) (n * (h : ℂ)) = cexp (2 * π * I / m) ^ n := by
    rw [qParam, ofReal_mul, ofReal_natCast, ← exp_natCast_mul]
    congr 1
    field_simp [ofReal_ne_zero.mpr hh.ne']
  have he := qExpansion_coeff_comp_vadd hmh hp hhol hb h n
  have hshift : (fun z ↦ f (h +ᵥ z)) = cexp (2 * π * I / m) ^ r • f := funext hf
  rw [hshift, qExpansion_smul (analyticAt_cuspFunction_zero hmh hp hhol hb),
    PowerSeries.coeff_smul, smul_eq_mul, hq] at he
  have hmod := pow_mod_orderOf (cexp (2 * π * I / m)) n
  rw [← hζ.eq_orderOf] at hmod
  exact hζ.pow_inj (Nat.mod_lt n hm) hr (hmod.trans (mul_right_cancel₀ hn he).symm)

/-- The expansion with exponents `n + r/m`, written in the parameter of width `m * h`. -/
theorem hasSum_qExpansion_of_vadd (hh : 0 < h) (hr : r < m)
    (hf : ∀ z, f (h +ᵥ z) = cexp (2 * π * I / m) ^ r * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hb : IsBoundedAtImInfty f) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion (m * h) f).coeff (m * n + r) *
      qParam (m * h) z ^ (m * n + r)) (f z) := by
  have hm : 0 < m := by omega
  have hp := periodic_comp_ofComplex_of_vadd_mul (m := m)
    (by rw [pow_right_comm, (isPrimitiveRoot_exp m hm.ne').pow_eq_one, one_pow]) hf
  have hi : Function.Injective (fun n : ℕ ↦ m * n + r) :=
    (add_left_injective r).comp (mul_right_injective₀ hm.ne')
  have hs := hasSum_qExpansion (by positivity : 0 < (m : ℝ) * h) hp hhol hb z
  simp only [smul_eq_mul] at hs
  refine (hi.hasSum_iff fun n hn ↦ ?_).mpr hs
  suffices (qExpansion (m * h) f).coeff n = 0 by rw [this, zero_mul]
  by_contra hc
  apply hn
  rw [← mod_eq_of_qExpansion_coeff_ne_zero_of_vadd hh hr hf hhol hb hc]
  exact ⟨n / m, Nat.div_add_mod n m⟩

/-- The limit of a shifted expansion is `c 0` for shift zero and zero for positive shift. -/
theorem tendsto_atImInfty_of_hasSum_qParam_pow_mul_add (hh : 0 < h) (hm : 0 < m)
    {c : ℕ → ℂ} (hs : ∀ z : ℍ, HasSum (fun n ↦ c n * qParam (m * h) z ^ (m * n + r)) (f z)) :
    Tendsto f atImInfty (𝓝 (if r = 0 then c 0 else 0)) := by
  have ht : Tendsto (fun z : ℍ ↦ f z / qParam (m * h) z ^ r) atImInfty (𝓝 (c 0)) := by
    refine tendsto_atImInfty_of_hasSum_qExpansion hh fun z ↦ ?_
    refine ((hs z).div_const (qParam (m * h) z ^ r)).congr_fun fun n ↦ ?_
    rw [pow_add, pow_mul, TauCeti.Periodic.qParam_nat_mul_pow hm.ne', ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (qParam_ne_zero _)), smul_eq_mul]
  have ht' := ht.mul ((qParam_tendsto_atImInfty (by positivity : 0 < (m : ℝ) * h)).pow r)
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (qParam_ne_zero _)), zero_pow_eq, mul_ite,
    mul_one, mul_zero] using ht'

/-- Boundedness is equivalent to an expansion with no negative shifted exponents. -/
theorem isBoundedAtImInfty_iff_exists_hasSum_of_vadd (hh : 0 < h) (hr : r < m)
    (hf : ∀ z, f (h +ᵥ z) = cexp (2 * π * I / m) ^ r * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    IsBoundedAtImInfty f ↔ ∃ c : ℕ → ℂ, ∀ z : ℍ,
      HasSum (fun n ↦ c n * qParam (m * h) z ^ (m * n + r)) (f z) := by
  refine ⟨fun hb ↦ ⟨_, hasSum_qExpansion_of_vadd hh hr hf hhol hb⟩, ?_⟩
  rintro ⟨c, hc⟩
  exact (tendsto_atImInfty_of_hasSum_qParam_pow_mul_add hh (by omega) hc).isBigO_one ℝ

/-- For a given shifted expansion only a zero shift requires testing the first coefficient. -/
theorem isZeroAtImInfty_iff_of_hasSum_qParam_pow_mul_add (hh : 0 < h) (hm : 0 < m)
    {c : ℕ → ℂ} (hs : ∀ z : ℍ, HasSum (fun n ↦ c n * qParam (m * h) z ^ (m * n + r)) (f z)) :
    IsZeroAtImInfty f ↔ (r = 0 → c 0 = 0) := by
  have ht := tendsto_atImInfty_of_hasSum_qParam_pow_mul_add hh hm hs
  rw [← ite_eq_right_iff, IsZeroAtImInfty, ZeroAtFilter]
  exact ⟨fun hz ↦ tendsto_nhds_unique ht hz, fun hc ↦ hc ▸ ht⟩

/-- Vanishing is equivalent to the shifted expansion with no constant term. At nonzero
phase this imposes no extra condition. -/
theorem isZeroAtImInfty_iff_exists_hasSum_of_vadd (hh : 0 < h) (hr : r < m)
    (hf : ∀ z, f (h +ᵥ z) = cexp (2 * π * I / m) ^ r * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    IsZeroAtImInfty f ↔ ∃ c : ℕ → ℂ, (r = 0 → c 0 = 0) ∧ ∀ z : ℍ,
      HasSum (fun n ↦ c n * qParam (m * h) z ^ (m * n + r)) (f z) := by
  have hm : 0 < m := by omega
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := (isBoundedAtImInfty_iff_exists_hasSum_of_vadd hh hr hf hhol).mp
      hz.isBoundedAtImInfty
    exact ⟨c, (isZeroAtImInfty_iff_of_hasSum_qParam_pow_mul_add hh hm hc).mp hz, hc⟩
  · rintro ⟨c, h0, hc⟩
    exact (isZeroAtImInfty_iff_of_hasSum_qParam_pow_mul_add hh hm hc).mpr h0

end TauCeti.UpperHalfPlane
