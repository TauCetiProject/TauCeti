/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Kato
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.NumberTheory.ModularForms.DedekindEta
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# The logarithmic derivative of a Siegel function

For a level `N` and a nonzero torsion index `(α, β) = (a₀ / N, a₁ / N)` with `0 ≤ a₀, a₁ < N`,
the Siegel function `g_(α,β)` (`TauCeti.ModularForm.siegelFunction`) is a constant times

`q^(B₂(α)/2) ∏_{n ≥ 0} (1 - q^(n + α) ζ_N^(a₁)) ∏_{n ≥ 1} (1 - q^(n - α) ζ_N^(-a₁))`,

with `q = e^{2πiτ}`, `ζ_N = e^{2πi/N}` and `B₂(x) = x² - x + 1/6`. Its logarithmic derivative is
Kato's weight-two Eisenstein series `F^(2)_(α,β)` (`TauCeti.EisensteinSeries.katoEisensteinF2`):

`dlog g_(α,β) = -F^(2)_(α,β)`, that is `g_(α,β)' / g_(α,β) = -2πi F^(2)_(α,β)`,

the identity of differential forms written with `dq / q = 2πi dτ`. This is Kato's
Proposition 3.11(2), which links the Siegel units, whose symbols build Kato's Euler system, to
the Eisenstein series computing the critical values of `L`-functions.

The proof compares `q`-expansions in `q_N = e^{2πiτ/N}`. Logarithmic differentiation of the
product, divided by `2πi`, gives the constant `B₂(α)/2` and, for each factor, minus the Lambert
series `(n ± α) ∑_{c ≥ 1} q^(c (n ± α)) ζ_N^(± a₁ c)`. Writing `d = N (n ± α)`, a positive integer
congruent to `± a₀` modulo `N`, the term `(d / N) ζ_N^(± a₁ c) q_N^(c d)` is the `(c, d)` term of
the `q`-expansion of `F^(2)_(α,β)` (`TauCeti.EisensteinSeries.qExpansion_katoEisensteinF2_coeff`),
whose constant term is `-B₂(α)/2`
(`TauCeti.EisensteinSeries.qExpansion_katoEisensteinF2_coeff_zero`).

## Main results

* `TauCeti.ModularForm.logDeriv_siegelFunction_eq_katoEisensteinF2`:
  `g_(a/N)' / g_(a/N) = -2πi F^(2)_(a/N)` on the upper half-plane, with the least nonnegative
  representatives of `a`; at `a = 0` both sides vanish.
* `TauCeti.ModularForm.logDeriv_siegelFunction_intCast_eq_katoEisensteinF2`: the same identity for
  any integral lift `b` of `a`.
* `TauCeti.ModularForm.deriv_siegelFunction_eq_katoEisensteinF2_mul`: the same identity as
  `g_(a/N)' = -2πi F^(2)_(a/N) g_(a/N)`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §1 (the Siegel units and their product formula) and Proposition 3.11(2).
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1, for the product formula.
-/

public section

noncomputable section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-! ### Lambert series of the factors -/

/-- The term `(n + s) e^{2πi m ((n + s) τ + t)}` of the Lambert series of the factor
`1 - e^{2πi ((n + s) τ + t)}`, indexed by `(n, m)` with `m ≥ 1`. -/
private def lambertTerm (s t : ℝ) (τ : ℂ) (p : ℕ × ℕ+) : ℂ :=
  ((p.1 : ℂ) + s) * cexp (2 * π * I * (((p.1 : ℂ) + s) * τ + t)) ^ (p.2 : ℕ)

/-- The logarithmic derivative of `z ↦ 1 - e^{2πi (s z + t)}`. -/
private lemma logDeriv_one_sub_cexp (s t τ : ℂ) :
    logDeriv (fun z ↦ 1 - cexp (2 * π * I * (s * z + t))) τ =
      -(2 * π * I) * (s * cexp (2 * π * I * (s * τ + t)) /
        (1 - cexp (2 * π * I * (s * τ + t)))) := by
  have h := congrFun (ModularForm.logDeriv_one_sub_mul_cexp_comp 1
    (g := fun z ↦ 2 * π * I * (s * z + t)) (by fun_prop)) τ
  simp only [Function.comp_def, one_mul] at h
  rw [h, ((((hasDerivAt_id' τ).const_mul s).add_const t).const_mul (2 * π * I)).deriv]
  ring

private lemma norm_cexp_lt_one {s : ℝ} (hs : 0 < s) (t : ℝ) (τ : ℍ) :
    ‖cexp (2 * π * I * (s * (τ : ℂ) + t))‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨s * τ + t, by simpa using mul_pos hs τ.im_pos⟩

/-- For `0 ≤ s`, the factor `1 - e^{2πi ((n + s) τ + t)}` gives the Lambert series
`∑_{m ≥ 1} (n + s) e^{2πi m ((n + s) τ + t)} = (n + s) x / (1 - x)`, `x = e^{2πi ((n + s) τ + t)}`;
when `n + s = 0` both sides vanish. -/
private lemma hasSum_lambertTerm {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (τ : ℍ) (n : ℕ) :
    HasSum (fun m : ℕ+ ↦ lambertTerm s t τ (n, m))
      (((n : ℂ) + s) * cexp (2 * π * I * (((n : ℂ) + s) * τ + t)) /
        (1 - cexp (2 * π * I * (((n : ℂ) + s) * τ + t)))) := by
  simp only [lambertTerm]
  set x := cexp (2 * π * I * (((n : ℂ) + s) * τ + t))
  rcases (add_nonneg (Nat.cast_nonneg n) hs).eq_or_lt with h0 | hpos
  · have h : ((n : ℂ) + s) = 0 := by exact_mod_cast h0.symm
    simp [h]
  have hx : ‖x‖ < 1 := by simpa [x] using norm_cexp_lt_one hpos t τ
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hx
  refine (hasSum_pnat_iff (f := fun m : ℕ ↦ ((n : ℂ) + s) * x ^ m)).mpr ?_
  convert (hasSum_geometric_of_norm_lt_one hx).mul_left ((n : ℂ) + s) using 1
  field_simp
  ring

private lemma one_sub_cexp_ne_zero {s : ℝ} (hs : 0 < s) (t : ℝ) (τ : ℍ) :
    1 - cexp (2 * π * I * (s * (τ : ℂ) + t)) ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by simpa [← h] using norm_cexp_lt_one hs t τ

/-! ### The logarithmic derivative of the Siegel function -/

/-- The factor `(1 - q^(n+1) w) (1 - q^(n+1) w⁻¹)` of the Siegel function, with `q = e^{2πiz}`
and `w = e^{2πi (r₀ z + r₁)}`, is
`(1 - e^{2πi ((n + 1 + r₀) z + r₁)}) (1 - e^{2πi ((n + 1 - r₀) z - r₁)})`. -/
private lemma siegelFactor_eq (r : Fin 2 → ℝ) (n : ℕ) :
    (fun z : ℂ ↦ (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (2 * π * I * (r 0 * z + r 1))) *
        (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * z + r 1))))) =
      fun z ↦ (1 - cexp (2 * π * I * ((((n + 1 : ℕ) : ℂ) + (r 0 : ℝ)) * z + (r 1 : ℝ)))) *
        (1 - cexp (2 * π * I * (((n : ℂ) + ((1 - r 0 : ℝ) : ℂ)) * z + ((-r 1 : ℝ) : ℂ)))) := by
  ext z
  simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma siegelFactor_ne_zero {r : Fin 2 → ℝ} (h0 : 0 ≤ r 0) (h1 : r 0 < 1) (τ : ℍ)
    (n : ℕ) :
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
        (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))) ≠ 0 := by
  have hX := one_sub_cexp_ne_zero (s := (n + 1 : ℕ) + r 0) (by positivity) (r 1) τ
  have hY := one_sub_cexp_ne_zero (s := n + (1 - r 0)) (by positivity) (-r 1) τ
  push_cast at hX hY
  rw [congrFun (siegelFactor_eq r n) τ]
  push_cast
  exact mul_ne_zero hX hY

/-- For `0 ≤ r₀ < 1` the infinite product `∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)` of the Siegel
function has no zero on the upper half-plane. -/
private lemma tprod_siegelFactor_ne_zero {r : Fin 2 → ℝ} (h0 : 0 ≤ r 0) (h1 : r 0 < 1) (τ : ℍ) :
    ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
        (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))) ≠ 0 := by
  have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  rw [(multipliable_one_sub_pow_mul hq _).tprod_mul (multipliable_one_sub_pow_mul hq _)]
  exact mul_ne_zero
    (tprod_one_sub_pow_mul_ne_zero hq fun n ↦ left_ne_zero_of_mul (siegelFactor_ne_zero h0 h1 τ n))
    (tprod_one_sub_pow_mul_ne_zero hq fun n ↦ right_ne_zero_of_mul (siegelFactor_ne_zero h0 h1 τ n))

/-- The logarithmic derivative of the factor `(1 - q^(n+1) w) (1 - q^(n+1) w⁻¹)` of the Siegel
function is `-2πi` times the sum of the two Lambert sums `(s X / (1 - X))` of the factors
`1 - X = 1 - e^{2πi (s z + t)}` of `siegelFactor_eq`. -/
private lemma logDeriv_siegelFactor {r : Fin 2 → ℝ} (h0 : 0 ≤ r 0) (h1 : r 0 < 1) (τ : ℍ)
    (n : ℕ) :
    logDeriv (fun z ↦ (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (2 * π * I * (r 0 * z + r 1))) *
        (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * z + r 1))))) τ =
      -(2 * π * I) * ((((n + 1 : ℕ) : ℂ) + (r 0 : ℝ)) *
          cexp (2 * π * I * ((((n + 1 : ℕ) : ℂ) + (r 0 : ℝ)) * τ + (r 1 : ℝ))) /
          (1 - cexp (2 * π * I * ((((n + 1 : ℕ) : ℂ) + (r 0 : ℝ)) * τ + (r 1 : ℝ)))) +
        ((n : ℂ) + ((1 - r 0 : ℝ) : ℂ)) *
          cexp (2 * π * I * (((n : ℂ) + ((1 - r 0 : ℝ) : ℂ)) * τ + ((-r 1 : ℝ) : ℂ))) /
          (1 - cexp (2 * π * I * (((n : ℂ) + ((1 - r 0 : ℝ) : ℂ)) * τ + ((-r 1 : ℝ) : ℂ))))) := by
  have h := siegelFactor_ne_zero h0 h1 τ n
  rw [congrFun (siegelFactor_eq r n) τ] at h
  rw [siegelFactor_eq, logDeriv_fun_mul (τ : ℂ) (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    (by fun_prop) (by fun_prop), logDeriv_one_sub_cexp, logDeriv_one_sub_cexp]
  ring

/-- The logarithmic derivative of the infinite product
`∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)` of the Siegel function, given the sums `SP`, `SM` of the
Lambert terms of the factors `1 - q^(n + r₀) e^{2πi r₁}` (`n ≥ 0`) and
`1 - q^(n + 1 - r₀) e^{-2πi r₁}` (`n ≥ 0`): the factor `n = 0` of the first family, `1 - w`,
is not part of the product, so its Lambert sum `L₀` is subtracted. -/
private lemma logDeriv_tprod_siegelFactor {r : Fin 2 → ℝ} (h0 : 0 ≤ r 0) (h1 : r 0 < 1) (τ : ℍ)
    {SP SM : ℂ} (hP : HasSum (lambertTerm (r 0) (r 1) τ) SP)
    (hM : HasSum (lambertTerm (1 - r 0) (-r 1) τ) SM) :
    logDeriv (fun z ↦ ∏' n : ℕ,
        (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (2 * π * I * (r 0 * z + r 1))) *
          (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * z + r 1))))) τ =
      -(2 * π * I) * (SP - (r 0 : ℂ) * cexp (2 * π * I * ((r 0 : ℂ) * τ + (r 1 : ℝ))) /
        (1 - cexp (2 * π * I * ((r 0 : ℂ) * τ + (r 1 : ℝ)))) + SM) := by
  -- the Lambert sums of the individual factors, summed over `n`
  have hLp := hP.prod_fiberwise (hasSum_lambertTerm h0 (r 1) τ)
  have hLm := hM.prod_fiberwise (hasSum_lambertTerm (sub_nonneg.mpr h1.le) (-r 1) τ)
  have hLp' := (hasSum_nat_add_iff' 1).mpr hLp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add] at hLp'
  have hsum := (hLp'.add hLm).mul_left (-(2 * π * I))
  rw [logDeriv_tprod_eq_tsum isOpen_upperHalfPlaneSet τ.coe_im_pos
    (siegelFactor_ne_zero h0 h1 τ) (fun n ↦ by fun_prop) ?_
    ⟨_, hasProdLocallyUniformlyOn_siegelFunction r⟩ (tprod_siegelFactor_ne_zero h0 h1 τ)]
  · simp_rw [logDeriv_siegelFactor h0 h1 τ]
    exact hsum.tsum_eq
  · simp_rw [logDeriv_siegelFactor h0 h1 τ]
    exact hsum.summable

/-- **The logarithmic derivative of `g_r` as a Lambert series.** For `0 ≤ r₀ < 1` and `r ∉ ℤ²`,
`g_r' / g_r = 2πi (B₂(r₀) / 2 - SP - SM)`, where `SP` and `SM` are the sums of the Lambert terms of
the factors `1 - q^(n + r₀) e^{2πi r₁}` and `1 - q^(n + 1 - r₀) e^{-2πi r₁}`, `n ≥ 0`. -/
private lemma logDeriv_siegelFunction_eq_of_hasSum {r : Fin 2 → ℝ} (h0 : 0 ≤ r 0) (h1 : r 0 < 1)
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) {SP SM : ℂ}
    (hP : HasSum (lambertTerm (r 0) (r 1) τ) SP)
    (hM : HasSum (lambertTerm (1 - r 0) (-r 1) τ) SM) :
    logDeriv (siegelFunction r) τ = 2 * π * I * (bernoulliFun 2 (r 0) / 2 - SP - SM) := by
  -- name the three factors `g_r = A C T`: the exponential, `1 - w` and the infinite product
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ,
      A = fun z ↦ -cexp (π * I * bernoulliFun 2 (r 0) * z) * cexp (π * I * r 1 * (r 0 - 1)) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℂ → ℂ, C = fun z ↦ 1 - cexp (2 * π * I * (r 0 * z + r 1)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun z ↦ ∏' n : ℕ,
      (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (2 * π * I * (r 0 * z + r 1))) *
        (1 - cexp (2 * π * I * z) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * z + r 1)))) :=
    ⟨_, rfl⟩
  have hg : siegelFunction r = fun z ↦ A z * C z * T z := by
    ext z
    rw [siegelFunction_def, hA, hC, hT]
  have hg0 := siegelFunction_ne_zero hr τ.coe_im_pos
  rw [hg] at hg0
  obtain ⟨hAC0, hT0⟩ := mul_ne_zero_iff.mp hg0
  obtain ⟨hA0, hC0⟩ := mul_ne_zero_iff.mp hAC0
  have hAd : DifferentiableAt ℂ A τ := hA ▸ by fun_prop
  have hCd : DifferentiableAt ℂ C τ := hC ▸ by fun_prop
  have hTd : DifferentiableAt ℂ T τ :=
    hT ▸ ((hasProdLocallyUniformlyOn_siegelFunction r).differentiableOn
      (.of_forall fun _ ↦ by fun_prop) isOpen_upperHalfPlaneSet).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos)
  -- the exponential factor `e^{π i B₂(r₀) τ}` contributes `π i B₂(r₀)`
  have hAl : logDeriv A τ = π * I * bernoulliFun 2 (r 0) := by
    have h := ((((hasDerivAt_id' (τ : ℂ)).const_mul (π * I * bernoulliFun 2 (r 0))).cexp.const_mul
      (-1 : ℂ)).mul_const (cexp (π * I * r 1 * (r 0 - 1))))
    have hA' : A = fun z ↦ -1 * cexp (π * I * bernoulliFun 2 (r 0) * z) *
        cexp (π * I * r 1 * (r 0 - 1)) := by
      rw [hA]
      ext z
      ring
    rw [logDeriv_apply, hA', h.deriv]
    field_simp [Complex.exp_ne_zero]
  rw [hg, logDeriv_fun_mul (f := fun z ↦ A z * C z) (g := T) _ hAC0 hT0 (by fun_prop) hTd,
    logDeriv_fun_mul (f := A) (g := C) _ hA0 hC0 hAd hCd, hAl,
    hC, logDeriv_one_sub_cexp, hT,
    logDeriv_tprod_siegelFactor h0 h1 τ hP hM]
  ring

/-! ### The Lambert terms at a rational index -/

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The `(c, d)` term `N⁻¹ δ(d ≡ e) ζ_N^(j c) d q_N^(c d)` of the `q`-expansion of `-F^(2)`. -/
private def coeffTerm (e : ℕ) (j : ℤ) (τ : ℂ) (c d : ℕ) : ℂ :=
  (N : ℂ)⁻¹ *
    ((if (d : ZMod N) = e then ZMod.stdAddChar ((j : ZMod N) * (c : ZMod N)) else 0) * d) *
      𝕢 N τ ^ (c * d)

/-- At the rational index `(s, t) = (e / N, j / N)`, the Lambert term `(n, m)` is the term
`(m, N n + e)` of the `q_N`-expansion. -/
private lemma lambertTerm_eq_coeffTerm (e : ℕ) (j : ℤ) (τ : ℂ) (p : ℕ × ℕ+) :
    lambertTerm ((e : ℝ) / N) ((j : ℝ) / N) τ p = coeffTerm N e j τ p.2 (N * p.1 + e) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hd : (((N * p.1 + e : ℕ)) : ZMod N) = e := by simp
  have hχ : ZMod.stdAddChar ((j : ZMod N) * ((p.2 : ℕ) : ZMod N)) =
      cexp (2 * π * I * (j * (p.2 : ℕ)) / N) := by
    rw [show (j : ZMod N) * ((p.2 : ℕ) : ZMod N) = ((j * (p.2 : ℕ) : ℤ) : ZMod N) by
      push_cast; ring, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  simp only [lambertTerm, coeffTerm, hd, ↓reduceIte]
  rw [hχ, Function.Periodic.qParam, ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul]
  rw [show ∀ u v w : ℂ, (N : ℂ)⁻¹ * (u * v) * w = v / N * (u * w) by intros; ring,
    ← Complex.exp_add]
  push_cast
  congr 2
  · field_simp
  · field_simp
    ring

/-- The terms `(c, d)` with `d ≢ e` vanish; the others are the Lambert terms `(n, m) ↦ (m, N n + e)`
with `n ≥ 0`, provided `e ≤ N`. So the double series of Lambert terms and the double series of
`q_N`-expansion terms over pairs of positive integers have the same sum. -/
private lemma hasSum_lambertTerm_iff {e : ℕ} (he : e ≤ N) (j : ℤ) (τ : ℂ) {S : ℂ} :
    HasSum (lambertTerm ((e : ℝ) / N) ((j : ℝ) / N) τ) S ↔
      HasSum (fun p : ℕ+ × ℕ+ ↦ coeffTerm N e j τ p.1 p.2) S := by
  have hNpos := NeZero.pos N
  -- the pairs `(c, d)` with `d ≥ 0`: the terms with `d = 0` vanish
  have h₁ : HasSum (fun p : ℕ+ × ℕ+ ↦ coeffTerm N e j τ p.1 p.2) S ↔
      HasSum (fun p : ℕ+ × ℕ ↦ coeffTerm N e j τ p.1 p.2) S := by
    refine Function.Injective.hasSum_iff (f := fun p : ℕ+ × ℕ ↦ coeffTerm N e j τ p.1 p.2)
      (g := fun p : ℕ+ × ℕ+ ↦ (p.1, (p.2 : ℕ))) (fun p q h ↦ ?_) fun p hp ↦ ?_
    · simp only [Prod.mk.injEq, PNat.coe_inj] at h
      exact Prod.ext h.1 h.2
    · have : p.2 = 0 := by
        by_contra h
        exact hp ⟨(p.1, ⟨p.2, Nat.pos_of_ne_zero h⟩), rfl⟩
      simp [coeffTerm, this]
  rw [h₁, ← Function.Injective.hasSum_iff (f := fun p : ℕ+ × ℕ ↦ coeffTerm N e j τ p.1 p.2)
    (g := fun p : ℕ × ℕ+ ↦ (p.2, N * p.1 + e))
    (fun p q h ↦ ?_) fun p hp ↦ ?_]
  · exact Iff.of_eq (congrArg (HasSum · S) (funext fun p ↦ lambertTerm_eq_coeffTerm e j τ p))
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hNpos (by omega)) h.1
  · -- a term `(c, d)` with `d ≡ e` and `d ≠ 0` is a Lambert term
    simp only [coeffTerm]
    by_cases hd : (p.2 : ZMod N) = e
    swap
    · simp [hd]
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · simp [h0]
    exfalso
    rw [ZMod.natCast_eq_natCast_iff'] at hd
    obtain ⟨n, hn⟩ : ∃ n, N * n + e = p.2 := by
      rcases he.lt_or_eq with he | rfl
      · exact ⟨p.2 / N, by rw [← Nat.mod_eq_of_lt he, ← hd, Nat.div_add_mod]⟩
      · rw [Nat.mod_self] at hd
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd
        refine ⟨k - 1, ?_⟩
        have : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; omega)
        rw [hk, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
    exact hp ⟨(n, p.1), by simp [hn]⟩

/-- The double series of `q_N`-expansion terms converges absolutely: its terms are bounded by
`N⁻¹ d |q_N|^(c d)`. -/
private lemma summable_coeffTerm (e : ℕ) (j : ℤ) (τ : ℍ) :
    Summable fun p : ℕ+ × ℕ+ ↦ coeffTerm N e j τ p.1 p.2 := by
  have hq : ‖𝕢 N τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos N)) τ.im_pos
  refine .of_norm_bounded ((summable_prod_mul_pow 1 hq).norm.mul_left (N : ℝ)⁻¹) fun p ↦ ?_
  have hχ : ‖if ((p.2 : ℕ) : ZMod N) = e then
      ZMod.stdAddChar ((j : ZMod N) * ((p.1 : ℕ) : ZMod N)) else 0‖ ≤ 1 := by
    split_ifs <;> simp
  simp only [coeffTerm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, pow_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hχ) (by positivity)

private lemma summable_lambertTerm {e : ℕ} (he : e ≤ N) (j : ℤ) (τ : ℍ) :
    Summable (lambertTerm ((e : ℝ) / N) ((j : ℝ) / N) τ) :=
  ⟨_, (hasSum_lambertTerm_iff he j τ).mpr (summable_coeffTerm e j τ).hasSum⟩

/-! ### Comparison with `F^(2)` -/

/-- The terms of the two Lambert families at the rational index `a / N`, grouped by `n = c d`, are
the nonconstant terms of the `q_N`-expansion of `F^(2)_(a/N)`. -/
private lemma sum_coeffTerm_eq_qExpansion_coeff {a : Fin 2 → ZMod N} (ha : a ≠ 0) (τ : ℂ)
    (n : ℕ+) :
    ∑ x ∈ (n : ℕ).divisorsAntidiagonal, (coeffTerm N (a 0).val (a 1).val τ x.1 x.2 +
        coeffTerm N (N - (a 0).val) (-((a 1).val : ℤ)) τ x.1 x.2) =
      (qExpansion N (EisensteinSeries.katoEisensteinF2 a)).coeff n * 𝕢 N τ ^ (n : ℕ) := by
  have hM0 : (((N - (a 0).val : ℕ)) : ZMod N) = -a 0 := by
    rw [Nat.cast_sub (a 0).val_lt.le]
    simp
  rw [EisensteinSeries.qExpansion_katoEisensteinF2_coeff ha]
  simp only [PNat.ne_zero, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [coeffTerm, hM0, ZMod.natCast_zmod_val, Int.cast_natCast, Int.cast_neg, neg_mul,
    (Nat.mem_divisorsAntidiagonal.mp hx).1]
  ring

/-- For `a ≠ 0` the index `a / N`, with the least nonnegative representatives, is not integral:
it lies in `[0, 1)²` and is not zero. -/
private lemma val_div_ne_intCast {a : Fin 2 → ZMod N} (ha : a ≠ 0) (s : Fin 2 → ℤ) :
    (fun i ↦ ((a i).val : ℝ) / N) ≠ fun i ↦ (s i : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  intro hs
  refine ha (funext fun i ↦ ?_)
  have hi := congrFun hs i
  have hlt : ((a i).val : ℝ) / N < 1 := (div_lt_one hN).mpr (mod_cast (a i).val_lt)
  have hs0 : s i = 0 := by
    have hle : (0 : ℝ) ≤ s i := hi ▸ by positivity
    have hlt' : (s i : ℝ) < 1 := hi ▸ hlt
    have : 0 ≤ s i := mod_cast hle
    have : s i < 1 := mod_cast hlt'
    omega
  rw [hs0, Int.cast_zero, div_eq_zero_iff] at hi
  have : (a i).val = 0 := by exact_mod_cast hi.resolve_right hN.ne'
  simpa using this

/-- At the index `(0, 0)` the Siegel function vanishes identically: its factor `1 - w` is zero. -/
private lemma siegelFunction_fun_zero : siegelFunction (fun _ ↦ 0) = 0 := by
  ext z
  simp [siegelFunction_def]

/-- **Kato's `dlog g = -F^(2)`.** For a torsion index `(α, β) = (a₀ / N, a₁ / N)`, with
`0 ≤ a₀, a₁ < N` the least nonnegative representatives, the logarithmic derivative of the Siegel
function `g_(α,β)` is `-2πi` times Kato's weight-two Eisenstein series `F^(2)_(α,β)`:
`g_(α,β)' / g_(α,β) = -2πi F^(2)_(α,β)` on the upper half-plane. With `dq / q = 2πi dτ` this is the
identity of differential forms `dlog g_(α,β) = -F^(2)_(α,β) dq / q`. At the index `(0, 0)`, which
Kato excludes, both sides vanish: `g_(0,0)` is identically zero and `F^(2)_(0,0) = 0`. -/
theorem logDeriv_siegelFunction_eq_katoEisensteinF2 (a : Fin 2 → ZMod N) (τ : ℍ) :
    logDeriv (siegelFunction fun i ↦ ((a i).val : ℝ) / N) τ =
      -(2 * π * I) * EisensteinSeries.katoEisensteinF2 a τ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [siegelFunction_fun_zero, logDeriv_apply]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set r : Fin 2 → ℝ := fun i ↦ ((a i).val : ℝ) / N with hr_def
  have h0 : 0 ≤ r 0 := by positivity
  have h1 : r 0 < 1 := (div_lt_one hN).mpr (mod_cast (a 0).val_lt)
  have hr := val_div_ne_intCast ha
  -- the two Lambert families converge, at the rational indices `(a₀ / N, a₁ / N)` and
  -- `((N - a₀) / N, -a₁ / N)`
  have hP0 : r 0 = (((a 0).val : ℕ) : ℝ) / N := rfl
  have hP1 : r 1 = ((((a 1).val : ℤ)) : ℝ) / N := by simp [r]
  have hM0 : 1 - r 0 = ((N - (a 0).val : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub (a 0).val_lt.le, hr_def]
    field_simp
  have hM1 : -r 1 = ((-((a 1).val : ℤ) : ℤ) : ℝ) / N := by
    simp only [r, Int.cast_neg, Int.cast_natCast]
    ring
  obtain ⟨SP, hSP⟩ := summable_lambertTerm (a 0).val_lt.le ((a 1).val) τ
  obtain ⟨SM, hSM⟩ := summable_lambertTerm (Nat.sub_le N (a 0).val) (-((a 1).val : ℤ)) τ
  rw [logDeriv_siegelFunction_eq_of_hasSum h0 h1 hr τ (by rwa [hP0, hP1]) (by rwa [hM0, hM1])]
  -- regroup the Lambert series into the `q_N`-expansion of `F^(2)` and compare
  have hq := ((((hasSum_lambertTerm_iff (a 0).val_lt.le _ _).mp hSP).add
    ((hasSum_lambertTerm_iff (Nat.sub_le N (a 0).val) _ _).mp hSM)).sum_divisorsAntidiagonal
    (f := fun c d ↦ coeffTerm N (a 0).val (a 1).val τ c d +
      coeffTerm N (N - (a 0).val) (-((a 1).val : ℤ)) τ c d))
  simp_rw [sum_coeffTerm_eq_qExpansion_coeff ha] at hq
  have hF := (hasSum_pnat_iff.mp hq).unique (ModularForm.hasSum_qExpansion
    (EisensteinSeries.katoEisensteinF2 a) (Nat.cast_pos.mpr (NeZero.pos N)) (by simp) τ)
  rw [← hF, pow_zero, mul_one, EisensteinSeries.qExpansion_katoEisensteinF2_coeff_zero ha]
  ring

/-- **Kato's `dlog g = -F^(2)` for any lift.** For integers `b₀, b₁`,
`g_(b/N)' / g_(b/N) = -2πi F^(2)_(b mod N)` on the upper half-plane: translating the index by an
integral vector multiplies the Siegel function by a constant
(`TauCeti.ModularForm.siegelFunction_add_intCast`), which does not change its logarithmic
derivative. -/
theorem logDeriv_siegelFunction_intCast_eq_katoEisensteinF2 (b : Fin 2 → ℤ) (τ : ℍ) :
    logDeriv (siegelFunction fun i ↦ (b i : ℝ) / N) τ =
      -(2 * π * I) * EisensteinSeries.katoEisensteinF2 ((↑) ∘ b : Fin 2 → ZMod N) τ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- `b = ã + N s` with `ã` the least nonnegative representatives of `b mod N`
  have hdvd (i : Fin 2) : (N : ℤ) ∣ b i - (((b i : ZMod N)).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (by simp)
  choose s hs using hdvd
  have hr : (fun i ↦ (b i : ℝ) / N) =
      (fun i ↦ ((((↑) ∘ b : Fin 2 → ZMod N) i).val : ℝ) / N) + fun i ↦ (s i : ℝ) := by
    ext i
    have h := congrArg (fun x : ℤ ↦ (x : ℝ)) (hs i)
    push_cast at h
    simp only [Function.comp_apply, Pi.add_apply]
    field_simp
    linear_combination h
  rw [hr, ← logDeriv_siegelFunction_eq_katoEisensteinF2,
    (logDeriv_congr_nhds (Filter.eventually_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos)
      fun z hz ↦ siegelFunction_add_intCast _ s hz)).eq_of_nhds,
    logDeriv_const_mul _ _ (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))]

/-- **Kato's `dlog g = -F^(2)`, differentiated form.** For a torsion index
`(α, β) = (a₀ / N, a₁ / N)` with `0 ≤ a₀, a₁ < N`, `g_(α,β)' = -2πi F^(2)_(α,β) g_(α,β)` on the
upper half-plane. -/
theorem deriv_siegelFunction_eq_katoEisensteinF2_mul (a : Fin 2 → ZMod N) (τ : ℍ) :
    deriv (siegelFunction fun i ↦ ((a i).val : ℝ) / N) τ =
      -(2 * π * I) * EisensteinSeries.katoEisensteinF2 a τ *
        siegelFunction (fun i ↦ ((a i).val : ℝ) / N) τ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [siegelFunction_fun_zero]
  rw [← logDeriv_siegelFunction_eq_katoEisensteinF2, logDeriv_apply,
    div_mul_cancel₀ _ (siegelFunction_ne_zero (val_div_ne_intCast ha) τ.coe_im_pos)]

end TauCeti.ModularForm
