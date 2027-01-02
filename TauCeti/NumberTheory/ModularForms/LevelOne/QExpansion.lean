/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Eisenstein
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield

import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Low-order `q`-expansion coefficients at level one

Mathlib records the constant and linear `q`-coefficients of `E₄`, `E₆` and `Δ`.  This file
continues them to the `q²` and `q³` terms,
`E₄ = 1 + 240 q + 2160 q² + 6720 q³ + ⋯`, `E₆ = 1 - 504 q - 16632 q² - 122976 q³ + ⋯` and
`Δ = q - 24 q² + 252 q³ + ⋯`, proves that every coefficient of a normalised Eisenstein series is
rational and every coefficient of `E₄` and of `Δ` is an integer, reads off its
expansion at every period `N`, and records that `Δ` is asymptotic to `q` at `i∞`.  These are
the coefficients the `q`-expansion of the modular invariant `j = E₄³ / Δ` is computed from.

The Eisenstein coefficients are `240 σ₃(n)` and `-504 σ₅(n)` (Mathlib's
`EisensteinSeries.E_qExpansion_coeff`).  The coefficients of `Δ` are read off the identity
`1728 Δ = E₄³ - E₆²` in the graded ring, transported to `q`-expansions.

## Main results

* `TauCeti.ModularForm.E_twelve_qExpansion_coeff`: `E₁₂ = 1 + (65520/691) ∑ σ₁₁(m) qᵐ`.
* `ModularForm.qExpansion_add_smul_discriminant`: the `q`-expansion of `f + c Δ` in
  weight `12`.
* `TauCeti.ModularForm.qExpansion_E₄_eq`, `TauCeti.ModularForm.qExpansion_E₆_eq`: the
  `q`-expansions `E₄ = 1 + 240 ∑ σ₃(n) qⁿ` and `E₆ = 1 - 504 ∑ σ₅(n) qⁿ`, as images of integral
  power series.
* `TauCeti.ModularForm.orderTop_laurentQExpansion_E₄`,
  `TauCeti.ModularForm.orderTop_laurentQExpansion_E₆` and the corresponding `leadingCoeff`
  theorems: the Laurent expansions of `E₄` and `E₆` have order zero and leading coefficient one.
* `TauCeti.ModularForm.E_apply_eq_divisorSumAt`, `TauCeti.ModularForm.E₄_apply_eq_divisorSumAt`,
  `TauCeti.ModularForm.E₆_apply_eq_divisorSumAt`: the values `E_k(z) = 1 - (2k / B_k) s_{k-1}(q)`,
  `E₄(z) = 1 + 240 s₃(q)` and `E₆(z) = 1 - 504 s₅(q)` at `q = e^(2π i z)`.
* `TauCeti.ModularForm.map_eisensteinQExpansionRat_eq_qExpansion_E`: the rational series agrees
  with the analytic `q`-expansion in even weights at least four.
* `TauCeti.ModularForm.eisensteinGSeries_eq_C_mul_eisensteinQExpansionRat`,
  `TauCeti.ModularForm.qExpansion_smul_E_eq_map_eisensteinGSeries`: `Gₖ = -(Bₖ / 2k) Eₖ`, for the
  rational series and for the analytic `q`-expansions.
* `TauCeti.ModularForm.eq_C_mul_eisensteinQExpansionRat`: in a weight without nonzero cusp forms, a
  rational `q`-expansion is its constant term times that of `E_k`.
* `TauCeti.ModularForm.rationalQExpansion`, `TauCeti.ModularForm.mem_rationalQExpansion`: the
  rational power series that are `q`-expansions of level-one forms of weight `k`. They form a graded
  monoid of `ℚ`-subspaces of `ℚ⟦q⟧`.
* `ModularForm.qExpansion_mul_restrict_E`: multiplication by a restricted level-one Eisenstein
  series multiplies the rational `q`-expansion by the rational Eisenstein series.
* `TauCeti.ModularForm.qExpansion_E_mem_range_map`: the `q`-expansion of a normalised Eisenstein
  series has rational coefficients.
* `TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero`,
  `TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast`: the coefficients of `E₄` are
  `240 σ₃(m)`, so they are integers.
* `TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq`: the `q`-expansion of `Δ`
  is `(E₄³ - E₆²) / 1728`, computed on power series.
* `TauCeti.ModularForm.discriminant_qExpansion_coeff_two`,
  `TauCeti.ModularForm.discriminant_qExpansion_coeff_three`: `τ(2) = -24` and `τ(3) = 252`.
* `TauCeti.ModularForm.leadingCoeff_laurentQExpansion_discriminant`: at positive natural period
  `N`, the Laurent coefficient of `Δ` at `N` is its leading coefficient and is one.
* `TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast`: every `q`-coefficient
  of `Δ` is an integer.
* `TauCeti.ModularForm.qExpansion_natCast_discriminant`: at positive natural
  period `N`, the expansion of `Δ` is its expansion at period `1` in the variable `qᴺ`, so it is
  `qᴺ + ⋯` with integer coefficients.
* `TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow`: at every natural period
  `N`, including zero, the Laurent order of `Δ` is `N` and that of `Δᵐ` is `m N`.
* `TauCeti.ModularForm.orderTop_laurentQExpansion_exponentGauge_discriminant_pow_mul`,
  `TauCeti.ModularForm.exists_analyticAt_cuspFunction_exponentGauge_discriminant_pow_mul`:
  multiplying by `Δᵐ` keeps an exponential gauge and raises its order by `m N`, so a large enough
  power of `Δ` clears the principal part in that gauge.
* `TauCeti.ModularForm.laurentQExpansion_discriminant_zpow_mem_range`: at every positive natural
  period `N`, the Laurent expansion of every integer power of `Δ` has integer coefficients, so it
  has coefficients in every subring of `ℂ`
  (`TauCeti.ModularForm.laurentQExpansion_discriminant_zpow_mem_coeffSubring`).
* `TauCeti.ModularForm.mapRingHom_laurentQExpansion_discriminant_zpow`: every complex ring
  endomorphism fixes the Laurent expansion of every integer power of `Δ` at every positive natural
  period `N`.
* `TauCeti.ModularForm.mem_range_map_of_qExpansion_discriminant_mul_mem`: if `Δ Q` is the image
  of a power series over a ring `R` under `R →+* ℂ`, then so is the power series `Q`.
* `CuspForm.qExpansion_discriminant_mul_qExpansion_discriminantEquiv`: the `q`-expansion of a
  level-one cusp form `g` is that of `Δ` times that of `g / Δ`.
* `TauCeti.ModularForm.qExpansion_discriminantEquiv_mem_range`: dividing a level-one cusp form by
  `Δ` preserves the property that its `q`-expansion is the image of a power series over a ring `R`
  under `R →+* ℂ`.
* `TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty`: `Δ / q → 1` at `i∞`.
* `TauCeti.ModularForm.algebraicIndependent_qExpansion_E₄_E₆`: the `q`-expansions of `E₄` and
  `E₆` are algebraically independent over `ℂ`.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §3.5, proof of Lemma 3.2 (pp. 17–18): multiplication by powers of `Δ`
  shifts cusp orders in a fixed exponent gauge. The results here prove the local pole-clearing
  mechanism, without asserting the vector-valued dimension or bijective-exponent statements.
* J.-P. Serre, *A Course in Arithmetic*, VII.4 — the expansions of `E₄`, `E₆` and `Δ`.
-/

public noncomputable section

open Function UpperHalfPlane ModularForm EisensteinSeries Filter Topology
open scoped ArithmeticFunction.sigma MatrixGroups

namespace TauCeti.ModularForm

/-- The `q`-expansion of `E₄` is `1 + 240 ∑ σ₃(n) qⁿ`. -/
theorem qExpansion_E₄_eq :
    qExpansion 1 E₄ = (1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3).map (Int.castRingHom ℂ) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  simp only [map_add, map_mul, map_one, map_ofNat, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]
    norm_num

/-- The `q`-expansion of `E₆` is `1 - 504 ∑ σ₅(n) qⁿ`. -/
theorem qExpansion_E₆_eq :
    qExpansion 1 E₆ = (1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5).map (Int.castRingHom ℂ) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  simp only [map_sub, map_mul, map_one, map_ofNat, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]
    norm_num

/-- The cusp value of `E₄` is its constant term one. -/
private theorem cuspFunction_E₄_zero : cuspFunction 1 E₄ 0 = 1 := by
  simpa [UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using
    EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨2, rfl⟩

/-- The cusp value of `E₆` is its constant term one. -/
private theorem cuspFunction_E₆_zero : cuspFunction 1 E₆ 0 = 1 := by
  simpa [UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using
    EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨3, rfl⟩

/-- The Laurent `q`-expansion of `E₄` has order zero. -/
@[simp] theorem orderTop_laurentQExpansion_E₄ :
    (UpperHalfPlane.laurentQExpansion 1 E₄).orderTop = 0 := by
  have h0 := cuspFunction_E₄_zero
  exact UpperHalfPlane.orderTop_laurentQExpansion_eq_zero_of_analyticAt
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (h0.trans_ne one_ne_zero)

/-- The leading coefficient of the Laurent `q`-expansion of `E₄` is one. -/
@[simp] theorem leadingCoeff_laurentQExpansion_E₄ :
    (UpperHalfPlane.laurentQExpansion 1 E₄).leadingCoeff = 1 := by
  have h0 := cuspFunction_E₄_zero
  simpa only [h0] using
    UpperHalfPlane.leadingCoeff_laurentQExpansion_eq_cuspFunction_of_analyticAt
      (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
      (h0.trans_ne one_ne_zero)

/-- The Laurent `q`-expansion of `E₆` has order zero. -/
@[simp] theorem orderTop_laurentQExpansion_E₆ :
    (UpperHalfPlane.laurentQExpansion 1 E₆).orderTop = 0 := by
  have h0 := cuspFunction_E₆_zero
  exact UpperHalfPlane.orderTop_laurentQExpansion_eq_zero_of_analyticAt
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)
    (h0.trans_ne one_ne_zero)

/-- The leading coefficient of the Laurent `q`-expansion of `E₆` is one. -/
@[simp] theorem leadingCoeff_laurentQExpansion_E₆ :
    (UpperHalfPlane.laurentQExpansion 1 E₆).leadingCoeff = 1 := by
  have h0 := cuspFunction_E₆_zero
  simpa only [h0] using
    UpperHalfPlane.leadingCoeff_laurentQExpansion_eq_cuspFunction_of_analyticAt
      (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)
      (h0.trans_ne one_ne_zero)

open scoped Real in
/-- The value of the normalised Eisenstein series of even weight `k ≥ 4` at `z`, as the sum of its
`q`-expansion at `q = e^(2π i z)`: `E_k(z) = 1 - (2k / B_k) s_{k-1}(q)`. -/
theorem E_apply_eq_divisorSumAt {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    E hk z = 1 - 2 * k / bernoulli k *
      TauCeti.divisorSumAt (k - 1) (Complex.exp (2 * π * Complex.I * z)) := by
  simp only [q_expansion_bernoulli hk hk2 z, TauCeti.divisorSumAt_eq_tsum_pnat, zpow_natCast]

open scoped Real in
/-- The value `E₄(z) = 1 + 240 s₃(q)` of the `q`-expansion at `q = e^(2π i z)`. -/
theorem E₄_apply_eq_divisorSumAt (z : ℍ) :
    E₄ z = 1 + 240 * TauCeti.divisorSumAt 3 (Complex.exp (2 * π * Complex.I * z)) := by
  rw [E₄, E_apply_eq_divisorSumAt _ ⟨2, rfl⟩, bernoulli_four]
  norm_num

open scoped Real in
/-- The value `E₆(z) = 1 - 504 s₅(q)` of the `q`-expansion at `q = e^(2π i z)`. -/
theorem E₆_apply_eq_divisorSumAt (z : ℍ) :
    E₆ z = 1 - 504 * TauCeti.divisorSumAt 5 (Complex.exp (2 * π * Complex.I * z)) := by
  rw [E₆, E_apply_eq_divisorSumAt _ ⟨3, rfl⟩, bernoulli_six]
  norm_num

/-- The `q²`-coefficient of `E₄` is `240 σ₃(2) = 2160`. -/
theorem E₄_qExpansion_coeff_two : (qExpansion 1 E₄).coeff 2 = 2160 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, bernoulli_four, ArithmeticFunction.sigma_apply,
    Nat.prime_two.divisors]

/-- The constant coefficient of `E₄³` is `1`. -/
theorem E₄_cube_qExpansion_coeff_zero : (qExpansion 1 E₄ ^ 3).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, E_qExpansion_coeff_zero _ ⟨2, rfl⟩, one_pow]

/-- The linear coefficient of `E₄³` is `720`. -/
theorem E₄_cube_qExpansion_coeff_one : (qExpansion 1 E₄ ^ 3).coeff 1 = 720 := by
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

/-- The quadratic coefficient of `E₄³` is `179280`. -/
theorem E₄_cube_qExpansion_coeff_two : (qExpansion 1 E₄ ^ 3).coeff 2 = 179280 := by
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

/-- The `q³`-coefficient of `E₄` is `240 σ₃(3) = 6720`. -/
theorem E₄_qExpansion_coeff_three : (qExpansion 1 E₄).coeff 3 = 6720 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, bernoulli_four, ArithmeticFunction.sigma_apply,
    Nat.prime_three.divisors]

/-- For `m ≠ 0`, the `qᵐ`-coefficient of `E₄` is `240 σ₃(m)`. -/
theorem E₄_qExpansion_coeff_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E₄).coeff m = 240 * σ 3 m := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, hm, bernoulli_four]

/-- **The `q`-expansion of `E₄` has integer coefficients.** -/
theorem exists_E₄_qExpansion_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 E₄).coeff n = m := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp [E_qExpansion_coeff_zero _ ⟨2, rfl⟩]⟩
  · exact ⟨240 * σ 3 n, by simp [E₄_qExpansion_coeff_of_ne_zero hn]⟩

/-- The `q²`-coefficient of `E₆` is `-504 σ₅(2) = -16632`. -/
theorem E₆_qExpansion_coeff_two : (qExpansion 1 E₆).coeff 2 = -16632 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, bernoulli_six, ArithmeticFunction.sigma_apply,
    Nat.prime_two.divisors]

/-- The `q³`-coefficient of `E₆` is `-504 σ₅(3) = -122976`. -/
theorem E₆_qExpansion_coeff_three : (qExpansion 1 E₆).coeff 3 = -122976 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, bernoulli_six, ArithmeticFunction.sigma_apply,
    Nat.prime_three.divisors]

/-- The `q`-coefficients of the normalised Eisenstein series of weight `12`: the constant term is
`1`, and for `m ≥ 1` the coefficient of `qᵐ` is `-(24 / B₁₂) σ₁₁(m) = (65520/691) σ₁₁(m)`. -/
theorem E_twelve_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 (E (by norm_num : 3 ≤ 12))).coeff m =
      if m = 0 then 1 else (65520 / 691 : ℂ) * σ 11 m := by
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩, bernoulli_twelve]
  norm_num

/-- For every natural period `N`, the cusp function of the discriminant at `i∞` is analytic at
`0`. At `N = 0` the cusp function is locally constant. -/
theorem analyticAt_cuspFunction_discriminant {N : ℕ} :
    AnalyticAt ℂ (cuspFunction N discriminant) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact analyticAt_const.congr
      (UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos (by simp) discriminant).symm
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hNpos
        (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨N, by simp⟩)

/-- Every natural number is a period of the discriminant composed with `ofComplex`. -/
lemma periodic_natCast_discriminant_comp_ofComplex (w : ℕ) :
    Periodic (discriminant ∘ ofComplex) (w : ℝ) := by
  have hper : Periodic (discriminant ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL
  simpa using hper.nat_mul w

end TauCeti.ModularForm

namespace ModularForm

/-- The `q`-expansion of a weight-`12` level-one form plus a multiple of `Δ` is the
corresponding linear combination of power series. -/
theorem qExpansion_add_smul_discriminant (f : ModularForm 𝒮ℒ 12) (c : ℂ) :
    qExpansion 1 (f + c • CuspForm.toModularFormₗ CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      qExpansion 1 f + c • qExpansion 1 ModularForm.discriminant := by
  have hΔ : ⇑(CuspForm.toModularFormₗ CuspForm.discriminant) =
      ModularForm.discriminant := (funext (CuspForm.toModularFormₗ_apply _)).trans
        CuspForm.coe_discriminant
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hΔ]

end ModularForm

namespace TauCeti.ModularForm

/-- The `q`-expansion of the weight-`12` form `E₄³ + c Δ` is the corresponding linear
combination of power series. -/
theorem qExpansion_E₄_cube_add_smul_discriminant (c : ℂ) :
    qExpansion 1
      (ModularForm.mcast (by norm_num) (E₄.pow 3) +
        c • CuspForm.toModularFormₗ CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      qExpansion 1 E₄ ^ 3 + c • qExpansion 1 ModularForm.discriminant := by
  rw [qExpansion_add_smul_discriminant, coe_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- The rational multiplier `-2k/B_k` of the divisor sums in the Eisenstein series. -/
def eisensteinMultiplier (k : ℕ) : ℚ := -(2 * (k : ℚ) / bernoulli k)

/-- The Eisenstein multiplier in terms of the Bernoulli number. -/
theorem eisensteinMultiplier_def (k : ℕ) :
    eisensteinMultiplier k = -(2 * (k : ℚ) / bernoulli k) := (rfl)

/-- The rational series `1 - (2k/B_k) ∑_{n ≥ 1} σ_{k-1}(n) q^n`. -/
def eisensteinQExpansionRat (k : ℕ) : PowerSeries ℚ :=
  1 + PowerSeries.C (eisensteinMultiplier k) * divisorSumSeries (k - 1)

/-- The rational Eisenstein series in terms of the divisor-sum series. -/
theorem eisensteinQExpansionRat_def (k : ℕ) :
    eisensteinQExpansionRat k =
      1 + PowerSeries.C (eisensteinMultiplier k) * divisorSumSeries (k - 1) := (rfl)

/-- The rational Eisenstein series has constant coefficient one and positive coefficients
`-(2k/B_k) σ_{k-1}(n)`. -/
@[simp]
theorem coeff_eisensteinQExpansionRat (k n : ℕ) :
    (eisensteinQExpansionRat k).coeff n =
      if n = 0 then 1 else eisensteinMultiplier k * σ (k - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eisensteinQExpansionRat_def]
  · simp [eisensteinQExpansionRat_def, hn.ne']

/-- The normalized rational Eisenstein series has constant term one. -/
@[simp]
theorem constantCoeff_eisensteinQExpansionRat (k : ℕ) :
    PowerSeries.constantCoeff (eisensteinQExpansionRat k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- In even weight at least four, the rational Eisenstein series gives the analytic
`q`-expansion of the normalized Eisenstein series. -/
theorem map_eisensteinQExpansionRat_eq_qExpansion_E {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    (eisensteinQExpansionRat k).map (Rat.castHom ℂ) = qExpansion 1 (E hk) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_eisensteinQExpansionRat, E_qExpansion_coeff hk heven]
  split_ifs <;> simp [eisensteinMultiplier_def]

/-- If there are no nonzero cusp forms of weight `k` on `SL(2, ℤ)`, then a rational power series
that is the `q`-expansion of a modular form of weight `k` is its constant term times the series
`eisensteinQExpansionRat k` of the normalized Eisenstein series. In weight `0` the latter is `1`; in
weight `2` and in odd weights both sides vanish. -/
theorem eq_C_mul_eisensteinQExpansionRat {k : ℕ} [Subsingleton (CuspForm 𝒮ℒ k)]
    {a : PowerSeries ℚ} {f : ModularForm 𝒮ℒ k}
    (h : qExpansion 1 f = PowerSeries.map (algebraMap ℚ ℂ) a) :
    a = PowerSeries.C (PowerSeries.constantCoeff a) * eisensteinQExpansionRat k := by
  have hinj := PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  -- It suffices to know a form with the `q`-expansion `eisensteinQExpansionRat k`.
  have key (g : ModularForm 𝒮ℒ k)
      (hg : qExpansion 1 g = PowerSeries.map (algebraMap ℚ ℂ) (eisensteinQExpansionRat k)) :
      a = PowerSeries.C (PowerSeries.constantCoeff a) * eisensteinQExpansionRat k := by
    refine hinj ?_
    have h' := congrArg (fun g : ModularForm 𝒮ℒ k ↦ qExpansion 1 g)
      (ModularForm.eq_coeff_zero_smul f g (by simp [hg]))
    simp only [FunLike.coe_smul] at h'
    rwa [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, h, hg,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.smul_eq_C_mul, ← PowerSeries.map_C, ← map_mul] at h'
  have hzero (hf : f = 0) :
      a = PowerSeries.C (PowerSeries.constantCoeff a) * eisensteinQExpansionRat k := by
    have ha : a = 0 := hinj (by rw [← h, hf, FunLike.coe_zero, qExpansion_zero, map_zero])
    simp [ha]
  rcases Nat.even_or_odd k with he | ho
  · obtain rfl | rfl | hk : k = 0 ∨ k = 2 ∨ 3 ≤ k := by
      obtain ⟨j, rfl⟩ := he
      omega
    · refine key (1 : ModularForm 𝒮ℒ 0) ?_
      rw [show eisensteinQExpansionRat 0 = 1 by
        simp [eisensteinQExpansionRat_def, eisensteinMultiplier_def], map_one]
      exact ModularForm.qExpansion_one
    · exact hzero (rank_zero_iff_forall_zero.1 ModularForm.levelOne_weight_two_rank_zero f)
    · refine key (E hk) ?_
      rw [← map_eisensteinQExpansionRat_eq_qExpansion_E hk he,
        RingHom.ext_rat (algebraMap ℚ ℂ) (Rat.castHom ℂ)]
  · exact hzero (levelOne_odd_weight_eq_zero ho.natCast f)

/-- **The two normalizations of the Eisenstein series**: `Gₖ = -(Bₖ / 2k) Eₖ` for even `k ≠ 0`, as
rational power series. -/
theorem eisensteinGSeries_eq_C_mul_eisensteinQExpansionRat {k : ℕ} (hk : k ≠ 0) (he : Even k) :
    eisensteinGSeries ℚ k =
      PowerSeries.C (-bernoulli k / (2 * k)) * eisensteinQExpansionRat k := by
  have hb : bernoulli k ≠ 0 := by
    obtain ⟨j, rfl⟩ := he.two_dvd
    exact bernoulli_two_mul_ne_zero j
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk
  ext n
  rw [coeff_eisensteinGSeries, PowerSeries.coeff_C_mul, coeff_eisensteinQExpansionRat]
  split_ifs
  · simp
  · rw [eisensteinMultiplier_def]
    field_simp

/-- The Bernoulli-normalized series `Gₖ` of even weight `k ≥ 4` is the `q`-expansion of a level-one
modular form, namely `-(Bₖ / 2k) Eₖ`. -/
theorem qExpansion_smul_E_eq_map_eisensteinGSeries {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    qExpansion 1 ⇑(((-bernoulli k / (2 * k) : ℚ) : ℂ) • E hk) =
      PowerSeries.map (algebraMap ℚ ℂ) (eisensteinGSeries ℚ k) := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ← map_eisensteinQExpansionRat_eq_qExpansion_E hk he,
    eisensteinGSeries_eq_C_mul_eisensteinQExpansionRat (by omega) he, map_mul, PowerSeries.map_C,
    PowerSeries.smul_eq_C_mul, RingHom.ext_rat (algebraMap ℚ ℂ) (Rat.castHom ℂ), Rat.coe_castHom]

/-- The rational power series that are `q`-expansions of modular forms of weight `k` on
`SL(2, ℤ)`. -/
def rationalQExpansion (k : ℤ) : Submodule ℚ (PowerSeries ℚ) :=
  ((LinearMap.range
    (ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL k)).restrictScalars ℚ).comap
      (PowerSeries.mapAlgHom (Algebra.ofId ℚ ℂ)).toLinearMap

/-- A rational power series lies in `rationalQExpansion k` if and only if it is the `q`-expansion of
a modular form of weight `k`. -/
@[simp]
theorem mem_rationalQExpansion {k : ℤ} {a : PowerSeries ℚ} :
    a ∈ rationalQExpansion k ↔
      ∃ f : ModularForm 𝒮ℒ k, qExpansion 1 f = PowerSeries.map (algebraMap ℚ ℂ) a := by
  simp [rationalQExpansion, PowerSeries.mapAlgHom_apply]

/-- Products of rational `q`-expansions are rational `q`-expansions, and the weights add. -/
instance : SetLike.GradedMonoid rationalQExpansion where
  one_mem := mem_rationalQExpansion.2 ⟨1, by rw [map_one, ModularForm.qExpansion_one]⟩
  mul_mem i j a b ha hb := by
    obtain ⟨f, hf⟩ := mem_rationalQExpansion.1 ha
    obtain ⟨g, hg⟩ := mem_rationalQExpansion.1 hb
    refine mem_rationalQExpansion.2 ⟨f.mul g, ?_⟩
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, hf, hg, map_mul]

end TauCeti.ModularForm

namespace ModularForm

open TauCeti.ModularForm in
/-- If `f` has rational expansion `S` at period one and its cusp function is analytic at zero,
then multiplying `f` by the restriction of the level-one Eisenstein series of even weight
`k ≥ 4` gives the rational expansion `S * eisensteinQExpansionRat k`. -/
theorem qExpansion_mul_restrict_E
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {w : ℤ} (f : ModularForm Γ w) (hΓ : Γ ≤ (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (hf₀ : AnalyticAt ℂ (cuspFunction 1 f) 0)
    {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    {S : PowerSeries ℚ} (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f) :
    (S * eisensteinQExpansionRat k).map (Rat.castHom ℂ) =
      qExpansion 1 (f.mul ((E hk).restrict hΓ)) := by
  have hE := ModularFormClass.analyticAt_cuspFunction_zero (E hk) one_pos
    one_mem_strictPeriods_SL
  rw [ModularForm.coe_mul, ModularForm.coe_restrict, UpperHalfPlane.qExpansion_mul hf₀ hE,
    map_mul, hS, map_eisensteinQExpansionRat_eq_qExpansion_E hk he]

end ModularForm

namespace TauCeti.ModularForm

/-- The `q`-expansion of a normalised Eisenstein series of weight `k ≥ 3` has rational
coefficients, so it is the image of a power series over `K` under every ring homomorphism
`φ : K →+* ℂ`. For odd `k` the series vanishes. -/
theorem qExpansion_E_mem_range_map {K : Type*} [Field K] (φ : K →+* ℂ) {k : ℕ} (hk : 3 ≤ k) :
    qExpansion 1 (E hk) ∈ (PowerSeries.map φ).range := by
  rcases Nat.even_or_odd k with hk2 | hk2
  · have : CharZero K := φ.charZero
    refine RingHom.mem_range.2 ⟨(eisensteinQExpansionRat k).map (Rat.castHom K), ?_⟩
    rw [← map_eisensteinQExpansionRat_eq_qExpansion_E hk hk2, ← RingHom.comp_apply,
      ← PowerSeries.map_comp, RingHom.ext_rat (φ.comp (Rat.castHom K)) (Rat.castHom ℂ)]
  · rw [levelOne_odd_weight_eq_zero hk2.natCast (E hk), FunLike.coe_zero, qExpansion_zero]
    exact zero_mem _

/-- The `q`-expansion of the discriminant is `(E₄³ - E₆²) / 1728`, the image of Mathlib's
`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq_graded` under the `q`-expansion algebra
homomorphism `ModularForm.qExpansionAlgHom`. -/
theorem qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq :
    qExpansion 1 discriminant = (1728 : ℂ)⁻¹ • (qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2) := by
  simpa [CuspForm.coe_discriminant] using congr(ModularForm.qExpansionAlgHom 1 one_pos
    one_mem_strictPeriods_SL $discriminant_eq_E₄_cube_sub_E₆_sq_graded)

/-- The constant coefficient of the discriminant vanishes: `Δ` is a cusp form. -/
theorem discriminant_qExpansion_coeff_zero : (qExpansion 1 discriminant).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

/-- The `q²`-coefficient of the discriminant is Ramanujan's `τ(2) = -24`. -/
theorem discriminant_qExpansion_coeff_two : (qExpansion 1 discriminant).coeff 2 = -24 := by
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E₆_qExpansion_coeff_two,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  norm_num

/-- The `q³`-coefficient of the discriminant is Ramanujan's `τ(3) = 252`. -/
theorem discriminant_qExpansion_coeff_three : (qExpansion 1 discriminant).coeff 3 = 252 := by
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E₆_qExpansion_coeff_two,
    E₄_qExpansion_coeff_three, E₆_qExpansion_coeff_three,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  norm_num

/-- **The `q`-expansion of the discriminant has integer coefficients.** -/
theorem exists_discriminant_qExpansion_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 discriminant).coeff n = m := by
  -- With `E₄ = 1 + 240 A`, `E₆ = 1 - 504 B`, `A = ∑ σ₃(n) qⁿ` and `B = ∑ σ₅(n) qⁿ`, one has
  -- `(E₄³ - E₆²) / 1728 = (5 A + 7 B) / 12 + 100 A² + 8000 A³ - 147 B²`, and `C = (5 A + 7 B) / 12`
  -- is integral by the congruence `12 ∣ 5 σ₃(n) + 7 σ₅(n)`
  -- (`TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two` at `k = 3`).
  let A := TauCeti.divisorSumSeries (R := ℤ) 3
  let B := TauCeti.divisorSumSeries (R := ℤ) 5
  let C : PowerSeries ℤ := PowerSeries.mk fun n ↦ ((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ)
  have hC : 12 * C = 5 * A + 7 * B := by
    ext n
    have := Nat.mul_div_cancel'
      (twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two (k := 3) (by norm_num) n)
    simp only [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_mk,
      TauCeti.coeff_divisorSumSeries, C, A, B]
    exact_mod_cast this
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hE₄ : qExpansion 1 E₄ = 1 + 240 * φ A := by
    simp only [qExpansion_E₄_eq, map_add, map_mul, map_one, map_ofNat, φ, A]
  have hE₆ : qExpansion 1 E₆ = 1 - 504 * φ B := by
    simp only [qExpansion_E₆_eq, map_sub, map_mul, map_one, map_ofNat, φ, B]
  set P := C + 100 * A ^ 2 + 8000 * A ^ 3 - 147 * B ^ 2
  have hP : (1 + 240 * φ A) ^ 3 - (1 - 504 * φ B) ^ 2 = 1728 * φ P := by
    have : (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2 = 1728 * P := by
      linear_combination (-144) * hC
    simpa only [map_sub, map_pow, map_add, map_mul, map_one, map_ofNat] using congrArg φ this
  refine ⟨P.coeff n, ?_⟩
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, hE₄, hE₆, hP, PowerSeries.coeff_smul,
    PowerSeries.coeff_ofNat_mul, smul_eq_mul, inv_mul_cancel_left₀ (by norm_num)]
  simp [φ]

section Period

variable {N : ℕ} [NeZero N]

/-- The expansion of a normalized Eisenstein series of weight `k ≥ 3` in the parameter of any
positive natural period is the image of a power series over `K` under every ring homomorphism
`φ : K →+* ℂ`. -/
theorem qExpansion_natCast_E_mem_range_map {K : Type*} [Field K] (φ : K →+* ℂ) {k : ℕ}
    (hk : 3 ≤ k) : qExpansion N (E hk) ∈ (PowerSeries.map φ).range := by
  have hperiod : qExpansion N (E hk) =
      PowerSeries.expand N (NeZero.ne N) (qExpansion 1 (E hk)) :=
    ModularFormClass.qExpansion_natCast_eq_expand (E hk) one_mem_strictPeriods_SL
  obtain ⟨P, hP⟩ := qExpansion_E_mem_range_map φ hk
  exact ⟨PowerSeries.expand N (NeZero.ne N) P, by rw [PowerSeries.map_expand, hP, hperiod]⟩

/-- The normalized Eisenstein series has coefficients in every subfield of `ℂ`, also
when expanded in the parameter of any positive natural period. -/
theorem qExpansion_natCast_E_coeff_mem {K : Subfield ℂ} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    (qExpansion N (E hk)).coeff i ∈ K := by
  obtain ⟨P, hP⟩ := qExpansion_natCast_E_mem_range_map (N := N) K.subtype hk
  rw [← hP, PowerSeries.coeff_map]
  exact (P.coeff i).property

/-- The expansion of `Δ` at period `N` is its expansion at period `1` in the variable `qᴺ`. -/
theorem qExpansion_natCast_discriminant :
    qExpansion N discriminant =
      PowerSeries.expand N (NeZero.ne N) (qExpansion 1 discriminant) := by
  simpa only [CuspForm.coe_discriminant] using ModularFormClass.qExpansion_natCast_eq_expand
    (m := N) CuspForm.discriminant one_mem_strictPeriods_SL

omit [NeZero N] in
/-- The coefficients of `Δ` at period `N` vanish below `N`. -/
@[simp]
theorem qExpansion_natCast_discriminant_coeff_of_lt {i : ℕ} (hi : i < N) :
    (qExpansion N discriminant).coeff i = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [qExpansion_natCast_discriminant, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h hi
    simpa using discriminant_qExpansion_coeff_zero
  · rfl

/-- The coefficient of `qᴺ` in the expansion of `Δ` at period `N` is `1`. -/
@[simp]
theorem qExpansion_natCast_discriminant_coeff_self :
    (qExpansion N discriminant).coeff N = 1 := by
  simpa [qExpansion_natCast_discriminant, discriminant_qExpansion_coeff_one] using
    PowerSeries.coeff_expand_mul N (NeZero.ne N) (qExpansion 1 discriminant) 1

/-- The expansion of `Δ` at period `N` has order `N`. -/
@[simp]
theorem qExpansion_natCast_discriminant_order : (qExpansion N discriminant).order = N :=
  PowerSeries.order_eq_nat.mpr
    ⟨by simp, fun _ hi ↦ qExpansion_natCast_discriminant_coeff_of_lt hi⟩

/-- The coefficients of the normalized period-one discriminant are `τ(n + 1)`. -/
theorem coeff_divXPowOrder_qExpansion_discriminant (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 discriminant).divXPowOrder =
      (qExpansion 1 discriminant).coeff (n + 1) := by
  rw [PowerSeries.coeff_divXPowOrder, ModularForm.discriminant_qExpansion_order,
    ENat.toNat_one]

/-- The normalized period-one discriminant has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_divXPowOrder_qExpansion_discriminant :
    PowerSeries.constantCoeff (qExpansion 1 discriminant).divXPowOrder = 1 := by
  rw [PowerSeries.constantCoeff_divXPowOrder, ModularForm.discriminant_qExpansion_order]
  simpa using ModularForm.discriminant_qExpansion_coeff_one

omit [NeZero N] in
/-- At every natural period `N`, every natural power of the discriminant is meromorphic at the
cusp. At period zero the cusp function is locally constant. -/
theorem meromorphicAt_cuspFunction_discriminant_pow (m : ℕ) :
    MeromorphicAt (cuspFunction N (discriminant ^ m)) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_pow
    (analyticAt_cuspFunction_discriminant (N := N)).meromorphicAt m

omit [NeZero N] in
/-- At natural period `N`, the Laurent expansion of `Δ ^ m` has order `m N`. At positive period
this is the order in the parameter `exp (2 π i τ / N)`; at period zero the expansion is a nonzero
constant. -/
@[simp]
theorem orderTop_laurentQExpansion_discriminant_pow (m : ℕ) :
    (UpperHalfPlane.laurentQExpansion N (discriminant ^ m)).orderTop = (m * N : WithTop ℤ) := by
  have hΔ := analyticAt_cuspFunction_discriminant (N := N)
  have horder : (UpperHalfPlane.laurentQExpansion N discriminant).orderTop = (N : ℤ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · rw [Nat.cast_zero, UpperHalfPlane.laurentQExpansion_of_nonpos le_rfl]
      simp [discriminant_ne_zero]
    · have : NeZero N := ⟨hN⟩
      rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ, PowerSeries.orderTop_coe,
        qExpansion_natCast_discriminant_order, ENat.map_natCast]
  rw [UpperHalfPlane.laurentQExpansion_pow hΔ.meromorphicAt, HahnSeries.orderTop_pow, horder,
    ← WithTop.coe_nsmul, nsmul_eq_mul]
  simp

/-- At positive natural period `N`, the discriminant's Laurent leading coefficient is one. -/
@[simp] theorem leadingCoeff_laurentQExpansion_discriminant :
    (UpperHalfPlane.laurentQExpansion (N : ℝ) discriminant).leadingCoeff = 1 := by
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
    (analyticAt_cuspFunction_discriminant (N := N)), HahnSeries.leadingCoeff_eq,
    PowerSeries.order_coe, qExpansion_natCast_discriminant_order]
  simp

omit [NeZero N] in
/-- **Multiplication by `Δᵐ` in an exponential gauge.** Suppose the gauge of `f` with exponent `r`
at period `N` is meromorphic at `i∞`. Then the gauge of `Δᵐ f` with the same exponent has order
`m N` more. -/
theorem orderTop_laurentQExpansion_exponentGauge_discriminant_pow_mul (m : ℕ) {r : ℂ}
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction N (UpperHalfPlane.exponentGauge N r f)) 0) :
    (UpperHalfPlane.laurentQExpansion N
        (UpperHalfPlane.exponentGauge N r (discriminant ^ m * f))).orderTop =
      (m * N : WithTop ℤ) +
        (UpperHalfPlane.laurentQExpansion N (UpperHalfPlane.exponentGauge N r f)).orderTop := by
  rw [UpperHalfPlane.orderTop_laurentQExpansion_exponentGauge_mul_left
    (meromorphicAt_cuspFunction_discriminant_pow m) hf,
    orderTop_laurentQExpansion_discriminant_pow]

omit [NeZero N] in
/-- In the gauge with exponent `r` at natural period `N`, `Δᵐ f` is holomorphic at `i∞` exactly when
the gauge of `f` has order at least `-(m N)`. -/
theorem analyticAt_cuspFunction_exponentGauge_discriminant_pow_mul_iff (m : ℕ) {r : ℂ}
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction N (UpperHalfPlane.exponentGauge N r f)) 0) :
    AnalyticAt ℂ (cuspFunction N (UpperHalfPlane.exponentGauge N r (discriminant ^ m * f))) 0 ↔
      ((-(m * N : ℤ) : ℤ) : WithTop ℤ) ≤
        (UpperHalfPlane.laurentQExpansion N (UpperHalfPlane.exponentGauge N r f)).orderTop := by
  have hm : MeromorphicAt
      (cuspFunction N (UpperHalfPlane.exponentGauge N r (discriminant ^ m * f))) 0 := by
    rw [UpperHalfPlane.exponentGauge_mul_left]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (meromorphicAt_cuspFunction_discriminant_pow m) hf
  rw [UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg hm,
    orderTop_laurentQExpansion_exponentGauge_discriminant_pow_mul m hf]
  induction (UpperHalfPlane.laurentQExpansion N (UpperHalfPlane.exponentGauge N r f)).orderTop
    using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_mul, ← WithTop.coe_add,
      WithTop.coe_nonneg, WithTop.coe_le_coe]
    omega

/-- **Clearing the principal part by a power of `Δ`.** If the gauge of `f` with exponent `r` at
period `N` is meromorphic at `i∞`, then for some `m` the gauge of `Δᵐ f` with the same exponent is
holomorphic there. -/
theorem exists_analyticAt_cuspFunction_exponentGauge_discriminant_pow_mul {r : ℂ}
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction N (UpperHalfPlane.exponentGauge N r f)) 0) :
    ∃ m : ℕ, AnalyticAt ℂ
      (cuspFunction N (UpperHalfPlane.exponentGauge N r (discriminant ^ m * f))) 0 := by
  simp_rw [analyticAt_cuspFunction_exponentGauge_discriminant_pow_mul_iff _ hf]
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction N
    (UpperHalfPlane.exponentGauge N r f)
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hf] at hk
  refine ⟨k, le_trans (WithTop.coe_le_coe.mpr ?_) hk⟩
  have hN : (1 : ℤ) ≤ N := by exact_mod_cast NeZero.one_le
  nlinarith

/-- The coefficients of `Δ` at period `N` lie in every subring of `ℂ`. -/
theorem qExpansion_natCast_discriminant_coeff_mem {R : Subring ℂ} (i : ℕ) :
    (qExpansion N discriminant).coeff i ∈ R := by
  rw [qExpansion_natCast_discriminant, PowerSeries.coeff_expand]
  split_ifs
  · obtain ⟨m, hm⟩ := exists_discriminant_qExpansion_coeff_eq_intCast (i / N)
    rw [hm]
    exact intCast_mem R m
  · exact R.zero_mem

/-- **The Laurent expansion of `Δ ^ m` has integer coefficients** at every positive integer period
`N` and for every integer `m`, negative ones included: the expansion of `Δ` is `qᴺ + ⋯` with integer
coefficients, a unit of `ℤ⸨q⸩`. -/
theorem laurentQExpansion_discriminant_zpow_mem_range (m : ℤ) :
    UpperHalfPlane.laurentQExpansion N (fun τ ↦ ModularForm.discriminant τ ^ m) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).range := by
  have hΔ := analyticAt_cuspFunction_discriminant (N := N)
  obtain ⟨p, hp⟩ : qExpansion N ModularForm.discriminant ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    (PowerSeries.mem_map_range _).mpr fun n ↦ by
      simpa using qExpansion_natCast_discriminant_coeff_mem (R := (Int.castRingHom ℂ).range) n
  have hcoeff (n : ℕ) :
      ((p.coeff n : ℤ) : ℂ) = (qExpansion N ModularForm.discriminant).coeff n := by
    rw [← hp, PowerSeries.coeff_map, eq_intCast]
  have hself : p.coeff N = 1 := by
    exact_mod_cast (hcoeff N).trans qExpansion_natCast_discriminant_coeff_self
  have horder : p.order = N := by
    rw [← PowerSeries.order_map_of_injective (φ := Int.castRingHom ℂ) Int.cast_injective, hp,
      qExpansion_natCast_discriminant_order]
  have hunit : IsUnit (p : LaurentSeries ℤ) := HahnSeries.isUnit_iff.mpr <| by
    rw [HahnSeries.leadingCoeff_eq, PowerSeries.order_coe, horder]
    simp [hself]
  obtain ⟨u, hu⟩ := hunit
  have hmap : HahnSeries.mapRingHom (Int.castRingHom ℂ) (u : LaurentSeries ℤ) =
      UpperHalfPlane.laurentQExpansion N ModularForm.discriminant := by
    rw [hu, UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]
    exact HahnSeries.mapRingHom_ofPowerSeries_eq_ofPowerSeries_iff.mpr hcoeff
  refine ⟨↑(u ^ m), ?_⟩
  have hpow := UpperHalfPlane.laurentQExpansion_zpow hΔ.meromorphicAt m
  rw [← hmap] at hpow
  refine Eq.trans ?_ hpow.symm
  exact ((Units.coe_map _ _).symm.trans (by rw [map_zpow])).trans (Units.val_zpow_eq_zpow_val _ m)

/-- The Laurent expansion of `Δ ^ m` at every positive integer period `N` has coefficients in every
subring of `ℂ`: they are integers. -/
theorem laurentQExpansion_discriminant_zpow_mem_coeffSubring (m : ℤ) (R : Subring ℂ) :
    UpperHalfPlane.laurentQExpansion N (fun τ ↦ ModularForm.discriminant τ ^ m) ∈
      LaurentSeries.coeffSubring R := by
  obtain ⟨w, hw⟩ := laurentQExpansion_discriminant_zpow_mem_range (N := N) m
  simp [← hw]

/-- The Laurent expansion of `Δ ^ m` at `∞`, at every positive integer period `N`, is fixed by every
ring endomorphism of `ℂ`: its coefficients are integers. -/
theorem mapRingHom_laurentQExpansion_discriminant_zpow (φ : ℂ →+* ℂ) (m : ℤ) :
    HahnSeries.mapRingHom φ (UpperHalfPlane.laurentQExpansion N
        fun τ ↦ ModularForm.discriminant τ ^ m) =
      UpperHalfPlane.laurentQExpansion N fun τ ↦ ModularForm.discriminant τ ^ m := by
  obtain ⟨w, hw⟩ := laurentQExpansion_discriminant_zpow_mem_range (N := N) m
  ext n
  simp [← hw]

end Period

/-- If the `q`-expansion of `Δ` times a power series `Q` is the image of a power series over a
ring `R` under `φ : R →+* ℂ`, then so is `Q`: the `q`-expansion of `Δ` has integer coefficients and
is `q` times a power series with constant term `1`. -/
theorem mem_range_map_of_qExpansion_discriminant_mul_mem {R : Type*} [Ring R] (φ : R →+* ℂ)
    {Q : PowerSeries ℂ} (hQ : qExpansion 1 discriminant * Q ∈ (PowerSeries.map φ).range) :
    Q ∈ (PowerSeries.map φ).range := by
  rw [PowerSeries.mem_map_range] at hQ ⊢
  refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 1) (D := qExpansion 1 discriminant)
    (fun i hi ↦ by rw [Nat.lt_one_iff.1 hi, discriminant_qExpansion_coeff_zero])
    discriminant_qExpansion_coeff_one (fun i ↦ ?_) (by simpa only [mul_comm] using hQ)
  simpa using
    qExpansion_natCast_discriminant_coeff_mem (N := 1) (R := φ.range) i

/-- The `q`-expansion of a level-one cusp form `g` is the `q`-expansion of `Δ` times that of
`g / Δ`. This is Mathlib's `ModularForm.qExpansion_eq_qExpansion_discriminant_mul` for a form given
as a cusp form. -/
@[simp]
theorem _root_.CuspForm.qExpansion_discriminant_mul_qExpansion_discriminantEquiv {k : ℤ}
    (g : CuspForm 𝒮ℒ k) :
    qExpansion 1 discriminant * qExpansion 1 (CuspForm.discriminantEquiv g) = qExpansion 1 g := by
  rw [← CuspForm.coe_discriminant, ← ModularForm.qExpansion_mul_coe one_pos
    one_mem_strictPeriods_SL, CuspForm.coe_discriminant, discriminant_mul_discriminantEquiv]

/-- Dividing a level-one cusp form by `Δ` preserves the property that its `q`-expansion is
the image of a power series over a ring `R` under `φ : R →+* ℂ`. -/
theorem qExpansion_discriminantEquiv_mem_range {R : Type*} [Ring R] (φ : R →+* ℂ) {k : ℤ}
    {g : CuspForm 𝒮ℒ k} (hg : qExpansion 1 g ∈ (PowerSeries.map φ).range) :
    qExpansion 1 (CuspForm.discriminantEquiv g) ∈ (PowerSeries.map φ).range :=
  mem_range_map_of_qExpansion_discriminant_mul_mem φ
    (g.qExpansion_discriminant_mul_qExpansion_discriminantEquiv ▸ hg)

/-- The discriminant is asymptotic to `q` at `i∞`: `Δ / q → 1`. -/
theorem tendsto_discriminant_div_qParam_atImInfty :
    Tendsto (fun τ ↦ discriminant τ / Function.Periodic.qParam 1 τ) atImInfty (𝓝 1) := by
  simpa [discriminant_qExpansion_coeff_one] using
    TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos
      (by simpa only [Nat.cast_one] using periodic_natCast_discriminant_comp_ofComplex 1)
      (by simpa only [Nat.cast_one] using
        (analyticAt_cuspFunction_discriminant (N := 1)).differentiableAt)
      discriminant_qExpansion_coeff_zero

/-- The level-one `q`-expansions of `E₄` and `E₆` satisfy no nonzero polynomial relation over
`ℂ` in `ℂ⟦q⟧`. -/
theorem algebraicIndependent_qExpansion_E₄_E₆ :
    AlgebraicIndependent ℂ ![qExpansion 1 E₄, qExpansion 1 E₆] := by
  convert _root_.ModularForm.algebraicIndependent_E₄_E₆.map'
    (_root_.ModularForm.qExpansionAlgHom_injective one_pos one_mem_strictPeriods_SL) using 1
  ext i
  fin_cases i <;> simp

end TauCeti.ModularForm
