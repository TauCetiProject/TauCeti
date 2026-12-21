/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
public import TauCeti.Analysis.PDE.Regularity.Harnack.Inhomogeneous
public import TauCeti.Analysis.PDE.Regularity.LowerOrder.SignChangingMass
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Supersolution.LowerOrder

/-!
# De Giorgi–Nash–Moser with lower-order terms under inverse-coercive ellipticity

Let `a` be a measurable coefficient field on an open set `Ω ⊆ ℝⁿ` which is uniformly elliptic in
the almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`λ, Λ`, not necessarily symmetric, and consider the full divergence-form operator

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`

with a measurable drift `‖b‖ ≤ β` and a measurable mass coefficient `|c| ≤ γ` on `Ω`. This file
proves the interior regularity theorems for weak solutions, subsolutions and supersolutions of
this operator under the inverse-coercive predicate, with constants depending only on an upper
bound `ratio` for the ellipticity ratio `Λ / λ`, on a bound `σ` for the dimensionless sizes `βR/λ`
and `γR²/λ` of the lower-order terms where they enter through a smallness condition, on the
exponents and the dimension, and on the normalization of the Haar measure. All of them are in the
`TauCeti.PDE.IsUniformlyEllipticAE` namespace.

* **Local boundedness (De Giorgi).** Above every level `k ≥ 0` when `c ≥ 0`,
  `u ≤ k + D (1 + (βR/λ)²)ⁿ R^(-n/2) ‖(u - k)⁺‖_{L²(B(x₀, R))}` on `B(x₀, R/2)` for a weak
  subsolution (`exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder`) and
  the two-sided bound for a weak solution; for `c` of either sign, the same at the level `0` with
  the additional term `γR²/λ` in the constant
  (`exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder`). On balls with
  `βR ≤ σλ` and `γR² ≤ σλ`, a weak subsolution with `c` of either sign satisfies
  `u ≤ D R^(-n/p) ‖u⁺‖_{Lᵖ(B(x₀, R))}` on `B(x₀, R/2)` for every `0 < p ≤ 2`
  (`exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder`).
* **Moser's lower bound.** On the same balls, a weak supersolution with `u ≥ m > 0` and `c` of
  either sign satisfies `u⁻¹ ≤ D R^(-n/p) ‖u⁻¹‖_{Lᵖ(B(x₀, R))}` on `B(x₀, R/2)` for every
  `p > 0`, with `D` independent of `m`
  (`exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder`).
* **Oscillation decay (De Giorgi).** For `c = 0` and `βR ≤ σλ`, a weak solution with values in
  `[m, M]` on `B(x₀, R)` takes values on `B(x₀, r)`, `0 < r ≤ R`, in an interval of length
  `C (r/R)^α (M - m)` (`exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift`), and with no bound
  on `u`, for `0 < r ≤ R/2`, in one of length `C (r/R)^α R^(-n/2) ‖u‖_{L²(B(x₀, R))}`
  (Gilbarg–Trudinger, Theorem 8.22;
  `exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift`).
* **De Giorgi's theorem.** For `c ≥ 0` and `βR ≤ σλ`, a weak solution has a precise representative
  which is `α`-Hölder on every set `K` whose closed `R`-thickening lies in `Ω`, with constant
  `C R^(-α) (1 + γR²/λ) R^(-n/2) ‖u‖_{L²(Ω)}`
  (`TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder`),
  and with a right-hand side `f + ∂ᵢFⁱ`, `f ∈ Lʳ`, `r ≥ 1`, `r > n/2`, `F ∈ L^q`, `q > 2`, `q > n`,
  the data enter through `‖f‖_{Lʳ} / λ` and `‖F‖_{L^q} / λ` with their Morrey gains
  (Gilbarg–Trudinger, Theorem 8.24), for every exponent `α < α₀` at most both gains, where `α₀`
  depends neither on `σ` nor on `r` and `q`.
* **De Giorgi's estimates for a mass coefficient of either sign.** On balls with `βR ≤ σλ` and
  `γR² ≤ σλ`, with no sign condition on `c` and a right-hand side `f + ∂ᵢFⁱ` as above but with
  `r > 1`, a weak solution satisfies
  `|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2-n/r) ‖f‖_{Lʳ} + R^(1-n/q) ‖F‖_{L^q}) / λ)` on
  `B(x₀, R/2)`, and its precise representative is `α`-Hölder on every set `K` whose closed
  `R`-thickening lies in `Ω`, with constant
  `C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2-n/r) ‖f‖_{Lʳ} + R^(1-n/q) ‖F‖_{L^q}) / λ)`
  (Gilbarg–Trudinger, Theorems 8.17 and 8.24; in the same namespace, the theorems with the suffix
  `_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`, and for `f = 0`, `F = 0`,
  `exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le`). On every compact subset
  of `Ω` the precise representative of a weak solution of the homogeneous equation is `α`-Hölder
  with `α` depending only on `ratio`, the dimension and the Haar normalization, not on `β` or `γ`
  (`exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder`); in particular it is
  continuous on `Ω`
  (`TauCeti.PDE.IsUniformlyEllipticAE.continuousOn_preciseRepresentative_lowerOrder`).
* **Moser's iteration for small powers.** A weak supersolution with `u ≥ ε > 0` and `c` of either
  sign satisfies, on every ball `B(x₀, R) ⊆ Ω`,
  `(⨍_{B(x₀, R/2)} u^s)^{1/s} ≤ D (1 + √((βR/λ)² + γR²/λ))^e (⨍_{B(x₀, R)} u^p)^{1/p}` for
  `0 < p ≤ 2` and `(n - 2) s < n`, with `D` and `e` independent of `ε`
  (`exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder`).
* **Moser's weak Harnack and Harnack inequalities.** On balls with `βr ≤ σλ` and `γr² ≤ σλ`, a
  nonnegative weak supersolution satisfies `(⨍_{B(x₀, r)} u^s)^{1/s} ≤ C u(x)` for
  `(n - 2) s < n`, and a nonnegative weak solution satisfies `u(y) ≤ C u(x)` for almost every
  `x, y ∈ B(x₀, r)`, with no sign condition on `c` (Gilbarg–Trudinger, Theorems 8.18 and 8.20).
  With a right-hand side `f + ∂ᵢFⁱ`, `f ∈ Lᵖ`, `p ≥ 1`, `p > n/2`, `F ∈ L^q`, `q > 2`, `q > n`,
  and `c ≥ 0`, the same holds with `u(x)` replaced by
  `u(x) + (r^(2 - n/p) ‖f‖_{Lᵖ} + r^(1 - n/q) ‖F‖_{L^q}) / λ`
  (in the same namespace, the theorems with the suffix `_add_lowerOrder_of_memLp_add_divergence`).
* **The strong maximum principle.** On a connected `Ω`, a weak subsolution with `u ≤ M` and
  `c M ≥ 0` which attains the essential supremum `M` near a point, or on a compact subset, is
  constant (`TauCeti.PDE.IsUniformlyEllipticAE.ae_value_eq_of_frequently_sub_lt_lowerOrder`),
  and dually for weak supersolutions (Gilbarg–Trudinger, Theorem 8.19). Taking `b = 0` and
  `c = 0` gives the strong maximum principle for `-∂ᵢ(aⁱʲ ∂ⱼu)`.

## The argument

Every statement reduces to its counterpart for the pointwise operator-bound predicate
`TauCeti.PDE.UniformlyEllipticOn` with constants `(1, ratio)`. Dividing all three coefficients by
`λ` multiplies the energy form by `λ⁻¹`, so the weak solutions, subsolutions and supersolutions
of the operators with coefficients `(a, b, c)` and `(λ⁻¹ a, λ⁻¹ b, λ⁻¹ c)` coincide, and changing
`λ⁻¹ a` on a null set gives a field satisfying the operator bound everywhere
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq`). The lower-order
coefficients `λ⁻¹ b` and `λ⁻¹ c` are bounded by `β / λ` and `γ / λ`, and the right-hand sides
become `λ⁻¹ f` and `λ⁻¹ F`, so the dimensionless quantities `βR/λ`, `γR²/λ`, `‖f‖/λ` and `‖F‖/λ`
in the operator-bound estimates at `λ = 1` are exactly those of the original equation.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17–8.20, 8.22 and 8.24.
-/

public section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-! ### The normalized lower-order coefficients -/

/-- Dividing a coefficient bounded by `β` on `s` by `λ > 0` gives one bounded by `β / λ`. -/
private theorem norm_inv_smul_apply_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam beta : ℝ} (hlam : 0 < lam) {s : Set X} {b : X → E} (hb : ∀ x ∈ s, ‖b x‖ ≤ beta) :
    ∀ x ∈ s, ‖(lam⁻¹ • b) x‖ ≤ beta / lam := fun x hx =>
  (norm_inv_smul_le_iff hlam).2 (by rw [mul_div_cancel₀ beta hlam.ne']; exact hb x hx)

/-- Dividing a nonnegative mass coefficient by `λ ≥ 0` keeps it nonnegative. -/
private theorem inv_smul_apply_nonneg {X : Type*} {lam : ℝ} (hlam : 0 ≤ lam) {s : Set X}
    {c : X → ℝ} (hc : ∀ x ∈ s, 0 ≤ c x) :
    ∀ x ∈ s, 0 ≤ (lam⁻¹ • c) x := fun x hx =>
  smul_nonneg (inv_nonneg.2 hlam) (hc x hx)

/-- Dividing a mass coefficient by `λ ≥ 0` keeps the sign condition `c M ≥ 0` of the strong
maximum principle. -/
private theorem ae_inv_smul_apply_mul_nonneg {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam M : ℝ} (hlam : 0 ≤ lam) {c : X → ℝ} (hcM : ∀ᵐ x ∂ν, 0 ≤ c x * M) :
    ∀ᵐ x ∂ν, 0 ≤ (lam⁻¹ • c) x * M := by
  filter_upwards [hcM] with x hx
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonneg (inv_nonneg.2 hlam) hx

/-- Dividing a mass coefficient by `λ ≥ 0` keeps the sign condition `c m ≤ 0` of the strong
minimum principle. -/
private theorem ae_inv_smul_apply_mul_nonpos {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam m : ℝ} (hlam : 0 ≤ lam) {c : X → ℝ} (hcm : ∀ᵐ x ∂ν, c x * m ≤ 0) :
    ∀ᵐ x ∂ν, (lam⁻¹ • c) x * m ≤ 0 := by
  filter_upwards [hcm] with x hx
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hlam) hx

/-- A smallness condition `β R ≤ σ λ` is the condition `(β / λ) R ≤ σ · 1` at `λ = 1`. -/
private theorem div_mul_le_mul_one {lam beta R σ : ℝ} (hlam : 0 < lam)
    (h : beta * R ≤ σ * lam) : beta / lam * R ≤ σ * 1 := by
  rwa [mul_one, div_mul_eq_mul_div, div_le_iff₀ hlam]

/-- The dimensionless size of a lower-order coefficient at `λ = 1`, after dividing it by `λ`. -/
private theorem div_mul_div_one (beta lam R : ℝ) : beta / lam * R / 1 = beta * R / lam := by
  rw [div_one, div_mul_eq_mul_div]

namespace IsUniformlyEllipticAE

/-! ### Local boundedness -/

/-- **Local boundedness of weak subsolutions with lower-order terms under inverse-coercive
ellipticity (De Giorgi).** Fix a bound `ratio` for the ellipticity ratio. In every dimension
`n ≥ 1` there is `D > 0`, depending only on `ratio`, the dimension and the normalization of the
additive Haar measure `mu`, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not
necessarily symmetric, and let `b` and `c` be measurable with `‖b‖ ≤ β`, `‖c‖ ≤ γ` and `c ≥ 0` on
`Ω`. Let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`, that is
`a(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`. Then for every level `k ≥ 0` and every ball
`B(x₀, R) ⊆ Ω`,

`u ≤ k + D (1 + (βR/λ)²)ⁿ R^(-n/2) (∫_{B(x₀, R)} ((u - k)⁺)²)^(1/2)` almost everywhere on
`B(x₀, R/2)`.

The bound `γ` does not enter the constant. -/
theorem exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      0 ≤ k → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * (1 + (beta * R / lam) ^ 2) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u k x₀ R} h hratio ha hb hc hbb hcb hc0 hu
    hk hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hk hball
  simpa only [div_mul_div_one] using key

/-- **Local boundedness of weak solutions with lower-order terms under inverse-coercive
ellipticity (De Giorgi).** Fix a bound `ratio` for the ellipticity ratio. In every dimension
`n ≥ 1` there is `D > 0`, depending only on `ratio`, the dimension and the normalization of the
additive Haar measure `mu`, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not
necessarily symmetric, and let `b` and `c` be measurable with `‖b‖ ≤ β`, `‖c‖ ≤ γ` and `c ≥ 0` on
`Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. Then for every ball
`B(x₀, R) ⊆ Ω`,

`|u| ≤ D (1 + (βR/λ)²)ⁿ R^(-n/2) ‖u‖_{L²(B(x₀, R))}` almost everywhere on `B(x₀, R/2)`. -/
theorem exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder_of_nonneg
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * (1 + (beta * R / lam) ^ 2) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder_of_nonneg
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hc0 hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hball
  simpa only [div_mul_div_one] using key

/-- **Local boundedness of weak subsolutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).** Fix a bound `ratio` for the ellipticity ratio. In
every dimension `n ≥ 1` there is `D > 0`, depending only on `ratio`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, and let `b` and `c` be measurable with `‖b‖ ≤ β` and
`|c| ≤ γ` on `Ω`, with no condition on the sign of `c`. Let `u ∈ H¹(Ω)` be a weak subsolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`. Then for every ball `B(x₀, R) ⊆ Ω`,

`u ≤ D (1 + (βR/λ)² + γR²/λ)ⁿ R^(-n/2) (∫_{B(x₀, R)} (u⁺)²)^(1/2)` almost everywhere on
`B(x₀, R/2)`. -/
theorem exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ D * (1 + (beta * R / lam) ^ 2 + gamma * R ^ 2 / lam) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, max (W1p.value u x) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
  simpa only [div_mul_div_one] using key

/-- **Local boundedness of weak solutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).** Fix a bound `ratio` for the ellipticity ratio. In
every dimension `n ≥ 1` there is `D > 0`, depending only on `ratio`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, and let `b` and `c` be measurable with `‖b‖ ≤ β` and
`|c| ≤ γ` on `Ω`, with no condition on the sign of `c`. Let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. Then for every ball `B(x₀, R) ⊆ Ω`,

`|u| ≤ D (1 + (βR/λ)² + γR²/λ)ⁿ R^(-n/2) ‖u‖_{L²(B(x₀, R))}` almost everywhere on
`B(x₀, R/2)`. -/
theorem exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * (1 + (beta * R / lam) ^ 2 + gamma * R ^ 2 / lam) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
  simpa only [div_mul_div_one] using key

/-- **Local boundedness in `Lᵖ` of weak subsolutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).** Fix a bound `ratio` for the ellipticity ratio, a bound
`σ` for `βR/λ` and `γR²/λ`, and an exponent `0 < p ≤ 2`. In every dimension `n ≥ 1` there is
`D > 0`, depending only on `ratio`, `σ`, `p`, the dimension and the normalization of the additive
Haar measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on
`Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily
symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, with no condition on
the sign of `c`, and let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`.
Then on every ball `B(x₀, R) ⊆ Ω` with `βR ≤ σλ` and `γR² ≤ σλ`,

`u ≤ D R^(-n/p) (∫_{B(x₀, R)} (u⁺)ᵖ)^(1/p)` almost everywhere on `B(x₀, R/2)`. -/
theorem exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder [Nonempty ι] (ratio σ : ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, max (W1p.value u x) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := PDE.exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder
    (mu := mu) (lam := 1) (Lam := ratio) σ hp hp2
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  exact hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- **Moser's lower bound from negative powers, with lower-order terms, under inverse-coercive
ellipticity.** Fix a bound `ratio` for the ellipticity ratio, a bound `σ ≥ 0` for `βR/λ` and
`γR²/λ`, and an exponent `p > 0`. In every dimension `n ≥ 1` there is `D > 0`, depending only on
`ratio`, `σ`, `p`, the dimension and the normalization of the additive Haar measure `mu`, such that
the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive
sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be
measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0` with `u ≥ m` almost everywhere for some `m > 0`. Then on every
ball `B(x₀, R) ⊆ Ω` with `βR ≤ σλ` and `γR² ≤ σλ`,

`u⁻¹ ≤ D R^(-n/p) (∫_{B(x₀, R)} u⁻ᵖ)^(1/p)` almost everywhere on `B(x₀, R/2)`.

The constant does not depend on `m`, and no sign condition on `c` is needed. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder [Nonempty ι]
    (ratio : ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 ≤ σ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      0 < m → (∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        (W1p.value u x)⁻¹ ≤ D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := PDE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder
    (mu := mu) (lam := 1) (Lam := ratio) hp hσ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u m x₀ R} h hratio ha hb hc hbb hcb hu hm hum
    hR hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  exact hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hm hum hR hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-! ### Oscillation decay -/

/-- **Power-law oscillation decay with a drift under inverse-coercive ellipticity (De Giorgi).**
Fix a bound `ratio` for the ellipticity ratio and a bound `σ` for `βR/λ`. In every dimension
`n ≥ 1` there are `α ∈ (0, 1]` and `C > 0`, depending only on `ratio`, `σ`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, let `b` be measurable with `‖b‖ ≤ β` on `Ω`, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = 0`. If `B(x₀, R) ⊆ Ω`, `βR ≤ σλ` and
`u ∈ [m, M]` almost everywhere on `B(x₀, R)`, then for every radius `0 < r ≤ R`, almost
everywhere on `B(x₀, r)` the function `u` takes values in an interval of length
`C (r / R)^α (M - m)`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift [Nonempty ι] (ratio σ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R r m M : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      (∀ᵐ x ∂mu.restrict (ball x₀ R), W1p.value u x ∈ Icc m M) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (M - m)) := by
  obtain ⟨α, C, hα, hα1, hC, hpow⟩ :=
    PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift (mu := mu) (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b beta u x₀ R r m M} h hratio ha hb hbb hu hr
    hrR hball hσ hmM => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero] at hu'
  exact hpow h' ha' (hb.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hbb) hu' hr hrR hball
    (div_mul_le_mul_one h.pos hσ) hmM

/-- **De Giorgi's interior oscillation estimate with a drift under inverse-coercive
ellipticity.** Fix a bound `ratio` for the ellipticity ratio and a bound `σ` for `βR/λ`. In every
dimension `n ≥ 1` there are `α ∈ (0, 1]` and `C > 0`, depending only on `ratio`, `σ`, the
dimension and the normalization of the additive Haar measure `mu`, such that the following holds.
Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants
`λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` be measurable with `‖b‖ ≤ β` on `Ω`,
and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = 0`. If `B(x₀, R) ⊆ Ω`,
`βR ≤ σλ` and `0 < r ≤ R/2`, then almost everywhere on `B(x₀, r)` the function `u` takes values
in an interval of length

`C (r / R)^α R^(-n/2) ‖u‖_{L²(B(x₀, R))}`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift [Nonempty ι]
    (ratio σ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu))) := by
  obtain ⟨α, C, hα, hα1, hC, hosc⟩ :=
    PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift (mu := mu)
      (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b beta u x₀ R r} h hratio ha hb hbb hu hr hrR
    hball hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero] at hu'
  exact hosc h' ha' (hb.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hbb) hu' hr hrR hball
    (div_mul_le_mul_one h.pos hσ)

/-! ### Hölder continuity -/

/-- **De Giorgi's theorem with lower-order terms under inverse-coercive ellipticity**
(Gilbarg–Trudinger, Theorem 8.24). Fix a bound `ratio` for the ellipticity ratio and a bound `σ`
for `βR/λ`. There are `α ∈ (0, 1]` and `C > 0`, depending only on `ratio`, `σ`, the dimension and
the normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and
`0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. If
the closed `R`-thickening of a set `K` lies in `Ω` and `βR ≤ σλ`, then the precise representative
of `u` is Hölder continuous on `K` with exponent `α` and constant

`C R^(-α) (1 + γR²/λ) R^(-n/2) ‖u‖_{L²(Ω)}`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder
    (ratio σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder (mu := mu) (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b c beta gamma u K R} h hratio ha hb hc hbb hcb
    hc0 hu hR hRK hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hR hRK (div_mul_le_mul_one h.pos hσ)
  simpa only [div_mul_div_one] using key

/-- **Continuity of weak solutions with lower-order terms under inverse-coercive ellipticity.**
Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense, let `b` and
`c` be measurable and bounded on `Ω`, `c` of either sign, and let `u ∈ H¹(Ω)` be a weak solution
of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. Then the precise representative of `u`, which agrees with
`u` almost everywhere on `Ω`, is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_lowerOrder {lam Lam : ℝ}
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    {u : W1p mu Omega 2}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact PDE.continuousOn_preciseRepresentative_lowerOrder h' ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hu'

/-! ### A right-hand side `f + ∂ᵢFⁱ` -/

/-- **Local boundedness with lower-order terms and a right-hand side under inverse-coercive
ellipticity** (Gilbarg–Trudinger, Theorem 8.17). Let `n ≥ 1` be the dimension, let `r ≥ 1` with
`r > n/2`, let `q > 2` with `q > n`, and fix a bound `ratio` for the ellipticity ratio and a bound
`σ` for `βR/λ`. There is `D > 0`, depending only on `ratio`, `σ`, `n`, `r`, `q` and the
normalization of `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic
on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily
symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with
`f ∈ Lʳ(B(x₀, R))` and `F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω` and `βR ≤ σλ`, then almost
everywhere on `B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

The constant does not depend on the bound `γ`. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hR hball hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hball
    (div_mul_le_mul_one h.pos hσ)).mono fun x hx => hx.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- **De Giorgi's theorem with lower-order terms and a right-hand side under inverse-coercive
ellipticity** (Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension and fix a bound
`ratio` for the ellipticity ratio. There is an exponent `α₀ ∈ (0, 1]`, depending only on `ratio`,
`n` and the normalization of the additive Haar measure `mu`, with the following property. Let
`r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, fix a bound `σ` for `βR/λ`, and let `0 < α < α₀`
with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b`
and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`,
and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. If the closed
`R`-thickening of a set `K` lies in `Ω` and `βR ≤ σλ`, then the precise representative of `u` is
Hölder continuous on `K` with exponent `α` and constant

`C R^(-α) (1 + γR²/λ) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} +`
`  R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn σ hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u K R} h hratio ha hb hc hbb
    hcb hc0 hf hF hu hR hRK hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hRK
    (div_mul_le_mul_one h.pos hσ)
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-! ### A right-hand side and a mass coefficient of either sign -/

/-- **Local boundedness with a right-hand side and a mass coefficient of either sign under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.17). Let `n ≥ 1` be the dimension,
let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and fix a bound `ratio` for the ellipticity
ratio and a bound `σ` for `βR/λ` and `γR²/λ`. There is `D > 0`, depending only on `ratio`, `σ`,
`n`, `r`, `q` and the normalization of `mu`, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and
`|c| ≤ γ` on `Ω`, `c` of either sign, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with `f ∈ Lʳ(B(x₀, R))` and `F ∈ L^q(B(x₀, R); ℝⁿ)`. If
`B(x₀, R) ⊆ Ω`, `βR ≤ σλ` and `γR² ≤ σλ`, then almost everywhere on `B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

For `c ≥ 0` the condition on `γ` is not needed and `D` does not depend on it: see
`exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence` in this namespace. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hf
    hF hu hR hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hu' hR hball (div_mul_le_mul_one h.pos hβ)
    (div_mul_le_mul_one h.pos hγ)).mono fun x hx => hx.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- **De Giorgi's theorem with a right-hand side and a mass coefficient of either sign under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension and
fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ ∈ (0, 1]`, depending only on
`ratio`, `n` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, fix a bound `σ` for `βR/λ` and `γR²/λ`, and
let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`, depending only on these
quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in
the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let
`b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either sign, let `f ∈ Lʳ(Ω)`
and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. If the closed `R`-thickening of a set `K` lies in `Ω`,
`βR ≤ σλ` and `γR² ≤ σλ`, then the precise representative of `u` is Hölder continuous on `K` with
exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). For `c ≥ 0` the condition on `γ` is not needed, at
the cost of the factor `1 + γR²/λ` in the constant: see
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence` in this namespace. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn σ hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u K R} h hratio ha hb hc hbb
    hcb hf hF hu hR hRK hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hu' hR hRK (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- **De Giorgi's theorem with lower-order terms and a mass coefficient of either sign under
inverse-coercive ellipticity.** Fix a bound `ratio` for the ellipticity ratio and a bound `σ` for
`βR/λ` and `γR²/λ`. There are `α ∈ (0, 1]` and `C > 0`, depending only on `ratio`, `σ`, the
dimension and the normalization of the additive Haar measure `mu`, such that the following holds.
Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants
`λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `|c| ≤ γ` on `Ω`, `c` of either sign, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. If the closed `R`-thickening of a set `K` lies in `Ω`,
`βR ≤ σλ` and `γR² ≤ σλ`, then the precise representative of `u` is Hölder continuous on `K` with
exponent `α` and constant `C R^(-α) R^(-n/2) ‖u‖_{L²(Ω)}`.

For `c ≥ 0` the condition on `γ` is not needed, at the cost of the factor `1 + γR²/λ` in the
constant: `TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder`.
-/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (ratio σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (mu := mu) (lam := 1)
      (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b c beta gamma u K R} h hratio ha hb hc hbb hcb
    hu hR hRK hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hR hRK
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- **De Giorgi's theorem with lower-order terms on compact sets under inverse-coercive
ellipticity.** Fix a bound `ratio` for the ellipticity ratio. There is `α ∈ (0, 1]`, depending only
on `ratio`, the dimension and the normalization of the additive Haar measure `mu`, such that the
following holds. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense
with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable and
bounded on `Ω`, `c` of either sign, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. Then the precise representative of `u` is Hölder continuous
with exponent `α` on every compact `K ⊆ Ω`.

The exponent depends neither on `λ` and `Λ` separately nor on the bounds `β` and `γ` of the
lower-order coefficients: around a compact set the radius `R` of the estimate on thickenings, in
this namespace `exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le`, can be chosen
with `βR ≤ λ` and `γR² ≤ λ`. The Hölder constant depends on `K` through that radius,
and no constant independent of the distance from `K` to `∂Ω` exists
(`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_of_isCompact`). -/
theorem exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder (ratio : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∃ C : ℝ≥0, HolderOnWith C α (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, _, hα, hα1, -, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (mu := mu) ratio 1
  refine ⟨α, hα, hα1, fun {lam Lam Omega a b c beta gamma u K} h hratio ha hb hc hbb hcb hu hK
    hKΩ => ?_⟩
  obtain ⟨R, hR, hRK, hβ, hγ⟩ :=
    exists_pos_cthickening_subset_mul_le_of_isCompact beta gamma h.pos hK Omega.isOpen hKΩ
  exact ⟨_, hhol h hratio ha hb hc hbb hcb hu hR hRK (by rwa [one_mul]) (by rwa [one_mul])⟩

/-! ### The Harnack inequalities -/

/-- **Moser's iteration for small positive powers with lower-order terms under inverse-coercive
ellipticity.** Let `n ≥ 1` be the dimension and fix a bound `ratio` for the ellipticity ratio. For
exponents `0 < p ≤ 2` and `s > 0` with `(n - 2) s < n` there are `D > 0` and `e ≥ 0`, depending
only on `ratio`, `p`, `s`, the dimension and the normalization of the additive Haar measure `mu`,
such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b`
and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak
supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0` with `u ≥ ε` almost everywhere for some
`ε > 0`. Then on every ball `B(x₀, R) ⊆ Ω`, `u^s` is integrable on `B(x₀, R/2)` and

`(⨍_{B(x₀, R/2)} u^s)^{1/s} ≤ D (1 + √((βR/λ)² + γR²/λ))^e (⨍_{B(x₀, R)} u^p)^{1/p}`.

The constants do not depend on `ε`, and no sign condition on `c` is needed. -/
theorem exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder
    [Nonempty ι] (ratio : ℝ) {p s : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ D e : ℝ, 0 < D ∧ 0 ≤ e ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {ε : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      0 < ε → (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value u x) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ (R / 2)) mu ∧
        (⨍ y in ball x₀ (R / 2), W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          D * (1 + √((beta * R / lam) ^ 2 + gamma * R ^ 2 / lam)) ^ e *
            (⨍ y in ball x₀ R, W1p.value u y ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, e, hD, he, hmoser⟩ :=
    PDE.exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio) hp hp2 hs hsn
  refine ⟨D, e, hD, he, fun {lam Lam Omega a b c beta gamma u ε x₀ R} h hratio ha hb hc hbb hcb hu
    hε hεu hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  have key := hmoser h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hε hεu hball
  rwa [div_mul_div_one, div_mul_div_one] at key

/-- **Moser's weak Harnack inequality with lower-order terms under inverse-coercive
ellipticity.** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
bound `σ` for `βr/λ` and `γr²/λ`. For every exponent `s > 0` with `(n - 2) s < n` there is `C > 0`,
depending only on `ratio`, `σ`, `s`, the dimension and the normalization of the additive Haar
measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω`
in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric,
let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a
nonnegative weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0`. Then on every ball with
`B(x₀, 2r) ⊆ Ω`, `βr ≤ σλ` and `γr² ≤ σλ`, `u^s` is integrable on `B(x₀, r)` and

`(⨍_{B(x₀, r)} u^s)^{1/s} ≤ C u(x)` for almost every `x ∈ B(x₀, r)`.

The constant does not depend on the sign of `c`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder
    [Nonempty ι] (ratio σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (2 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * r ≤ σ * lam → gamma * r ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ r) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ r),
        (⨍ y in ball x₀ r, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hweak⟩ :=
    PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio) σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hbb hcb hu hu0 hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  exact hweak h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hu0 hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- **Moser's Harnack inequality with lower-order terms under inverse-coercive ellipticity.** Let
`n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a bound `σ` for `βr/λ`
and `γr²/λ`. There is `C > 0`, depending only on `ratio`, `σ`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and
`|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` with
`u ≥ 0` almost everywhere. Then on every ball with `B(x₀, 4r) ⊆ Ω`, `βr ≤ σλ` and
`γr² ≤ σλ`,

`u(y) ≤ C u(x)` for almost every `x, y ∈ B(x₀, r)`,

that is, `ess sup_{B(x₀, r)} u ≤ C ess inf_{B(x₀, r)} u`. The constant does not depend on the sign
of `c`. -/
theorem exists_ae_ae_value_le_mul_value_lowerOrder [Nonempty ι]
    (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * r ≤ σ * lam → gamma * r ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ᵐ y ∂mu.restrict (ball x₀ r),
        W1p.value u y ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hH⟩ := PDE.exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := 1)
    (Lam := ratio) σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hbb hcb hu hu0 hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hu0 hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- **Moser's weak Harnack inequality with lower-order terms and a right-hand side under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.18). Let `n ≥ 1` be the dimension,
let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, let `s > 0` with `(n - 2) s < n`, and fix a
bound `ratio` for the ellipticity ratio and a bound `σ` for `βR/λ` and `γR²/λ`. There is `C > 0`,
depending only on `ratio`, `σ`, `n`, `r`, `q`, `s` and the normalization of the additive Haar
measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in
the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let
`b` and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak
supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is
`∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative `v ∈ H¹₀(Ω)`. If
`B' = B(x₀, 2R) ⊆ Ω`, `f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0` almost everywhere on `B'`,
`βR ≤ σλ` and `γR² ≤ σλ`, then `u^s` is integrable on `B(x₀, R)` and for almost every
`x ∈ B(x₀, R)`

`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`.
-/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (2 * R))) →
      MemLp F q (mu.restrict (ball x₀ (2 * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (2 * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (2 * R)))).toReal) /
            lam) := by
  obtain ⟨C, hC, hweak⟩ :=
    PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1 hratio ha hu
  obtain ⟨hint, hae⟩ := hweak h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hu0
    hball (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)
  refine ⟨hint, hae.mono fun x hx => hx.trans_eq ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- **Moser's Harnack inequality with lower-order terms and a right-hand side under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.20). Let `n ≥ 1` be the dimension,
let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, and fix a bound `ratio` for the ellipticity
ratio and a bound `σ` for `βR/λ` and `γR²/λ`. There is `C > 0`, depending only on `ratio`, `σ`,
`n`, `r`, `q` and the normalization of the additive Haar measure `mu`, such that the following
holds. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with
constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with
`‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. If `B' = B(x₀, 4R) ⊆ Ω`, `f ∈ Lʳ(B')`,
`F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0` almost everywhere on `B'`, `βR ≤ σλ` and `γR² ≤ σλ`, then

`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`

for almost every `x, y ∈ B(x₀, R)`. -/
theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (4 * R))) →
      MemLp F q (mu.restrict (ball x₀ (4 * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (4 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (4 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (4 * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (4 * R)))).toReal) /
          lam) := by
  obtain ⟨C, hC, hH⟩ :=
    PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hu0
    hball (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)).mono
    fun x hx => hx.mono fun y hy => hy.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-! ### The strong maximum principle -/

variable {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma : ℝ} {u : W1p mu Omega 2}

/-- **The strong maximum principle for weak subsolutions with lower-order terms under
inverse-coercive ellipticity.** Let `a` be measurable and uniformly elliptic on a connected open
set `Ω` in the inverse-coercive sense, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ`
on `Ω`, and let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`. Suppose
that `u ≤ M` and `c M ≥ 0` almost everywhere on `Ω`, and that `M` is the essential supremum of `u`
on every ball about a point `y ∈ Ω`: for every ball `B(y, ρ) ⊆ Ω` and every `ε > 0`, `u > M - ε` on
a subset of `B(y, ρ)` of positive measure. Then `u = M` almost everywhere on `Ω`. -/
theorem ae_value_eq_of_frequently_sub_lt_lowerOrder [Nonempty ι] {M : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (hM : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M)
    (hcM : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x * M) {y : EuclideanSpace ℝ ι} (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), M - ε < W1p.value u x) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = M := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_sub_lt_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hM (ae_inv_smul_apply_mul_nonneg h.pos.le hcM)
    hy hfreq

/-- **The strong maximum principle for weak subsolutions with lower-order terms under
inverse-coercive ellipticity, compact form.** Let `a` be measurable and uniformly elliptic on a
connected open set `Ω` in the inverse-coercive sense, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak subsolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`. If `u ≤ M` and `c M ≥ 0` almost everywhere on `Ω` and the
essential supremum of `u` on a compact `K ⊆ Ω` is `M`, that is, `u > M - ε` on a subset of `K` of
positive measure for every `ε > 0`, then `u = M` almost everywhere on `Ω`. -/
theorem ae_value_eq_of_frequently_sub_lt_of_isCompact_lowerOrder [Nonempty ι] {M : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (hM : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M)
    (hcM : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x * M) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hfreq : ∀ ε > 0, ∃ᵐ x ∂mu.restrict K, M - ε < W1p.value u x) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = M := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_sub_lt_of_isCompact_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hM (ae_inv_smul_apply_mul_nonneg h.pos.le hcM)
    hK hKΩ hfreq

/-- **The strong minimum principle for weak supersolutions with lower-order terms under
inverse-coercive ellipticity.** Let `a` be measurable and uniformly elliptic on a connected open
set `Ω` in the inverse-coercive sense, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ`
on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0`. Suppose
that `m ≤ u` and `c m ≤ 0` almost everywhere on `Ω`, and that `m` is the essential infimum of `u`
on every ball about a point `y ∈ Ω`: for every ball `B(y, ρ) ⊆ Ω` and every `ε > 0`, `u < m + ε` on
a subset of `B(y, ρ)` of positive measure. Then `u = m` almost everywhere on `Ω`. -/
theorem ae_value_eq_of_frequently_lt_add_lowerOrder [Nonempty ι]
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {m : ℝ} (hm : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hcm : ∀ᵐ x ∂mu.restrict Omega, c x * m ≤ 0) {y : EuclideanSpace ℝ ι} (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), W1p.value u x < m + ε) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = m := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_lt_add_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hm (ae_inv_smul_apply_mul_nonpos h.pos.le hcm)
    hy hfreq

/-- **The strong minimum principle for weak supersolutions with lower-order terms under
inverse-coercive ellipticity, compact form.** Let `a` be measurable and uniformly elliptic on a
connected open set `Ω` in the inverse-coercive sense, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0`. If `m ≤ u` and `c m ≤ 0` almost everywhere on `Ω` and the
essential infimum of `u` on a compact `K ⊆ Ω` is `m`, that is, `u < m + ε` on a subset of `K` of
positive measure for every `ε > 0`, then `u = m` almost everywhere on `Ω`. -/
theorem ae_value_eq_of_frequently_lt_add_of_isCompact_lowerOrder [Nonempty ι]
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {m : ℝ} (hm : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hcm : ∀ᵐ x ∂mu.restrict Omega, c x * m ≤ 0) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hfreq : ∀ ε > 0, ∃ᵐ x ∂mu.restrict K, W1p.value u x < m + ε) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = m := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_lt_add_of_isCompact_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hm (ae_inv_smul_apply_mul_nonpos h.pos.le hcm)
    hK hKΩ hfreq

end IsUniformlyEllipticAE

end TauCeti.PDE
