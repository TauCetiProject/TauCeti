/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Harnack.Inhomogeneous

/-!
# Moser's Harnack inequalities with lower-order terms, normalized by `λ`

Let `a` be measurable and uniformly elliptic on `Ω ⊆ ℝⁿ` with constants `0 < λ ≤ Λ`, and let `b`
and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`. Moser's weak Harnack inequality and
Harnack inequality for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`
(`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder`,
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`), and their versions with a right-hand
side `f + ∂ᵢFⁱ`
(`exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence`, in the
`TauCeti.PDE` namespace, and
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence`), already
measure the lower-order coefficients and the data relative to `λ`: on a ball of radius `R` they
assume `βR ≤ σλ` and `γR² ≤ σλ`, and the data `f ∈ Lʳ`, `F ∈ L^q` enter through
`(R^(2 - n/r) ‖f‖_{Lʳ} + R^(1 - n/q) ‖F‖_{L^q}) / λ`. Their constants, however, are chosen after
`λ` and `Λ`.

Dividing `a`, `b`, `c`, `f` and `F` by `λ > 0` does not change the weak solutions and
supersolutions. It turns the ellipticity constants into `1` and `Λ / λ`, the bounds `β`, `γ` into
`β / λ`, `γ / λ` and the conditions `βR ≤ σλ`, `γR² ≤ σλ` into `(β / λ) R ≤ σ`, `(γ / λ) R² ≤ σ`,
and it leaves the data term unchanged. So the four inequalities hold with a constant depending on
`λ` and `Λ` only through a bound `ratio` for the ellipticity ratio `Λ / λ`, together with `σ`, the
dimension, the exponents and the normalization of the Haar measure. This is the dependence of the
constants in Gilbarg–Trudinger, which measure `b` and `c` relative to `λ` as well:

* `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder_of_le_mul`: the weak
  Harnack inequality for nonnegative weak supersolutions;
* `TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder_of_le_mul`: the Harnack inequality for
  nonnegative weak solutions;
* `exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence_of_le_mul`
  and `exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence_of_le_mul`, in the
  `TauCeti.PDE` namespace: the same with a right-hand side `f + ∂ᵢFⁱ` and `c ≥ 0`.

The case `b = 0`, `c = 0` without a right-hand side, for the inverse-coercive ellipticity
predicate, is `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_of_isUniformlyEllipticAE`
and `TauCeti.PDE.exists_ae_ae_value_le_mul_value_of_isUniformlyEllipticAE`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17, 8.18 and 8.20.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

omit [mu.IsAddHaarMeasure] in
/-- Dividing the coefficients `a`, `b`, `c` by `λ` turns the hypotheses of Moser's inequalities
with ellipticity constants `λ ≤ Λ ≤ ratio · λ`, bounds `‖b‖ ≤ β`, `|c| ≤ γ` and `βr ≤ σλ`,
`γr² ≤ σλ` into those with ellipticity constants `1`, `ratio`, bounds `β / λ`, `γ / λ` and
`(β / λ) r ≤ σ`, `(γ / λ) r² ≤ σ`. -/
private theorem normalized_lowerOrder {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam ratio beta gamma σ r : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hβ : beta * r ≤ σ * lam) (hγ : gamma * r ^ 2 ≤ σ * lam) :
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (lam⁻¹ • a) 1 ratio ∧
      AEStronglyMeasurable (lam⁻¹ • a) (mu.restrict Omega) ∧
      AEStronglyMeasurable (lam⁻¹ • b) (mu.restrict Omega) ∧
      AEStronglyMeasurable (lam⁻¹ • c) (mu.restrict Omega) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(lam⁻¹ • b) x‖ ≤ beta / lam) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(lam⁻¹ • c) x‖ ≤ gamma / lam) ∧
      beta / lam * r ≤ σ * 1 ∧ gamma / lam * r ^ 2 ≤ σ * 1 := by
  have hlam := h.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  refine ⟨h.inv_smul_of_le_mul hratio, ha.const_smul _, hb.const_smul _, hc.const_smul _,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul, hnorm, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (hb_bound x hx) (inv_nonneg.2 hlam.le)
  · rw [Pi.smul_apply, norm_smul, hnorm, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (hc_bound x hx) (inv_nonneg.2 hlam.le)
  · rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ hlam]
    exact hβ
  · rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ hlam]
    exact hγ

omit [Fintype ι] [DecidableEq ι] in
/-- Dividing the data `f`, `F` by `λ > 0` divides their norms by `λ`, so the data term of the
normalized equation, divided by its lower ellipticity constant `1`, is that of the original one
divided by `λ`. -/
private theorem data_inv_smul_div_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → E} {p q : ℝ≥0∞}
    {ν : Measure (EuclideanSpace ℝ ι)} {lam : ℝ} (hlam : 0 < lam) (A B : ℝ) :
    (A * (eLpNorm (lam⁻¹ • f) p ν).toReal + B * (eLpNorm (lam⁻¹ • F) q ν).toReal) / 1 =
      (A * (eLpNorm f p ν).toReal + B * (eLpNorm F q ν).toReal) / lam := by
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, hnorm]
  field_simp

/-- **Moser's weak Harnack inequality with lower-order terms, normalized by the ellipticity
constant** (Gilbarg–Trudinger, Theorem 8.18). Let `n ≥ 1` be the dimension, and fix a bound
`ratio` for the ellipticity ratio and a real `σ`. For every exponent `s > 0` with `(n - 2) s < n`,
there is `C > 0`, depending only on `ratio`, `σ`, `s`, the dimension and the normalization of the
additive Haar measure `mu`, with the following property. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a nonnegative weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0`, that is `a(u, v) ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`.
Then on every ball with `B(x₀, 2r) ⊆ Ω`, `βr ≤ σλ` and `γr² ≤ σλ`, `u^s` is integrable on
`B(x₀, r)` and

`(⨍_{B(x₀, r)} u^s)^{1/s} ≤ C u(x)` for almost every `x ∈ B(x₀, r)`.

Compare `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder`, whose constant
depends on `λ` and `Λ` separately. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder_of_le_mul [Nonempty ι]
    (ratio σ : ℝ) {s : ℝ} (hs : 0 < s) (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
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
  obtain ⟨C, hC, H⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder (mu := mu)
    (lam := 1) (Lam := ratio) σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hb_bound hc_bound
    hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨h', ha', hb', hc', hb_bound', hc_bound', hβ', hγ'⟩ :=
    normalized_lowerOrder h hratio ha hb hc hb_bound hc_bound hβ hγ
  refine H h' ha' hb' hc' hb_bound' hc_bound' (fun v hv => ?_) hu0 hball hβ' hγ'
  rw [energyFormH1_smul_coefficients]
  exact mul_nonneg (inv_nonneg.2 h.pos.le) (hu v hv)

/-- **Moser's Harnack inequality with lower-order terms, normalized by the ellipticity
constant** (Gilbarg–Trudinger, Theorem 8.20). Let `n ≥ 1` be the dimension, and fix a bound
`ratio` for the ellipticity ratio and a real `σ`. There is `C > 0`, depending only on `ratio`,
`σ`, the dimension and the normalization of the additive Haar measure `mu`, with the following
property. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, that is `a(u, v) = 0` for
every `v ∈ H¹₀(Ω)`, with `u ≥ 0` almost everywhere. Then on every ball with `B(x₀, 4r) ⊆ Ω`,
`βr ≤ σλ` and `γr² ≤ σλ`,

`u(y) ≤ C u(x)` for almost every `x, y ∈ B(x₀, r)`,

that is, `ess sup_{B(x₀, r)} u ≤ C ess inf_{B(x₀, r)} u`.

Compare `TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`, whose constant depends on `λ`
and `Λ` separately. -/
theorem exists_ae_ae_value_le_mul_value_lowerOrder_of_le_mul [Nonempty ι] (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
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
  obtain ⟨C, hC, H⟩ := exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := 1)
    (Lam := ratio) σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hb_bound hc_bound
    hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨h', ha', hb', hc', hb_bound', hc_bound', hβ', hγ'⟩ :=
    normalized_lowerOrder h hratio ha hb hc hb_bound hc_bound hβ hγ
  exact H h' ha' hb' hc' hb_bound' hc_bound'
    (fun v => by rw [energyFormH1_smul_coefficients, hu v, mul_zero]) hu0 hball hβ' hγ'

/-- **Moser's weak Harnack inequality with lower-order terms and a right-hand side, normalized by
the ellipticity constant.** Let `n ≥ 1` be the dimension, let `r > 1` with `r > n/2`, let `q > 2`
with `q > n`, let `s > 0` with `(n - 2) s < n`, and fix a bound `ratio` for the ellipticity ratio
and a real `σ`. There is `C > 0`, depending only on `ratio`, `σ`, `n`, `r`, `q`, `s` and the
normalization of the additive Haar measure `mu`, with the following property. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `b` and `c` be
measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every
nonnegative `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 2R) ⊆ Ω`, `f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0`
almost everywhere on `B'`, `βR ≤ σλ` and `γR² ≤ σλ`, then `u^s` is integrable on `B(x₀, R)` and
for almost every `x ∈ B(x₀, R)`

`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`.

Compare `exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence`,
in the `TauCeti.PDE` namespace, whose constant depends on `λ` and `Λ` separately. -/
theorem
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence_of_le_mul
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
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
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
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
  obtain ⟨C, hC, H⟩ :=
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hb_bound
    hc_bound hc_nonneg hf hF hu hu0 hball hβ hγ => ?_⟩
  have hlam := h.pos
  obtain ⟨h', ha', hb', hc', hb_bound', hc_bound', hβ', hγ'⟩ :=
    normalized_lowerOrder h hratio ha hb hc hb_bound hc_bound hβ hγ
  -- The tested inequality, multiplied by `λ⁻¹ ≥ 0`.
  have hu' : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        ∫ x in Omega, (lam⁻¹ • f) x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪(lam⁻¹ • F) x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
            energyFormH1 (lam⁻¹ • a) (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) := by
    intro v hv
    rw [energyFormH1_smul_coefficients]
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
      ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hu v hv) (inv_nonneg.2 hlam.le)
  obtain ⟨hint, hae⟩ := H h' ha' hb' hc' hb_bound' hc_bound'
    (fun x hx => smul_nonneg (inv_nonneg.2 hlam.le) (hc_nonneg x hx)) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hu' hu0 hball hβ' hγ'
  rw [data_inv_smul_div_one hlam] at hae
  exact ⟨hint, hae⟩

/-- **Moser's Harnack inequality with lower-order terms and a right-hand side, normalized by the
ellipticity constant.** Let `n ≥ 1` be the dimension, let `r > 1` with `r > n/2`, let `q > 2`
with `q > n`, and fix a bound `ratio` for the ellipticity ratio and a real `σ`. There is `C > 0`,
depending only on `ratio`, `σ`, `n`, `r`, `q` and the normalization of the additive Haar measure
`mu`, with the following property. Let `a` be measurable and uniformly elliptic on `Ω` with
constants `λ ≤ Λ ≤ ratio · λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on
`Ω`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, that is
`a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 4R) ⊆ Ω`,
`f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0` almost everywhere on `B'`, `βR ≤ σλ` and `γR² ≤ σλ`, then

`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`

for almost every `x, y ∈ B(x₀, R)`.

Compare `TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence`,
whose constant depends on `λ` and `Λ` separately. -/
theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence_of_le_mul
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (4 * R))) →
      MemLp F q (mu.restrict (ball x₀ (4 * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (4 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (4 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (4 * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (4 * R)))).toReal) /
          lam) := by
  obtain ⟨C, hC, H⟩ := exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence
    (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hb_bound
    hc_bound hc_nonneg hf hF hu hu0 hball hβ hγ => ?_⟩
  have hlam := h.pos
  obtain ⟨h', ha', hb', hc', hb_bound', hc_bound', hβ', hγ'⟩ :=
    normalized_lowerOrder h hratio ha hb hc hb_bound hc_bound hβ hγ
  have key := H h' ha' hb' hc' hb_bound' hc_bound'
    (fun x hx => smul_nonneg (inv_nonneg.2 hlam.le) (hc_nonneg x hx)) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) (fun v => energyFormH1_smul_coefficients_eq_sub_of_eq lam⁻¹ (hu v))
    hu0 hball hβ' hγ'
  rwa [data_inv_smul_div_one hlam] at key

end PDE

end TauCeti
