/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange

/-!
# Meyers' global `W^{1,p}` theory under inverse-coercive ellipticity

Let `a` be a measurable coefficient field on an open set `Ω ⊆ ℝⁿ` which is uniformly elliptic in
the almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`0 < λ ≤ Λ ≤ K λ`: for almost every `x ∈ Ω` and every `ξ`, `ξ · a(x)ξ ≥ λ‖ξ‖²` and
`ξ · a(x)⁻¹ξ ≥ Λ⁻¹‖ξ‖²`, with no symmetry. This is the ellipticity hypothesis of the
divergence-form theory. Suppose that the complement of `Ω` has density at least `θ > 0` at its
points up to a scale `r₀ > 0`, `θ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and `0 < r ≤ r₀`, as for
Lipschitz domains. This file proves Meyers' global theory of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`

under this hypothesis, for exponents near `2` on either side (Meyers, Theorem 1). The range of
exponents is `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))`, where `A` depends only on the dimension
`n` and the normalization of the Haar measure (`TauCeti.PDE.meyersGain`); it is positive and
shrinks as the ratio bound `K` grows or `θ` decreases (`TauCeti.PDE.meyersGain_antitoneOn`). The
constants depend only on `n`, the normalization of the Haar measure, `K`, `θ` and `ε`, and the
datum enters through `‖F‖ / λ`. All declarations are in the namespace
`TauCeti.PDE.IsUniformlyEllipticAE`.

* **Above `2`, up to the boundary.** For `u ∈ H¹₀(Ω)` solving the problem with `F ∈ L²(Ω; ℝⁿ)`,
  the gradient of the zero extension of `u` satisfies a reverse Hölder inequality with exponent
  `2 + ε` on every ball of radius at most `r₀`
  (`exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`), so `∇u ∈ L^{2+ε}(Ω)` on a
  bounded `Ω` when `F ∈ L^{2+ε}(Ω)` (`exists_memLp_gradient_divergence`).
* **Above `2`, globally.**
  `∫_Ω ‖∇u‖^(2+ε) ≤ C (|B_{r₀}|^(-ε/2) (∫_Ω (‖F‖/λ)²)^((2+ε)/2) + ∫_Ω (‖F‖/λ)^(2+ε))`
  (`exists_lintegral_enorm_gradient_rpow_le_divergence`), and in norm form
  `‖∇u‖_{L^{2+ε}(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{L^{2+ε}(Ω)} / λ`
  (`exists_eLpNorm_gradient_le_divergence`).
* **Below `2`.** For the conjugate exponent `p = (2+ε)/(1+ε)` and `Ω` of finite measure, every
  `u ∈ W^{1,p}_0(Ω)` with `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with
  `∇v ∈ L^{2+ε}(Ω)` satisfies the same bound with `Lᵖ` norms
  (`exists_eLpNorm_gradient_conjExponent_le_divergence`); for every `F ∈ Lᵖ(Ω; ℝⁿ)` there is
  exactly one such `u` (`exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence`),
  and a solution tested against `W^{1,2+ε}_0(Ω)` obeying the bound
  (`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le`).
* **Well-posedness below `2` on a bounded set.** On a bounded `Ω` the estimate holds for every
  weak solution `u ∈ W^{1,p}_0(Ω)` tested against `C_c^∞(Ω)`
  (`exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`), and for every
  `F ∈ Lᵖ(Ω; ℝⁿ)` the problem has exactly one such weak solution
  (`exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`).

## The argument

An inverse-coercive field with constants `(λ, Λ)` agrees almost everywhere on `Ω` with a field
satisfying the pointwise operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` everywhere,
with the same constants (`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`).
Every weak formulation above only sees `a` through integrals over `Ω`, so the two fields have the
same weak solutions, and each statement is its operator-bound counterpart applied to the
representative: `TauCeti.PDE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`,
`TauCeti.PDE.exists_memLp_gradient_divergence`,
`TauCeti.PDE.exists_lintegral_enorm_gradient_rpow_le_divergence`,
`TauCeti.PDE.exists_eLpNorm_gradient_le_divergence`,
`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`,
`TauCeti.PDE.exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence`,
`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le`,
`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction` and
`TauCeti.PDE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`.
The constants of these depend on the ellipticity constants only through the bound `K` for their
ratio and through `λ` in `‖F‖ / λ`, so they are calibrated against the inverse-coercive pair.

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, Theorem 1.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti.PDE

namespace IsUniformlyEllipticAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-! ### Above the exponent `2` -/

/-- **Meyers' higher integrability estimate up to the boundary under inverse-coercive
ellipticity.** There is a constant `A`, depending only on the dimension `n` and the normalization
of `mu`, with the following property. Let `K` bound the ellipticity ratio, let `θ > 0` and let
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))`. There is a constant `C`, depending only on `n`,
the normalization of `mu`, `K`, `θ` and `ε`, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, not
necessarily symmetric, let `F ∈ L²(Ω; ℝⁿ)`, and let `u ∈ H¹₀(Ω)` satisfy `a(u, v) = -∫_Ω ⟪F, ∇v⟫`
for every `v ∈ H¹₀(Ω)`. Suppose that the complement of `Ω` has density at least `θ` at its points
up to the scale `r₀`: `θ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and `0 < r ≤ r₀`. Then for every
ball `B = B(x₀, R)` with `R ≤ r₀`, centred anywhere,

`⨍_{½B} ‖1_Ω ∇u‖ ^ (2 + ε) ≤ C ((⨍_B ‖1_Ω ∇u‖²) ^ ((2 + ε)/2) + ⨍_B (‖1_Ω F‖/λ) ^ (2 + ε))`,

where `1_Ω ∇u` is the gradient of the zero extension of `u`. The averages are extended-valued. -/
theorem exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      R ≤ r₀ →
      ⨍⁻ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ ι)).indicator
          (W1p.gradient (u : W1p mu Omega 2)) x‖ₑ ^ (2 + ε) ∂mu ≤
        C * ((⨍⁻ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ ι)).indicator
          (W1p.gradient (u : W1p mu Omega 2)) x‖ₑ ^ (2 : ℝ) ∂mu) ^ ((2 + ε) / 2) +
          ⨍⁻ x in ball x₀ R,
            (‖(Omega : Set (EuclideanSpace ℝ ι)).indicator F x‖ₑ / ENNReal.ofReal lam) ^ (2 + ε)
              ∂mu) := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀ x₀ R} h hK ha hF hu hdens hR => ?_⟩
  -- Replace `a` by an almost everywhere equal field with the pointwise operator bound.
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hR

/-- **Meyers' theorem up to the boundary under inverse-coercive ellipticity.** There is a constant
`A`, depending only on the dimension `n` and the normalization of `mu`, with the following
property. Let `K` bound the ellipticity ratio, let `θ > 0` and let
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))`. Let `Ω` be bounded, and suppose that the complement
of `Ω` has density at least `θ` at its points up to a scale `r₀ > 0`. Let `a` be measurable and
uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, not
necessarily symmetric, and let `u ∈ H¹₀(Ω)` satisfy `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ H¹₀(Ω)`. If `F ∈ L^{2 + ε}(Ω; ℝⁿ)`, then `∇u ∈ L^{2 + ε}(Ω)`. -/
theorem exists_memLp_gradient_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp F (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
      MemLp (W1p.gradient (u : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) := by
  obtain ⟨A, hM⟩ := PDE.exists_memLp_gradient_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {Omega a lam Lam F u r₀} h hK ha hu hdens hr₀ hb hF => ?_⟩
  obtain ⟨a', haa', ha'⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hM K hθ ε hε hεle (ha'.mono_set (subset_univ _)) hK (ha.congr haa')
    (fun v => (energyFormH1_congr_ae haa'.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀ hb hF

/-- **Meyers' global estimate above `2` under inverse-coercive ellipticity.** Let `n ≥ 1` be the
dimension, let `K` bound the ellipticity ratio and let `θ > 0`. There is a constant `A`, depending
only on `n` and the normalization of `mu`, and for each
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` a constant `C`, depending only on `n`, `K`, `θ` and
`ε`, with the following property. Let `a` be measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, not necessarily symmetric, let
`F ∈ L²(Ω; ℝⁿ)`, and let `u ∈ H¹₀(Ω)` satisfy `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`.
Suppose that the complement of `Ω` has density at least `θ` at its points up to a scale `r₀ > 0`.
Then

`∫_Ω ‖∇u‖^(2+ε) ≤ C (|B_{r₀}|^(-ε/2) (∫_Ω (‖F‖/λ)²)^((2+ε)/2) + ∫_Ω (‖F‖/λ)^(2+ε))`,

where `B_{r₀}` is a ball of radius `r₀`. No boundedness of `Ω` is assumed. -/
theorem exists_lintegral_enorm_gradient_rpow_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∫⁻ x in Omega, ‖W1p.gradient (u : W1p mu Omega 2) x‖ₑ ^ (2 + ε) ∂mu ≤
        C * ((mu (ball 0 r₀))⁻¹ ^ (ε / 2) *
            (∫⁻ x in Omega, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 : ℝ) ∂mu) ^ ((2 + ε) / 2) +
          ∫⁻ x in Omega, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 + ε) ∂mu) := by
  obtain ⟨A, hM⟩ := PDE.exists_lintegral_enorm_gradient_rpow_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀} h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀

/-- **Meyers' global estimate above `2` under inverse-coercive ellipticity, in norm form.** Let
`K` bound the ellipticity ratio and let `θ > 0`. There is a constant `A`, depending only on the
dimension and the normalization of `mu`, and for each `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))`
a constant `C`, depending only on the dimension, `K`, `θ` and `ε`, with the following property.
Under the hypotheses of
`TauCeti.PDE.IsUniformlyEllipticAE.exists_lintegral_enorm_gradient_rpow_le_divergence`,

`‖∇u‖_{L^{2+ε}(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{L^{2+ε}(Ω)} / λ`,

where `B_{r₀}` is a ball of radius `r₀`. The bound is finite when `Ω` has finite measure and
`F ∈ L^{2+ε}(Ω)`. -/
theorem exists_eLpNorm_gradient_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := PDE.exists_eLpNorm_gradient_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀} h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀

/-! ### Below the exponent `2` -/

/-- **Meyers' global estimate below `2` under inverse-coercive ellipticity.** Let `K` bound the
ellipticity ratio and let `θ > 0`. There is a constant `A`, depending only on the dimension and the
normalization of `mu`, and for each `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` a constant `C`,
depending only on the dimension, `K`, `θ` and `ε`, with the following property for the exponent
`p = (2+ε)/(1+ε)`, the conjugate of `2 + ε`. Let `Ω ⊆ ℝⁿ` be open of finite measure, and suppose
that its complement has density at least `θ` at its points up to a scale `r₀ > 0`. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ K λ`, not necessarily symmetric, and let `u ∈ W^{1,p}_0(Ω)` satisfy
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^{2+ε}(Ω)`. Then

`‖∇u‖_{Lᵖ(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{Lᵖ(Ω)} / λ`,

where `B_{r₀}` is a ball of radius `r₀`. The test functions include `C_c^∞(Ω)`. -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := PDE.exists_eLpNorm_gradient_conjExponent_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p _ _ Omega a lam Lam F u r₀} h hK ha hu hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) (fun v hv => ?_) hdens hr₀ hfin
  rw [← hu v hv]
  exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- **Existence, and uniqueness in a solution class, for the Dirichlet problem in `W^{1,p}_0`
below `2` under inverse-coercive ellipticity.** Let `K` bound the ellipticity ratio and let
`θ > 0`. There is a constant `A`, depending only on the dimension and the normalization of `mu`,
with the following property for every `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` and the
conjugate exponent `p = (2+ε)/(1+ε)` of `2 + ε`. Let `Ω ⊆ ℝⁿ` be open of finite measure, and
suppose that its complement has density at least `θ` at its points up to a scale `r₀ > 0`. Let `a`
be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ K λ`, not necessarily symmetric. Then for every `F ∈ Lᵖ(Ω; ℝⁿ)` the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one solution `u ∈ W^{1,p}_0(Ω)` in the
following sense: `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with
`∇v ∈ L^{2+ε}(Ω)`. These test functions include `C_c^∞(Ω)`; uniqueness among all solutions tested
only against `C_c^∞(Ω)` on a bounded `Ω` is, in the same namespace,
`exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`. -/
theorem exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      ∃! u : W1p0 mu Omega p, ∀ v : W1p0 mu Omega 2,
        MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ Omega a lam Lam F r₀} h hK ha hF hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine (existsUnique_congr fun u => forall₂_congr fun v _ => ?_).1
    (hM K hθ ε hε hεle (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀ hfin)
  rw [integral_congr_ae (g := fun x => matrixBilinearForm (a x)
    (W1p.gradient (v : W1p mu Omega 2) x) (W1p.gradient (u : W1p mu Omega p) x))
    (hab.mono fun x hx => by simp only [hx])]

/-- **Meyers' `W^{1,p}` solutions of the Dirichlet problem below `2` under inverse-coercive
ellipticity.** Let `K` bound the ellipticity ratio and let `θ > 0`. There is a constant `A`,
depending only on the dimension and the normalization of `mu`, and for each
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` a constant `C`, depending only on the dimension, `K`,
`θ` and `ε`, with the following property for the exponent `p = (2+ε)/(1+ε)` and its conjugate
`q = 2 + ε`. Let `Ω ⊆ ℝⁿ` be open of finite measure, and suppose that its complement has density
at least `θ` at its points up to a scale `r₀ > 0`. Let `a` be measurable and uniformly elliptic on
`Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, not necessarily symmetric, and
let `F ∈ Lᵖ(Ω; ℝⁿ)`, which need not be square integrable. Then the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω` has a solution `u ∈ W^{1,p}_0(Ω)`, in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{Lᵖ(Ω)} / λ`,

where `B_{r₀}` is a ball of radius `r₀`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], p = ENNReal.ofReal (2 + ε).conjExponent →
      q = ENNReal.ofReal (2 + ε) →
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      ∃ u : W1p0 mu Omega p,
        (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
            (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ∧
        eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
          (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
            eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p q} _ _ hp hq {Omega a lam Lam F r₀} h hK ha hF hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  obtain ⟨u, hu, hle⟩ :=
    hC hp hq (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀ hfin
  exact ⟨u, fun v => (energyFormIntegral_congr_ae _ _ _ _ _ _ hab .rfl .rfl .rfl .rfl).trans
    (hu v), hle⟩

/-- **Meyers' global estimate below `2` on a bounded open set under inverse-coercive ellipticity,
for weak solutions.** Let `K` bound the ellipticity ratio and let `θ > 0`. There is a constant
`A`, depending only on the dimension and the normalization of `mu`, and for each
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` a constant `C`, depending only on the dimension, `K`,
`θ` and `ε`, with the following property for the exponent `p = (2+ε)/(1+ε)`, the conjugate of
`2 + ε`. Let `Ω ⊆ ℝⁿ` be a bounded open set whose complement has density at least `θ` at its points
up to a scale `r₀ > 0`, as every bounded Lipschitz domain does for some `θ` and `r₀`
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ K λ`, not necessarily symmetric, let `F ∈ Lᵖ(Ω; ℝⁿ)`, and let `u ∈ W^{1,p}_0(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the usual sense: `∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every
`φ ∈ C_c^∞(Ω)`. Then

`‖∇u‖_{Lᵖ(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{Lᵖ(Ω)} / λ`,

where `B_{r₀}` is a ball of radius `r₀`. -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p _ _ Omega a lam Lam F u r₀} hbd h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine hC hbd (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF (fun φ => ?_) hdens hr₀
  rw [← hu φ]
  exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- **Well-posedness of the Dirichlet problem in `W^{1,p}_0` below `2` on a bounded open set
under inverse-coercive ellipticity.** Let `K` bound the ellipticity ratio and let `θ > 0`. There
is a constant `A`, depending only on the dimension and the normalization of `mu`, with the
following property for every `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` and the conjugate
exponent `p = (2+ε)/(1+ε)` of `2 + ε`. Let `Ω ⊆ ℝⁿ` be a bounded open set whose complement has
density at least `θ` at its points up to a scale `r₀ > 0`, as every bounded Lipschitz domain does
for some `θ` and `r₀`. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive
sense with constants `λ, Λ`, `Λ ≤ K λ`, not necessarily symmetric. Then for every
`F ∈ Lᵖ(Ω; ℝⁿ)` the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly
one weak solution `u ∈ W^{1,p}_0(Ω)` in the usual sense: `∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for
every `φ ∈ C_c^∞(Ω)`. Its gradient obeys the bound of
`exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`, in the same
namespace. -/
theorem exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∃! u : W1p0 mu Omega p, ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ Omega a lam Lam F r₀} hbd h hK ha hF hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine (existsUnique_congr fun u => forall_congr' fun φ => ?_).1
    (hM K hθ ε hε hεle hbd (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀)
  rw [integral_congr_ae (g := fun x => matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
    (W1p.gradient (u : W1p mu Omega p) x)) (hab.mono fun x hx => by simp only [hx])]

end IsUniformlyEllipticAE

end TauCeti.PDE
