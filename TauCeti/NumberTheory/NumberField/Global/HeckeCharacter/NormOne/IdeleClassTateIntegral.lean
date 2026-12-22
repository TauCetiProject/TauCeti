/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.FiniteTateIntegral
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalUnfolding
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
import TauCeti.NumberTheory.NumberField.Global.Ideles.MeasurePreserving
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# Tate's integral over the idele classes with the line factor

Let `E` be a CM field, `ν` a character of the norm-one ideles of `E` that is trivial on the
principal ones, `ν_E` its base change to a Hecke character of `E`, and `S` a finite set of finite
places that contains no place together with its conjugate, such that `ν_E` is unramified outside
`S ∪ conj S`. Let `F` be a function of an idele and of parameters `y₁`, `y₂` that factors through
the line factor `λ_fin` of `ν` at `S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor`): for a fixed idele `k`,
`F(y₁, y₂, x k) = Z(y₁, y₂, x_∞) λ_fin(x_f)`. Then for `Re s > 1` Tate's integral

  `∫ ν_E(x) |x|^s ∑_{ξ ∈ Eˣ} F(y₁, y₂, ξ x)`

over the idele classes and the parameters converges absolutely if the integral of `Z ν_{E,∞} |·|^s`
does, and it is `ν_E(k) |k|^s (∫ Z ν_{E,∞} |·|^s) L^S(s, ν) ρ(Ô^×)`. The sum has no term at `0`. The
variable `x` may be `j(a) u` for an automorphism `j` of the ideles that permutes the principal
ideles, such as `a ↦ (conj a)⁻¹`, and a fixed idele `u`.

If moreover `F` satisfies Poisson's formula `|x| ∑_{ξ ∈ Eˣ} F(y₁, y₂, ξ x) =
∑_{ξ ∈ Eˣ} G(y₁, y₂, ξ (conj x)⁻¹)` for a function `G` that factors in the same way, then Tate's
integral `𝒵(s)` in the variable `x = a u` converges absolutely for every `s`, it is an entire
function of `s`, and for `Re s > 1` both `𝒵(s)` and `𝒵(1 - s)` are given by the formula above,
for `F` and for `G`. Only values of `L^S(·, ν)` in the half-plane of convergence of its Euler
product occur.

This is meant to be applied to the theta values of a pair of hermitian spaces along an isotropic
line, on data that are ramified at `S`, which are expected to factor in this way; for `Re s > 1` it
would then express the constant term of a theta integral along such a line through `L^S(s, ν)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.integrable_and_integral_mul_tsum_of_lineFiniteFactor`:
  the convergence and the value of Tate's integral for `Re s > 1`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.integrable_and_differentiable_integral_of_poisson`:
  under Poisson's formula, the convergence of Tate's integral for every `s`, its holomorphy in
  `s`, and its values at `s` and `1 - s` for `Re s > 1`.

## References

Adapted from `New.Exchange.integral_zetaIntegrand_of_one_lt` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `F` is the theta value along the line of
the plane datum of a pair of hermitian spaces, `s` is real, and `j(a)` is `a` or `(conj a)⁻¹`.

The integral for every exponent is adapted from `New.Exchange.zetaIntegrand_eq_tsum`,
`New.Exchange.analyticOnNhd_integral_zetaIntegrand` and
`New.Exchange.integral_zetaIntegrand_analytic_and_eq` in the same file. There Poisson's formula is
the one for the theta values along the line, the exponent is real, and the values are also given at
`s = 1`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory Measure NumberField NumberField.IsCMField
open Filter
open scoped AdeleGaloisAction NNReal NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))} {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- **Tate's integral of a function with the line factor at the finite places.** Let `E` be a CM
field and let `ν`, `S` be as in
`integrable_and_integral_lineFiniteFactor_mul_finitePart_mul_distribHaarChar_cpow`: `S` contains no
place together with its conjugate, `ν` is trivial on the principal norm-one ideles and its base
change `ν_E` is unramified outside `S ∪ conj S`. Let `μ` be a Haar measure on the ideles, `j` an
automorphism of the ideles that permutes the principal ideles, and `η`, `ρ` measures on the
infinite and finite ideles such that `a ↦ (j(a)_∞, j(a)_f)` carries `μ` to `η × ρ`. Let `F` satisfy
`F(y₁, y₂, x k) = Z(y₁, y₂, x_∞) λ_fin(x_f)` for a fixed idele `k` and all ideles `x`, with
`Z ν_{E,∞} |·|^s` integrable. Then for `Re s > 1` and every idele `u` the function
`(a, y₁, y₂) ↦ ν_E(x) |x|^s ∑_{ξ ∈ Eˣ} F(y₁, y₂, ξ x)`, with `x = j(a) u`, is integrable over the
idele classes times `Y₁ × Y₂`, and its integral is
`ν_E(k) |k|^s (∫ Z ν_{E,∞} |·|^s) L^S(s, ν) ρ(Ô^×)`. -/
theorem integrable_and_integral_mul_tsum_of_lineFiniteFactor
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hν : ∀ v ∉ conjClosure S,
      (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).conductorExponent v = 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    {μ : Measure (IdeleGroup (𝓞 E) E)} [μ.IsHaarMeasure] {η : Measure (InfiniteAdeleRing E)ˣ}
    [SFinite η] {ρ : Measure 𝔸ᶠ[E]ˣ} [SFinite ρ] [ρ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts ρ]
    (j : IdeleGroup (𝓞 E) E ≃* IdeleGroup (𝓞 E) E)
    (hj : ∀ x, j x ∈ IdeleGroup.principalSubgroup (𝓞 E) E ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 E) E)
    (hρ : MeasurePreserving
      (fun a ↦ ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] (j a)) μ (η.prod ρ))
    {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁}
    {m₂ : Measure Y₂} [SFinite m₁] [SFinite m₂] {F : Y₁ → Y₂ → IdeleGroup (𝓞 E) E → ℂ}
    {Z : Y₁ × Y₂ × (InfiniteAdeleRing E)ˣ → ℂ} {k : IdeleGroup (𝓞 E) E}
    (hF : ∀ y₁ y₂ x, F y₁ y₂ (x * k) =
      Z (y₁, y₂, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).1) *
        lineFiniteFactor S ν (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).2)
    {s : ℂ} (hs : 1 < s.re)
    (hZ : Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing E)ˣ ↦
      Z q * (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
          (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
        (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s)
      (m₁.prod (m₂.prod η)))
    (u : IdeleGroup (𝓞 E) E) :
    let χ := ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
    Integrable (fun p : (IdeleGroup (𝓞 E) E × Y₁) × Y₂ ↦
        (χ (QuotientGroup.mk (j p.1.1 * u)) : ℂ) *
          (((ideleNorm (j p.1.1 * u) : ℝ≥0) : ℝ) : ℂ) ^ s *
          ∑' ξ : Eˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (j p.1.1 * u)))
        ((((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure μ).prod m₁).prod m₂) ∧
      ∫ p : (IdeleGroup (𝓞 E) E × Y₁) × Y₂,
          (χ (QuotientGroup.mk (j p.1.1 * u)) : ℂ) *
            (((ideleNorm (j p.1.1 * u) : ℝ≥0) : ℝ) : ℂ) ^ s *
            ∑' ξ : Eˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (j p.1.1 * u))
          ∂(((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure μ).prod m₁).prod m₂ =
        (χ (QuotientGroup.mk k) : ℂ) * (((ideleNorm k : ℝ≥0) : ℝ) : ℂ) ^ s *
          (∫ q, Z q * (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
            (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s
            ∂m₁.prod (m₂.prod η)) *
          (normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s *
            ρ.real (integralUnits (𝓞 E) E)) := by
  intro χ
  -- The weight `ω = ν_E |·|^s` is the Hecke character `χ ‖·‖^s` on the ideles, so it is
  -- multiplicative and trivial on the principal ideles.
  let ω : IdeleGroup (𝓞 E) E →* ℂ := (Units.coeHom ℂ).comp
    ((χ * normPow E s).toMonoidHom.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E)))
  have hω_apply (x : IdeleGroup (𝓞 E) E) :
      ω x = (χ (QuotientGroup.mk x) : ℂ) * (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ s := by
    simp [ω, normPow_apply, ideleClassNorm_mk]
  have hω (ξ : Eˣ) : ω (IdeleGroup.unitEmbedding (𝓞 E) E ξ) = 1 := by
    have h_mk : (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 E) E ξ) :
        IdeleClassGroup (𝓞 E) E) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨ξ, rfl⟩
    simp [ω, h_mk]
  -- On the finite ideles the idele norm is the Haar modulus.
  have h_norm (a : 𝔸ᶠ[E]ˣ) :
      ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E a) : ℝ≥0) : ℝ) =
        distribHaarChar (FiniteAdeleRing (𝓞 E) E) a := by
    have h_eq : IdeleGroup.ofFiniteIdele (𝓞 E) E a =
        (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm (1, a) := by
      rw [IdeleGroup.prodUnits_symm_eq_ofInfiniteIdele_mul_ofFiniteIdele, map_one, one_mul]
    rw [h_eq, coe_ideleNorm_prodUnits_symm, Units.val_one, map_one, map_one, one_mul]
  obtain ⟨h_int, h_eq⟩ :=
    integrable_and_integral_lineFiniteFactor_mul_finitePart_mul_distribHaarChar_cpow hS hprin hν hϖ
      ρ hs
  have h_fin : ∫ a, lineFiniteFactor S ν a * ω (IdeleGroup.ofFiniteIdele (𝓞 E) E a) ∂ρ =
      normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s *
        ρ.real (integralUnits (𝓞 E) E) := by
    simpa only [hω_apply, h_norm, finitePart_apply, mul_assoc, χ] using h_eq
  have h := integral_cutoffMeasure_mul_tsum_of_factor ω hω j hj hρ hF
    (by simpa only [hω_apply, mul_assoc] using hZ)
    (by simpa only [hω_apply, h_norm, finitePart_apply, mul_assoc] using h_int) u
  rw [h_fin] at h
  simpa only [hω_apply, mul_assoc] using h

/-- **Poisson's formula in Tate's integrand.** If `|x| ∑_{ξ ∈ Eˣ} F(ξ x) = ∑_{ξ ∈ Eˣ} G(ξ x')` for
every idele `x`, where `x' = (conj x)⁻¹`, then `ν_E(x) |x|^(1 - s) ∑_{ξ ∈ Eˣ} F(ξ x)` is
`ν_E(x') |x'|^s ∑_{ξ ∈ Eˣ} G(ξ x')`, for the base change `ν_E` of `ν`. -/
private theorem mul_cpow_one_sub_mul_tsum_eq_of_poisson
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {F G : IdeleGroup (𝓞 E) E → ℂ}
    (hFG : ∀ x, (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) *
        ∑' ξ : Eˣ, F (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x) =
      ∑' ξ : Eˣ, G (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹))
    (s : ℂ) (x : IdeleGroup (𝓞 E) E) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin) (QuotientGroup.mk x) : ℂ) *
        (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ (1 - s) *
        ∑' ξ : Eˣ, F (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x) =
      (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
          (QuotientGroup.mk (complexConj E • x)⁻¹) : ℂ) *
        (((ideleNorm (complexConj E • x)⁻¹ : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∑' ξ : Eˣ, G (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹) := by
  have hx := coe_ideleNorm_pos x
  have h_arg : (((ideleNorm x : ℝ≥0) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [← hFG]
  simp only [ofNormOneHom_apply_mk, map_inv, IdeleGroup.ideleDivConj_complexConj_smul,
    inv_inv, ideleNorm_smul, Units.val_inv_eq_inv_val, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.inv_cpow _ _ h_arg, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hx.ne'),
    Complex.cpow_one]
  ring

/-- **Tate's integral along a line, for every exponent.** Let `E`, `ν`, `S`, `ϖ` and `ρ` be as in
`integrable_and_integral_mul_tsum_of_lineFiniteFactor`, let `ν_E` be the base change of `ν`, and
let `μ` be a Haar measure on the ideles carried to `η × ρ` by the infinite and finite parts. Let
`F`, `G` be functions of an idele and of parameters `y₁`, `y₂` that satisfy Poisson's formula
`|x| ∑_{ξ ∈ Eˣ} F(y₁, y₂, ξ x) = ∑_{ξ ∈ Eˣ} G(y₁, y₂, ξ (conj x)⁻¹)`, and that factor through
the line factor `λ_fin` of `ν` at `S`: `F(y₁, y₂, x k) = Z(y₁, y₂, x_∞) λ_fin(x_f)` and
`G(y₁, y₂, x k') = Z'(y₁, y₂, x_∞) λ_fin(x_f)`, with `Z ν_{E,∞} |·|^s` and `Z' ν_{E,∞} |·|^s`
integrable for `Re s > 1`. Then for every idele `u` and every complex `s` Tate's integrand
`ν_E(x) |x|^s ∑_{ξ ∈ Eˣ} F(y₁, y₂, ξ x)`, with `x = a u`, is integrable over the idele classes
times `Y₁ × Y₂`, its integral `𝒵(s)` is an entire function of `s`, and for `Re s > 1`
`𝒵(s) = ν_E(k) |k|^s (∫ Z ν_{E,∞} |·|^s) L^S(s, ν) ρ(Ô^×)` and
`𝒵(1 - s) = ν_E(k') |k'|^s (∫ Z' ν_{E,∞} |·|^s) L^S(s, ν) ρ(Ô^×)`. -/
theorem integrable_and_differentiable_integral_of_poisson
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hν : ∀ v ∉ conjClosure S,
      (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).conductorExponent v = 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    {μ : Measure (IdeleGroup (𝓞 E) E)} [μ.IsHaarMeasure] {η : Measure (InfiniteAdeleRing E)ˣ}
    [SFinite η] {ρ : Measure 𝔸ᶠ[E]ˣ} [SFinite ρ] [ρ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts ρ]
    (hρ : MeasurePreserving (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E]) μ
      (η.prod ρ))
    {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁}
    {m₂ : Measure Y₂} [SFinite m₁] [SFinite m₂] {F G : Y₁ → Y₂ → IdeleGroup (𝓞 E) E → ℂ}
    (hFG : ∀ y₁ y₂ x, (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) *
        ∑' ξ : Eˣ, F y₁ y₂ (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x) =
      ∑' ξ : Eˣ, G y₁ y₂ (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹))
    {Z Z' : Y₁ × Y₂ × (InfiniteAdeleRing E)ˣ → ℂ} {k k' : IdeleGroup (𝓞 E) E}
    (hF : ∀ y₁ y₂ x, F y₁ y₂ (x * k) =
      Z (y₁, y₂, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).1) *
        lineFiniteFactor S ν (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).2)
    (hG : ∀ y₁ y₂ x, G y₁ y₂ (x * k') =
      Z' (y₁, y₂, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).1) *
        lineFiniteFactor S ν (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] x).2)
    (hZ : ∀ s : ℂ, 1 < s.re → Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing E)ˣ ↦
      Z q * (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
          (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
        (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s)
      (m₁.prod (m₂.prod η)))
    (hZ' : ∀ s : ℂ, 1 < s.re → Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing E)ˣ ↦
      Z' q * (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
          (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
        (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s)
      (m₁.prod (m₂.prod η)))
    (u : IdeleGroup (𝓞 E) E) :
    let χ := ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
    let 𝒯 : ℂ → (IdeleGroup (𝓞 E) E × Y₁) × Y₂ → ℂ := fun s p ↦
      (χ (QuotientGroup.mk (p.1.1 * u)) : ℂ) * (((ideleNorm (p.1.1 * u) : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∑' ξ : Eˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (p.1.1 * u))
    let M := (((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure μ).prod m₁).prod m₂
    (∀ s, Integrable (𝒯 s) M) ∧ Differentiable ℂ (fun s ↦ ∫ p, 𝒯 s p ∂M) ∧
      ∀ s : ℂ, 1 < s.re →
        ∫ p, 𝒯 s p ∂M = (χ (QuotientGroup.mk k) : ℂ) * (((ideleNorm k : ℝ≥0) : ℝ) : ℂ) ^ s *
          (∫ q, Z q * (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
            (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s
            ∂m₁.prod (m₂.prod η)) *
          (normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s *
            ρ.real (integralUnits (𝓞 E) E)) ∧
        ∫ p, 𝒯 (1 - s) p ∂M = (χ (QuotientGroup.mk k') : ℂ) *
          (((ideleNorm k' : ℝ≥0) : ℝ) : ℂ) ^ s *
          (∫ q, Z' q * (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂ) *
            (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : ℝ≥0) : ℝ) : ℂ) ^ s
            ∂m₁.prod (m₂.prod η)) *
          (normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s *
            ρ.real (integralUnits (𝓞 E) E)) := by
  intro χ 𝒯 M
  -- For `Re s > 1` the integral at `s` is the one of `F` in the variable `a u`.
  have h_plus (s : ℂ) (hs : 1 < s.re) := integrable_and_integral_mul_tsum_of_lineFiniteFactor hS
    hprin hν hϖ (MulEquiv.refl _) (fun _ ↦ Iff.rfl) hρ hF hs (hZ s hs) u
  -- At `1 - s` it is the one of `G` in the variable `(conj x)⁻¹ = j(a) (conj u)⁻¹`, by Poisson's
  -- formula.
  let j : IdeleGroup (𝓞 E) E ≃* IdeleGroup (𝓞 E) E :=
    (MulDistribMulAction.toMulEquiv _ (complexConj E)).trans (MulEquiv.inv _)
  have hj_apply (x : IdeleGroup (𝓞 E) E) : j x = (complexConj E • x)⁻¹ := by
    simp only [j, MulEquiv.trans_apply, MulDistribMulAction.toMulEquiv_apply, MulEquiv.inv_apply]
  have hj (x : IdeleGroup (𝓞 E) E) : j x ∈ IdeleGroup.principalSubgroup (𝓞 E) E ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 E) E := by
    rw [hj_apply, inv_mem_iff, smul_mem_principalSubgroup_iff]
  have hρj : MeasurePreserving
      (fun a ↦ ContinuousMulEquiv.prodUnits (InfiniteAdeleRing E) 𝔸ᶠ[E] (j a)) μ (η.prod ρ) :=
    hρ.comp (measurePreserving_idele_smul_inv (complexConj E) μ)
  have h_dual (s : ℂ) (p : (IdeleGroup (𝓞 E) E × Y₁) × Y₂) : 𝒯 (1 - s) p =
      (χ (QuotientGroup.mk (j p.1.1 * (complexConj E • u)⁻¹)) : ℂ) *
        (((ideleNorm (j p.1.1 * (complexConj E • u)⁻¹) : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∑' ξ : Eˣ, G p.1.2 p.2
          (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (j p.1.1 * (complexConj E • u)⁻¹)) := by
    rw [hj_apply, ← mul_inv, ← smul_mul']
    exact mul_cpow_one_sub_mul_tsum_eq_of_poisson hprin (hFG p.1.2 p.2) s (p.1.1 * u)
  have h_minus (s : ℂ) (hs : 1 < s.re) :=
    integrable_and_integral_mul_tsum_of_lineFiniteFactor hS hprin hν hϖ j hj hρj hG hs (hZ' s hs)
      (complexConj E • u)⁻¹
  have h_minus_int (s : ℂ) (hs : 1 < s.re) : Integrable (𝒯 (1 - s)) M := by
    rw [funext (h_dual s)]
    exact (h_minus s hs).1
  -- In `s` the integral is a Mellin transform, with `|a u|` as the variable.
  have ha (p : (IdeleGroup (𝓞 E) E × Y₁) × Y₂) : 0 < ((ideleNorm (p.1.1 * u) : ℝ≥0) : ℝ) :=
    coe_ideleNorm_pos _
  have h_mellin (s : ℂ) : 𝒯 s = fun p ↦ ((χ (QuotientGroup.mk (p.1.1 * u)) : ℂ) *
      ∑' ξ : Eˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (p.1.1 * u))) *
      (((ideleNorm (p.1.1 * u) : ℝ≥0) : ℝ) : ℂ) ^ s :=
    funext fun p ↦ mul_right_comm _ _ _
  have h_real (σ : ℝ) (h : Integrable (𝒯 σ) M) : Integrable (fun p ↦
      ((χ (QuotientGroup.mk (p.1.1 * u)) : ℂ) *
        ∑' ξ : Eˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (p.1.1 * u))) *
      ((((ideleNorm (p.1.1 * u) : ℝ≥0) : ℝ) ^ σ : ℝ) : ℂ)) M := by
    simpa only [h_mellin, Complex.ofReal_cpow (ha _).le] using h
  have h_top := ((eventually_gt_atTop (1 : ℝ)).mono fun σ (hσ : 1 < σ) ↦
    h_real σ (h_plus σ (by simpa using hσ)).1).frequently
  have h_bot := ((eventually_lt_atBot (0 : ℝ)).mono fun σ (hσ : σ < 0) ↦ by
    have h := h_minus_int ((1 - σ : ℝ) : ℂ) (by simp; linarith)
    rw [show (1 : ℂ) - ((1 - σ : ℝ) : ℂ) = σ by push_cast; ring] at h
    exact h_real σ h).frequently
  obtain ⟨h_int, h_diff⟩ := integrable_and_differentiable_integral_mul_cpow ha h_bot h_top
  refine ⟨fun s ↦ by rw [h_mellin]; exact h_int s, by simpa only [h_mellin] using h_diff,
    fun s hs ↦ ⟨(h_plus s hs).2, ?_⟩⟩
  rw [funext (h_dual s)]
  exact (h_minus s hs).2

end TauCeti.GlobalNumberFields.HeckeCharacter
