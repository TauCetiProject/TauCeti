/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.FiniteTateIntegral
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalUnfolding
import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar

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

This is meant to be applied to the theta values of a pair of hermitian spaces along an isotropic
line, on data that are ramified at `S`, which are expected to factor in this way; for `Re s > 1` it
would then express the constant term of a theta integral along such a line through `L^S(s, ν)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.integrable_and_integral_mul_tsum_of_lineFiniteFactor`:
  the convergence and the value of Tate's integral for `Re s > 1`.

## References

Adapted from `New.Exchange.integral_zetaIntegrand_of_one_lt` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `F` is the theta value along the line of
the plane datum of a pair of hermitian spaces, `s` is real, and `j(a)` is `a` or `(conj a)⁻¹`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory Measure NumberField NumberField.IsCMField
open scoped NNReal NumberField.AdeleRing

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

end TauCeti.GlobalNumberFields.HeckeCharacter
