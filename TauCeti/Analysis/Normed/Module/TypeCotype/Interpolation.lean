/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Interpolation of type constants

Finite synthesis `x ↦ ∑ i, zᵢ • xᵢ`, with independent coefficients `zᵢ` of law `ν`, is
complex-linear from the counting `ℓᵖ` space of `E`-valued tuples to the Bochner space `Lˢ(E)` of
the product law, and its operator norm at length `n` is the type constant `typeAt E ν p s n`.
The Riesz–Thorin theorem therefore interpolates type constants geometrically: for `0 < θ < 1` and

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / s = (1 - θ) / s₀ + θ / s₁`,

the bounds `τᵛ(p₀; s₀) ≤ M₀` and `τᵛ(p₁; s₁) ≤ M₁` give `τᵛ(p; s) ≤ M₀ ^ (1 - θ) * M₁ ^ θ`, at
each length (`TauCeti.TypeCotype.typeAt_le_rpow_mul_rpow`) and uniformly
(`TauCeti.TypeCotype.tau_le_rpow_mul_rpow`).

In particular, on a complex normed space, the synthesis operator for a probability law
supported in the closed unit ball has norm at most one from finite `ℓ¹` into `L∞`.
Interpolating this with its `ℓ² → L²` bound gives an `ℓᵖ → Lᵖ'` bound of size
`C ^ (2 / p')`, for `1 ≤ p ≤ 2`. Consequently this also bounds the type constant at every
moment at most `p'`. Both endpoints are included, and completeness is not needed.

The coefficient field may be real or complex, provided its action commutes with complex
scalars. In particular the result applies to real signs on a complex normed space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 55–56 and 59–62.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §2.2.a.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E]
  [SMulCommClass 𝕜 ℂ E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q s : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

private def synthesis (ν : Measure 𝕜) (n : ℕ) :
    SimpleFunc (Fin n) E →ₗ[ℂ] ((Fin n → 𝕜) →ₘ[Measure.pi fun _ ↦ ν] E) where
  toFun f := AEEqFun.mk (fun z ↦ ∑ i, z i • f i)
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (measurable_pi_apply i).stronglyMeasurable.smul_const (f i)).aestronglyMeasurable
  map_add' f g := by
    rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
    exact Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, AEEqFun.smul_mk, AEEqFun.mk_eq_mk]
    exact Filter.Eventually.of_forall fun z ↦ by simp [smul_comm, Finset.smul_sum]

omit [IsProbabilityMeasure ν] in
private theorem eLpNorm_synthesis (f : SimpleFunc (Fin n) E) (r : ℝ≥0∞) :
    eLpNorm (synthesis ν n f) r (Measure.pi fun _ ↦ ν) = lawNorm ν r (fun i ↦ f i) := by
  rw [synthesis, LinearMap.coe_mk, AddHom.coe_mk, lawNorm_def]
  exact eLpNorm_aeeqFun _

section General

variable {p₀ p₁ s₀ s₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} {M₀ M₁ : ℝ≥0}

omit [IsProbabilityMeasure ν] in
/-- A fixed-length type bound is a bound for the synthesis operator on the counting `ℓᵖ`
space. -/
private theorem eLpNorm_synthesis_le [Fact (1 ≤ p)] (h : typeAt E ν p s n ≤ M₀)
    (x : SimpleFunc (Fin n) E) :
    eLpNorm (synthesis ν n x) s (Measure.pi fun _ ↦ ν) ≤ M₀ * eLpNorm x p Measure.count := by
  rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm]
  exact (lawNorm_le_typeAt_mul _).trans (mul_le_mul_left h _)

omit [IsProbabilityMeasure ν] in
/-- **Interpolation of type constants at a fixed length.** For a complex normed space and a
coefficient law whose field acts compatibly, type bounds `M₀` at `(p₀, s₀)` and `M₁` at
`(p₁, s₁)` give the bound `M₀ ^ (1 - θ) * M₁ ^ θ` at the interpolated sequence exponent `p`
and moment `s`. -/
theorem typeAt_le_rpow_mul_rpow [SigmaFinite ν] (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (h₀ : typeAt E ν p₀ s₀ n ≤ M₀) (h₁ : typeAt E ν p₁ s₁ n ≤ M₁) :
    typeAt E ν p s n ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have : Fact (1 ≤ p) :=
    ⟨one_le_of_inv_eq Fact.out Fact.out (Set.Ioo_subset_Icc_self hθ) hp⟩
  refine typeAt_le_iff.mpr fun x ↦ ?_
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hs₀ hs₁ hθ hp hs
    (eLpNorm_synthesis_le h₀) (eLpNorm_synthesis_le h₁) (SimpleFunc.ofFinite x)
  rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm] at key
  simpa only [SimpleFunc.ofFinite, SimpleFunc.coe_mk] using key

omit [IsProbabilityMeasure ν] in
/-- **Interpolation of type constants.** For a complex normed space and a coefficient law whose
field acts compatibly, uniform type bounds `M₀` at `(p₀, s₀)` and `M₁` at `(p₁, s₁)` give the
uniform bound `M₀ ^ (1 - θ) * M₁ ^ θ` at the interpolated sequence exponent `p` and moment `s`. -/
theorem tau_le_rpow_mul_rpow [SigmaFinite ν] (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (h₀ : tau E ν p₀ s₀ ≤ M₀) (h₁ : tau E ν p₁ s₁ ≤ M₁) :
    tau E ν p s ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) := by
  rw [tau_def]
  exact iSup_le fun n ↦ typeAt_le_rpow_mul_rpow hs₀ hs₁ hθ hp hs
    ((typeAt_le_tau n).trans h₀) ((typeAt_le_tau n).trans h₁)

end General

/-- Interpolating the length-`n` type-two bound with the type-one bound gives a type-`p`
bound at every moment at most the conjugate exponent `q`. The coefficient law need only
be supported in the closed unit ball. -/
theorem typeAt_le_rpow_of_typeAt_two_le [p.HolderConjugate q]
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 2 ≤ q) (hs : s ≤ q)
    (hC : typeAt E ν 2 2 n ≤ C) :
    typeAt E ν p s n ≤ (C : ℝ≥0∞) ^ (2 * (q⁻¹).toReal) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have h₀ (f : SimpleFunc (Fin n) E) :
      eLpNorm (synthesis ν n f) ∞ (Measure.pi fun _ ↦ ν) ≤
        (1 : ℝ≥0) * eLpNorm f 1 Measure.count := by
    rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, ENNReal.coe_one]
    exact typeAt_le_iff.mp (typeAt_one_le_one_of_ae_norm_le_one hν) (fun i ↦ f i)
  have h₁ (f : SimpleFunc (Fin n) E) :
      eLpNorm (synthesis ν n f) 2 (Measure.pi fun _ ↦ ν) ≤
        C * eLpNorm f 2 Measure.count := by
    rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm]
    exact typeAt_le_iff.mp hC (fun i ↦ f i)
  refine typeAt_le_iff.mpr fun x ↦ ?_
  have h := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (p := p) (q := q) h₀ h₁ hq
    (SimpleFunc.ofFinite x)
  rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm] at h
  have hexp : 0 ≤ 2 * (q⁻¹).toReal := by positivity
  simp only [NNReal.one_rpow, one_mul, ENNReal.coe_rpow_of_nonneg C
    hexp, SimpleFunc.ofFinite, SimpleFunc.coe_mk] at h
  exact (lawNorm_mono_exponent hs x).trans h

/-- A uniform type-two bound `C` implies a type-`p` bound `C ^ (2 / q)` at every moment
at most `q`, where `p` and `q ≥ 2` are conjugate. -/
theorem tau_le_rpow_of_tau_two_le [p.HolderConjugate q]
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 2 ≤ q) (hs : s ≤ q)
    (hC : tau E ν 2 2 ≤ C) :
    tau E ν p s ≤ (C : ℝ≥0∞) ^ (2 * (q⁻¹).toReal) := by
  rw [tau_def]
  exact iSup_le fun n ↦ typeAt_le_rpow_of_typeAt_two_le hν hq hs
    ((typeAt_le_tau n).trans hC)

end TauCeti.TypeCotype
