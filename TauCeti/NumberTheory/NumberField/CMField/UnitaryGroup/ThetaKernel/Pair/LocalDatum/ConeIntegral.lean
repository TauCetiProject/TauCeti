/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LocalDatum
public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel.ConeIntegral

/-!
# Theta integrals of cone integrals

Let `h` be a mixed model from a Fock space `𝓕(ε')` to the Fock space of the real coordinates of
`Hom(S, T)`, and let `C_z(v) = ∫ c_z(k, a) dκ(k) d^×a` be the cone integral of a Fock vector `v`
of finite moments for `z > 0` (`TauCeti.Fock.MixedModel.coneIntegral`), the integral over a compact
space `K` and the cone `Φ' → ℂˣ`, for a finite type `Φ'`, of the cone integrand `c_z(k, a)`. For
a function `Ψ` supported on the `m × n` matrices `x` with `L xᵀ = 1` for some `L`, and a finite
measure `μ` on `G(t)`, the theta integral of the local datum of `C_z(v)` is the integral over
`K × (Φ' → ℂˣ)` of the theta integrals of the local data of the cone integrand, and the integral
over `G(t) × K × (Φ' → ℂˣ)` of the theta kernel on them.

## Main results

* `TauCeti.WeilData.integrable_pairTheta_localDatum_coneIntegrand`: the theta kernel of the cone
  integrand is integrable over `G(t) × K × (Φ' → ℂˣ)`.
* `TauCeti.WeilData.localThetaIntegral_coneIntegral_eq_integral_prod`: the theta integral of
  `C_z(v)` is the integral of the theta kernel over `G(t) × K × (Φ' → ℂˣ)`.
* `TauCeti.WeilData.localThetaIntegral_coneIntegral`: the theta integral of `C_z(v)` is the
  integral over `K × (Φ' → ℂˣ)` of the theta integrals of the cone integrand.

## References

Adapted from `New.Exchange.integrable_coneKernel` and `New.Exchange.integral_coneKernel` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the mixed model is that of the real
terms along a line, `K` is the maximal compact subgroup of a unitary group and `Ψ` a standard row
datum; here they are arbitrary.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ENNReal NNReal NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  (a : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure μ]
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
  [Nontrivial F] {Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
  (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
  {ι' q Φ' K : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype q] [DecidableEq q] [Fintype Φ']
  {ε' : ι' → ℤˣ} (hM : Fock.MixedModel q ε' (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
  {emb : (Φ' → ℂ) → (q → ℂ)} (hemb_meas : Measurable emb) {c : ℝ≥0}
  (hemb_norm : ∀ x, ‖x‖ₑ ≤ c * ‖emb x‖ₑ)
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (κ : Measure K) [IsFiniteMeasure κ] {χ : K → ℂ} {u : K → Fock.unitaryGroup ε'} (hχ : Continuous χ)
  (hu : Continuous u) (w : Φ' → ℤ) {z : ℝ} (hz : 0 < z) {v : Fock.FockSpace ε'}
  (hv : Fock.HasFiniteMoments v)

include hθ hΨ hemb_meas hemb_norm hχ hu hz hv in
/-- **The theta kernel of the cone integrand is integrable.** Let `Ψ` be supported on `m × n`
matrices `x` with `L xᵀ = 1` for some `L`, `μ` a finite measure on `G(t)`, `κ` a finite measure on
the compact space `K`, `z > 0` and `v` a Fock vector of finite moments. Then for all characters `a`
and `a'` the function `θ(ω_{a,a'}(g, x) D(c_z(k, b), Ψ))` of `(x, (k, b))` is integrable over
`G(t) × K × (Φ' → ℂˣ)`. -/
theorem integrable_pairTheta_localDatum_coneIntegrand (a' : normOneAutomorphicCharacters E)
    (g : adelicUnitaryGroup E s) :
    Integrable (fun p : adelicUnitaryGroup E t × K × (Φ' → ℂˣ) ↦
      W.pairTheta a a' h₄ h₇ θ
        (W.localDatum (pairSigns t s) hc h Ψ (hM.coneIntegrand emb χ u w z v p.2)) (g, p.1))
      (μ.prod (κ.prod (Measure.pi fun _ : Φ' ↦ TauCeti.complexUnitsMultHaar))) :=
  W.integrable_pairTheta_localDatum a a' h₄ h₇ hθ μ hc h hΨ
    (hM.stronglyMeasurable_coneIntegrand emb hemb_meas hχ.stronglyMeasurable
      hu.stronglyMeasurable w z v).aestronglyMeasurable
    (hM.lintegral_moment_coneIntegrand_ne_top emb κ hemb_norm hχ hu w hz hv) g

include hΨ hemb_meas hemb_norm hχ hu hz hv in
/-- **The theta integral of a cone integral, over the product.** Let `Ψ` be supported on `m × n`
matrices `x` with `L xᵀ = 1` for some `L`, `μ` a finite measure on `G(t)`, `κ` a finite measure on
the compact space `K`, `z > 0` and `v` a Fock vector of finite moments. Then the theta integral of
the local datum of the cone integral `C_z(v)` at `g` is the integral of
`θ(ω_{a,a}(g, x) D(c_z(k, b), Ψ))` over `(x, (k, b)) ∈ G(t) × K × (Φ' → ℂˣ)`. -/
theorem localThetaIntegral_coneIntegral_eq_integral_prod (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (hM.coneIntegral emb κ χ u w z v) g =
      ∫ p : adelicUnitaryGroup E t × K × (Φ' → ℂˣ),
        W.pairTheta a a h₄ h₇ θ
          (W.localDatum (pairSigns t s) hc h Ψ (hM.coneIntegrand emb χ u w z v p.2)) (g, p.1)
          ∂μ.prod (κ.prod (Measure.pi fun _ : Φ' ↦ TauCeti.complexUnitsMultHaar)) := by
  rw [Fock.MixedModel.coneIntegral_def]
  exact W.localThetaIntegral_integral_eq_integral_prod a h₄ h₇ hθ μ hc h hΨ
    (hM.stronglyMeasurable_coneIntegrand emb hemb_meas hχ.stronglyMeasurable
      hu.stronglyMeasurable w z v).aestronglyMeasurable
    (hM.lintegral_moment_coneIntegrand_ne_top emb κ hemb_norm hχ hu w hz hv) g

include hΨ hemb_meas hemb_norm hχ hu hz hv in
/-- **The theta integral of a cone integral** is the integral of the theta integrals of the cone
integrand. Let `Ψ` be supported on `m × n` matrices `x` with `L xᵀ = 1` for some `L`, `μ` a finite
measure on `G(t)`, `κ` a finite measure on the compact space `K`, `z > 0` and `v` a Fock vector of
finite moments. Then `I(C_z(v), Ψ)(g) = ∫ I(c_z(k, b), Ψ)(g) dκ(k) d^×b`. -/
theorem localThetaIntegral_coneIntegral (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (hM.coneIntegral emb κ χ u w z v) g =
      ∫ p, W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (hM.coneIntegrand emb χ u w z v p) g
        ∂κ.prod (Measure.pi fun _ : Φ' ↦ TauCeti.complexUnitsMultHaar) := by
  rw [Fock.MixedModel.coneIntegral_def]
  exact W.localThetaIntegral_integral a h₄ h₇ hθ μ hc h hΨ
    (hM.stronglyMeasurable_coneIntegrand emb hemb_meas hχ.stronglyMeasurable
      hu.stronglyMeasurable w z v).aestronglyMeasurable
    (hM.lintegral_moment_coneIntegrand_ne_top emb κ hemb_norm hχ hu w hz hv) g

end WeilData

end TauCeti
