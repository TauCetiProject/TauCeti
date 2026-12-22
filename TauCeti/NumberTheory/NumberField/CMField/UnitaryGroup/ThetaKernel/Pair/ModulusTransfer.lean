/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TameModulus

/-!
# Identities of theta integrals modulo an ideal from identities on the completions

Let `𝔪` be a conjugation-free modulus of a CM field with set `S` of finite places, and let `ν` be a
character of the norm-one ideles that is tame for `(𝔪, χ)`. Suppose that for all functions `Φ₀`,
`Ψ₀` matched over `∏_{v ∈ S} 𝒪_v` for the local character of `ν`, the theta integral of the local
datum of `Φ₀` is `c` times that of the local datum of `Ψ₀`. Then the same holds for the data modulo
`𝔪` of all functions matched modulo `𝔪` for `χ`.

## Main results

* `TauCeti.WeilData.rel_modDatum_of_localDatum`: a relation between local data of matched functions
  on the completions gives the same relation between data modulo `𝔪`.
* `TauCeti.WeilData.thetaIntegral_modDatum_eq_smul_of_localDatum`: in particular, an identity of
  theta integrals on the completions gives the identity modulo `𝔪`.

## References

Adapted from the last step of `New.Exchange.exchange_theorem` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix

namespace TauCeti.WeilData

open GlobalNumberFields GlobalNumberFields.HeckeCharacter ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {n a b : Type*} [Fintype n] [DecidableEq n] [Fintype a]
  [DecidableEq a] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {u : b → ℤˣ}
  {X : FramedHermitianSpace E s} {V : FramedHermitianSpace E t} {V' : FramedHermitianSpace E u}
  (σ : b ⊕ a ≃ n)
  (x : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
  (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s u)))

/-- **Relations between data pass from the completions to a modulus.** Let `𝔪` be a
conjugation-free modulus with set `S` of finite places and `ν` tame for `(𝔪, χ)`. If a relation
`R` holds between the local data `(x, Φ₀)` and `(y, Ψ₀)` for all `Φ₀`, `Ψ₀` matched over
`∏_{v ∈ S} 𝒪_v` for the local character of `ν`, then it holds between the data `(x, Φ₁)` and
`(y, Ψ₁)` modulo `𝔪` for all `Φ₁`, `Ψ₁` matched modulo `𝔪` for `χ`. Matching refers to the
splitting `σ` of the index set. -/
theorem rel_modDatum_of_localDatum {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
    {χ : (𝓞 E ⧸ 𝔪.finitePart)ˣ →* Circle} (h : Φ.IsTameFor 𝔪.finitePart ν d χ)
    {R : W.spaceOfData (pairSigns t s) → W.spaceOfData (pairSigns s u) → Prop}
    (hloc : ∀ (Φ₀ : LocallyConstant.compactlySupported ℂ
          (a × n → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ)
        (Ψ₀ : LocallyConstant.compactlySupported ℂ
          (n × b → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ),
      (piIntegers E (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
        (semilocalIntegerCharacter 𝔪.support.finite_toSet ν)
        (fun z ↦ Φ₀.val fun i ↦ z i.1 (σ.symm i.2)) (fun z ↦ Ψ₀.val fun i ↦ z (σ.symm i.1) i.2) →
      R (W.localDatum (pairSigns t s) h𝔪.indicatorOne_support_mul_star_eq_zero
          (readsAt_restrictAt 𝔪.support.finite_toSet) Φ₀ x)
        (W.localDatum (pairSigns s u) h𝔪.indicatorOne_support_mul_star_eq_zero
          (readsAt_restrictAt 𝔪.support.finite_toSet) Ψ₀ y))
    {Φ₁ : Matrix a n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    {Ψ₁ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E
        𝔪.finitePart)).AreMatrixPartners
        ((quotientCompletedIdealMulChar E h.ne_bot χ).domRestrict ⊤)
      (fun z ↦ Φ₁ (z.submatrix id σ.symm)) (fun z ↦ Ψ₁ (z.submatrix σ.symm id))) :
    R (W.modDatum (ε := pairSigns t s) h𝔪 (fun r ↦ Φ₁ (of (Function.curry r))) x)
      (W.modDatum (ε := pairSigns s u) h𝔪 (fun r ↦ Ψ₁ (of (Function.curry r))) y) := by
  rw [W.modDatum_eq_localDatum, W.modDatum_eq_localDatum]
  refine hloc _ _ ?_
  have hS (v) : v ∈ 𝔪.support ↔ 𝔪.finitePart ≤ v.asIdeal :=
    (𝔪.mem_support_iff v).trans Ideal.dvd_iff_le
  convert h.areMatrixPartners_piIntegersQuotientLift hS (fun v hv ↦ h𝔪.conjPlace_notMem hv) hm
    using 1
  · ext z
    rw [piIntegersQuotientLift_apply, piIntegersQuotientLift_apply,
      Subring.matrixLift_submatrix _ _ Φ₁ Function.surjective_id σ.symm.surjective]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id]
  · ext z
    rw [piIntegersQuotientLift_apply, piIntegersQuotientLift_apply,
      Subring.matrixLift_submatrix _ _ Ψ₁ σ.symm.surjective Function.surjective_id]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id]

variable {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μV : Measure (adelicUnitaryGroup E t))
  {θ' : W.spaceOfData (pairSigns s u) →L[ℂ] ℂ}
  (hθ' : IsLatticeInvariant (V'.hom X).rationalVectors θ')
  [MeasurableSpace (adelicUnitaryGroup E u)] (μV' : Measure (adelicUnitaryGroup E u))
  (γ₁ γ₂ δ₁ δ₂ : normOneAutomorphicCharacters E)

/-- **Exchange identities pass from the completions to a modulus.** Let `𝔪` be a conjugation-free
modulus with set `S` of finite places and `ν` tame for `(𝔪, χ)`. If the theta integral over `V` of
the local datum `(x, Φ₀)` is `c` times the theta integral over `V'` of the local datum `(y, Ψ₀)` for
all `Φ₀`, `Ψ₀` matched over `∏_{v ∈ S} 𝒪_v` for the local character of `ν`, then the theta integral
over `V` of the datum `(x, Φ₁)` modulo `𝔪` is `c` times that of `(y, Ψ₁)` over `V'` for all `Φ₁`,
`Ψ₁` matched modulo `𝔪` for `χ`. Matching refers to the splitting `σ` of the index set. -/
theorem thetaIntegral_modDatum_eq_smul_of_localDatum {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
    {χ : (𝓞 E ⧸ 𝔪.finitePart)ˣ →* Circle} (h : Φ.IsTameFor 𝔪.finitePart ν d χ) {c : ℂ}
    (hloc : ∀ (Φ₀ : LocallyConstant.compactlySupported ℂ
          (a × n → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ)
        (Ψ₀ : LocallyConstant.compactlySupported ℂ
          (n × b → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ),
      (piIntegers E (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
        (semilocalIntegerCharacter 𝔪.support.finite_toSet ν)
        (fun z ↦ Φ₀.val fun i ↦ z i.1 (σ.symm i.2)) (fun z ↦ Ψ₀.val fun i ↦ z (σ.symm i.1) i.2) →
      (W.pairThetaKernel γ₁ γ₂ h₄ h₇ hθ).thetaIntegral μV
          (W.localDatum (pairSigns t s) h𝔪.indicatorOne_support_mul_star_eq_zero
            (readsAt_restrictAt 𝔪.support.finite_toSet) Φ₀ x) =
        c • (W.pairThetaKernel δ₁ δ₂ h₄ h₇ hθ').swap.thetaIntegral μV'
          (W.localDatum (pairSigns s u) h𝔪.indicatorOne_support_mul_star_eq_zero
            (readsAt_restrictAt 𝔪.support.finite_toSet) Ψ₀ y))
    {Φ₁ : Matrix a n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    {Ψ₁ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E
        𝔪.finitePart)).AreMatrixPartners
        ((quotientCompletedIdealMulChar E h.ne_bot χ).domRestrict ⊤)
      (fun z ↦ Φ₁ (z.submatrix id σ.symm)) (fun z ↦ Ψ₁ (z.submatrix σ.symm id))) :
    (W.pairThetaKernel γ₁ γ₂ h₄ h₇ hθ).thetaIntegral μV
        (W.modDatum (ε := pairSigns t s) h𝔪 (fun r ↦ Φ₁ (of (Function.curry r))) x) =
      c • (W.pairThetaKernel δ₁ δ₂ h₄ h₇ hθ').swap.thetaIntegral μV'
        (W.modDatum (ε := pairSigns s u) h𝔪 (fun r ↦ Ψ₁ (of (Function.curry r))) y) :=
  W.rel_modDatum_of_localDatum
    (R := fun f g ↦ (W.pairThetaKernel γ₁ γ₂ h₄ h₇ hθ).thetaIntegral μV f =
      c • (W.pairThetaKernel δ₁ δ₂ h₄ h₇ hθ').swap.thetaIntegral μV' g) σ x y h𝔪 h hloc hm

end TauCeti.WeilData
