/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Modulus

/-!
# Integrals of theta kernels modulo an ideal, as linear forms of the archimedean datum

Let `E` be a CM field with Weil data `W`, `S` and `T` hermitian spaces with adelic frames of signs
`s` and `s′`, and `θ` a bounded form on the space of data of `Hom(S, T)` invariant under the
rational vectors. Fix a conjugation-free modulus `𝔪` and a function `Ψ` of matrices over
`Ô / 𝔪 Ô`. The datum `v ⊗ (lift Ψ · vac)` modulo `𝔪` (`TauCeti.WeilData.modDatum`) still depends on
a Fock vector `v` at the infinite places. An integral of the theta kernel of this datum over one of
the two groups, with the other variable fixed, is a linear form of `v`:

* over `G(s′)`, if the constant function `1` decays rapidly there, for instance if `T` is definite:
  the integral is a continuous linear form of `v`
  (`TauCeti.WeilData.exists_continuousLinearMap_thetaIntegral_modDatum`);
* over `G(s)`, if `𝔪 ≠ 𝒪_E` and `Ψ` is supported on left invertible matrices: the kernel decays
  rapidly if `v` is the Fock vector of a polynomial `P`
  (`TauCeti.WeilData.hasRapidDecay_modKernel`), and the integral is a linear form of `P`
  (`TauCeti.WeilData.exists_linearMap_eq_integral_modKernel`).

So an identity between two such integrals is an identity between two linear forms, and it is enough
to prove it for archimedean data that span.

Against a function of rapid decay on `G(s)`, the kernel is integrable for every finite measure
(`TauCeti.WeilData.integrable_mul_modKernel`); in particular, if `𝔪 ≠ 𝒪_E`, so is the product
of a kernel modulo `𝔪` whose datum is supported on left invertible matrices with any kernel of the
same source (`TauCeti.WeilData.integrable_modKernel_mul_modKernel`).

## Attribution

Adapted from `New.Rows.exists_clm_eq_thetaIntegral_modDatum` and
`New.Rows.exists_linearMap_eq_integral_modKernel` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. There `T` is the standard definite space
in the first statement, the function `Ψ` in the second is one of a pair of matched functions, and
the measures are the quotient measures. The integrability of products of kernels is adapted from
`New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul` in
`src/New/OneLift/ComparisonOperator/OneExchange.lean` of the same repository and commit, where the
first kernel has the datum `χ ∘ det` of the standard definite space.
-/

public section

open MeasureTheory NumberField Matrix IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'} {𝔪 : Modulus E}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- **Theta integrals of data modulo `𝔪` are continuous in the Fock vector.** Let `ν` be a finite
measure on `G(s′)`, let the constant function `1` decay rapidly there, as it does if `T` is definite
(`FramedHermitianSpace.hasRapidDecay_iff_of_definite`), and let `Ψ` be a function on `n′ × n`
matrices over `Ô / 𝔪 Ô`. For each `g`, the theta integral at `g` of the datum `v ⊗ (lift Ψ · vac)`
is a continuous linear form of the Fock vector `v`. -/
theorem exists_continuousLinearMap_thetaIntegral_modDatum
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ) (h𝔪 : 𝔪.IsConjFree)
    [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    (ν : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure ν]
    (hT : T.HasRapidDecay (1 : adelicUnitaryGroup E s' → ℂ))
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    ∃ L : adelicUnitaryGroup E s →
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ] ℂ,
      ∀ v g, (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral ν (W.modDatum h𝔪 Ψ v) g = L g v := by
  obtain ⟨L, hL⟩ :=
    (W.pairThetaKernel a b h₄ h₇ hθ).exists_continuousLinearMap_thetaIntegral ν hT
  -- The datum is `v` inserted into a fixed datum `f₀`, which is continuous and linear in `v`.
  let f₀ := W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
    (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero 𝔪.finitePart_ne_bot Ψ)
    (W.dataVacuum _)
  refine ⟨fun g ↦ L g ∘L (W.realIntegrated _).flip f₀, fun v g ↦ ?_⟩
  rw [hL, modDatum_def]
  simp [f₀]

/-- **Integrals of kernels modulo `𝔪` are linear in the polynomial.** Under the hypotheses of
`TauCeti.WeilData.hasRapidDecay_modKernel`, for a finite measure `ν` on `G(s)` and a point `h`, the
integral `∫ θ_{a,b}[Ψ, P](g, h) dν(g)` is a linear form of the polynomial `P`. -/
theorem exists_linearMap_eq_integral_modKernel
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    (ν : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure ν] (h : adelicUnitaryGroup E s') :
    ∃ ℓ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ,
      ∀ P, ℓ P = ∫ g, W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) ∂ν := by
  -- The kernels decay rapidly, so they are bounded, hence integrable.
  have h_int (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
      Integrable (fun g ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h)) ν := by
    obtain ⟨C, hC⟩ :=
      (hasRapidDecay_iff S).1 (W.hasRapidDecay_modKernel h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ P h) 0
    exact .of_bound (by fun_prop : Continuous _).aestronglyMeasurable C
      (.of_forall fun g ↦ by simpa using hC g)
  exact ⟨{ toFun P := ∫ g, W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) ∂ν
           map_add' P Q := by
             simp only [modKernel_add_right, integral_add (h_int P) (h_int Q)]
           map_smul' c P := by
             simp only [modKernel_smul_right, integral_const_mul, RingHom.id_apply, smul_eq_mul] },
    fun _ ↦ rfl⟩

/-- **Kernels modulo `𝔪` are integrable against functions of rapid decay.** For a bounded form `θ`
invariant under the rational vectors of `Hom(S, T)`, a finite measure `ν` on `G(s)` and an almost
everywhere strongly measurable function `F` of rapid decay on `G(s)`, the function
`g ↦ F(g) θ_{a,b}[Ψ, P](g, h)` is integrable. -/
theorem integrable_mul_modKernel
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ) (h𝔪 : 𝔪.IsConjFree)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    (ν : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure ν] {F : adelicUnitaryGroup E s → ℂ}
    (hF : S.HasRapidDecay F) (hFm : AEStronglyMeasurable F ν)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s') :
    Integrable (fun g ↦ F g * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h)) ν :=
  ((W.pairThetaKernel a b h₄ h₇ hθ).integrable_theta_omega_mul ν hF hFm
    (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P)) h).congr
      (.of_forall fun _ ↦ by
        simp only [pairThetaKernel_theta, pairThetaKernel_omega, modKernel_apply, pairTheta_apply]
        exact mul_comm _ _)

/-- **Products of kernels are integrable.** Let `θ`, `θ′` be bounded forms invariant under the
rational vectors of `Hom(S, T)` and `Hom(S, T′)`, `𝔪 ≠ 𝒪_E` and `𝔪′` conjugation-free moduli, and
`Ψ` a function on `n′ × n` matrices modulo `𝔪` supported on matrices with a left inverse. For
every finite measure on `G(s)`, the function
`g ↦ θ_{a,b}[Ψ, P](g, h) θ′_{a′,b′}[Ψ′, P′](g, h′)` is integrable, as the first factor decays
rapidly. -/
theorem integrable_modKernel_mul_modKernel {n'' : Type*} [Fintype n''] [DecidableEq n'']
    {s'' : n'' → ℤˣ} {T' : FramedHermitianSpace E s''}
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    {θ' : W.spaceOfData (pairSigns s'' s) →L[ℂ] ℂ}
    (hθ' : ReproducingModel.IsLatticeInvariant (S.hom T').rationalVectors θ')
    (a' b' : normOneAutomorphicCharacters E) {𝔪' : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (h𝔪_ne : 𝔪.support.Nonempty) (h𝔪' : 𝔪'.IsConjFree)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1)
    (Ψ' : (n'' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪'.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (P' : MvPolynomial (InfinitePlace E × n'' × n) ℂ)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    (ν : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure ν] (h : adelicUnitaryGroup E s')
    (h' : adelicUnitaryGroup E s'') :
    Integrable (fun g ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) *
      W.modKernel a' b' h₄ h₇ θ' h𝔪' Ψ' P' (g, h')) ν :=
  W.integrable_mul_modKernel h₄ h₇ a' b' hθ' h𝔪' ν
    (W.hasRapidDecay_modKernel h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ P h)
    (by fun_prop : Continuous fun g ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h)).aestronglyMeasurable
    Ψ' P' h'

end TauCeti.WeilData
