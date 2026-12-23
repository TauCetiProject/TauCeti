/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Poisson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.LineIwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ConstantTerm.Center
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.ZeroSlice

/-!
# Constant terms of theta integrals as Tate integrals

Let `A` split a framed hermitian space `S′` over `S` and `X` split `T′` over `T`, both along one
isotropic line, with `S` of even rank `|n|` and `T` of rank `|m|`. The constant term along `A` of
the theta integral of a target-bounded datum `f` of the pair `(S′, T′)`, at a Levi point
`m_A(u, g)`, unfolds to the integral over ideles `x` modulo `E^×`, points `h` of `G(t)` modulo the
rational points and the maximal compact subgroup of `G(t′)` of a sum of theta values along the line.
For the characters `ν⁻¹ υ_1^{|n|/2 + 1}` this is Tate's integral `𝒵(r)` at `r = |m| - |n|/2 + 1`,
with the character `ν_E |·|^r` of the ideles. It applies to the plane data, for which the term of
the zero vector vanishes.

## Main definitions

* `TauCeti.IsotropicSplitting.zetaIntegrand`: the integrand of Tate's integral `𝒵(r)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_constantTerm_thetaIntegral_eq_smul_integral`: the constant term
  of the theta integral of a target-bounded datum with vanishing `CT_0` is a nonzero constant times
  Tate's integral.
* `TauCeti.WeilData.exists_planeConstantTerm_eq_smul_integral`: the case of a plane datum.

## Attribution

Ported from `New.Exchange.zetaIntegrand` and `New.Exchange.exists_planeConstantTerm_eq_integral` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the theta functionals and the measures
are fixed and the datum is a plane datum; here they are parameters, the datum is any target-bounded
one, and target-boundedness of the plane datum is a hypothesis.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis, Princeton
  (1950), in Cassels and Fröhlich (eds.), *Algebraic Number Theory* (1967), for the integral `𝒵(r)`.
* S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram Unit)
  (X : IsotropicSplitting T'.gram T.gram Unit) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range))
  (μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)


section Integrand

variable (ν : normOneAutomorphicCharacters E)

variable (θ θ₁ θ₀) in
/-- The **integrand of Tate's integral** `𝒵(r)` of a datum `f` on `Hom(S′, T′)`, at an idele `x`,
a point `h` of `G(t)` and a point `k` of the maximal compact subgroup of `G(t′)`: with
`c = ν⁻¹ υ_1^{|n|/2}`, it is `ν_E(x u) |x u| ^ r` times the sum over `ξ ∈ Eˣ` of the theta value
along the line of `ω_{c υ_1, c υ_1}(1, k) f` at `ξ x u`. Here `u` is a fixed idele, `g` a fixed
point of `G(s)` and `ν_E` the base change of the character `ν` of `U(1)`. -/
def zetaIntegrand (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (u : IdeleGroup (𝓞 E) E) (r : ℝ)
    (x : (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E t) × adelicUnitaryGroup.maxCompact E t') : ℂ :=
  (ofNormOneHom ν (QuotientGroup.mk (x.1.1 * u)) : ℂ) *
    ((((ideleNorm (x.1.1 * u) : ℝ≥0) : ℝ) ^ r : ℝ) : ℂ) *
    ∑' ξ : Eˣ, A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (W.pairWeilRep s' t'
        (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
          normOneAutomorphicRestriction W.υ)
        (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
          normOneAutomorphicRestriction W.υ) h₄ h₇ (1, (x.2 : adelicUnitaryGroup E t')) f) g x.1.2
      (algebraMap E (AdeleRing (𝓞 E) E) ξ * (x.1.1 * u : IdeleGroup (𝓞 E) E))


omit [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] in
variable (θ θ₁ θ₀) in
/-- Tate's integrand at `x` is `ν_E(x u) |x u| ^ r` times the sum over `ξ ∈ Eˣ` of the theta values
along the line of `ω_{c υ_1, c υ_1}(1, k) f` at `ξ x u`. -/
theorem zetaIntegrand_def (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (u : IdeleGroup (𝓞 E) E) (r : ℝ)
    (x : (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E t) × adelicUnitaryGroup.maxCompact E t') :
    A.zetaIntegrand X W h₄ h₇ μ μ' θ θ₁ θ₀ ν f g u r x =
      (ofNormOneHom ν (QuotientGroup.mk (x.1.1 * u)) : ℂ) *
        ((((ideleNorm (x.1.1 * u) : ℝ≥0) : ℝ) ^ r : ℝ) : ℂ) *
        ∑' ξ : Eˣ, A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (W.pairWeilRep s' t'
            (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
              normOneAutomorphicRestriction W.υ)
            (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
              normOneAutomorphicRestriction W.υ) h₄ h₇ (1, (x.2 : adelicUnitaryGroup E t')) f)
          g x.1.2
          (algebraMap E (AdeleRing (𝓞 E) E) ξ * (x.1.1 * u : IdeleGroup (𝓞 E) E)) :=
  (rfl)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
include hθ hθ₁ hθ₀ in
/-- **The unfolded integrand is Tate's integrand.** -/
theorem ideleNorm_pow_smul_lineSum_eq_zetaIntegrand (hn : Even (Fintype.card n))
    {u : IdeleGroup (𝓞 E) E} (hu : u = 1 ∨ Fintype.card m = Fintype.card n)
    (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (x : (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E t) × adelicUnitaryGroup.maxCompact E t') :
    ((ideleNorm x.1.1 : ℝ≥0) ^ (Fintype.card m + 1) : ℝ) •
        A.lineSum X W h₄ h₇
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
            normOneAutomorphicRestriction W.υ)
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
            normOneAutomorphicRestriction W.υ) μ μ' θ θ₁ θ₀
          (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g)) f (X.adelicLineLevi x.1 * x.2) =
      A.zetaIntegrand X W h₄ h₇ μ μ' θ θ₁ θ₀ ν f g u
        ((Fintype.card m : ℝ) - Fintype.card n / 2 + 1) x := by
  obtain ⟨⟨x, h⟩, k⟩ := x
  have hX : X.adelicLineLevi (x, h) = X.adelicLevi (ideleScalar (𝓞 E) E Unit x⁻¹, h) :=
    X.adelicLineLevi_apply (x, h)
  have hk (c : normOneAutomorphicCharacters E) :
      W.pairWeilRep s' t' c c h₄ h₇ (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g),
          X.adelicLineLevi (x, h) * (k : adelicUnitaryGroup E t')) f =
        W.pairWeilRep s' t' c c h₄ h₇ (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g),
          X.adelicLevi (ideleScalar (𝓞 E) E Unit x⁻¹, h))
          (W.pairWeilRep s' t' c c h₄ h₇ (1, (k : adelicUnitaryGroup E t')) f) := by
    rw [hX, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one]
  rw [lineSum_of_unique, zetaIntegrand, Complex.real_smul, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun ξ ↦ ?_
  have h_levi := A.ideleNorm_pow_mul_apply_lineTerm_pairWeilRep_adelicLevi X W μ μ' h₄ h₇ hθ hθ₁
    hθ₀ ν hn hu (x := x) (W.pairWeilRep s' t'
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
        normOneAutomorphicRestriction W.υ)
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
        normOneAutomorphicRestriction W.υ) h₄ h₇ (1, (k : adelicUnitaryGroup E t')) f) g h
    (algebraMap E (AdeleRing (𝓞 E) E) ξ)
  have hξ : ((of fun _ _ ↦ algebraMap E _ (ξ : E), of fun _ _ ↦ algebraMap E _ (ξ : E)) :
      Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) =
      (scalar Unit (algebraMap E (AdeleRing (𝓞 E) E) ξ).1,
        scalar Unit (algebraMap E (AdeleRing (𝓞 E) E) ξ).2) := by
    refine Prod.ext ?_ ?_ <;> ext <;> simp
  rw [hk, hξ, ← h_levi]
  push_cast
  -- The two sides now print the same; they differ only in how the casts were elaborated.
  rfl

end Integrand

include hθ hθ₁ hθ₀ in
/-- **The constant term of a theta integral is a Tate integral.** Let `A` and `X` split off one
isotropic line, let the rank `|n|` of `S` be even, and let `ρ`, `μ₀`, `η` and `κ` be Haar measures
on `G(t′)`, `G(t)`, the ideles and the maximal compact subgroup of `G(t′)`. There is `c ≠ 0` such
that for every automorphic character `ν` of `U(1)`, every target-bounded datum `f` and every Levi
point `m_A(u, g)` with `u = 1` or `|m| = |n|` for which the terms `CT_0(ω(m_A(u, g), h) f)` vanish
and Tate's integrand at `|m| - |n|/2 + 1` is integrable, the constant term along `A` of the theta
integral of `f`, for the characters `ν⁻¹ υ_1^{|n|/2 + 1}`, is `c` times the integral of Tate's
integrand. -/
theorem exists_constantTerm_thetaIntegral_eq_smul_integral (hn : Even (Fintype.card n))
    (ρ : Measure (adelicUnitaryGroup E t')) [ρ.IsHaarMeasure]
    [IsFiniteMeasure (T'.rationalPoints.cutoffMeasure ρ)]
    (μ₀ : Measure (adelicUnitaryGroup E t)) [μ₀.IsHaarMeasure]
    (η : Measure (IdeleGroup (𝓞 E) E)) [η.IsHaarMeasure]
    (κ : Measure (adelicUnitaryGroup.maxCompact E t')) [κ.IsHaarMeasure] :
    ∃ c ≠ (0 : ℝ), ∀ (ν : normOneAutomorphicCharacters E) (f : W.spaceOfData (pairSigns t' s'))
      (g : adelicUnitaryGroup E s) {u : IdeleGroup (𝓞 E) E},
      (u = 1 ∨ Fintype.card m = Fintype.card n) →
      let a := ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
        normOneAutomorphicRestriction W.υ
      let Θ := A.zetaIntegrand X W h₄ h₇ μ μ' θ θ₁ θ₀ ν f g u
        ((Fintype.card m : ℝ) - Fintype.card n / 2 + 1)
      let α := (((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure η).prod
        (T.rationalPoints.cutoffMeasure μ₀)).prod κ
      (W.pairThetaKernel a a h₄ h₇ hθ).IsTargetBounded f →
      (∀ h, A.radicalThetaTerm T' W μ θ θ₁ a a h₄ h₇ 0
        (W.pairWeilRep s' t' a a h₄ h₇ (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g), h) f) = 0) →
      Integrable Θ α →
      A.constantTerm (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          ((W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral (T'.rationalPoints.cutoffMeasure ρ) f)
          (ideleScalar (𝓞 E) E Unit u, g) = c • ∫ x, Θ x ∂α := by
  obtain ⟨c, hc, h_unfold⟩ := A.exists_integral_tsum_radicalThetaTerm_eq_smul_integral X W h₄ h₇
    μ μ' hθ hθ₁ hθ₀ ρ μ₀ η κ
  refine ⟨c, hc, ?_⟩
  intro ν f g u hu a Θ α hf h_zero hΘ
  have h_eq := funext (A.ideleNorm_pow_smul_lineSum_eq_zetaIntegrand X W h₄ h₇ μ μ' hθ hθ₁ hθ₀ ν hn
    hu f g)
  have h_aut := hf.isAutomorphicFunction_thetaIntegral (T'.rationalPoints.cutoffMeasure ρ)
  have h_ct := A.quotientMean_centerCoeff_zero_thetaIntegral_eq_integral_tsum_radicalThetaTerm T' W
    μ a a h₄ h₇ hθ hθ₁ (T'.rationalPoints.cutoffMeasure ρ) hf
    (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g))
  simp only [coe_units_inv] at h_ct
  rw [A.constantTerm_eq_quotientMean_centerCoeff_zero (j := Units.mk0 W.j W.j_ne_zero) W.star_j
    (fun γ hγ ↦ h_aut.rationalPoint_mul hγ)
    h_aut.continuous, h_ct]
  have h := (h_unfold a a (A.adelicLevi (ideleScalar (𝓞 E) E Unit u, g)) f h_zero (h_eq ▸ hΘ)).2
  rw [h]
  exact congrArg (fun F ↦ c • ∫ x, F x ∂α) h_eq

end IsotropicSplitting

namespace WeilData

open ReproducingModel FramedHermitianSpace GlobalNumberFields HeckeCharacter IsotropicSplitting
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {F : Type*} [CommRing F] [TopologicalSpace F] [Nontrivial F] {O : Subring F}
  {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' m m' b : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m]
  [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype b] [DecidableEq b]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {A : IsotropicSplitting S'.gram S.gram Unit}
  (hA : IsBaseAdapted S' S A) (X : IsotropicSplitting T'.gram T.gram Unit)
  (h : ReadsAt O P π) (σ : b ⊕ m' ≃ n')
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hP : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
  (μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range))
  (μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

include X hθ₁ hθ₀ in
/-- **The plane constant term is a Tate integral.** Let the base-adapted splitting `A` of `S′` and
the splitting `X` of `T′` split off one isotropic line, and let the rank `|n|` of `S` be even. There
is `c ≠ 0` such that for every automorphic character `ν` of `U(1)`, every target-bounded plane datum
and every Levi point `m_A(u, g)` with `u = 1` or `|m| = |n|`, if Tate's integrand of the plane datum
at `|m| - |n|/2 + 1` is integrable, then the plane constant term at `(u, g)`, for the character
`ν⁻¹ υ_1^{|n|/2 + 1}`, is `c` times its integral. -/
theorem exists_planeConstantTerm_eq_smul_integral (hn : Even (Fintype.card n))
    (ρ : Measure (adelicUnitaryGroup E t')) [ρ.IsHaarMeasure]
    [IsFiniteMeasure (T'.rationalPoints.cutoffMeasure ρ)]
    (μ₀ : Measure (adelicUnitaryGroup E t)) [μ₀.IsHaarMeasure]
    (η : Measure (IdeleGroup (𝓞 E) E)) [η.IsHaarMeasure]
    (κ : Measure (adelicUnitaryGroup.maxCompact E t')) [κ.IsHaarMeasure] :
    ∃ c ≠ (0 : ℝ), ∀ (ν : normOneAutomorphicCharacters E) (y : Matrix b n O) (χ : MulChar O ℂ)
      (hχ : IsLocallyConstant χ)
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
      (g : adelicUnitaryGroup E s) {u : IdeleGroup (𝓞 E) E},
      (u = 1 ∨ Fintype.card m = Fintype.card n) →
      let a := ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
        normOneAutomorphicRestriction W.υ
      let f := W.planeDatum hA hP h σ y χ hχ v
      let Θ := A.zetaIntegrand X W h₄ h₇ μ μ' θ θ₁ θ₀ ν f g u
        ((Fintype.card m : ℝ) - Fintype.card n / 2 + 1)
      let α := (((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure η).prod
        (T.rationalPoints.cutoffMeasure μ₀)).prod κ
      (W.pairThetaKernel a a h₄ h₇ hθ).IsTargetBounded f → Integrable Θ α →
      W.planeConstantTerm hA hP h σ y χ hχ v a h₄ h₇ hθ (T'.rationalPoints.cutoffMeasure ρ)
          (j := Units.mk0 W.j W.j_ne_zero) W.star_j (ideleScalar (𝓞 E) E Unit u, g) =
        c • ∫ x, Θ x ∂α := by
  obtain ⟨c, hc, h_ct⟩ := A.exists_constantTerm_thetaIntegral_eq_smul_integral X W h₄ h₇ μ μ' hθ hθ₁
    hθ₀ hn ρ μ₀ η κ
  refine ⟨c, hc, ?_⟩
  intro ν y χ hχ v g u hu a f Θ α hf hΘ
  have h_datum : W.localThetaIntegral a h₄ h₇ hθ (T'.rationalPoints.cutoffMeasure ρ) hP h
      (planeRowDatum hA h σ y χ hχ) v =
      (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral (T'.rationalPoints.cutoffMeasure ρ) f := by
    rw [localThetaIntegral_def, ← planeDatum_def]
  refine (W.planeConstantTerm_def hA hP h σ y χ hχ v a h₄ h₇ hθ _ _ _).trans
    ((congrArg (fun F ↦ A.constantTerm (j := Units.mk0 W.j W.j_ne_zero) W.star_j F
      (ideleScalar (𝓞 E) E Unit u, g)) h_datum).trans (h_ct ν f g hu hf (fun h' ↦ ?_) hΘ))
  exact hA.radicalThetaTerm_zero_pairWeilRep_adelicLevi_planeDatum_eq_zero h σ y χ hχ W h₄ h₇ μ hθ
    hθ₁ a a hP _ g h' v

end WeilData

end TauCeti
