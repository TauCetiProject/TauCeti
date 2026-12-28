/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.TateIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.ZeroSlice

/-!
# The plane constant term as a Tate integral

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Let the
base-adapted splitting `A` of `S′` and the splitting `X` of `T′` split off one isotropic line, with
`S` of even rank `|n|` and `T` of rank `|m|`. For a plane datum at a set of finite places disjoint
from its conjugate, the terms `CT_0` of the zero vector vanish, so
`TauCeti.IsotropicSplitting.exists_constantTerm_thetaIntegral_eq_smul_integral` applies to it: at a
Levi point `m_A(u, g)` with `u = 1` or `|m| = |n|`, the plane constant term is a nonzero constant
times Tate's integral `𝒵(r)` at `r = |m| - |n|/2 + 1`. Finiteness of the measure of
`Γ_{T′} \ G(t′)`, target-boundedness of the plane datum and integrability of Tate's integrand remain
hypotheses.

## Main results

* `TauCeti.WeilData.exists_planeConstantTerm_eq_smul_integral`: the plane constant term as a Tate
  integral.

## Attribution

Ported from `New.Exchange.exists_planeConstantTerm_eq_integral` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the theta functionals and the measures
are fixed; here they are parameters, and target-boundedness of the plane datum is a hypothesis.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis, Princeton
  (1950), in Cassels and Fröhlich (eds.), *Algebraic Number Theory* (1967).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

namespace WeilData

open ReproducingModel FramedHermitianSpace GlobalNumberFields HeckeCharacter IsotropicSplitting
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m]
  [DecidableEq m] [Fintype m'] [DecidableEq m']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {A : IsotropicSplitting S'.gram S.gram Unit}
  (hA : IsBaseAdapted S' S A) (X : IsotropicSplitting T'.gram T.gram Unit)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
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
/-- **The plane constant term is a Tate integral.** Let `E` be a CM field containing a primitive
fourth and a primitive seventh root of unity, let the base-adapted splitting `A` of `S′` and the
splitting `X` of `T′` split off one isotropic line, let the rank `|n|` of `S` be even, and let
`Γ_{T′} \ G(t′)` have finite measure for `ρ`. Let `θ` be invariant under the rational vectors of
`Hom(S′, T′)`, and `θ₁` and `θ₀` theta functionals, as in
`TauCeti.IsotropicSplitting.exists_integral_tsum_radicalThetaTerm_eq_smul_integral`. There is
`c ≠ 0`, depending only on the measures and the splittings, such that for every automorphic
character `ν` of `U(1)`, every target-bounded plane datum (for any nontrivial commutative ring `F`
with a topology, any set `P` of finite places disjoint from its conjugate, any `h : ReadsAt O P π`
and any coordinates `σ`) and every Levi point `m_A(u, g)` with `u = 1` or `|m| = |n|`, if Tate's
integrand of the plane datum at `|m| - |n|/2 + 1` is integrable, then the plane constant term at
`(u, g)`, for the character `ν⁻¹ υ_1^{|n|/2 + 1}`, is `c` times its integral. -/
theorem exists_planeConstantTerm_eq_smul_integral (hn : Even (Fintype.card n))
    (ρ : Measure (adelicUnitaryGroup E t')) [ρ.IsHaarMeasure]
    [IsFiniteMeasure (T'.rationalPoints.cutoffMeasure ρ)]
    (μ₀ : Measure (adelicUnitaryGroup E t)) [μ₀.IsHaarMeasure]
    (η : Measure (IdeleGroup (𝓞 E) E)) [η.IsHaarMeasure]
    (κ : Measure (adelicUnitaryGroup.maxCompact E t')) [κ.IsHaarMeasure] :
    ∃ c ≠ (0 : ℝ), ∀ (ν : normOneAutomorphicCharacters E) {F : Type*} [CommRing F]
      [TopologicalSpace F] [Nontrivial F] {O : Subring F} {P : Set (HeightOneSpectrum (𝓞 E))}
      {π : 𝔸ᶠ[E] →+* F} (h : ReadsAt O P π)
      (hP : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0) {b : Type*} [Fintype b]
      [DecidableEq b] (σ : b ⊕ m' ≃ n') (y : Matrix b n O) (χ : MulChar O ℂ)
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
  intro ν F _ _ _ O P π h hP b _ _ σ y χ hχ v g u hu a f Θ α hf hΘ
  have h_datum : W.localThetaIntegral a h₄ h₇ hθ (T'.rationalPoints.cutoffMeasure ρ) hP h
      (planeRowDatum hA h σ y χ hχ) v =
      (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral (T'.rationalPoints.cutoffMeasure ρ) f := by
    rw [localThetaIntegral_def, ← planeDatum_def]
  refine (W.planeConstantTerm_def hA hP h σ y χ hχ v a h₄ h₇ hθ _ _ _).trans
    ((congrArg (fun Ψ ↦ A.constantTerm (j := Units.mk0 W.j W.j_ne_zero) W.star_j Ψ
      (ideleScalar (𝓞 E) E Unit u, g)) h_datum).trans (h_ct ν f g hu hf (fun h' ↦ ?_) hΘ))
  exact hA.radicalThetaTerm_zero_pairWeilRep_adelicLevi_planeDatum_eq_zero h σ y χ hχ W h₄ h₇ μ hθ
    hθ₁ a a hP _ g h' v

end WeilData

end TauCeti
