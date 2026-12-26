/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.LineTerm.Tame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Poisson

/-!
# The theta values along the line of the translated plane datum

For a character `ν` with a tame part on `P` that is nontrivial at every place of `P`, and points
`k` of `G(t′)` whose finite part lies in the standard compact subgroup `K₀`, the theta value along
the line of the translate `ω_{a,c}(1, k) f` of the plane datum `f`, at `g`, `h` and the adele
`(α, x k₀)` with `x` a finite idele, is `c₁ c₂ γ λ_fin(x)` times the theta kernel at `(g, h)` of
the local datum of `λ^ℝ₊(α) ω_∞(1, k_∞) v` and the standard row datum
(`TauCeti.IsotropicSplitting.exists_lineValue_pairWeilRep_planeDatum_eq`). If `P` is nonempty,
the theta value along the line vanishes at the adeles `(α, 0)`. These are the factorisation and
vanishing hypotheses of the Tate integral of the plane constant term in the Siegel-Weil
formulas.

## References

Adapted from `New.Exchange.exists_lineValue_eq` and `New.Exchange.lineValue_zero_of_factor` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti
open WeilData FramedHermitianSpace GlobalNumberFields

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D)
  {X : IsotropicSplitting T'.gram T.gram Unit} (hX : IsBaseAdapted T' T X)
  (σ : b ⊕ m' ≃ n') {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {P : Finset (HeightOneSpectrum (𝓞 E))}
  {μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range)}
  {μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

include hD hX in
/-- **The theta value along the line of the translated plane datum.** In the setting of
`exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul`, let `ν` be trivial on the principal
ideles, let `a = ν⁻¹ υ_1^r` have weight `γ₁` on the ideles with trivial finite part, let `c` be
any character and `γ₂` any weight, and let `f_k = ω_{a,c}(1, k) f` be the translate of the plane
datum `f` of `v` and `y` by a point `k` of `G(t′)` whose finite part lies in the standard compact
subgroup. Let `k₀ = α_W conj(ϖ_P)⁻¹`, with `ϖ_P` extended by `1` off `P`. There is `γ` with
`‖γ‖² = 1 / #(𝒪_P / ϖ_P)` such that the theta value of `f_k` along the line, at `g`, `h` and the
adele `(α, x k₀)` with `x` a finite idele, is `c₁ c₂ γ λ_fin(x)` times the theta kernel at
`(g, h)` of the local datum of `λ^ℝ₊(α) ω_∞(1, k_∞) v` and the standard row datum of `y`. If `P`
is nonempty, the theta value of `f_k` along the line vanishes at every adele `(α, 0)`. -/
theorem exists_lineValue_pairWeilRep_planeDatum_eq [DecidableEq (InfinitePlace E)]
    {e : InfinitePlace E → ℤ}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (r : ℕ) (c : normOneAutomorphicCharacters E) {γ₁ : InfinitePlace E → ℤ}
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
        (((circleNormOneAutomorphicCharacter ν hprin)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ r).val u : ℂ) = Φ.normOneWeightCharacter γ₁ u)
    (γ₂ : InfinitePlace E → ℤ)
    {ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖP : ∀ v, Valued.v (ϖP.val v) = WithZero.exp (-1)) (σX : b ⊕ m ≃ n)
    (hT₁ : (D.homSource T').IsMixedLaw W ((D.homSource T').slice W μ θ θ₁))
    (hT₁0 : (D.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (D.homSource T').slice W μ θ θ₁ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (X.homTarget S).slice W μ' θ₁ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _)
    (a₁ b₁ : normOneAutomorphicCharacters E) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Nat.card (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))),
        IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)) : ℝ)⁻¹ ∧
      (∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))))) (v : Fock.FockSpace
          (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) {k : adelicUnitaryGroup E t'},
        adelicUnitaryGroup.finitePart E t' k ∈ integralAdelicUnitaryGroup E m' →
        ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (α : InfiniteAdeleRing E)
          (x : (𝔸ᶠ[E])ˣ),
          D.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a₁ b₁
              (W.pairWeilRep s' t' ((circleNormOneAutomorphicCharacter ν hprin)⁻¹ *
                normOneAutomorphicRestriction W.υ ^ r) c h₄ h₇ (1, k)
                (W.planeDatum hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
                  (readsAt_restrictAt P.finite_toSet) σ y
                  (semilocalIntegerCharacter P.finite_toSet ν)
                  (hν.isLocallyConstant_semilocalIntegerCharacter hS) v)) g h
              ((α, ((x * (W.α * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) :
                𝔸ᶠ[E])) : AdeleRing (𝓞 E) E) =
            c₁ * c₂ * γ * W.pairTheta a₁ b₁ h₄ h₇ θ₀
              (W.localDatum _ (indicatorOne_mul_star_eq_zero_iff.2 hS)
                (readsAt_restrictAt P.finite_toSet)
                ((readsAt_restrictAt P.finite_toSet).standardRowSchwartzBruhat
                  (semilocalIntegerCharacter P.finite_toSet ν)
                  (hν.isLocallyConstant_semilocalIntegerCharacter hS) σX y)
                (D.realLineTerm X W h₄ h₇ hD hX hT₁ hT₁0 hT₂ hT₂0 (scalar Unit α)
                  (realPairWeil Φ s' t' γ₁ γ₂ (1, adelicUnitaryGroup.infinitePart E t' k) v)))
              (g, h) * lineFiniteFactor P ν x) ∧
      (P.Nonempty → ∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (v : Fock.FockSpace
          (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) {k : adelicUnitaryGroup E t'},
        adelicUnitaryGroup.finitePart E t' k ∈ integralAdelicUnitaryGroup E m' →
        ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (α : InfiniteAdeleRing E),
          D.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a₁ b₁
              (W.pairWeilRep s' t' ((circleNormOneAutomorphicCharacter ν hprin)⁻¹ *
                normOneAutomorphicRestriction W.υ ^ r) c h₄ h₇ (1, k)
                (W.planeDatum hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
                  (readsAt_restrictAt P.finite_toSet) σ y
                  (semilocalIntegerCharacter P.finite_toSet ν)
                  (hν.isLocallyConstant_semilocalIntegerCharacter hS) v)) g h
              ((α, 0) : AdeleRing (𝓞 E) E) = 0) := by
  obtain ⟨γ, hγ, h_val, h_zero⟩ := exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul hD hX σ W
    h₄ h₇ hν hψ hS hϖP σX hT₁ hT₁0 hT₂ hT₂0 hc₁ hc₂
  refine ⟨γ, hγ, fun y v k hk g h α x ↦ ?_, fun hP y v k hk g h α ↦ ?_⟩
  · rw [lineValue_def, W.pairWeilRep_one_planeDatum_of_finitePart_mem hD σ h₄ h₇ hν hS hprin r c
      ha γ₂ y hk v]
    dsimp only
    rw [h_val, pairTheta_smul]
    ring
  · rw [lineValue_def, W.pairWeilRep_one_planeDatum_of_finitePart_mem hD σ h₄ h₇ hν hS hprin r c
      ha γ₂ y hk v]
    dsimp only
    rw [map_zero, h_zero hP, pairTheta_zero]

end IsotropicSplitting

end TauCeti
