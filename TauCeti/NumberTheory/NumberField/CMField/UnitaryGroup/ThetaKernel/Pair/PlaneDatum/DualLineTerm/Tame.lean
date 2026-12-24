/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.LineTerm.Tame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.DualLineTerm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted.IntegralBox

/-!
# The dual term along a line on the plane datum of a character with a tame part

Let `ν` be a character of the norm-one ideles with a tame part on a finite set `P` of finite places
containing no place together with its conjugate, nontrivial at every place of `P`. This file
evaluates the dual term `λ₋(α, x k)` along the line on the plane datum of `ν`, at a finite idele
`x` shifted by `k = α_W conj(ϖ_P)⁻¹`: it is `c₁ c₂ γ λ_fin(x)` times the local datum of the real
dual line term and the standard row datum, for the line factor `λ_fin` of `ν` at `P` and a
constant `γ` with `‖γ‖² = 1 / #(𝒪_P / ϖ_P)`. If `P` is nonempty, the dual term at the adeles
`(α, 0)` vanishes. The computation is
that of `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul`, starting
from `TauCeti.IsotropicSplitting.exists_dualLineTerm_planeDatum_eq`.

## Main results

* `TauCeti.IsotropicSplitting.exists_dualLineTerm_planeDatum_eq_lineFiniteFactor_smul`: the dual
  term along the line on the plane datum, as a multiple of the line factor.

## References

Adapted from `New.Exchange.exists_lineValue_eq` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean),
which treats both signs at once.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField MeasureTheory WithZero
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

variable (σ : b ⊕ m' ≃ n') {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {P : Finset (HeightOneSpectrum (𝓞 E))}
  {μ : Measure (((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n')).rationalVectors.range)}
  {μ' : Measure (((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × Unit)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

include hD hX in
/-- **The dual term along a line on the plane datum of a character with a tame part.** Let `D` and
`X` split `S′` over `S` and `T′` over `T` along lines, both base-adapted, with slices of the
splittings of `Hom(S′, T′)` and `Hom(S′, T)` induced by `X` and `D` respectively of the mixed law,
nonzero at `0` and sending the vacuum to `c₁ vac` and `c₂ vac`. Let `P` be a finite set of finite
places containing no place together with its conjugate, `ν` a character of the norm-one ideles
with a tame part on `P` that is nontrivial at every place, `χ` its integral character on
`𝒪_P = ∏_{v ∈ P} 𝒪_v` and `ϖ_P` uniformizers at `P`. There is `γ` with `‖γ‖² = 1 / #(𝒪_P / ϖ_P)`
such that, for `k = α_W conj(ϖ_P)⁻¹` (with `ϖ_P` extended by `1` off `P`), every integral `y`,
real `α` and finite idele `x`, the dual term `λ₋(α, x k)` sends the plane datum of `v` and `y` to
`c₁ c₂ γ λ_fin(x)` times the local datum of `λ^ℝ₋(α) v` and the standard row datum of `y`, for the
line factor `λ_fin` of `ν` at `P`; if `P` is nonempty, `λ₋(α, 0)` sends the plane datum to `0`. -/
theorem exists_dualLineTerm_planeDatum_eq_lineFiniteFactor_smul [DecidableEq (InfinitePlace E)]
    {Φ' : CMType E} {e : InfinitePlace E → ℤ}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ'.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    {ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖP : ∀ v, Valued.v (ϖP.val v) = exp (-1)) (σX : b ⊕ m ≃ n)
    (hT₃ : (X.homTarget S').IsMixedLaw W ((X.homTarget S').slice W μ θ θ₂))
    (hT₃0 : (X.homTarget S').slice W μ θ θ₂ 0 ≠ 0)
    (hT₄ : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ' θ₂ θ₀))
    (hT₄0 : (D.homSource T).slice W μ' θ₂ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (X.homTarget S').slice W μ θ θ₂ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (D.homSource T).slice W μ' θ₂ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Nat.card (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))),
        IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)) : ℝ)⁻¹ ∧
      (∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (x : (𝔸ᶠ[E])ˣ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.dualLineTerm X W μ μ' θ θ₂ θ₀ (α, scalar Unit
            ((x * (W.α * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]))
            (W.planeDatum hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
              (readsAt_restrictAt P.finite_toSet) σ y _
              (hν.isLocallyConstant_semilocalIntegerCharacter hS) v) =
          (c₁ * c₂ * γ * lineFiniteFactor P ν x) •
            W.localDatum _ (indicatorOne_mul_star_eq_zero_iff.2 hS)
              (readsAt_restrictAt P.finite_toSet)
              ((readsAt_restrictAt P.finite_toSet).standardRowSchwartzBruhat _
                (hν.isLocallyConstant_semilocalIntegerCharacter hS) σX y)
              (D.realDualLineTerm X W h₄ h₇ hD hX hT₃ hT₃0 hT₄ hT₄0 α v)) ∧
      (P.Nonempty → ∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.dualLineTerm X W μ μ' θ θ₂ θ₀ (α, 0)
          (W.planeDatum hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
            (readsAt_restrictAt P.finite_toSet) σ y _
            (hν.isLocallyConstant_semilocalIntegerCharacter hS) v) = 0) := by
  -- the tame data of `ν`: the reduction of `𝒪_P` to the product of the residue fields
  let R := ∀ v : P, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)
  let : Fintype R := Fintype.ofFinite R
  have : IsLocalHom (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E))) :
      piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))) →+* R) :=
    inferInstanceAs (IsLocalHom (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E)))))
  obtain ⟨hϖ, hker, hη, hχη⟩ := hν.tameReduction hψ hS hϖP
  obtain ⟨γ, hγ, h_term⟩ := exists_dualLineTerm_planeDatum_eq hD hX
    (readsAt_restrictAt P.finite_toSet) σ _ (hν.isLocallyConstant_semilocalIntegerCharacter hS) W
    h₄ h₇ (indicatorOne_mul_star_eq_zero_iff.2 hS) hϖ (R := R) piIntegersResidue_surjective hker
    hη hχη σX hT₃ hT₃0 hT₄ hT₄0 hc₁ hc₂
  refine ⟨γ, by rw [hγ, ← Nat.card_eq_fintype_card]; rfl, fun y α x v ↦ ?_,
    fun ⟨w, hw⟩ y α v ↦ ?_⟩
  · rw [h_term]
    congr 1
    exact ite_mul_invExtend_mul_dite_eq_lineFiniteFactor ν hS ϖP W.α x
      (hD.smul_vec_scalar_mul_lCoord_mem_integralBox_iff W.α _ _) _ γ
  · have : Nonempty (P : Set (HeightOneSpectrum (𝓞 E))) := ⟨w, hw⟩
    simp only [h_term, Matrix.zero_apply, mul_zero,
      map_zero (restrictAt E (P : Set (HeightOneSpectrum (𝓞 E)))),
      Subring.invExtend_zero, zero_mul, zero_smul]

end IsotropicSplitting

end TauCeti
