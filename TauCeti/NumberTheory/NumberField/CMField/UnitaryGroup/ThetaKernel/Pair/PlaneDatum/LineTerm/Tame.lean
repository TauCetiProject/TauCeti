/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.LineTerm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.FiniteTateIntegral.Uniformizer
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted.IntegralBox

/-!
# The term along a line on the plane datum of a character with a tame part

Let `ν` be a character of the norm-one ideles with a tame part on a finite set `P` of finite places
containing no place together with its conjugate, nontrivial at every place of `P`. This file
evaluates the term `λ₊(α, x k)` along the line on the plane datum of `ν`, at a finite idele `x`
shifted by `k = α_W conj(ϖ_P)⁻¹`: it is `c₁ c₂ γ λ_fin(x)` times the local datum of the real line
term and the standard row datum, for the line factor `λ_fin` of `ν` at `P` and a constant `γ` with
`‖γ‖² = 1 / #(𝒪_P / ϖ_P)`. If `P` is nonempty, the term at the adeles `(α, 0)` vanishes.

The tame Gauss sum of `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq` is computed with
the tame reduction of `ν` (`TauCeti.CMType.HasWeightTamePart.tameReduction`): the primitivity of
the integral character of `ν` on `𝒪_P`
(`MulChar.exists_isUnit_one_add_mul_and_inv_piCoprod_ne_one`), and the shift by `conj(ϖ_P)` turns
its character value into the line factor
(`TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_star_extendByOneUnits`).

## Main results

* `TauCeti.CMType.HasWeightTamePart.tameReduction`: the tame hypotheses of the terms along a line
  on the plane datum, for a character with a tame part nontrivial at every place.
* `TauCeti.IsotropicSplitting.ite_mul_invExtend_mul_dite_eq_lineFiniteFactor`: the coefficient
  of the terms along a line (of either sign) on the plane datum at `x κ conj(ϖ_P)⁻¹` is a multiple
  of the line factor at `x`.
* `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul`: the term
  along the line on the plane datum, as a multiple of the line factor.

## References

Adapted from `New.Exchange.exists_lineValue_eq` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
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

/-- **The tame reduction of a character with a tame part.** Let `ν` have tame part `ψ` on `P`,
nontrivial at every place, where `P` contains no place together with its conjugate, and let `ϖ_P`
have components of valuation `exp (-1)`. Then `ϖ_P` is integral and generates the kernel of the
reduction `𝒪_P → ∏_{v ∈ P} k_v`, the inverse `η` of `∏_{v ∈ P} ψ_v` is primitive on the reduction,
and `η` at the reduction of a unit is the inverse of the integral character of `ν`. These are the
tame hypotheses of `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq` and
`TauCeti.IsotropicSplitting.exists_dualLineTerm_planeDatum_eq`. -/
theorem _root_.TauCeti.CMType.HasWeightTamePart.tameReduction {Φ' : CMType E}
    {e : InfinitePlace E → ℤ} {P : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ'.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    {ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖP : ∀ v, Valued.v (ϖP.val v) = exp (-1)) :
    ∃ hϖ : (ϖP : ∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ∈
        piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))),
      RingHom.ker (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E)))) =
        Ideal.span {⟨_, hϖ⟩} ∧
      (∀ a : ∀ v : P, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E), a ≠ 0 →
        ∃ c, IsUnit (1 + c * a) ∧
          (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹ (1 + c * a) ≠ 1) ∧
      ∀ x : piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))), IsUnit x →
        (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹
            (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E))) x) =
          (semilocalIntegerCharacter P.finite_toSet ν)⁻¹ x :=
  ⟨mem_piIntegers_of_valued_eq hϖP, ker_piIntegersResidue hϖP,
    fun _ ↦ MulChar.exists_isUnit_one_add_mul_and_inv_piCoprod_ne_one fun v ↦
      Circle.toUnits_comp_ne_one (hψ v),
    fun x _ ↦ hν.inv_piCoprod_piIntegersResidue hS x⟩

variable (σ : b ⊕ m' ≃ n') {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {P : Finset (HeightOneSpectrum (𝓞 E))}
  {μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range)}
  {μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

open scoped Classical in
/-- **The coefficient of the terms along a line on the plane datum.** Let `P` contain no place
together with its conjugate, `c` be a family `ϖ_P` of units at `P` extended by `1` off `P`, and
`B` hold exactly when `κ⁻¹ x κ conj(c)⁻¹` is integral outside `P ∪ conj P`. At the finite adele
`x κ conj(c)⁻¹`, the coefficient of the terms along a line on the plane datum of `ν`, with
constant `γ`, is `d γ λ_fin(x)` for the line factor `λ_fin` of `ν` at `P`. -/
theorem ite_mul_invExtend_mul_dite_eq_lineFiniteFactor
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    (ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ)
    (κ x : (𝔸ᶠ[E])ˣ) {B : Prop}
    (hB : B ↔ ∀ w ∈ ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))))ᶜ,
      (↑κ⁻¹ * ((x * (κ * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) :
        𝔸ᶠ[E]) : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E)
    (d γ : ℂ) :
    (if B then d else 0) *
        ((piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))).invExtend
            (semilocalIntegerCharacter P.finite_toSet ν)
            (restrictAt E (P : Set (HeightOneSpectrum (𝓞 E))) (↑κ⁻¹ * (scalar Unit
              ((x * (κ * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) :
                𝔸ᶠ[E])) () ())) *
          if hu : (ϖP : ∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
            restrictAt E (P : Set (HeightOneSpectrum (𝓞 E)))
              (star (↑κ⁻¹ * (scalar Unit
                ((x * (κ * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) :
                  𝔸ᶠ[E])) () ())) ∈ piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))) then
            γ * semilocalIntegerCharacter P.finite_toSet ν ⟨_, hu⟩
          else 0) =
      d * γ * lineFiniteFactor P ν x := by
  set c := extendByOneUnits P.finite_toSet ϖP
  set a := x * (star c)⁻¹
  have ha : (↑κ⁻¹ * (scalar Unit ((x * (κ * (star c)⁻¹) : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) () () :
      𝔸ᶠ[E]) = a := by
    simp only [scalar_apply, diagonal_apply_eq, a]
    rw [← Units.val_mul, mul_left_comm, inv_mul_cancel_left]
  have hB' : B ↔ (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure P) := by
    rw [hB, mem_sIntegralAdeles, ← Units.val_mul, mul_left_comm, inv_mul_cancel_left]
    rfl
  have hshift := lineFiniteFactor_mul_star_extendByOneUnits (ϖ := ϖP) ν hS a
  rw [show a * star c = x by simp [a]] at hshift
  rw [ha, hB', hshift]
  split_ifs <;> ring

include hD hX in
/-- **The term along a line on the plane datum of a character with a tame part.** Let `D` and `X`
split `S′` over `S` and `T′` over `T` along lines, both base-adapted, with slices of the mixed
law, nonzero at `0` and sending the vacuum to `c₁ vac` and `c₂ vac`. Let `P` be a finite set of
finite places containing no place together with its conjugate, `ν` a character of the norm-one
ideles with a tame part on `P` that is nontrivial at every place, `χ` its integral character on
`𝒪_P = ∏_{v ∈ P} 𝒪_v` and `ϖ_P` uniformizers at `P`. There is `γ` with `‖γ‖² = 1 / #(𝒪_P / ϖ_P)`
such that, for `k = α_W conj(ϖ_P)⁻¹` (with `ϖ_P` extended by `1` off `P`), every integral `y`,
real `α` and finite idele `x`, the term `λ₊(α, x k)` sends the plane datum of `v` and `y` to
`c₁ c₂ γ λ_fin(x)` times the local datum of `λ^ℝ₊(α) v` and the standard row datum of `y`, for the
line factor `λ_fin` of `ν` at `P`; if `P` is nonempty, `λ₊(α, 0)` sends the plane datum to `0`. -/
theorem exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul [DecidableEq (InfinitePlace E)]
    {Φ' : CMType E} {e : InfinitePlace E → ℤ}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ'.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    {ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖP : ∀ v, Valued.v (ϖP.val v) = exp (-1)) (σX : b ⊕ m ≃ n)
    (hT₁ : (D.homSource T').IsMixedLaw W ((D.homSource T').slice W μ θ θ₁))
    (hT₁0 : (D.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (D.homSource T').slice W μ θ θ₁ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (X.homTarget S).slice W μ' θ₁ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Nat.card (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))),
        IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)) : ℝ)⁻¹ ∧
      (∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (x : (𝔸ᶠ[E])ˣ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.lineTerm X W μ μ' θ θ₁ θ₀ (α, scalar Unit
            ((x * (W.α * (star (extendByOneUnits P.finite_toSet ϖP))⁻¹) : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]))
            (W.planeDatum hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
              (readsAt_restrictAt P.finite_toSet) σ y _
              (hν.isLocallyConstant_semilocalIntegerCharacter hS) v) =
          (c₁ * c₂ * γ * lineFiniteFactor P ν x) •
            W.localDatum _ (indicatorOne_mul_star_eq_zero_iff.2 hS)
              (readsAt_restrictAt P.finite_toSet)
              ((readsAt_restrictAt P.finite_toSet).standardRowSchwartzBruhat _
                (hν.isLocallyConstant_semilocalIntegerCharacter hS) σX y)
              (D.realLineTerm X W h₄ h₇ hD hX hT₁ hT₁0 hT₂ hT₂0 α v)) ∧
      (P.Nonempty → ∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.lineTerm X W μ μ' θ θ₁ θ₀ (α, 0)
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
  obtain ⟨γ, hγ, h_term⟩ := exists_lineTerm_planeDatum_eq hD hX (readsAt_restrictAt P.finite_toSet)
    σ _ (hν.isLocallyConstant_semilocalIntegerCharacter hS) W h₄ h₇
    (indicatorOne_mul_star_eq_zero_iff.2 hS) hϖ (R := R) piIntegersResidue_surjective hker hη hχη
    σX hT₁ hT₁0 hT₂ hT₂0 hc₁ hc₂
  refine ⟨γ, by rw [hγ, ← Nat.card_eq_fintype_card]; rfl, fun y α x v ↦ ?_,
    fun ⟨w, hw⟩ y α v ↦ ?_⟩
  · rw [h_term]
    congr 1
    exact ite_mul_invExtend_mul_dite_eq_lineFiniteFactor ν hS ϖP W.α x
      (hX.smul_vec_k_mul_scalar_mem_integralBox_iff W.α _ _) _ γ
  · simp only [h_term, Matrix.zero_apply, mul_zero,
      map_zero (restrictAt E (P : Set (HeightOneSpectrum (𝓞 E)))),
      invExtend_piIntegers_zero ⟨w, hw⟩, zero_mul, zero_smul]

end IsotropicSplitting

end TauCeti
