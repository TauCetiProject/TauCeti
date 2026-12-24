/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.LineTerm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.MulChar.Prod
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.FiniteTateIntegral
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

/-!
# The term along a line on the plane datum of a character with a tame part

Let `ν` be a character of the norm-one ideles with a tame part on a finite set `P` of finite places
containing no place together with its conjugate, nontrivial at every place of `P`. This file
evaluates the term `λ₊(α, x k)` along the line on the plane datum of `ν`, at a finite idele `x`
shifted by `k = α_W conj(ϖ_P)⁻¹`: it is `c₁ c₂ γ λ_fin(x)` times the local datum of the real line
term and the standard row datum, for the line factor `λ_fin` of `ν` at `P` and a constant `γ` with
`‖γ‖² = 1 / #(𝒪_P / ϖ)`. At `x = 0` the term vanishes.

The tame Gauss sum of `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq` is computed with
the primitivity of the integral character of `ν` on `𝒪_P`
(`MulChar.exists_isUnit_one_add_mul_and_inv_piCoprod_ne_one`), and the shift by `conj(ϖ_P)` turns
its character value into the line factor
(`TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_star_extendByOneUnits`).

## Main results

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

include hX in
/-- For a base-adapted splitting `X` along a line, `κ⁻¹ k_X t` is integral at the places of `Q`
exactly when `κ⁻¹ t` is: the frame `k_X` is integral, with integral left inverse `l_X^*`. -/
theorem IsBaseAdapted.smul_vec_k_mul_scalar_mem_integralBox_iff (u : (𝔸ᶠ[E])ˣ) (t₀ : 𝔸ᶠ[E])
    (Q : Set (HeightOneSpectrum (𝓞 E))) :
    u⁻¹ • vec (X.finiteSplitting.k * scalar Unit t₀)ᵀ ∈ integralBox (K := E) Q ↔
      ∀ w ∈ Q, (↑u⁻¹ * t₀ : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E := by
  set a : 𝔸ᶠ[E] := ↑u⁻¹ * t₀
  have hz : u⁻¹ • vec (X.finiteSplitting.k * scalar Unit t₀)ᵀ =
      fun q ↦ X.finiteSplitting.k q.1 () * a := by
    ext ⟨i, ⟨⟩⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    simp only [vec, transpose_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      scalar_apply, diagonal_apply_eq, a]
    exact mul_left_comm _ _ _
  have hbox : (fun _ : Unit ↦ a) ∈ integralBox (K := E) Q ↔
      ∀ w ∈ Q, a w ∈ w.adicCompletionIntegers E := by
    rw [mem_integralBox_iff_forall_mem]
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [hz, ← hbox, mem_integralBox_iff, mem_integralBox_iff]
  simp only [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
  -- `l^* k = 1`, as the Gram matrix of the finite splitting is `1`
  have hlk : ∑ i, star (X.finiteSplitting.l i ()) * X.finiteSplitting.k i () = 1 := by
    have := congrFun (congrFun X.finiteSplitting.kCoord_mul_k ()) ()
    simp only [kCoord_def, Matrix.mul_one, Matrix.mul_apply, conjTranspose_apply,
      Matrix.one_apply_eq] at this
    exact this
  constructor
  · intro h _
    have heq : indicatorOne (K := E) Q * a = ∑ i : m', star (X.finiteSplitting.l i ()) *
        (indicatorOne (K := E) Q * (X.finiteSplitting.k i () * a)) := by
      rw [← one_mul (indicatorOne (K := E) Q * a), ← hlk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact sum_mem fun i _ ↦ mul_mem
      (star_mem_integralAdeles_iff.2 ((hX.finiteSplitting_mem_integralAdeles i).2.2 ()))
      (h (i, ()))
  · intro h q
    rw [mul_left_comm]
    exact mul_mem ((hX.finiteSplitting_mem_integralAdeles q.1).1 ()) (h ())

/-- On `∏_{v ∈ P} 𝒪_v`, the inverse of the integral character of a character `ν` with tame part
`ψ` on `P`, where `P` contains no place together with its conjugate, is the inverse of the
character `∏_{v ∈ P} ψ_v` at the reduction. -/
theorem _root_.TauCeti.CMType.HasWeightTamePart.inv_piCoprod_piIntegersResidue {Φ' : CMType E}
    {e : InfinitePlace E → ℤ} {P : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ'.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ P, v.conjPlace ∉ P) (x : piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))) :
    (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹
        (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E))) x) =
      (semilocalIntegerCharacter P.finite_toSet ν)⁻¹ x := by
  rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hν.semilocalIntegerCharacter_apply hS]

/-- A circle-valued homomorphism is trivial as soon as its composite with `Circle.toUnits` is. -/
theorem _root_.Circle.toUnits_comp_ne_one {G : Type*} [Group G] {f : G →* Circle} (hf : f ≠ 1) :
    Circle.toUnits.comp f ≠ 1 := fun h ↦ hf (MonoidHom.ext fun u ↦ Circle.ext (by
  simpa using congrArg Units.val (DFunLike.congr_fun h u)))

variable (σ : b ⊕ m' ≃ n') {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {P : Finset (HeightOneSpectrum (𝓞 E))}
  (hc : indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) *
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) = 0)
  {μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range)}
  {μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

omit [IsCMField E] in
/-- For nonempty `P`, the inverse of a character of `∏_{v ∈ P} 𝒪_v`, extended by zero, vanishes
at `0`: the ring `∏_{v ∈ P} 𝒪_v` is not the zero ring. -/
theorem _root_.IsDedekindDomain.FiniteAdeleRing.invExtend_piIntegers_zero (hP : P.Nonempty)
    (χ : MulChar (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))) ℂ) :
    (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))).invExtend χ 0 = 0 := by
  obtain ⟨w, hw⟩ := hP
  have : Nontrivial (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))) :=
    ⟨0, 1, fun h01 ↦ by simpa using congrFun (congrArg Subtype.val h01) ⟨w, hw⟩⟩
  rw [Subring.invExtend_of_mem _ _ (zero_mem _)]
  simp only [show (⟨0, zero_mem _⟩ : piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))) = 0 from rfl,
    MulChar.map_zero, _root_.inv_zero]

open scoped Classical in
/-- **The coefficient of the terms along a line on the plane datum.** Let `P` contain no place
together with its conjugate, `ϖ_P` have components of valuation `exp (-1)`, `c` be `ϖ_P` extended
by `1` off `P`, and `B` hold exactly when `κ⁻¹ x κ conj(c)⁻¹` is integral outside `P ∪ conj P`.
At the finite adele `x κ conj(c)⁻¹`, the coefficient of the terms along a line on the plane datum
of `ν`, with constant `γ`, is `d γ λ_fin(x)` for the line factor `λ_fin` of `ν` at `P`. -/
theorem ite_mul_invExtend_mul_dite_eq_lineFiniteFactor
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    {ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖP : ∀ v, Valued.v (ϖP.val v) = exp (-1)) (κ x : (𝔸ᶠ[E])ˣ) {B : Prop}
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
  have hshift := lineFiniteFactor_mul_star_extendByOneUnits ν hS hϖP a
  rw [show a * star c = x by simp [a]] at hshift
  rw [ha, hB', hshift]
  split_ifs <;> ring

include hD hX in
/-- **The term along a line on the plane datum of a character with a tame part.** Let `D` and `X`
split `S′` over `S` and `T′` over `T` along lines, both base-adapted, with slices of the mixed
law, nonzero at `0` and sending the vacuum to `c₁ vac` and `c₂ vac`. Let `P` be a finite set of
finite places containing no place together with its conjugate, `ν` a character of the norm-one
ideles with a tame part on `P` that is nontrivial at every place, `χ` its integral character on
`𝒪_P = ∏_{v ∈ P} 𝒪_v` and `ϖ` uniformizers. There are a finite idele `k` and `γ` with
`‖γ‖² = 1 / #(𝒪_P / ϖ)` such that for every integral `y`, real `α` and finite idele `x`, the term
`λ₊(α, x k)` sends the plane datum of `v` and `y` to `c₁ c₂ γ λ_fin(x)` times the local datum of
`λ^ℝ₊(α) v` and the standard row datum of `y`, for the line factor `λ_fin` of `ν` at `P`; if
`P` is nonempty, `λ₊(α, 0)` sends the plane datum to `0`. -/
theorem exists_lineTerm_planeDatum_eq_lineFiniteFactor_smul [DecidableEq (InfinitePlace E)]
    {Φ' : CMType E} {e : InfinitePlace E → ℤ}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ'.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (χ : MulChar (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))) ℂ)
    (hχ : IsLocallyConstant χ)
    (hχν : χ = semilocalIntegerCharacter P.finite_toSet ν)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = exp (-1)) (σX : b ⊕ m ≃ n)
    (hT₁ : (D.homSource T').IsMixedLaw W ((D.homSource T').slice W μ θ θ₁))
    (hT₁0 : (D.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (D.homSource T').slice W μ θ θ₁ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (X.homTarget S).slice W μ' θ₁ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _) :
    ∃ (k : (𝔸ᶠ[E])ˣ) (γ : ℂ), k = W.α * (star (extendByOneUnits P.finite_toSet
        (MulEquiv.piUnits.symm fun v : (P : Set (HeightOneSpectrum (𝓞 E))) ↦ ϖ v.val)))⁻¹ ∧
      ‖γ‖ ^ 2 = (Nat.card (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))),
        IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)) : ℝ)⁻¹ ∧
      (∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (x : (𝔸ᶠ[E])ˣ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.lineTerm X W μ μ' θ θ₁ θ₀ (α, scalar Unit ((x * k : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]))
            (W.planeDatum hD hc (readsAt_restrictAt P.finite_toSet) σ y χ hχ v) =
          (c₁ * c₂ * γ * lineFiniteFactor P ν x) •
            W.localDatum _ hc (readsAt_restrictAt P.finite_toSet)
              ((readsAt_restrictAt P.finite_toSet).standardRowSchwartzBruhat χ hχ σX y)
              (D.realLineTerm X W h₄ h₇ hD hX hT₁ hT₁0 hT₂ hT₂0 α v)) ∧
      (P.Nonempty → ∀ (y : Matrix b n (piIntegers E (P : Set (HeightOneSpectrum (𝓞 E)))))
        (α : Matrix Unit Unit (InfiniteAdeleRing E))
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.lineTerm X W μ μ' θ θ₁ θ₀ (α, 0)
          (W.planeDatum hD hc (readsAt_restrictAt P.finite_toSet) σ y χ hχ v) = 0) := by
  have hS : ∀ v ∈ P, v.conjPlace ∉ P := by
    simpa using (indicatorOne_mul_star_eq_zero_iff (E := E)).1 hc
  subst hχν
  -- the tame data of `χ`: the reduction of `𝒪_P` to the product of the residue fields
  let R := ∀ v : P, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)
  let : Fintype R := Fintype.ofFinite R
  have : IsLocalHom (piIntegersResidue E (P : Set (HeightOneSpectrum (𝓞 E))) :
      piIntegers E (P : Set (HeightOneSpectrum (𝓞 E))) →+* R) :=
    ⟨fun _ ↦ isUnit_of_isUnit_piIntegersResidue⟩
  let ϖP : (∀ v : (P : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ :=
    MulEquiv.piUnits.symm fun v ↦ ϖ v.val
  have hϖP (v : (P : Set (HeightOneSpectrum (𝓞 E)))) : Valued.v (ϖP.val v) = exp (-1) :=
    hϖ v.val
  obtain ⟨γ, hγ, h_term⟩ := exists_lineTerm_planeDatum_eq hD hX (readsAt_restrictAt P.finite_toSet)
    σ _ hχ W h₄ h₇ hc (mem_piIntegers_of_valued_eq hϖP) (R := R) piIntegersResidue_surjective
    (ker_piIntegersResidue hϖP)
    (fun _ ↦ MulChar.exists_isUnit_one_add_mul_and_inv_piCoprod_ne_one fun v ↦
      Circle.toUnits_comp_ne_one (hψ v))
    (fun x _ ↦ hν.inv_piCoprod_piIntegersResidue hS x) σX hT₁ hT₁0 hT₂ hT₂0 hc₁ hc₂
  set c := extendByOneUnits P.finite_toSet ϖP
  refine ⟨W.α * (star c)⁻¹, γ, rfl, by rw [hγ, ← Nat.card_eq_fintype_card]; rfl, fun y α x v ↦ ?_,
    fun ⟨w, hw⟩ y α v ↦ ?_⟩
  · rw [h_term]
    congr 1
    exact ite_mul_invExtend_mul_dite_eq_lineFiniteFactor ν hS hϖP W.α x
      (hX.smul_vec_k_mul_scalar_mem_integralBox_iff W.α _ _) _ γ
  · simp only [h_term, Matrix.zero_apply, mul_zero,
      map_zero (restrictAt E (P : Set (HeightOneSpectrum (𝓞 E)))),
      invExtend_piIntegers_zero ⟨w, hw⟩, zero_mul, zero_smul]

end IsotropicSplitting

end TauCeti
