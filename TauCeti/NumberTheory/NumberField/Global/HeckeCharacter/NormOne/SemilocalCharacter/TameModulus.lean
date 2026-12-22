/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Reduction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.MulChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers.Quotient
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.MatrixLift

/-!
# The local character of a tame character, read modulo the modulus

Let `ν` be a character of the norm-one ideles that is tame for `(𝔪, χ)`, and let `S`, the set of
places dividing `𝔪`, contain no place together with its conjugate. Then the local character of `ν`
on `∏_{v ∈ S} 𝒪_v` is `χ`, extended by zero, at the reduction modulo `𝔪`
(`TauCeti.CMType.IsTameFor.semilocalIntegerCharacter_eq_compLocalHom`,
`TauCeti.CMType.IsTameFor.semilocalIntegerCharacter_apply`). So functions of matrices matched
modulo `𝔪` for `χ` lift to functions matched over `∏_{v ∈ S} 𝒪_v` for the local character of `ν`
(`TauCeti.CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift`).

## References

Adapted from `New.Exchange.isLocalHom_and_semilocalChar_eq_of_modulusResidue` and
`New.Exchange.exists_areMatched_modDatum_eq` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the lifts are shown to exist; here they
are given by the reduction.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti

namespace CMType

open GlobalNumberFields GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {𝔪 : Ideal (𝓞 E)}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

namespace IsTameFor

/-- If `ν` is tame for `(𝔪, χ)` and `S`, the set of places dividing `𝔪`, contains no place together
with its conjugate, then the local character of `ν` on `∏_{v ∈ S} 𝒪_v` is `χ`, extended by zero,
composed with the reduction modulo `𝔪`. The reduction is a local homomorphism by
`isLocalHom_piIntegersQuotient`. -/
theorem semilocalIntegerCharacter_eq_compLocalHom (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S)
    [IsLocalHom (piIntegersQuotient (K := E) (S := S) fun v hv ↦ (hS v).2 hv)] :
    semilocalIntegerCharacter S.finite_toSet ν = (quotientCompletedIdealMulChar E h.ne_bot
      χ).compLocalHom (piIntegersQuotient (K := E) (S := S) fun v hv ↦ (hS v).2 hv) := by
  -- both sides vanish off the units, so it suffices to compare them on units
  obtain ⟨-, Q, hQ, ψ, hν, -, rfl⟩ := CMType.isTameFor_iff.1 h
  obtain rfl : Q = S := Finset.ext fun v ↦ (hQ v).trans (hS v).symm
  refine MulChar.ext fun t ↦ ?_
  rw [hν.semilocalIntegerCharacter_apply_units hconj, MulChar.compLocalHom_apply]
  have hu := t.isUnit.map (piIntegersQuotient (K := E) (S := Q) fun v hv ↦ (hS v).2 hv)
  rw [← hu.unit_spec, quotientCompletedIdealMulChar_apply_units, tamePartCharacter_apply]
  refine .trans (Finset.prod_congr rfl fun v _ ↦ ?_) (map_prod Circle.coeHom _ _).symm
  refine congrArg _ (congrArg _ (Units.ext ?_))
  -- both sides are the residue at `v` of the component of `t` at `v`
  have hv := (hS v).1 v.property
  exact ((v.val.quotientResidue_quotientEquivQuotientCompletedIdeal_symm h.ne_bot hv _).trans
    (quotientCompletedIdealResidue_piIntegersQuotient (fun v hv ↦ (hS v).2 hv) hv t.val)).symm

/-- If `ν` is tame for `(𝔪, χ)` and `S`, the set of places dividing `𝔪`, contains no place together
with its conjugate, then the local character of `ν` at `x ∈ ∏_{v ∈ S} 𝒪_v` is `χ`, extended by
zero, at the reduction of `x` modulo `𝔪`. -/
theorem semilocalIntegerCharacter_apply (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S) (x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
    semilocalIntegerCharacter S.finite_toSet ν x =
      quotientCompletedIdealMulChar E h.ne_bot χ
        (piIntegersQuotient (fun v hv ↦ (hS v).2 hv) x) := by
  have := isLocalHom_piIntegersQuotient (K := E) (S := S) (fun v hv ↦ (hS v).2 hv)
    fun v hv ↦ (hS v).1 hv
  rw [h.semilocalIntegerCharacter_eq_compLocalHom hS hconj, MulChar.compLocalHom_apply]

/-- **Matched functions lift from the modulus to the completions.** Let `ν` be tame for `(𝔪, χ)`,
and let `S`, the set of places dividing `𝔪`, contain no place together with its conjugate. If `Φ₀`
and `Ψ₀` are matched modulo `𝔪` for `χ`, then their lifts are matched over `∏_{v ∈ S} 𝒪_v` for the
local character of `ν`. -/
theorem areMatrixPartners_piIntegersQuotientLift (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S) {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b]
    {Φ₀ : Matrix a (b ⊕ a) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    {Ψ₀ : Matrix (b ⊕ a) b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪)).AreMatrixPartners
      ((quotientCompletedIdealMulChar E h.ne_bot χ).domRestrict ⊤) Φ₀ Ψ₀) :
    (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
      (semilocalIntegerCharacter S.finite_toSet ν)
      (fun x ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Φ₀).val
        fun i ↦ x i.1 i.2)
      (fun y ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Ψ₀).val
        fun i ↦ y i.1 i.2) := by
  have := isLocalHom_piIntegersQuotient (K := E) (S := S) (fun v hv ↦ (hS v).2 hv)
    fun v hv ↦ (hS v).1 hv
  rw [h.semilocalIntegerCharacter_eq_compLocalHom hS hconj]
  simp only [piIntegersQuotientLift_apply]
  exact hm.matrixLift_of_top _ (piIntegersQuotient_surjective _)

end IsTameFor

end CMType

end TauCeti
