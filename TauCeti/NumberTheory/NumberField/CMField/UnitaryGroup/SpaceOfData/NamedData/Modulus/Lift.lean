/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Matrix.LocallyConstant
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Reduction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.PiIntegers
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus

/-!
# Matched functions modulo an ideal, on the completions at the ramified places

Let `𝔪` be a nonzero ideal of the ring of integers of a CM field `E` and `S` the set of places that
divide it. A function of matrices over `Ô ⧸ 𝔪Ô` lifts to a function of matrices over
`∏_{v ∈ S} E_v` along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ 𝔪Ô` (`TauCeti.piIntegersQuotientLift`).

The theta datum attached to a function modulo a conjugation-free modulus is the datum attached to
its lift (`TauCeti.WeilData.modDatum_eq_localDatum`). If a character `ν` of the norm-one ideles is
tame for `(𝔪, χ)`, then the lifts of functions matched modulo `𝔪` for `χ` are matched over
`∏_{v ∈ S} 𝒪_v` for the local character of `ν`
(`TauCeti.CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift`). So an identity for matched
functions on the completions at `S` gives the same identity for matched functions modulo `𝔪`.

## References

Adapted from `New.Exchange.isLocalHom_and_semilocalChar_eq_of_modulusResidue`,
`New.Exchange.liftFn_eq_and_isLocallyConstant_liftIntegralFn` and
`New.Exchange.exists_areMatched_modDatum_eq` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the lifts are shown to exist; here they
are given by the reduction.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix

namespace TauCeti

section Lift

variable {R K m n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite m] [Finite n] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)
  {N : Ideal R} (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)

/-- The lift to finite adelic matrices of a function `Ψ` of matrices modulo `NÔ` is its lift
along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ`, read at the components at `S`. -/
theorem integralBoxResidueLift_eq_matrixLift
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ)
    (x : m × n → FiniteAdeleRing R K) :
    integralBoxResidueLift S N (fun r ↦ Ψ (of (Function.curry r))) x =
      (piIntegers K S).matrixLift (piIntegersQuotient hN) Ψ
        (of fun i j ↦ restrictAt K S (x (i, j))) := by
  by_cases hx : x ∈ integralBox S
  · have hx' := mem_integralBox_iff_forall_restrictAt_mem.1 hx
    rw [integralBoxResidueLift_of_mem _ _ _ hx, Subring.matrixLift_of_forall_mem _ _ _
      (x := of fun i j ↦ restrictAt K S (x (i, j))) fun i j ↦ hx' (i, j)]
    exact congrArg Ψ (Matrix.ext fun i j ↦
      integralBoxResidue_eq_piIntegersQuotient hN ⟨x, hx⟩ (i, j))
  · rw [integralBoxResidueLift_of_notMem _ _ _ hx, Subring.matrixLift_of_not_forall_mem _ _ _
      fun h ↦ hx (mem_integralBox_iff_forall_restrictAt_mem.2 fun i ↦ h i.1 i.2)]

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- The lift along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` of a function `Ψ` of matrices modulo `NÔ`,
for `N ≠ 0`, as a locally constant function with compact support of the entries of a matrix over
`∏_{v ∈ S} K_v`. -/
def piIntegersQuotientLift (hN₀ : N ≠ ⊥)
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    LocallyConstant.compactlySupported ℂ (m × n → ∀ v : S, v.val.adicCompletion K) ℂ :=
  Subring.matrixLiftSchwartzBruhat (readsAt_restrictAt hS).isOpen
    (readsAt_restrictAt hS).isCompact (isLocallyConstant_piIntegersQuotient hN hN₀) Ψ

/-- The values of the lift: `Ψ` of the reduction at a matrix over `∏_{v ∈ S} 𝒪_v`, and `0` at every
other matrix. -/
@[simp]
theorem piIntegersQuotientLift_apply (hN₀ : N ≠ ⊥)
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ)
    (y : m × n → ∀ v : S, v.val.adicCompletion K) :
    (piIntegersQuotientLift hS hN hN₀ Ψ).val y =
      (piIntegers K S).matrixLift (piIntegersQuotient hN) Ψ (of fun i j ↦ y (i, j)) :=
  Subring.matrixLiftSchwartzBruhat_apply ..

end Lift

section QuotientCharacter

variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {N : Ideal R}

/-- For a nonzero ideal `N`, the character `χ` of `(R ⧸ N)ˣ`, read on the units of `Ô ⧸ NÔ` through
`R ⧸ N ≃ Ô ⧸ NÔ` and extended by zero to the other elements. -/
def quotientMulChar (hN₀ : N ≠ ⊥) (χ : (R ⧸ N)ˣ →* Circle) :
    MulChar (integralAdeles R K ⧸ completedIdeal K N) ℂ :=
  MulChar.ofUnitHom <| Circle.toUnits.comp <| χ.comp <|
    Units.map (quotientEquivQuotientCompletedIdeal K hN₀).symm.toMonoidHom

/-- On a unit of `Ô ⧸ NÔ`, `quotientMulChar` is the value of `χ` at the corresponding unit of
`R ⧸ N`. -/
@[simp]
theorem quotientMulChar_apply_units (hN₀ : N ≠ ⊥) (χ : (R ⧸ N)ˣ →* Circle)
    (u : (integralAdeles R K ⧸ completedIdeal K N)ˣ) :
    quotientMulChar K hN₀ χ u =
      χ (Units.map (quotientEquivQuotientCompletedIdeal K hN₀).symm.toMonoidHom u) := by
  rw [quotientMulChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, Circle.toUnits_apply,
    Units.val_mk0, MonoidHom.comp_apply]

end QuotientCharacter

open GlobalNumberFields GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- The theta datum of a function `Ψ` modulo a conjugation-free modulus `𝔪` is the datum of the lift
of `Ψ` to the completions at the places dividing `𝔪`. -/
theorem WeilData.modDatum_eq_localDatum (W : WeilData Φ) {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [DecidableEq (InfinitePlace E)] (s : m × n → ℤˣ)
    {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : Matrix m n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.modDatum h𝔪 (fun r ↦ Ψ (of (Function.curry r))) v =
      W.localDatum s h𝔪.indicatorOne_support_mul_star_eq_zero
        (readsAt_restrictAt 𝔪.support.finite_toSet)
        (piIntegersQuotientLift 𝔪.support.finite_toSet
          (fun v hv ↦ (𝔪.mem_support_iff v).2 (Ideal.dvd_iff_le.2 hv))
          𝔪.finitePart_ne_bot Ψ) v := by
  rw [W.modDatum_eq_realIntegrated, W.localDatum_def]
  congr 3
  refine Subtype.ext (funext fun x ↦ ?_)
  exact (integralBoxResidueLift_eq_matrixLift _ Ψ x).trans
    (piIntegersQuotientLift_apply _ _ 𝔪.finitePart_ne_bot Ψ (restrictAt E _ ∘ x)).symm

variable {𝔪 : Ideal (𝓞 E)} {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  {d : InfinitePlace E → ℤ} {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- If `ν` is tame for `(𝔪, χ)` and `S`, the set of places dividing `𝔪`, contains no place together
with its conjugate, then the local character of `ν` at `x ∈ ∏_{v ∈ S} 𝒪_v` is `χ`, extended by
zero, at the reduction of `x` modulo `𝔪`. -/
theorem CMType.IsTameFor.semilocalIntegerCharacter_apply (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S) (x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
    semilocalIntegerCharacter S.finite_toSet ν x =
      quotientMulChar E h.ne_bot χ (piIntegersQuotient (fun v hv ↦ (hS v).2 hv) x) := by
  have := isLocalHom_piIntegersQuotient (K := E) (S := S) (fun v hv ↦ (hS v).2 hv)
    fun v hv ↦ (hS v).1 hv
  -- both sides vanish off the units, so it suffices to compare them on units
  suffices heq : semilocalIntegerCharacter S.finite_toSet ν = (quotientMulChar E h.ne_bot
      χ).compLocalHom (piIntegersQuotient (K := E) (S := S) fun v hv ↦ (hS v).2 hv) by
    rw [heq, MulChar.compLocalHom_apply]
  obtain ⟨-, Q, hQ, ψ, hν, -, rfl⟩ := CMType.isTameFor_iff.1 h
  obtain rfl : Q = S := Finset.ext fun v ↦ (hQ v).trans (hS v).symm
  refine MulChar.ext fun t ↦ ?_
  rw [hν.semilocalIntegerCharacter_apply_units hconj, MulChar.compLocalHom_apply]
  have hu := t.isUnit.map (piIntegersQuotient (K := E) (S := Q) fun v hv ↦ (hS v).2 hv)
  rw [← hu.unit_spec, quotientMulChar_apply_units, tamePartCharacter_apply]
  refine .trans (Finset.prod_congr rfl fun v _ ↦ ?_) (map_prod Circle.coeHom _ _).symm
  refine congrArg _ (congrArg _ (Units.ext ?_))
  -- both sides are the residue at `v` of the component of `t` at `v`
  have hv := (hS v).1 v.property
  exact ((v.val.quotientResidue_quotientEquivQuotientCompletedIdeal_symm h.ne_bot hv _).trans
    (quotientCompletedIdealResidue_piIntegersQuotient (fun v hv ↦ (hS v).2 hv) hv t.val)).symm

/-- **Matched functions lift from the modulus to the completions.** Let `ν` be tame for `(𝔪, χ)`,
and let `S`, the set of places dividing `𝔪`, contain no place together with its conjugate. If `Φ₀`
and `Ψ₀` are matched modulo `𝔪` for `χ`, then their lifts are matched over `∏_{v ∈ S} 𝒪_v` for the
local character of `ν`. -/
theorem CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S) {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b]
    {Φ₀ : Matrix a (b ⊕ a) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    {Ψ₀ : Matrix (b ⊕ a) b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪)).AreMatrixPartners
      ((quotientMulChar E h.ne_bot χ).domRestrict ⊤) Φ₀ Ψ₀) :
    (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
      (semilocalIntegerCharacter S.finite_toSet ν)
      (fun x ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Φ₀).val
        fun i ↦ x i.1 i.2)
      (fun y ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Ψ₀).val
        fun i ↦ y i.1 i.2) := by
  have := isLocalHom_piIntegersQuotient (K := E) (S := S) (fun v hv ↦ (hS v).2 hv)
    fun v hv ↦ (hS v).1 hv
  have hχ : semilocalIntegerCharacter S.finite_toSet ν = (quotientMulChar E h.ne_bot
      χ).compLocalHom (piIntegersQuotient (K := E) (S := S) fun v hv ↦ (hS v).2 hv) :=
    MulChar.ext' fun x ↦ (h.semilocalIntegerCharacter_apply hS hconj x).trans
      (MulChar.compLocalHom_apply ..).symm
  rw [hχ]
  simp only [piIntegersQuotientLift_apply]
  exact hm.matrixLift_of_top _ (piIntegersQuotient_surjective _)

end TauCeti
