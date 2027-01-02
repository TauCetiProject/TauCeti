/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AutomorphicForms.CentralCharacterL2.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BlockUnipotent
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.EquivariantL2
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.ConstantTerm
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The cuspidal spectrum of `GLₙ` with a central character

Let `K` be a number field with adele ring `𝔸`, and let `ω` be a unitary character of `𝔸ˣ` that is
trivial on `Kˣ`. This file defines the subspace of cusp forms in the Hilbert space
`L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω)`, for `n ≥ 1`. A class is cuspidal if its constant terms

`∫ f ([[1, X], [0, 1]] g) dX`, over the adelic matrices `X` modulo the rational matrices,

vanish for almost every `g` and for each of the `n - 1` shapes of two diagonal blocks, that is,
along the unipotent radicals of the standard maximal parabolic subgroups. The irreducible
subrepresentations of this space are the cuspidal automorphic representations of `GLₙ` with central
character `ω`, in their unitary form. In the formal statements about cusp forms the size `n ≥ 1` of
the matrices is written `n + 1`.

The space is an instance of `TauCeti.EquivariantL2.cuspidalSubspace`, for the subgroup
`Z(𝔸) GLₙ(K)` of `GLₙ(𝔸)`. The results on that space apply because `Z(𝔸) GLₙ(K)` and `GLₙ(K)` meet
each of these unipotent radicals `N(𝔸)` in the same group `N(K)`. In particular the cuspidal
subspace is closed (`TauCeti.EquivariantL2.isClosed_cuspidalSubspace`), and `GLₙ(𝔸)` acts on it
unitarily and strongly continuously, by `TauCeti.EquivariantL2.cuspidalRightTranslation`.

An idele class character `χ` gives the character `χ ∘ det` of `GLₙ(𝔸)`. Multiplication by it takes
cusp forms with central character `ω` to cusp forms with central character `ω χⁿ`, and it takes the
representation `π` to its twist `π ⊗ χ`.

## Main definitions

* `TauCeti.cuspidalCentralCharacterL2 hω ρ`: the cuspidal subspace.
* `TauCeti.cuspidalCentralCharacterL2RightTranslation hω ρ`: the representation of `GLₙ(𝔸)` on it.

## Main results

* `TauCeti.toEquivariantL2_mem_cuspidalCentralCharacterL2_iff_hasVanishingConstantTerms`: the class
  of a continuous function is cuspidal exactly when the function has vanishing constant terms, in
  the sense of `TauCeti.GlobalNumberFields.HasVanishingConstantTerms`.
* `TauCeti.unitarilyEquivalent_charTwist_det_centralCharacterL2`,
  `TauCeti.unitarilyEquivalent_charTwist_det_cuspidalCentralCharacterL2`: the twist by `χ ∘ det` of
  the whole space and of the cuspidal subspace for `ω` is the same space for `ω χⁿ`.
* `TauCeti.finrank_contIntertwiningMap_charTwist_det_cuspidalCentralCharacterL2`: a representation
  and its twist by `χ ∘ det` have the same multiplicity in the cuspidal spectra for `ω` and `ω χⁿ`.
* `TauCeti.toEquivariantL2_det_mem_orthogonal_cuspidalCentralCharacterL2`: for `n ≥ 2` the functions
  `χ ∘ det` are orthogonal to the cusp forms.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §10.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.4.
-/

public noncomputable section

open Matrix MeasureTheory Measure MulAction NumberField Matrix.GeneralLinearGroup
  TauCeti.GlobalNumberFields
open scoped ContRepresentation NumberField.AdeleRing

namespace TauCeti

/-! ### The group `Z(𝔸) GLₙ(K)` and unipotent radicals -/

section Unipotent

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α)
  (K : Type*) [Field K] [NumberField K]

/-- `Z(𝔸) GLₙ(K)` meets the block unitriangular group over `𝔸` in a discrete subgroup. -/
instance discreteTopology_centerMulRange_subgroupOf_unitriangularSubgroup :
    DiscreteTopology ((centerMulRange m K 𝔸[K]).subgroupOf (unitriangularSubgroup b 𝔸[K])) := by
  rw [centerMulRange_subgroupOf_unitriangularSubgroup]
  infer_instance

/-- `Z(𝔸) GLₙ(K)` meets the unipotent radical of a maximal parabolic subgroup over `𝔸` in a
cocompact subgroup. -/
instance compactSpace_quotient_centerMulRange_subgroupOf_unitriangularSubgroup (p : m → Prop)
    [DecidablePred p] :
    CompactSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K] ⧸
      (centerMulRange m K 𝔸[K]).subgroupOf
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])) := by
  rw [centerMulRange_subgroupOf_unitriangularSubgroup]
  infer_instance

end Unipotent

/-! ### The cuspidal subspace -/

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {ω χ : 𝔸[K]ˣ →* unitary ℂ}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K 𝔸[K]) x) = 1)
  (ρ : Measure (orbitRel.Quotient (centerMulRange (Fin (n + 1)) K 𝔸[K]) (GL (Fin (n + 1)) 𝔸[K])))
  [IsFiniteMeasureOnCompacts ρ] [NeZero ρ]
  [SMulInvariantMeasure (GL (Fin (n + 1)) 𝔸[K])ᵐᵒᵖ
    (orbitRel.Quotient (centerMulRange (Fin (n + 1)) K 𝔸[K]) (GL (Fin (n + 1)) 𝔸[K])) ρ]

/-- **The space of square integrable cusp forms on `GL (n + 1)` with central character `ω`.** It is
the closed subspace of `L²(Z(𝔸) GL(K) \ GL(𝔸), ω)` of the classes of functions whose constant terms
along the unipotent radicals of the `n` standard maximal parabolic subgroups vanish almost
everywhere. -/
abbrev cuspidalCentralCharacterL2 : Submodule ℂ (CentralCharacterL2 (ι := Fin (n + 1)) hω ρ) :=
  EquivariantL2.cuspidalSubspace ℂ ρ (ω := centerMulRangeCharacter ω hω)
    (N := fun k : Fin n ↦ unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K])
    fun _ ↦ centerMulRangeCharacter_eq_one_of_mem_unitriangularSubgroup hω

/-- The representation of `GL (n + 1)` over the adeles by right translation on the space of square
integrable cusp forms with central character `ω`. -/
abbrev cuspidalCentralCharacterL2RightTranslation :
    ContRepresentation ℂ (GL (Fin (n + 1)) 𝔸[K]) (cuspidalCentralCharacterL2 hω ρ) :=
  EquivariantL2.cuspidalRightTranslation ℂ ρ fun _ ↦
    centerMulRangeCharacter_eq_one_of_mem_unitriangularSubgroup hω

variable {hω ρ}

/-- **Cuspidality of continuous functions.** The class of a continuous function with central
character `ω` is cuspidal exactly when the function has vanishing constant terms along the standard
maximal parabolic subgroups. -/
theorem toEquivariantL2_mem_cuspidalCentralCharacterL2_iff_hasVanishingConstantTerms
    {f : GL (Fin (n + 1)) 𝔸[K] → ℂ} (hf : IsEquivariantL2 (centerMulRangeCharacter ω hω) ρ f)
    (hfc : Continuous f) :
    hf.toEquivariantL2 ∈ cuspidalCentralCharacterL2 hω ρ ↔ HasVanishingConstantTerms f := by
  rw [EquivariantL2.toEquivariantL2_mem_cuspidalSubspace_iff_of_continuous hf hfc,
    hasVanishingConstantTerms_iff_constantTerm_eq_zero hfc fun γ g ↦ ?_]
  · refine forall_congr' fun k ↦ ?_
    rw [Subgroup.constantTerm_congr_subgroupOf _ _
      (centerMulRange_subgroupOf_unitriangularSubgroup K 𝔸[K] _)]
  · have h := hf.map_smul ⟨_, map_mem_centerMulRange (γ : GL (Fin (n + 1)) K)⟩ g
    rw [UpperUnitriangularGroup.coe_map]
    rwa [centerMulRangeCharacter_map, OneMemClass.coe_one, one_smul, Subgroup.smul_def,
      smul_eq_mul] at h

/-! ### Twists by idele class characters -/

section Twist

variable (hχ : Continuous χ) (hχK : ∀ x : Kˣ, χ (Units.map (algebraMap K 𝔸[K]) x) = 1)

private theorem measurable_coe_comp_det {m : Type*} [Fintype m] [DecidableEq m]
    (hχ : Continuous χ) : Measurable fun g : GL m 𝔸[K] ↦ ((χ.comp det) g : ℂ) :=
  (continuous_subtypeVal.comp (hχ.comp GeneralLinearGroup.continuous_det)).measurable

include hχ hχK in
/-- **Twisting the spectrum of `GLₙ`**: for idele class characters `ω` and `χ`, the twist by
`χ ∘ det` of the representation of `GLₙ(𝔸)` on `L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω)` is unitarily
equivalent to the representation on `L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω χⁿ)`. -/
theorem unitarilyEquivalent_charTwist_det_centralCharacterL2 {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {ρ : Measure (orbitRel.Quotient (centerMulRange m K 𝔸[K]) (GL m 𝔸[K]))}
    [SMulInvariantMeasure (GL m 𝔸[K])ᵐᵒᵖ
      (orbitRel.Quotient (centerMulRange m K 𝔸[K]) (GL m 𝔸[K])) ρ]
    {hωχ : ∀ x : Kˣ, (ω * χ ^ Fintype.card m) (Units.map (algebraMap K 𝔸[K]) x) = 1} :
    (ContRepresentation.charTwist (Unitary.toUnits.comp (χ.comp det))
      (EquivariantL2.rightTranslation (GL m 𝔸[K]) ℂ
        (centerMulRangeCharacter ω hω) ρ)).UnitarilyEquivalent
      (EquivariantL2.rightTranslation (GL m 𝔸[K]) ℂ
        (centerMulRangeCharacter (ω * χ ^ Fintype.card m) hωχ) ρ) :=
  EquivariantL2.unitarilyEquivalent_charTwist_rightTranslation (measurable_coe_comp_det hχ)
    fun k ↦ centerMulRangeCharacter_mul_pow_card hω hχK k

include hχK in
private theorem centerMulRangeCharacter_mul_pow
    {hωχ : ∀ x : Kˣ, (ω * χ ^ (n + 1)) (Units.map (algebraMap K 𝔸[K]) x) = 1}
    (k : centerMulRange (Fin (n + 1)) K 𝔸[K]) :
    centerMulRangeCharacter (ω * χ ^ (n + 1)) hωχ k =
      (χ.comp det) (k : GL (Fin (n + 1)) 𝔸[K]) * centerMulRangeCharacter ω hω k := by
  have h := centerMulRangeCharacter_mul_pow_card (n := Fin (n + 1)) hω hχK
    (hωχ := by rwa [Fintype.card_fin]) k
  simpa only [Fintype.card_fin, MonoidHom.comp_apply] using h

/-- The character `χ ∘ det` is trivial on unipotent radicals. -/
private theorem comp_det_apply_eq_one {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    {b : m → α} {g : GL m 𝔸[K]} (hg : g ∈ unitriangularSubgroup b 𝔸[K]) : (χ.comp det) g = 1 := by
  have h : det g = 1 := Units.ext ((mem_unitriangularSubgroup b).1 hg).det_eq_one
  rw [MonoidHom.comp_apply, h, map_one]

include hχ hχK in
/-- **Twisting the cuspidal spectrum of `GLₙ`**: for idele class characters `ω` and `χ`, the twist
by `χ ∘ det` of the representation on the cusp forms on `GL (n + 1)` with central character `ω` is
unitarily equivalent to the representation on those with central character `ω χ ^ (n + 1)`. -/
theorem unitarilyEquivalent_charTwist_det_cuspidalCentralCharacterL2
    {hωχ : ∀ x : Kˣ, (ω * χ ^ (n + 1)) (Units.map (algebraMap K 𝔸[K]) x) = 1} :
    (ContRepresentation.charTwist (Unitary.toUnits.comp (χ.comp det))
      (cuspidalCentralCharacterL2RightTranslation hω ρ)).UnitarilyEquivalent
      (cuspidalCentralCharacterL2RightTranslation hωχ ρ) :=
  EquivariantL2.unitarilyEquivalent_charTwist_cuspidalRightTranslation (measurable_coe_comp_det hχ)
    (centerMulRangeCharacter_mul_pow hχK) fun _ _ ↦ comp_det_apply_eq_one

include hχ hχK in
/-- **Twisting preserves multiplicities of cuspidal representations**: the twist `σ ⊗ χ` occurs in
the cuspidal spectrum with central character `ω χ ^ (n + 1)` as often as `σ` occurs in the cuspidal
spectrum with central character `ω`. -/
theorem finrank_contIntertwiningMap_charTwist_det_cuspidalCentralCharacterL2 {V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    [ContinuousConstSMul ℂ V] (σ : ContRepresentation ℂ (GL (Fin (n + 1)) 𝔸[K]) V)
    {hωχ : ∀ x : Kˣ, (ω * χ ^ (n + 1)) (Units.map (algebraMap K 𝔸[K]) x) = 1} :
    Module.finrank ℂ (ContRepresentation.charTwist (Unitary.toUnits.comp (χ.comp det)) σ →ⁱL
        cuspidalCentralCharacterL2RightTranslation hωχ ρ) =
      Module.finrank ℂ (σ →ⁱL cuspidalCentralCharacterL2RightTranslation hω ρ) :=
  EquivariantL2.finrank_contIntertwiningMap_charTwist_cuspidalRightTranslation
    (measurable_coe_comp_det hχ) (centerMulRangeCharacter_mul_pow hχK)
    (fun _ _ ↦ comp_det_apply_eq_one) σ

end Twist

/-- **Characters are orthogonal to cusp forms**: if `n ≥ 1` and a function `χ ∘ det` lies in the
space of square integrable functions on `GL (n + 1)` with central character `ω`, then it is
orthogonal to the cusp forms. -/
theorem toEquivariantL2_det_mem_orthogonal_cuspidalCentralCharacterL2 [NeZero n]
    (h : IsEquivariantL2 (centerMulRangeCharacter ω hω) ρ
      fun g : GL (Fin (n + 1)) 𝔸[K] ↦ (χ (det g) : ℂ)) :
    h.toEquivariantL2 ∈ (cuspidalCentralCharacterL2 hω ρ)ᗮ :=
  EquivariantL2.toEquivariantL2_character_mem_orthogonal_cuspidalSubspace (χ := χ.comp det) h
    (i := 0) fun _ ↦ comp_det_apply_eq_one

end TauCeti
