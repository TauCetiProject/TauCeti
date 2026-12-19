/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity

/-!
# The cyclotomic tower character and principal units

When the absolute cyclotomic character of a field is surjective, the Galois group of its
full cyclotomic tower is topologically isomorphic to the group of p-adic units. More generally,
when the image contains the principal units of depth `f`, the corresponding subgroup of the
cyclotomic tower Galois group is topologically isomorphic to those principal units. A chosen
principal unit of exact depth parameterizes this subgroup by the additive p-adic integers.
The results over the p-adic rationals are instances of these constructions.
-/

public section

namespace TauCeti

section General

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

local notation "F" => cyclotomicTower p K L
local notation "χ" => cyclotomicTowerCharacter p K L

/-- A surjective absolute cyclotomic character identifies the Galois group of the full
cyclotomic tower with the p-adic units as a topological group. -/
noncomputable def cyclotomicTowerCharacterEquiv
    (hK : Function.Surjective (localCyclotomicCharacter p K)) : (F ≃ₐ[K] F) ≃ₜ* ℤ_[p]ˣ :=
  ContinuousMulEquiv.ofBijectiveOfCompact χ (continuous_cyclotomicTowerCharacter p K L)
    ⟨cyclotomicTowerCharacter_injective p K L, by
      rw [← MonoidHom.range_eq_top, range_cyclotomicTowerCharacter, MonoidHom.range_eq_top]
      exact hK⟩

/-- In the surjective case the equivalence acts by the cyclotomic character. -/
@[simp]
theorem cyclotomicTowerCharacterEquiv_apply
    (hK : Function.Surjective (localCyclotomicCharacter p K)) (σ : F ≃ₐ[K] F) :
    cyclotomicTowerCharacterEquiv p K L hK σ = χ σ :=
  congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ

/-- The inverse equivalence gives the automorphism with the prescribed character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerCharacterEquiv_symm
    (hK : Function.Surjective (localCyclotomicCharacter p K)) (u : ℤ_[p]ˣ) :
    χ ((cyclotomicTowerCharacterEquiv p K L hK).symm u) = u := by
  rw [← cyclotomicTowerCharacterEquiv_apply _ _ _ hK, ContinuousMulEquiv.apply_symm_apply]

variable {f : ℕ} (hK : unitsPrincipal p f ≤ (localCyclotomicCharacter p K).range)

local notation "H" => Subgroup.comap (cyclotomicTowerCharacter p K L) (unitsPrincipal p f)

variable (f) in
private noncomputable def restrictedTowerCharacter : H →* unitsPrincipal p f :=
  ((χ).comp (H).subtype).codRestrict (unitsPrincipal p f) fun σ ↦ σ.property

private theorem compactSpacePrincipalComap : CompactSpace H :=
  isCompact_iff_compactSpace.mp
    ((isClosed_unitsPrincipal p f).preimage (continuous_cyclotomicTowerCharacter p K L)).isCompact

include hK

/-- When the absolute character image contains the principal units of depth `f`, the subgroup
of tower automorphisms lying above them is topologically isomorphic to the principal units. -/
noncomputable def cyclotomicTowerPrincipalCharacterEquiv : H ≃ₜ* unitsPrincipal p f := by
  haveI : CompactSpace H := compactSpacePrincipalComap p K L
  refine ContinuousMulEquiv.ofBijectiveOfCompact (restrictedTowerCharacter p K L f) ?_ ?_
  · exact ((continuous_cyclotomicTowerCharacter p K L).comp continuous_subtypeVal).subtype_mk _
  · refine ⟨fun σ τ h ↦ Subtype.ext (cyclotomicTowerCharacter_injective p K L
      (congrArg Subtype.val h)), fun u ↦ ?_⟩
    have hu : (u : ℤ_[p]ˣ) ∈ (χ).range := by
      rw [range_cyclotomicTowerCharacter]
      exact hK u.property
    obtain ⟨σ, hσ⟩ := hu
    exact ⟨⟨σ, Subgroup.mem_comap.mpr (by rw [hσ]; exact u.property)⟩, Subtype.ext hσ⟩

/-- The equivalence on the principal-depth subgroup is given by the tower character. -/
@[simp]
theorem cyclotomicTowerPrincipalCharacterEquiv_apply (σ : H) :
    (cyclotomicTowerPrincipalCharacterEquiv p K L hK σ : ℤ_[p]ˣ) = χ σ := by
  have : CompactSpace H := compactSpacePrincipalComap p K L
  exact congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ)

/-- The inverse of the principal-depth equivalence has the prescribed character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerPrincipalCharacterEquiv_symm
    (u : unitsPrincipal p f) :
    χ ((cyclotomicTowerPrincipalCharacterEquiv p K L hK).symm u : H) = u := by
  rw [← cyclotomicTowerPrincipalCharacterEquiv_apply _ _ _ hK,
    ContinuousMulEquiv.apply_symm_apply]

/-- A principal unit of exact depth gives a continuous embedding of the additive p-adic
integers into the tower Galois group as soon as the principal subgroup lies in the
character image. -/
noncomputable def cyclotomicTowerPrincipalParameterizationOfLe (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) : Multiplicative ℤ_[p] →ₜ* (F ≃ₐ[K] F) :=
  (⟨(H).subtype, continuous_subtypeVal⟩ : H →ₜ* (F ≃ₐ[K] F)).comp
    ((cyclotomicTowerPrincipalCharacterEquiv p K L hK).symm.toContinuousMonoidHom.comp
      (principalUnitsEquiv hf hf₂ hw hw').toContinuousMonoidHom)

/-- Evaluation of the parameterization through the principal-character equivalence. -/
@[simp]
theorem cyclotomicTowerPrincipalParameterizationOfLe_apply (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw' z =
      ((cyclotomicTowerPrincipalCharacterEquiv p K L hK).symm
        (principalUnitsEquiv hf hf₂ hw hw' z) : H) := by
  simp only [cyclotomicTowerPrincipalParameterizationOfLe, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom]
  -- The continuous homomorphism is constructed from the subgroup subtype homomorphism,
  -- so its underlying function is definitionally the subtype coercion.
  rfl

/-- The parameterized automorphism has the prescribed principal-unit character. -/
theorem cyclotomicTowerPrincipalParameterizationOfLe_character (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    χ (cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw' z) =
      (principalUnitsEquiv hf hf₂ hw hw' z : ℤ_[p]ˣ) := by
  rw [cyclotomicTowerPrincipalParameterizationOfLe_apply,
    cyclotomicTowerCharacter_cyclotomicTowerPrincipalCharacterEquiv_symm]

/-- The principal-unit parameterization is injective. -/
theorem cyclotomicTowerPrincipalParameterizationOfLe_injective (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Function.Injective (cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw') := by
  intro x y h
  apply (principalUnitsEquiv hf hf₂ hw hw').injective
  apply Subtype.ext
  rw [← cyclotomicTowerPrincipalParameterizationOfLe_character p K L hK hf hf₂ hw hw',
    ← cyclotomicTowerPrincipalParameterizationOfLe_character p K L hK hf hf₂ hw hw', h]

/-- The parameterization has precisely the Galois subgroup of principal depth at least `f`
as its image. -/
theorem cyclotomicTowerPrincipalParameterizationOfLe_range (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    (cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw').toMonoidHom.range =
      H := by
  ext σ
  constructor
  · rintro ⟨z, rfl⟩
    apply Subgroup.mem_comap.mpr
    rw [ContinuousMonoidHom.coe_toMonoidHom]
    -- Coercion to a monoid homomorphism retains the underlying function of the continuous one.
    change χ (cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw' z) ∈
      unitsPrincipal p f
    rw [cyclotomicTowerPrincipalParameterizationOfLe_character]
    exact (principalUnitsEquiv hf hf₂ hw hw' z).property
  · intro hs
    let u : unitsPrincipal p f := ⟨χ σ, Subgroup.mem_comap.mp hs⟩
    refine ⟨(principalUnitsEquiv hf hf₂ hw hw').symm u, ?_⟩
    apply cyclotomicTowerCharacter_injective p K L
    have he := cyclotomicTowerPrincipalParameterizationOfLe_character p K L hK hf hf₂ hw hw'
      ((principalUnitsEquiv hf hf₂ hw hw').symm u)
    rw [ContinuousMulEquiv.apply_symm_apply] at he
    exact he

/-- The additive generator one is sent to the automorphism with character `w`. -/
theorem cyclotomicTowerPrincipalParameterizationOfLe_character_one (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    χ (cyclotomicTowerPrincipalParameterizationOfLe p K L hK hf hf₂ hw hw'
      (Multiplicative.ofAdd 1)) = w := by
  rw [cyclotomicTowerPrincipalParameterizationOfLe_character, principalUnitsEquiv_ofAdd_one]

end General

section RatPadic

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

local notation "F" => cyclotomicTower p ℚ_[p] L

/-- Over the p-adic rationals the full cyclotomic tower has Galois group
topologically isomorphic to the group of p-adic units. -/
noncomputable def cyclotomicTowerCharacterEquivRatPadic : (F ≃ₐ[ℚ_[p]] F) ≃ₜ* ℤ_[p]ˣ :=
  cyclotomicTowerCharacterEquiv p ℚ_[p] L (surjective_localCyclotomicCharacter_ratPadic p)

/-- Evaluation of the character equivalence over the p-adic rationals. -/
@[simp]
theorem cyclotomicTowerCharacterEquivRatPadic_apply (σ : F ≃ₐ[ℚ_[p]] F) :
    cyclotomicTowerCharacterEquivRatPadic p L σ = cyclotomicTowerCharacter p ℚ_[p] L σ :=
  cyclotomicTowerCharacterEquiv_apply p ℚ_[p] L _ σ

/-- The inverse equivalence over the p-adic rationals has the prescribed character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerCharacterEquivRatPadic_symm (u : ℤ_[p]ˣ) :
    cyclotomicTowerCharacter p ℚ_[p] L ((cyclotomicTowerCharacterEquivRatPadic p L).symm u) = u :=
  cyclotomicTowerCharacter_cyclotomicTowerCharacterEquiv_symm p ℚ_[p] L _ u

private theorem unitsPrincipal_le_ratPadic_range (f : ℕ) :
    unitsPrincipal p f ≤ (localCyclotomicCharacter p ℚ_[p]).range := by
  rw [MonoidHom.range_eq_top.mpr (surjective_localCyclotomicCharacter_ratPadic p)]
  exact le_top

/-- A chosen principal unit of exact depth gives a continuous embedding of the additive
p-adic integers into the Galois group of the full cyclotomic tower over the p-adic rationals. -/
noncomputable def cyclotomicTowerPrincipalParameterization {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Multiplicative ℤ_[p] →ₜ* (F ≃ₐ[ℚ_[p]] F) :=
  cyclotomicTowerPrincipalParameterizationOfLe p ℚ_[p] L
    (unitsPrincipal_le_ratPadic_range p f) hf hf₂ hw hw'

/-- The parameterized automorphism has the prescribed principal-unit character. -/
theorem cyclotomicTowerPrincipalParameterization_character {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw' z) =
      (principalUnitsEquiv hf hf₂ hw hw' z : ℤ_[p]ˣ) :=
  cyclotomicTowerPrincipalParameterizationOfLe_character p ℚ_[p] L _ hf hf₂ hw hw' z

/-- Evaluation of the parameterization over the p-adic rationals through the character
equivalence. -/
@[simp]
theorem cyclotomicTowerPrincipalParameterization_apply {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw' z =
      (cyclotomicTowerCharacterEquivRatPadic p L).symm
        (principalUnitsEquiv hf hf₂ hw hw' z : ℤ_[p]ˣ) := by
  apply cyclotomicTowerCharacter_injective p ℚ_[p] L
  rw [cyclotomicTowerPrincipalParameterization_character,
    cyclotomicTowerCharacter_cyclotomicTowerCharacterEquivRatPadic_symm]

/-- The principal-unit parameterization is injective. -/
theorem cyclotomicTowerPrincipalParameterization_injective {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Function.Injective (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw') :=
  cyclotomicTowerPrincipalParameterizationOfLe_injective p ℚ_[p] L _ hf hf₂ hw hw'

/-- The parameterization has precisely the Galois subgroup whose character has principal
depth at least f as its image. -/
theorem cyclotomicTowerPrincipalParameterization_range {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw').toMonoidHom.range =
      (unitsPrincipal p f).comap (cyclotomicTowerCharacter p ℚ_[p] L) :=
  cyclotomicTowerPrincipalParameterizationOfLe_range p ℚ_[p] L _ hf hf₂ hw hw'

/-- At the additive generator one, the parameterized Galois element has character w. -/
theorem cyclotomicTowerPrincipalParameterization_character_one {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw'
        (Multiplicative.ofAdd 1)) = w := by
  rw [cyclotomicTowerPrincipalParameterization_character, principalUnitsEquiv_ofAdd_one]

end RatPadic

end TauCeti
