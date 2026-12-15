/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Quotient
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Profinite.Hopfian
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The cyclotomic ℤₚ-extension

Suppose `L` contains primitive roots of unity of every `p`-power order. We define
`cyclotomicZpExtension p K L` as the fixed field of the torsion subgroup of
`Gal(cyclotomicTower p K L/K)`. Its Galois group over `K` identifies canonically with
the image of `cyclotomicPrincipalCharacter`.

* `nonempty_zpExtension_cyclotomicZpExtension_iff`: the fixed field is a ℤₚ-extension of `K`
  exactly when this image is nontrivial. Over number fields the image is a full principal
  unit subgroup at some depth, so choosing a generator gives coordinates in `ℤ_[p]`.
* `cyclotomicZpExtension_unique`: every ℤₚ-extension of `K` in the tower equals this fixed field.
* `restrictScalars_lift_cyclotomicZpExtension_eq_sup`: if `L` is Galois over an intermediate
  field `M`, the fixed field over `M` is the compositum of `M` and the fixed field over `K`.

The torsion projection `cyclotomicTeichmullerCharacter` takes values in the ambient units.
At two, a negative sign can occur even if the full character image does not contain `-1`.
The kernel of the **principal** part, not the image of the sign, cuts out the desired field.

See Sharifi, *Iwasawa theory*, §3.1, Definitions 3.1.3 and 3.1.8 and Lemmas 3.1.5–3.1.7.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The subgroup Δ of `Gal(K(μ_{p^∞})/K)` consisting of automorphisms whose cyclotomic
character values are torsion in `ℤ_[p]ˣ`. -/
def cyclotomicTorsionSubgroup : Subgroup Gal(cyclotomicTower p K L/K) :=
  (CommGroup.torsion ℤ_[p]ˣ).comap (cyclotomicTowerCharacter p K L)

/-- The fixed field of `cyclotomicTorsionSubgroup` in the full tower over any base `K`.
If `L` contains primitive roots of unity of every `p`-power order, this is a ℤₚ-extension
exactly when the principal character is nontrivial
(`nonempty_zpExtension_cyclotomicZpExtension_iff`). This holds whenever `K` is a number field. -/
def cyclotomicZpExtension : IntermediateField K (cyclotomicTower p K L) :=
  fixedField (cyclotomicTorsionSubgroup p K L)

/-- The finite part of the full character, obtained by lifting its reduction modulo `p`
for odd `p` and modulo four for `p = 2`. -/
def cyclotomicTeichmullerCharacter : Gal(cyclotomicTower p K L/K) →* ℤ_[p]ˣ :=
  (padicUnitsSection p).comp ((PadicInt.unitsToZModPow (padicUnitsDepth p)).toMonoidHom.comp
    (cyclotomicTowerCharacter p K L))

/-- The principal part of the full character, before passing to the fixed field. -/
def cyclotomicPrincipalCharacter : Gal(cyclotomicTower p K L/K) →* ℤ_[p]ˣ :=
  cyclotomicTowerCharacter p K L / cyclotomicTeichmullerCharacter p K L

variable {p K L}

theorem cyclotomicTorsionSubgroup_def : cyclotomicTorsionSubgroup p K L =
    (CommGroup.torsion ℤ_[p]ˣ).comap (cyclotomicTowerCharacter p K L) := (rfl)

theorem cyclotomicZpExtension_def : cyclotomicZpExtension p K L =
    fixedField (cyclotomicTorsionSubgroup p K L) := (rfl)

theorem _root_.AlgEquiv.cyclotomicTeichmullerCharacter_apply (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicTeichmullerCharacter p K L σ = padicUnitsSection p
      (PadicInt.unitsToZModPow (padicUnitsDepth p) (cyclotomicTowerCharacter p K L σ)) := (rfl)

theorem _root_.AlgEquiv.cyclotomicPrincipalCharacter_apply (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicPrincipalCharacter p K L σ =
      cyclotomicTowerCharacter p K L σ / cyclotomicTeichmullerCharacter p K L σ := (rfl)

@[simp]
theorem _root_.AlgEquiv.unitsToZModPow_cyclotomicTeichmullerCharacter
    (σ : Gal(cyclotomicTower p K L/K)) :
    PadicInt.unitsToZModPow (padicUnitsDepth p) (cyclotomicTeichmullerCharacter p K L σ) =
      PadicInt.unitsToZModPow (padicUnitsDepth p) (cyclotomicTowerCharacter p K L σ) := by
  rw [σ.cyclotomicTeichmullerCharacter_apply, unitsToZModPow_padicUnitsSection]

/-- The finite part is trivial exactly when the full character is principal. -/
theorem _root_.AlgEquiv.cyclotomicTeichmullerCharacter_eq_one_iff
    (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicTeichmullerCharacter p K L σ = 1 ↔
      cyclotomicTowerCharacter p K L σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  have h : Function.LeftInverse (PadicInt.unitsToZModPow (padicUnitsDepth p))
      (padicUnitsSection p) := unitsToZModPow_padicUnitsSection
  rw [σ.cyclotomicTeichmullerCharacter_apply, map_eq_one_iff _ h.injective,
    unitsToZModPow_eq_one_iff]

@[simp]
theorem _root_.AlgEquiv.cyclotomicTeichmullerCharacter_mem_torsion
    (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicTeichmullerCharacter p K L σ ∈ CommGroup.torsion ℤ_[p]ˣ := by
  rw [torsion_padicIntUnits_eq_range_section, σ.cyclotomicTeichmullerCharacter_apply]
  exact ⟨_, rfl⟩

/-- The principal character takes values in `1 + pℤₚ` (in `1 + 4ℤ₂` at two). -/
theorem _root_.AlgEquiv.cyclotomicPrincipalCharacter_mem_unitsPrincipal
    (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicPrincipalCharacter p K L σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [← unitsToZModPow_eq_one_iff, σ.cyclotomicPrincipalCharacter_apply, map_div,
    σ.unitsToZModPow_cyclotomicTeichmullerCharacter, div_self']

/-- Removing the finite part kills exactly Δ, including at the dyadic prime. -/
@[simp]
theorem ker_cyclotomicPrincipalCharacter :
    (cyclotomicPrincipalCharacter p K L).ker = cyclotomicTorsionSubgroup p K L := by
  ext σ
  rw [MonoidHom.mem_ker, σ.cyclotomicPrincipalCharacter_apply, div_eq_one,
    cyclotomicTorsionSubgroup_def, Subgroup.mem_comap]
  refine ⟨fun h ↦ h.symm ▸ σ.cyclotomicTeichmullerCharacter_mem_torsion, fun h ↦ ?_⟩
  rw [torsion_padicIntUnits_eq_range_section] at h
  obtain ⟨δ, hδ⟩ := h
  rw [σ.cyclotomicTeichmullerCharacter_apply, ← hδ, unitsToZModPow_padicUnitsSection]

variable (p K L)

@[fun_prop]
theorem continuous_cyclotomicTeichmullerCharacter :
    Continuous (cyclotomicTeichmullerCharacter p K L) :=
  (continuous_of_discreteTopology (f := padicUnitsSection p)).comp
    ((PadicInt.unitsToZModPow (padicUnitsDepth p)).continuous.comp
      (continuous_cyclotomicTowerCharacter p K L))

@[fun_prop]
theorem continuous_cyclotomicPrincipalCharacter : Continuous (cyclotomicPrincipalCharacter p K L) :=
  (continuous_cyclotomicTowerCharacter p K L).div' (continuous_cyclotomicTeichmullerCharacter p K L)

variable [∀ i, HasEnoughRootsOfUnity L (p ^ i)]

variable {p K L} in
/-- Δ is precisely the finite-order automorphisms of the full tower. -/
theorem mem_cyclotomicTorsionSubgroup_iff {σ : Gal(cyclotomicTower p K L/K)} :
    σ ∈ cyclotomicTorsionSubgroup p K L ↔ IsOfFinOrder σ := by
  rw [cyclotomicTorsionSubgroup_def, Subgroup.mem_comap, CommGroup.mem_torsion,
    (cyclotomicTowerCharacter_injective p K L).isOfFinOrder_iff]

instance finite_cyclotomicTorsionSubgroup : Finite (cyclotomicTorsionSubgroup p K L) :=
  Finite.of_injective
    (fun σ : cyclotomicTorsionSubgroup p K L ↦
      (⟨cyclotomicTowerCharacter p K L σ, σ.property⟩ : CommGroup.torsion ℤ_[p]ˣ))
    fun _ _ he ↦ Subtype.ext (cyclotomicTowerCharacter_injective p K L (congrArg Subtype.val he))

variable {p K L} in
/-- Membership in the cyclotomic extension tests only finite-order automorphisms. -/
theorem mem_cyclotomicZpExtension_iff {x : cyclotomicTower p K L} :
    x ∈ cyclotomicZpExtension p K L ↔
      ∀ σ : Gal(cyclotomicTower p K L/K), IsOfFinOrder σ → σ x = x := by
  simp only [cyclotomicZpExtension_def, mem_fixedField_iff, mem_cyclotomicTorsionSubgroup_iff]

@[simp]
theorem fixingSubgroup_cyclotomicZpExtension :
    (cyclotomicZpExtension p K L).fixingSubgroup = cyclotomicTorsionSubgroup p K L := by
  rw [cyclotomicZpExtension_def, fixingSubgroup_fixedField_of_finite]

/-- The canonical identification of the Galois group of the fixed field with the principal
character image, without a generator choice. -/
def cyclotomicZpExtensionEquivRange :
    Gal(cyclotomicZpExtension p K L/K) ≃ₜ* (cyclotomicPrincipalCharacter p K L).range :=
  let hc := continuous_cyclotomicPrincipalCharacter p K L
  (quotientFixingSubgroupEquiv K _ (cyclotomicZpExtension p K L)).symm.trans <|
    (Subgroup.quotientContinuousMulEquivOfEq ((fixingSubgroup_cyclotomicZpExtension p K L).trans
      ker_cyclotomicPrincipalCharacter.symm)).trans <|
    ContinuousMulEquiv.quotientKerEquivRange (hc.isClosedMap.isStrictMap hc)

variable {p K L} in
@[simp]
theorem _root_.AlgEquiv.cyclotomicZpExtensionEquivRange_restrictNormalHom
    (σ : Gal(cyclotomicTower p K L/K)) :
    (cyclotomicZpExtensionEquivRange p K L
      (AlgEquiv.restrictNormalHom (cyclotomicZpExtension p K L) σ) : ℤ_[p]ˣ) =
        cyclotomicPrincipalCharacter p K L σ := by
  rw [cyclotomicZpExtensionEquivRange, ContinuousMulEquiv.trans_apply,
    quotientFixingSubgroupEquiv_symm_restrictNormalHom, ContinuousMulEquiv.trans_apply,
    Subgroup.quotientContinuousMulEquivOfEq_mk, ContinuousMulEquiv.quotientKerEquivRange_apply_mk]

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- A nontrivial principal image is a whole unit filtration step. Its depth may be larger
than one (larger than two at the dyadic prime). -/
theorem exists_range_cyclotomicPrincipalCharacter_eq_unitsPrincipal
    (hne : (cyclotomicPrincipalCharacter p K L).range ≠ ⊥) :
    ∃ f, padicUnitsDepth p ≤ f ∧
      (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f := by
  have hχ : cyclotomicTowerCharacter p K L ≠ 1 := by
    intro h
    apply hne
    refine MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ext fun σ ↦ ?_)
    simp [σ.cyclotomicPrincipalCharacter_apply, σ.cyclotomicTeichmullerCharacter_apply, h]
  have := hasEnoughRootsOfUnity_of_cyclotomicTowerCharacter_ne_one hχ
  refine exists_eq_unitsPrincipal_of_isClosed (padicUnitsDepth_pos p) two_le_padicUnitsDepth
    (isCompact_range (continuous_cyclotomicPrincipalCharacter p K L)).isClosed ?_ hne
  rintro _ ⟨σ, rfl⟩
  exact σ.cyclotomicPrincipalCharacter_mem_unitsPrincipal

/-- If `L` contains primitive roots of unity of every `p`-power order, the cyclotomic fixed
field is a ℤₚ-extension of `K` exactly when the principal character has nontrivial image. -/
theorem nonempty_zpExtension_cyclotomicZpExtension_iff :
    Nonempty (ZpExtension p K (cyclotomicZpExtension p K L)) ↔
      (cyclotomicPrincipalCharacter p K L).range ≠ ⊥ := by
  constructor
  · rintro ⟨e⟩
    exact (Subgroup.nontrivial_iff_ne_bot _).mp
      ((cyclotomicZpExtensionEquivRange p K L).symm.trans e.galEquiv).surjective.nontrivial
  intro hne
  obtain ⟨f, hf, he⟩ := exists_range_cyclotomicPrincipalCharacter_eq_unitsPrincipal p K L hne
  have hf' := (padicUnitsDepth_pos p).trans_le hf
  obtain ⟨w, hw, hw'⟩ := exists_mem_unitsPrincipal_and_notMem_succ_of_pos p hf'
  have e : Nonempty ((cyclotomicPrincipalCharacter p K L).range ≃ₜ* Multiplicative ℤ_[p]) := by
    rw [he]
    exact ⟨(principalUnitsEquiv hf' (fun h ↦ (two_le_padicUnitsDepth h).trans hf) hw hw').symm⟩
  exact ⟨⟨inferInstance, (cyclotomicZpExtensionEquivRange p K L).trans e.some⟩⟩

/-- The cyclotomic fixed field of a number field is a ℤₚ-extension. -/
theorem nonempty_zpExtension_cyclotomicZpExtension [NumberField K] :
    Nonempty (ZpExtension p K (cyclotomicZpExtension p K L)) := by
  rw [nonempty_zpExtension_cyclotomicZpExtension_iff]
  obtain ⟨m, hm⟩ := exists_unitsPrincipal_le_of_isOpen
    (isOpen_range_cyclotomicTowerCharacter_of_numberField p K L)
  refine ne_bot_of_le_ne_bot (unitsPrincipal_ne_bot p (max m (padicUnitsDepth p))) ?_
  intro x hx
  obtain ⟨σ, rfl⟩ := hm (unitsPrincipal_antitone p (le_max_left _ _) hx)
  have h := σ.cyclotomicTeichmullerCharacter_eq_one_iff.mpr
    (unitsPrincipal_antitone p (le_max_right _ _) hx)
  exact ⟨σ, by rw [σ.cyclotomicPrincipalCharacter_apply, h, div_one]⟩

variable {p K L}

/-- A subextension of the full tower with torsion-free Galois group lies in the
cyclotomic fixed field. -/
theorem _root_.IntermediateField.le_cyclotomicZpExtension_of_isMulTorsionFree
    (E : IntermediateField K (cyclotomicTower p K L)) [IsMulTorsionFree Gal(E/K)] :
    E ≤ cyclotomicZpExtension p K L := by
  rw [cyclotomicZpExtension_def, le_fixedField_iff_le_fixingSubgroup,
    ← E.restrictNormalHom_ker]
  intro σ hσ
  exact (isOfFinOrder_iff_eq_one _).mp
    ((AlgEquiv.restrictNormalHom E).isOfFinOrder (mem_cyclotomicTorsionSubgroup_iff.mp hσ))

/-- The cyclotomic extension is the unique ℤₚ-extension in the full tower. -/
theorem cyclotomicZpExtension_unique
    {E : IntermediateField K (cyclotomicTower p K L)} (e : ZpExtension p K E) :
    E = cyclotomicZpExtension p K L := by
  have : IsMulTorsionFree Gal(E/K) :=
    e.galEquiv.injective.isMulTorsionFree e.galEquiv.toMulEquiv.toMonoidHom
  have h := E.le_cyclotomicZpExtension_of_isMulTorsionFree
  let r := (inclusion h).restrictNormalHom
  have hc : Continuous r := by
    apply (isQuotientMap_restrictNormalHom (cyclotomicZpExtension p K L)).continuous_iff.mpr
    simpa only [Function.comp_def, r, restrictNormalHom_inclusion] using
      InfiniteGalois.restrictNormalHom_continuous E
  -- Restriction is surjective, hence injective by Hopficity in ℤₚ-coordinates.
  have hs := e.galEquiv.surjective.comp (inclusion h).restrictNormalHom_surjective
  have hne := (Subgroup.nontrivial_iff_ne_bot _).mp
    (hs.comp (cyclotomicZpExtensionEquivRange p K L).symm.surjective).nontrivial
  obtain ⟨c⟩ := (nonempty_zpExtension_cyclotomicZpExtension_iff p K L).mpr hne
  let f := e.galEquiv.toMulEquiv.toMonoidHom.comp (r.comp c.galEquiv.symm.toMulEquiv.toMonoidHom)
  have hf : Function.Injective f :=
    (isTopologicallyFinitelyGenerated_multiplicative_padicInt p).injective_of_surjective
      (e.galEquiv.continuous.comp (hc.comp c.galEquiv.symm.continuous))
      (hs.comp c.galEquiv.symm.surjective)
  apply InfiniteGalois.fixingSubgroup_injective
  rw [← E.restrictNormalHom_ker, ← (cyclotomicZpExtension p K L).restrictNormalHom_ker]
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_eq_one_iff c.galEquiv c.galEquiv.injective,
    ← map_eq_one_iff f hf]
  simp [f, r, restrictNormalHom_inclusion]

/-- In a common overfield, an automorphism fixes the cyclotomic ℤₚ-extension precisely
when its cyclotomic character has finite order. -/
theorem mem_fixingSubgroup_lift_cyclotomicZpExtension_iff {σ : Gal(L/K)} :
    σ ∈ (lift (cyclotomicZpExtension p K L)).fixingSubgroup ↔
      IsOfFinOrder (cyclotomicCharacter L p σ.toRingEquiv) := by
  -- `lift` uses the inclusion; `map_fixingSubgroup` names it via the scalar tower.
  have hval : (cyclotomicTower p K L).val = IsScalarTower.toAlgHom K (cyclotomicTower p K L) L :=
    (rfl)
  rw [lift, hval, IntermediateField.map_fixingSubgroup L, Subgroup.mem_comap,
    fixingSubgroup_cyclotomicZpExtension, cyclotomicTorsionSubgroup_def, Subgroup.mem_comap,
    CommGroup.mem_torsion, cyclotomicTowerCharacter_restrictNormalHom]

variable (p K L) in
/-- Cyclotomic base change is compositum, in a common overfield Galois over the larger
base. No disjointness or degree condition on the change of base is needed. -/
theorem restrictScalars_lift_cyclotomicZpExtension_eq_sup (M : IntermediateField K L)
    [IsGalois M L] :
    (lift (cyclotomicZpExtension p M L)).restrictScalars K =
      M ⊔ lift (cyclotomicZpExtension p K L) := by
  rw [← adjoin_self K (lift (cyclotomicZpExtension p K L)),
    ← restrictScalars_adjoin_eq_sup]
  congr 1
  apply InfiniteGalois.fixingSubgroup_injective
  ext σ
  rw [mem_fixingSubgroup_lift_cyclotomicZpExtension_iff,
    ← AlgEquiv.toRingEquiv_restrictScalars K σ,
    ← mem_fixingSubgroup_lift_cyclotomicZpExtension_iff (p := p) (σ := σ.restrictScalars K),
    IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact (AlgHom.eqOn_fieldAdjoin_iff (φ := σ.toAlgHom) (ψ := AlgHom.id M L)
    (s := lift (cyclotomicZpExtension p K L))).symm

end TauCeti
