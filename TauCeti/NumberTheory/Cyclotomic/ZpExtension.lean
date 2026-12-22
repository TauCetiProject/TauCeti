/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Quotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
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

If `K` contains a primitive `p ^ d`-th root of unity, with `0 < d` and `2 ≤ d` when `p = 2`, every
value of the cyclotomic character is `≡ 1 mod p ^ d`, so Δ is trivial and the whole tower
`K(μ_{p^∞})` is the cyclotomic ℤₚ-extension. If `d` is maximal, its layers are the levels.

* `range_cyclotomicTowerCharacter_le_unitsPrincipal_iff`: the character is `≡ 1 mod p ^ n`
  exactly when `K` contains a primitive `p ^ n`-th root of unity.
* `cyclotomicTorsionSubgroup_eq_bot`, `cyclotomicZpExtension_eq_top`: under the hypothesis above,
  Δ is trivial and the cyclotomic ℤₚ-extension is the whole tower.
* `nonempty_zpExtension_cyclotomicTower_iff`: under the same hypothesis, `K(μ_{p^∞}) / K` is a
  ℤₚ-extension exactly when `K` lacks some `p`-power root of unity.
* `ZpExtension.exists_isPrimitiveRoot`: conversely, if `K(μ_{p^∞}) / K` is a ℤₚ-extension then
  `K` contains a primitive `p`-th root of unity.
* `ZpExtension.lift_layer_eq_adjoin_pow_eq_one`: if `K` contains a primitive `p ^ d`-th root of
  unity but no primitive `p ^ (d + 1)`-th one, the `n`-th layer of `K(μ_{p^∞}) / K` is
  `K(μ_{p^(d + n)})`.

Over a general base the layers of the cyclotomic ℤₚ-extension are compared with the cyclotomic
levels through the image `U^(f)` of the principal character. An automorphism of `K(μ_{p^∞})`
fixes `K(μ_{p^m})` exactly when its character is `≡ 1 mod p ^ m`, and it fixes the `n`-th layer
`Kₙ` exactly when its principal character is `≡ 1 mod p ^ (f + n)`.

* `fixingSubgroup_restrict_adjoin_pow_eq_one`: the Galois group over `K(μ_{p^m})` is the
  preimage of `U^(m)` under the full character.
* `ZpExtension.fixingSubgroup_lift_layer_eq_comap_cyclotomicPrincipalCharacter`: the Galois
  group over `Kₙ` is the preimage of `U^(f + n)` under the principal character.
* `ZpExtension.lift_lift_layer_le_adjoin_pow_eq_one`: `Kₙ ⊆ K(μ_{p^(f + n)})`.
* `ZpExtension.lift_lift_layer_eq_inf_adjoin_pow_eq_one`: if moreover the full character image
  contains `U^(f + n)`, then `Kₙ = K_∞ ∩ K(μ_{p^(f + n)})`.
* `ZpExtension.lift_lift_layer_eq_inf_adjoin_pow_eq_one_rat`: over `ℚ`, where the full
  character is surjective, `ℚₙ = ℚ_∞ ∩ ℚ(μ_{p^(n + 1)})` for odd `p` and
  `ℚₙ = ℚ_∞ ∩ ℚ(μ_{2^(n + 2)})` for `p = 2`.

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

/-- The principal part of the full character is the full character exactly when the latter is
already a principal unit, `≡ 1 mod p` (`≡ 1 mod 4` at two). -/
theorem _root_.AlgEquiv.cyclotomicPrincipalCharacter_eq_cyclotomicTowerCharacter_iff
    (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicPrincipalCharacter p K L σ = cyclotomicTowerCharacter p K L σ ↔
      cyclotomicTowerCharacter p K L σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  refine ⟨fun h ↦ h ▸ σ.cyclotomicPrincipalCharacter_mem_unitsPrincipal, fun h ↦ ?_⟩
  rw [σ.cyclotomicPrincipalCharacter_apply, σ.cyclotomicTeichmullerCharacter_eq_one_iff.mpr h,
    div_one]

/-- The full character values that are principal units are principal character values. -/
theorem range_cyclotomicTowerCharacter_inf_le_range_cyclotomicPrincipalCharacter :
    (cyclotomicTowerCharacter p K L).range ⊓ unitsPrincipal p (padicUnitsDepth p) ≤
      (cyclotomicPrincipalCharacter p K L).range := by
  rintro _ ⟨⟨σ, rfl⟩, hσ⟩
  exact ⟨σ, σ.cyclotomicPrincipalCharacter_eq_cyclotomicTowerCharacter_iff.mpr hσ⟩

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
/-- A nontrivial principal character forces `L` to contain primitive roots of unity of every
`p`-power order. -/
private theorem hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot
    (hne : (cyclotomicPrincipalCharacter p K L).range ≠ ⊥) (i : ℕ) :
    HasEnoughRootsOfUnity L (p ^ i) := by
  refine hasEnoughRootsOfUnity_of_cyclotomicTowerCharacter_ne_one (K := K) (fun h ↦ hne ?_) i
  refine MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ext fun σ ↦ ?_)
  simp [σ.cyclotomicPrincipalCharacter_apply, σ.cyclotomicTeichmullerCharacter_apply, h]

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- A nontrivial principal image is a whole unit filtration step. Its depth may be larger
than one (larger than two at the dyadic prime). -/
theorem exists_range_cyclotomicPrincipalCharacter_eq_unitsPrincipal
    (hne : (cyclotomicPrincipalCharacter p K L).range ≠ ⊥) :
    ∃ f, padicUnitsDepth p ≤ f ∧
      (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f := by
  have := hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot p K L hne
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

/-! ### Base fields containing `p`-power roots of unity -/

/-- If `σ` acts on `K(μ_{p^∞})` with cyclotomic character `≡ 1 mod p ^ n`, it fixes every root of
unity of order dividing `p ^ n`. -/
theorem apply_eq_self_of_cyclotomicTowerCharacter_mem_unitsPrincipal {n : ℕ}
    {σ : Gal(cyclotomicTower p K L/K)} (hσ : cyclotomicTowerCharacter p K L σ ∈ unitsPrincipal p n)
    {x : cyclotomicTower p K L} (hx : x ^ p ^ n = 1) : σ x = x := by
  rw [cyclotomicTowerCharacter_spec σ hx, mem_unitsPrincipal_iff_toZModPow.mp hσ,
    ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hx, pow_one]

/-- An automorphism of `K(μ_{p^∞})` fixes a primitive `p ^ n`-th root of unity exactly when its
cyclotomic character is a principal unit of depth `n`, i.e. is `≡ 1 mod p ^ n`. -/
theorem _root_.IsPrimitiveRoot.apply_eq_self_iff_cyclotomicTowerCharacter_mem_unitsPrincipal
    {n : ℕ} {ζ : cyclotomicTower p K L} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (σ : Gal(cyclotomicTower p K L/K)) :
    σ ζ = ζ ↔ cyclotomicTowerCharacter p K L σ ∈ unitsPrincipal p n := by
  refine ⟨fun h ↦ ?_, fun h ↦ apply_eq_self_of_cyclotomicTowerCharacter_mem_unitsPrincipal h
    hζ.pow_eq_one⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [unitsPrincipal_zero]
    exact Subgroup.mem_top _
  have hmod : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  have : Fact (1 < p ^ n) := ⟨hmod⟩
  rw [cyclotomicTowerCharacter_spec σ hζ.pow_eq_one] at h
  rw [mem_unitsPrincipal_iff_toZModPow]
  refine ZMod.val_injective _ ?_
  rw [ZMod.val_one]
  exact hζ.pow_inj (ZMod.val_lt _) hmod (h.trans (pow_one _).symm)

variable (p K L) in
/-- **The image of the cyclotomic character of `K(μ_{p^∞})` lies in `U^(n) = 1 + p ^ n ℤ_p`
exactly when `K` contains a primitive `p ^ n`-th root of unity.** -/
theorem range_cyclotomicTowerCharacter_le_unitsPrincipal_iff (n : ℕ) :
    (cyclotomicTowerCharacter p K L).range ≤ unitsPrincipal p n ↔
      ∃ ζ : K, IsPrimitiveRoot ζ (p ^ n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ 1)
  have : NeZero (p : K) := pow_one p ▸ hζ.neZero_natCast_of_algebra K
  rw [range_cyclotomicTowerCharacter, range_localCyclotomicCharacter_le_unitsPrincipal_iff]

variable (p K L) in
/-- **The Galois group of `K(μ_{p^∞})` over `K(μ_{p^m})` is the preimage of `U^(m)`**: an
automorphism fixes the `p ^ m`-th roots of unity exactly when its cyclotomic character is
`≡ 1 mod p ^ m`. -/
theorem fixingSubgroup_restrict_adjoin_pow_eq_one (m : ℕ) :
    (restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L m)).fixingSubgroup =
      (unitsPrincipal p m).comap (cyclotomicTowerCharacter p K L) := by
  refine le_antisymm (fun σ hσ ↦ ?_) ?_
  · -- `σ` fixes a primitive `p ^ m`-th root of unity.
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (cyclotomicTower p K L) (p ^ m)
    have hζM : ζ ∈ restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L m) :=
      (mem_restrict _ ζ).mpr
        (subset_adjoin _ _ (by simpa using congrArg Subtype.val hζ.pow_eq_one))
    exact (hζ.apply_eq_self_iff_cyclotomicTowerCharacter_mem_unitsPrincipal σ).mp
      ((mem_fixingSubgroup_iff _ σ).mp hσ ζ hζM)
  · -- The preimage of `U^(m)` fixes the generators of `K(μ_{p^m})`.
    rw [← le_fixedField_iff_le_fixingSubgroup, ← lift_le_lift_iff, lift_restrict]
    refine adjoin_le_iff.mpr fun x hx ↦ ?_
    let y : cyclotomicTower p K L := ⟨x, mem_cyclotomicTower_of_pow_eq_one hx⟩
    exact (mem_lift y).mpr ((mem_fixedField_iff _ _).mpr fun σ hσ ↦
      apply_eq_self_of_cyclotomicTowerCharacter_mem_unitsPrincipal hσ (Subtype.ext hx))

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- If `K` contains a primitive `p ^ n`-th root of unity, every value of the cyclotomic character
of `K(μ_{p^∞})` is a principal unit `≡ 1 mod p ^ n`. -/
theorem cyclotomicTowerCharacter_mem_unitsPrincipal {n : ℕ}
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ n)) (σ : Gal(cyclotomicTower p K L/K)) :
    cyclotomicTowerCharacter p K L σ ∈ unitsPrincipal p n := by
  -- A trivial character, as when `L` lacks some `p`-power root of unity, is `≡ 1 mod p ^ n`.
  by_cases h : cyclotomicTowerCharacter p K L = 1
  · rw [h, one_apply]
    exact (unitsPrincipal p n).one_mem
  have := hasEnoughRootsOfUnity_of_cyclotomicTowerCharacter_ne_one h
  exact (range_cyclotomicTowerCharacter_le_unitsPrincipal_iff p K L n).mpr hmu ⟨σ, rfl⟩

/-- If `K` contains a primitive `p ^ d`-th root of unity, with `0 < d` and `2 ≤ d` when `p = 2`,
then `Gal(K(μ_{p^∞})/K)` is torsion-free: the subgroup `Δ` of finite-order automorphisms is
trivial. For odd `p` it suffices that `K` contains a primitive `p`-th root of unity. -/
theorem cyclotomicTorsionSubgroup_eq_bot {d : ℕ} (hd : 0 < d) (hd₂ : p = 2 → 2 ≤ d)
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d)) : cyclotomicTorsionSubgroup p K L = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  rw [Subgroup.mem_bot, ← (cyclotomicTowerCharacter_injective p K L).eq_iff, map_one]
  by_contra h
  exact not_isOfFinOrder_of_mem_unitsPrincipal hd hd₂
    (cyclotomicTowerCharacter_mem_unitsPrincipal hmu σ) h
    ((cyclotomicTowerCharacter p K L).isOfFinOrder (mem_cyclotomicTorsionSubgroup_iff.mp hσ))

/-- If `K` contains a primitive `p ^ d`-th root of unity, with `0 < d` and `2 ≤ d` when `p = 2`,
the cyclotomic `ℤ_p`-extension is the whole tower `K(μ_{p^∞})`. -/
theorem cyclotomicZpExtension_eq_top {d : ℕ} (hd : 0 < d) (hd₂ : p = 2 → 2 ≤ d)
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d)) : cyclotomicZpExtension p K L = ⊤ := by
  rw [cyclotomicZpExtension_def, cyclotomicTorsionSubgroup_eq_bot hd hd₂ hmu,
    IntermediateField.fixedField_bot]

/-- **When `K(μ_{p^∞}) / K` is a `ℤ_p`-extension.** Let `K` contain a primitive
`p ^ d`-th root of unity, with `0 < d` and `2 ≤ d` when `p = 2`. Then `K(μ_{p^∞}) / K` is a
`ℤ_p`-extension exactly when `K` does not contain primitive roots of unity of every `p`-power order.
For a number field this always holds
(`TauCeti.NumberField.Units.exists_forall_exists_isPrimitiveRoot_pow_iff_le`). -/
theorem nonempty_zpExtension_cyclotomicTower_iff {d : ℕ} (hd : 0 < d) (hd₂ : p = 2 → 2 ≤ d)
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d)) :
    Nonempty (ZpExtension p K (cyclotomicTower p K L)) ↔
      ∃ m, ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ m) := by
  simp_rw [← range_cyclotomicTowerCharacter_le_unitsPrincipal_iff p K L]
  constructor
  · -- A `ℤ_p`-extension has a nontrivial automorphism, whose character is not `1`.
    rintro ⟨E⟩
    by_contra! h
    set σ := E.galEquiv.symm (.ofAdd 1)
    have hχ : cyclotomicTowerCharacter p K L σ = 1 := by
      rw [← Subgroup.mem_bot, ← iInf_unitsPrincipal_eq_bot p, Subgroup.mem_iInf]
      exact fun m ↦ h m ⟨σ, rfl⟩
    have hσ := congrArg E.galEquiv
      (cyclotomicTowerCharacter_injective p K L (hχ.trans (map_one _).symm))
    simp [σ] at hσ
  · -- A nontrivial character makes the principal character nontrivial, as `Δ` is trivial.
    rintro ⟨m, hm⟩
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := Set.not_subset.mp hm
    have hσ1 : σ ≠ 1 := by
      rintro rfl
      exact hσ (by rw [map_one]; exact (unitsPrincipal p m).one_mem)
    have hne : (cyclotomicPrincipalCharacter p K L).range ≠ ⊥ := by
      refine (Subgroup.ne_bot_iff_exists_ne_one).mpr ⟨⟨_, σ, rfl⟩, fun h ↦ hσ1 ?_⟩
      rw [← Subgroup.mem_bot, ← cyclotomicTorsionSubgroup_eq_bot (L := L) hd hd₂ hmu,
        ← ker_cyclotomicPrincipalCharacter]
      exact congrArg Subtype.val h
    obtain ⟨E⟩ := (nonempty_zpExtension_cyclotomicZpExtension_iff p K L).mpr hne
    exact ⟨E.ofAlgEquiv ((equivOfEq (cyclotomicZpExtension_eq_top hd hd₂ hmu)).trans topEquiv)⟩

/-- **A `ℤ_p`-extension `K(μ_{p^∞}) / K` forces `μ_p ⊆ K`.** If `K(μ_{p^∞}) / K` carries a
`ℤ_p`-extension structure, then `K` contains a primitive `p`-th root of unity. -/
theorem ZpExtension.exists_isPrimitiveRoot (E : ZpExtension p K (cyclotomicTower p K L)) :
    ∃ ζ : K, IsPrimitiveRoot ζ p := by
  -- Every automorphism of a `ℤ_p`-extension is a `(p - 1)`-th power, so its character is
  -- `≡ 1 mod p`, as `(ℤ/pℤ)ˣ` has order `p - 1`.
  have hp := (Fact.out : p.Prime)
  suffices h : (cyclotomicTowerCharacter p K L).range ≤ unitsPrincipal p 1 by
    simpa using (range_cyclotomicTowerCharacter_le_unitsPrincipal_iff p K L 1).mp h
  rintro _ ⟨σ, rfl⟩
  obtain ⟨τ, rfl⟩ := E.exists_pow_eq_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos one_pos)) σ
  rw [map_pow, mem_unitsPrincipal_one_iff_toZMod, Units.val_pow_eq_pow_val, map_pow]
  exact ZMod.pow_card_sub_one_eq_one ((Units.isUnit _).map PadicInt.toZMod).ne_zero

/-- **The layers of `K(μ_{p^∞}) / K` are the cyclotomic levels.** Let `K` contain a primitive
`p ^ d`-th root of unity but no primitive `p ^ (d + 1)`-th one, with `2 ≤ d` when `p = 2`; such a
`d` is positive (`TauCeti.ZpExtension.exists_isPrimitiveRoot`). Then the `n`-th layer of the
`ℤ_p`-extension `K(μ_{p^∞}) / K` is `K(μ_{p^(d + n)})`. In particular its first layer, the unique
subextension of degree `p`, is `K(μ_{p^(d + 1)})`. -/
theorem ZpExtension.lift_layer_eq_adjoin_pow_eq_one (E : ZpExtension p K (cyclotomicTower p K L))
    {d : ℕ} (hd₂ : p = 2 → 2 ≤ d) (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d))
    (hK : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (d + 1))) (n : ℕ) :
    lift (E.layer n) = adjoin K {x : L | x ^ p ^ (d + n) = 1} := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hK (by simpa [h] using E.exists_isPrimitiveRoot)
  set M := adjoin K {x : L | x ^ p ^ (d + n) = 1}
  have hM : M ≤ cyclotomicTower p K L := adjoin_pow_eq_one_le_cyclotomicTower p K L (d + n)
  -- The `pⁿ`-th powers fix the generators of `M`, as their characters are `≡ 1 mod p ^ (d + n)`.
  have hle : M ≤ lift (E.layer n) := by
    refine adjoin_le_iff.mpr fun x hx ↦ ?_
    let y : cyclotomicTower p K L := ⟨x, mem_cyclotomicTower_of_pow_eq_one hx⟩
    refine (mem_lift y).mpr (E.mem_layer_iff.mpr fun τ hτ ↦ ?_)
    obtain ⟨σ, rfl⟩ := E.mem_layerSubgroup_iff_exists_pow_eq.mp (E.mem_layerSubgroup_iff.mpr hτ)
    refine apply_eq_self_of_cyclotomicTowerCharacter_mem_unitsPrincipal ?_ (Subtype.ext hx)
    rw [map_pow]
    exact pow_pow_mem_unitsPrincipal hd (cyclotomicTowerCharacter_mem_unitsPrincipal hmu σ) n
  obtain ⟨m, hmn, hm⟩ := E.le_layer_iff_exists_eq.mp
    fun y hy ↦ (mem_lift y).mp (hle ((mem_restrict hM y).mp hy))
  -- If `m < n`, an automorphism whose character is not `≡ 1 mod p ^ (d + 1)` contradicts `M ≤ Kₘ`.
  obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := Set.not_subset.mp
    (mt (range_cyclotomicTowerCharacter_le_unitsPrincipal_iff p K L (d + 1)).mp hK)
  obtain rfl : m = n := by
    refine le_antisymm hmn (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (cyclotomicTower p K L)
      (p ^ (d + n))
    have hζM : ζ ∈ E.layer m := hm ▸ (mem_restrict hM ζ).mpr (subset_adjoin _ _
      (by simpa using congrArg Subtype.val hζ.pow_eq_one))
    have hfix := E.mem_layer_iff.mp hζM (σ ^ p ^ m)
      (E.mem_layerSubgroup_iff.mp (E.mem_layerSubgroup_iff_exists_pow_eq.mpr ⟨σ, rfl⟩))
    rw [hζ.apply_eq_self_iff_cyclotomicTowerCharacter_mem_unitsPrincipal, map_pow] at hfix
    exact pow_pow_notMem_unitsPrincipal hd hd₂ (cyclotomicTowerCharacter_mem_unitsPrincipal hmu σ)
      hσ m (unitsPrincipal_antitone p (by omega) hfix)
  rw [← hm, lift_restrict]

/-! ### The layers of the cyclotomic `ℤ_p`-extension and the cyclotomic levels -/

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- The level of the image of the principal character is at least the depth. -/
private theorem padicUnitsDepth_le_of_range_cyclotomicPrincipalCharacter_eq {f : ℕ}
    (hf : (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f) :
    padicUnitsDepth p ≤ f := by
  refine unitsPrincipal_le_unitsPrincipal_padicUnitsDepth_iff.mp (hf ▸ ?_)
  rintro _ ⟨σ, rfl⟩
  exact σ.cyclotomicPrincipalCharacter_mem_unitsPrincipal

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- **The Galois group over the `n`-th layer of the cyclotomic `ℤ_p`-extension.** If the
principal character has image `U^(f)`, an automorphism of `K(μ_{p^∞})` fixes the `n`-th layer of
the cyclotomic `ℤ_p`-extension exactly when its principal character is `≡ 1 mod p ^ (f + n)`. -/
theorem ZpExtension.fixingSubgroup_lift_layer_eq_comap_cyclotomicPrincipalCharacter
    (E : ZpExtension p K (cyclotomicZpExtension p K L)) {f : ℕ}
    (hf : (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f) (n : ℕ) :
    (lift (E.layer n)).fixingSubgroup =
      (unitsPrincipal p (f + n)).comap (cyclotomicPrincipalCharacter p K L) := by
  have := hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot p K L
    (hf ▸ unitsPrincipal_ne_bot p f)
  have hdepth := padicUnitsDepth_le_of_range_cyclotomicPrincipalCharacter_eq hf
  have hval : (cyclotomicZpExtension p K L).val =
      IsScalarTower.toAlgHom K (cyclotomicZpExtension p K L) (cyclotomicTower p K L) := (rfl)
  rw [lift, hval, IntermediateField.map_fixingSubgroup, E.fixingSubgroup_layer]
  ext σ
  rw [Subgroup.mem_comap, Subgroup.mem_comap]
  -- Through `cyclotomicZpExtensionEquivRange`, the `pⁿ`-th powers of `Gal(K_∞/K)` correspond to
  -- the `pⁿ`-th powers of `U^(f)`, which make up `U^(f + n)`.
  refine E.mem_layerSubgroup_iff_exists_pow_eq.trans ?_
  rw [← map_powMonoidHom_pow_unitsPrincipal ((padicUnitsDepth_pos p).trans_le hdepth)
      (fun h ↦ (two_le_padicUnitsDepth h).trans hdepth), ← hf, MonoidHom.range_eq_map,
    Subgroup.map_map, ← MonoidHom.range_eq_map]
  set φ := cyclotomicZpExtensionEquivRange p K L
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨ρ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (cyclotomicTower p K L) τ
    exact ⟨ρ, by simpa [← map_pow, φ] using congrArg (fun x ↦ (φ x : ℤ_[p]ˣ)) hτ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨AlgEquiv.restrictNormalHom _ ρ, φ.injective (Subtype.ext (by simpa [φ] using hρ))⟩

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- The `n`-th layer of the cyclotomic `ℤ_p`-extension lies in `K(μ_{p^(f + n)})`, as subfields of
`K(μ_{p^∞})`, if the principal character has image `U^(f)`. -/
private theorem ZpExtension.lift_layer_le_restrict_adjoin_pow_eq_one
    (E : ZpExtension p K (cyclotomicZpExtension p K L)) {f : ℕ}
    (hf : (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f) (n : ℕ) :
    lift (E.layer n) ≤ restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L (f + n)) := by
  have := hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot p K L
    (hf ▸ unitsPrincipal_ne_bot p f)
  rw [← InfiniteGalois.fixedField_fixingSubgroup (restrict _), le_fixedField_iff_le_fixingSubgroup,
    fixingSubgroup_restrict_adjoin_pow_eq_one,
    E.fixingSubgroup_lift_layer_eq_comap_cyclotomicPrincipalCharacter hf]
  intro σ hσ
  rw [Subgroup.mem_comap] at hσ ⊢
  -- A full character value `≡ 1 mod p ^ (f + n)` is its own principal part.
  rwa [σ.cyclotomicPrincipalCharacter_eq_cyclotomicTowerCharacter_iff.mpr
    (unitsPrincipal_antitone p (Nat.le_add_right_of_le
      (padicUnitsDepth_le_of_range_cyclotomicPrincipalCharacter_eq hf)) hσ)]

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- **The `n`-th layer of the cyclotomic `ℤ_p`-extension lies in `K(μ_{p^(f + n)})`**, if the
principal character has image `U^(f)`. Over a number field such an `f` exists
(`TauCeti.exists_range_cyclotomicPrincipalCharacter_eq_unitsPrincipal`); over `ℚ` it is `1` for
odd `p` and `2` for `p = 2` (`TauCeti.range_cyclotomicPrincipalCharacter_rat`). -/
theorem ZpExtension.lift_lift_layer_le_adjoin_pow_eq_one
    (E : ZpExtension p K (cyclotomicZpExtension p K L)) {f : ℕ}
    (hf : (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f) (n : ℕ) :
    lift (lift (E.layer n)) ≤ adjoin K {x : L | x ^ p ^ (f + n) = 1} := by
  have := hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot p K L
    (hf ▸ unitsPrincipal_ne_bot p f)
  rw [← lift_restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L (f + n)), lift_le_lift_iff]
  exact E.lift_layer_le_restrict_adjoin_pow_eq_one hf n

omit [∀ i, HasEnoughRootsOfUnity L (p ^ i)] in
/-- **The `n`-th layer of the cyclotomic `ℤ_p`-extension is its intersection with
`K(μ_{p^(f + n)})`**, if the principal character has image `U^(f)` and the full character
image contains `U^(f + n)`. Over a number field the latter holds for all large `n`, as the full
character has open image (`TauCeti.isOpen_range_cyclotomicTowerCharacter_of_numberField`).
It can fail for small `n`: for `K = ℚ(√-2)` and `p = 2` the full image consists of the units
`≡ 1` or `3 mod 8`, so `f = 2`, and `K(μ_4) = K(i)` is the first layer, not `K`. -/
theorem ZpExtension.lift_lift_layer_eq_inf_adjoin_pow_eq_one
    (E : ZpExtension p K (cyclotomicZpExtension p K L)) {f : ℕ}
    (hf : (cyclotomicPrincipalCharacter p K L).range = unitsPrincipal p f) {n : ℕ}
    (hle : unitsPrincipal p (f + n) ≤ (cyclotomicTowerCharacter p K L).range) :
    lift (lift (E.layer n)) =
      lift (cyclotomicZpExtension p K L) ⊓ adjoin K {x : L | x ^ p ^ (f + n) = 1} := by
  have := hasEnoughRootsOfUnity_of_range_cyclotomicPrincipalCharacter_ne_bot p K L
    (hf ▸ unitsPrincipal_ne_bot p f)
  set R := restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L (f + n))
  rw [← lift_restrict (adjoin_pow_eq_one_le_cyclotomicTower p K L (f + n)), ← lift_inf]
  congr 1
  refine le_antisymm (le_inf (lift_le _) (E.lift_layer_le_restrict_adjoin_pow_eq_one hf n)) ?_
  rw [← InfiniteGalois.fixedField_fixingSubgroup (lift (E.layer n)),
    le_fixedField_iff_le_fixingSubgroup,
    E.fixingSubgroup_lift_layer_eq_comap_cyclotomicPrincipalCharacter hf]
  intro σ hσ
  rw [Subgroup.mem_comap] at hσ
  -- Write `σ = (σ * ρ⁻¹) * ρ`, where `ρ` fixes `K(μ_{p^(f + n)})` and `σ * ρ⁻¹ ∈ Δ` fixes the
  -- cyclotomic `ℤ_p`-extension.
  obtain ⟨ρ, hρ⟩ := hle hσ
  have hρR : ρ ∈ R.fixingSubgroup := by
    rw [fixingSubgroup_restrict_adjoin_pow_eq_one, Subgroup.mem_comap, hρ]
    exact hσ
  have hδ : σ * ρ⁻¹ ∈ (cyclotomicZpExtension p K L).fixingSubgroup := by
    rw [fixingSubgroup_cyclotomicZpExtension, ← ker_cyclotomicPrincipalCharacter,
      MonoidHom.mem_ker, map_mul, map_inv,
      ρ.cyclotomicPrincipalCharacter_eq_cyclotomicTowerCharacter_iff.mpr
        (unitsPrincipal_antitone p (Nat.le_add_right_of_le
          (padicUnitsDepth_le_of_range_cyclotomicPrincipalCharacter_eq hf)) (hρ ▸ hσ)),
      hρ, mul_inv_cancel]
  simpa using mul_mem (fixingSubgroup_antitone inf_le_left hδ)
    (fixingSubgroup_antitone inf_le_right hρR)

/-! ### The cyclotomic `ℤ_p`-extension of `ℚ` -/

/-- The cyclotomic character of `ℚ(μ_{p^∞}) / ℚ` is surjective onto `ℤ_pˣ`. -/
theorem range_cyclotomicTowerCharacter_rat [CharZero L] :
    (cyclotomicTowerCharacter p ℚ L).range = ⊤ := by
  rw [range_cyclotomicTowerCharacter, MonoidHom.range_eq_top]
  exact surjective_localCyclotomicCharacter_rat p

/-- Over `ℚ` the principal character has image `1 + qℤ_p`, where `q = p` for odd `p` and
`q = 4` for `p = 2`. -/
theorem range_cyclotomicPrincipalCharacter_rat [CharZero L] :
    (cyclotomicPrincipalCharacter p ℚ L).range = unitsPrincipal p (padicUnitsDepth p) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact σ.cyclotomicPrincipalCharacter_mem_unitsPrincipal
  · simpa [range_cyclotomicTowerCharacter_rat] using
      range_cyclotomicTowerCharacter_inf_le_range_cyclotomicPrincipalCharacter (p := p) (K := ℚ)
        (L := L)

/-- **The layers of the cyclotomic `ℤ_p`-extension of `ℚ` are cut out of the cyclotomic
levels**: the `n`-th layer `ℚ_n` is the intersection of the cyclotomic `ℤ_p`-extension with
`ℚ(μ_{p^(n + 1)})` for odd `p`, and with `ℚ(μ_{2^(n + 2)})` for `p = 2`. In particular `ℚ_n` lies
in that cyclotomic field. -/
theorem ZpExtension.lift_lift_layer_eq_inf_adjoin_pow_eq_one_rat [CharZero L]
    (E : ZpExtension p ℚ (cyclotomicZpExtension p ℚ L)) (n : ℕ) :
    lift (lift (E.layer n)) = lift (cyclotomicZpExtension p ℚ L) ⊓
      adjoin ℚ {x : L | x ^ p ^ (padicUnitsDepth p + n) = 1} :=
  E.lift_lift_layer_eq_inf_adjoin_pow_eq_one range_cyclotomicPrincipalCharacter_rat
    (by rw [range_cyclotomicTowerCharacter_rat]; exact le_top)

end TauCeti
