/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Anabelian.NumericalInvariants
public import TauCeti.Topology.Algebra.Group.DerivedSeries
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import TauCeti.Topology.Algebra.Group.ContinuousAut.Characteristic
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy

/-!
# Inertia and wild inertia from a topological group

Following Hoshi (2021), Definition 3.5, detect unramified extensions by equality of
ramification indices. We use only open subgroups with abelian quotient so the test
can be applied to metabelian Galois groups. For wild inertia we use the Sylow
description of Hyeon (2025), Lemma 4.1.

The constructions make sense without compactness or a field. The transport laws
allow comparisons with field-theoretic inertia to be used on either side of a
continuous group isomorphism.
-/

public section

namespace TauCeti.LocalAnabelian

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The intersection of open subgroups with abelian quotient whose abelianization
gives the same ramification index as that of the ambient group. -/
def inertia : Subgroup G :=
  sInf {U : Subgroup G | IsOpen (U : Set G) ∧ closedDerivedSeries G 1 ≤ U ∧
    ramificationIndex (TopologicalAbelianization U) =
      ramificationIndex (TopologicalAbelianization G)}

/-- The defining intersection of open subgroups for inertia. -/
theorem inertia_def : inertia G =
  sInf {U : Subgroup G | IsOpen (U : Set G) ∧ closedDerivedSeries G 1 ≤ U ∧
    ramificationIndex (TopologicalAbelianization U) =
      ramificationIndex (TopologicalAbelianization G)} := (rfl)

/-- Wild inertia inside the ambient group, obtained by intersecting the Sylow
pro-`p` subgroups inside inertia at the recovered residue prime. -/
def wildInertia : Subgroup G :=
  (sInf {P : Subgroup (inertia G) |
    IsProPSylow (residuePrime (TopologicalAbelianization G)) P}).map (inertia G).subtype

/-- The defining intersection in inertia, mapped into the ambient group. -/
theorem wildInertia_def : wildInertia G =
  (sInf {P : Subgroup (inertia G) |
    IsProPSylow (residuePrime (TopologicalAbelianization G)) P}).map (inertia G).subtype := (rfl)

/-- Inertia contains the closed commutator subgroup. -/
theorem closedDerivedSeries_one_le_inertia : closedDerivedSeries G 1 ≤ inertia G :=
  le_sInf fun _ h ↦ h.2.1

/-- Inertia is closed. -/
instance : IsClosed (inertia G : Set G) := by
  rw [inertia, Subgroup.coe_sInf]
  exact isClosed_iInter fun U ↦ isClosed_iInter fun h ↦ U.isClosed_of_isOpen h.1

/-- Wild inertia is contained in inertia. -/
theorem wildInertia_le_inertia : wildInertia G ≤ inertia G :=
  Subgroup.map_subtype_le _

/-- Wild inertia is closed in the ambient group. -/
instance : IsClosed (wildInertia G : Set G) := by
  rw [wildInertia, Subgroup.coe_map]
  have hc : IsClosed (inertia G : Set G) := inferInstance
  apply hc.isClosedEmbedding_subtypeVal.isClosedMap
  rw [Subgroup.coe_sInf]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun h ↦ IsProPSylow.isClosed h

variable {G} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The unramified subgroup test for membership in inertia. -/
theorem mem_inertia_iff {x : G} : x ∈ inertia G ↔
    ∀ U : Subgroup G, IsOpen (U : Set G) → closedDerivedSeries G 1 ≤ U →
      ramificationIndex (TopologicalAbelianization U) =
        ramificationIndex (TopologicalAbelianization G) → x ∈ U := by
  simp only [inertia, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Membership in wild inertia expressed using Sylow subgroups of inertia. -/
theorem mem_wildInertia_iff {x : G} : x ∈ wildInertia G ↔
    ∃ hx : x ∈ inertia G, ∀ P : Subgroup (inertia G),
      IsProPSylow (residuePrime (TopologicalAbelianization G)) P →
        (⟨x, hx⟩ : inertia G) ∈ P := by
  rw [wildInertia, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, h, rfl⟩
    exact ⟨hx, Subgroup.mem_sInf.mp h⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, Subgroup.mem_sInf.mpr h, rfl⟩

/-- Once the residue prime is identified, a normal Sylow pro-`p` subgroup of
inertia computes wild inertia in the ambient group. -/
theorem wildInertia_eq_map_of_normal [CompactSpace (inertia G)]
    [TotallyDisconnectedSpace (inertia G)]
    {p : ℕ} [Fact p.Prime] (hp : residuePrime (TopologicalAbelianization G) = p)
    {P : Subgroup (inertia G)} (hP : IsProPSylow p P) (hn : P.Normal) :
    wildInertia G = P.map (inertia G).subtype := by
  rw [wildInertia, hp, hP.sInf_eq_of_normal hn]

private theorem apply_mem_inertia (e : G ≃ₜ* H) {x : G} (hx : x ∈ inertia G) :
    e x ∈ inertia H := by
  refine mem_inertia_iff.mpr fun U hU hD hR ↦ ?_
  have h := mem_inertia_iff.mp hx (U.map e.symm.toMulEquiv.toMonoidHom)
    (e.symm.toHomeomorph.isOpenMap _ hU) ?_ ?_
  · exact Subgroup.mem_map_equiv.mp h
  · rw [← e.symm.map_closedDerivedSeries_eq]
    exact Subgroup.map_mono hD
  · have hU' := (e.symm.subgroupMap U).topologicalAbelianizationCongr.toMulEquiv
    exact hU'.ramificationIndex_congr.symm.trans
      (hR.trans e.symm.topologicalAbelianizationCongr.toMulEquiv.ramificationIndex_congr)

/-- Continuous isomorphisms transport abstract inertia. -/
@[simp]
theorem _root_.ContinuousMulEquiv.map_localAnabelian_inertia (e : G ≃ₜ* H) :
    (inertia G).map (e : G ≃* H) = inertia H := by
  ext x
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv]
  exact ⟨fun h ↦ by simpa using apply_mem_inertia e h, apply_mem_inertia e.symm⟩

/-- Continuous isomorphisms transport abstract wild inertia. -/
@[simp]
theorem _root_.ContinuousMulEquiv.map_localAnabelian_wildInertia (e : G ≃ₜ* H) :
    (wildInertia G).map (e : G ≃* H) = wildInertia H := by
  let f := e.ofSubgroups _ _ e.map_localAnabelian_inertia
  have hf : (inertia H).subtype.comp (f : inertia G ≃* inertia H) =
      ((e : G ≃* H) : G →* H).comp (inertia G).subtype := by
    ext x
    exact e.coe_ofSubgroups_apply _ x
  rw [wildInertia_def, wildInertia_def H, Subgroup.map_map, ← hf, ← Subgroup.map_map]
  rw [f.map_sInf_isProPSylow, e.topologicalAbelianizationCongr.toMulEquiv.residuePrime_congr]

instance : (inertia G).Normal :=
  IsTopCharacteristic.normal (isTopCharacteristic_iff_map_eq.mpr fun e ↦
    e.map_localAnabelian_inertia)

instance : (wildInertia G).Normal :=
  IsTopCharacteristic.normal (isTopCharacteristic_iff_map_eq.mpr fun e ↦
    e.map_localAnabelian_wildInertia)

end TauCeti.LocalAnabelian
