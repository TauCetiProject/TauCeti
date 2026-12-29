/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Conjugates
public import TauCeti.GroupTheory.Finiteness.Members
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Conjugates of a family of subgroups

A family of subgroups gives the set of all conjugates of its members, a union of orbits of the
conjugation action. The family lists each conjugacy class of this set once if its members lie in
different classes, that is, if they are pairwise non-conjugate.

## Main definitions

* `TauCeti.familyConjugates P`: the conjugates of the members of the family `P`.
* `TauCeti.PairwiseNotConj P`: no member of the family `P` is a conjugate of another one.

## Main results

* `TauCeti.familyConjugates_congr`, `TauCeti.pairwiseNotConj_congr`: neither notion changes when
  the members of a family are replaced by conjugates.
* `TauCeti.exists_pairwiseNotConj_and_familyConjugates_eq`: every set of subgroups that is closed
  under conjugation is the set of conjugates of a pairwise non-conjugate family.
* `MonoidHom.image_map_familyConjugates`: a surjective homomorphism maps the conjugates of a family
  to the conjugates of the image family.
* `MulEquiv.pairwiseNotConj_map_iff`: an isomorphism preserves and reflects that a family is
  pairwise non-conjugate.
* `TauCeti.hasFinitelyGeneratedMembers_familyConjugates_iff`: the conjugates of a family are
  finitely generated if and only if its members are.
-/

public section

open Function MulAction Set
open scoped Pointwise

universe u

namespace TauCeti

variable {G H ι κ : Type*} [Group G] [Group H] {P Q : ι → Subgroup G}

/-- The set of all conjugates of the members of a family of subgroups. -/
def familyConjugates (P : ι → Subgroup G) : Set (Subgroup G) :=
  ⋃ i, orbit (ConjAct G) (P i)

/-- The set of conjugates of a family is the union of the conjugacy classes of its members. -/
theorem familyConjugates_eq_iUnion_orbit (P : ι → Subgroup G) :
    familyConjugates P = ⋃ i, orbit (ConjAct G) (P i) := (rfl)

/-- Membership in the set of conjugates of the members of a family. -/
theorem mem_familyConjugates_iff {R : Subgroup G} :
    R ∈ familyConjugates P ↔ ∃ (i : ι) (g : G), MulAut.conj g • P i = R := by
  simp [familyConjugates, map_conj_eq_conj_smul]

/-- The members of a family belong to its set of conjugates. -/
@[simp]
theorem apply_mem_familyConjugates (P : ι → Subgroup G) (i : ι) : P i ∈ familyConjugates P :=
  mem_iUnion_of_mem i (mem_orbit_self _)

/-- The set of conjugates of a family is closed under conjugation. -/
@[simp]
theorem conj_smul_mem_familyConjugates_iff (g : G) {R : Subgroup G} :
    MulAut.conj g • R ∈ familyConjugates P ↔ R ∈ familyConjugates P := by
  simp only [familyConjugates, mem_iUnion, ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul,
    ← orbit_eq_iff, orbit_smul]

/-- The empty family has no conjugates. -/
@[simp]
theorem familyConjugates_of_isEmpty [IsEmpty ι] (P : ι → Subgroup G) : familyConjugates P = ∅ :=
  iUnion_of_empty _

/-- Reindexing a family along a surjection does not change its set of conjugates. -/
theorem _root_.Function.Surjective.familyConjugates_comp {f : κ → ι} (hf : Surjective f)
    (P : ι → Subgroup G) :
    familyConjugates (P ∘ f) = familyConjugates P :=
  hf.iUnion_comp fun i ↦ orbit (ConjAct G) (P i)

/-- Replacing the members of a family by conjugates does not change its set of conjugates. -/
theorem familyConjugates_congr (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    familyConjugates P = familyConjugates Q :=
  iUnion_congr fun i ↦ by
    obtain ⟨g, hg⟩ := h i
    rw [← hg, ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul, orbit_smul]

/-- A surjective homomorphism maps the conjugates of a family to the conjugates of the image
family. -/
theorem _root_.MonoidHom.image_map_familyConjugates (φ : G →* H) (hφ : Surjective φ)
    (P : ι → Subgroup G) :
    Subgroup.map φ '' familyConjugates P = familyConjugates fun i ↦ (P i).map φ := by
  ext R
  simp only [mem_image, mem_familyConjugates_iff, hφ.exists, ← map_conj_eq_conj_smul,
    ← MulEquiv.toMonoidHom_eq_coe, ← Subgroup.map_map_conj]
  exact ⟨fun ⟨_, ⟨i, g, rfl⟩, hR⟩ ↦ ⟨i, g, hR⟩, fun ⟨i, g, hR⟩ ↦ ⟨_, ⟨i, g, rfl⟩, hR⟩⟩

/-- A family of subgroups is pairwise non-conjugate if members with different indices lie in
different conjugacy classes. In particular, the family has no repetitions. -/
def PairwiseNotConj (P : ι → Subgroup G) : Prop :=
  Injective fun i ↦ (Quotient.mk'' (P i) : orbitRel.Quotient (ConjAct G) (Subgroup G))

/-- A family is pairwise non-conjugate if and only if the map to conjugacy classes is injective. -/
theorem pairwiseNotConj_iff_injective_mk : PairwiseNotConj P ↔
    Injective fun i ↦ (Quotient.mk'' (P i) : orbitRel.Quotient (ConjAct G) (Subgroup G)) := Iff.rfl

/-- In a pairwise non-conjugate family, conjugate members have the same index. -/
theorem pairwiseNotConj_iff :
    PairwiseNotConj P ↔ ∀ (i j : ι) (g : G), MulAut.conj g • P i = P j → i = j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_symm, mem_orbit_conjAct_iff, forall_exists_index]
  simp only [map_conj_eq_conj_smul]

/-- Being pairwise non-conjugate does not change when the members of a family are replaced by
conjugates. -/
theorem pairwiseNotConj_congr (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    PairwiseNotConj P ↔ PairwiseNotConj Q := by
  refine iff_of_eq (congrArg Injective (funext fun i ↦ Quotient.eq''.2 ?_))
  rw [orbitRel_apply, mem_orbit_symm, mem_orbit_conjAct_iff]
  simpa only [map_conj_eq_conj_smul] using h i

/-- Being pairwise non-conjugate does not depend on how the family is indexed. -/
@[simp]
theorem _root_.Equiv.pairwiseNotConj_comp_iff (e : κ ≃ ι) :
    PairwiseNotConj (P ∘ e) ↔ PairwiseNotConj P :=
  e.injective_comp fun i ↦ (Quotient.mk'' (P i) : orbitRel.Quotient (ConjAct G) (Subgroup G))

/-- The members of a pairwise non-conjugate family are distinct. -/
theorem PairwiseNotConj.injective (h : PairwiseNotConj P) : Injective P :=
  Injective.of_comp (f := Quotient.mk'') h

/-- A family with at most one member is pairwise non-conjugate. -/
@[simp]
theorem pairwiseNotConj_of_subsingleton [Subsingleton ι] (P : ι → Subgroup G) : PairwiseNotConj P :=
  injective_of_subsingleton _

/-- An isomorphism preserves and reflects that a family is pairwise non-conjugate. -/
@[simp]
theorem _root_.MulEquiv.pairwiseNotConj_map_iff (φ : G ≃* H) :
    PairwiseNotConj (fun i ↦ (P i).map (φ : G →* H)) ↔ PairwiseNotConj P := by
  simpa [comp_def, PairwiseNotConj] using φ.orbitRelQuotientSubgroupEquiv.comp_injective
    fun i ↦ (Quotient.mk'' (P i) : orbitRel.Quotient (ConjAct G) (Subgroup G))

/-- A set of subgroups that is closed under conjugation is the set of conjugates of a pairwise
non-conjugate family, which consists of one member of each conjugacy class in the set. -/
theorem exists_pairwiseNotConj_and_familyConjugates_eq {G : Type u} [Group G]
    {ℋ : Set (Subgroup G)} (h : ∀ (g : G) ⦃R : Subgroup G⦄, R ∈ ℋ → MulAut.conj g • R ∈ ℋ) :
    ∃ (ι : Type u) (P : ι → Subgroup G), PairwiseNotConj P ∧ familyConjugates P = ℋ := by
  -- Index by the conjugacy classes whose chosen representative is in the set.
  let P (c : {c : orbitRel.Quotient (ConjAct G) (Subgroup G) // c.out ∈ ℋ}) := c.val.out
  refine ⟨_, P, pairwiseNotConj_iff_injective_mk.2 fun c d hcd ↦ Subtype.ext ?_, ?_⟩
  · simpa only [P, Quotient.out_eq'] using hcd
  · ext R
    refine mem_familyConjugates_iff.trans ⟨fun ⟨c, g, hg⟩ ↦ hg ▸ h g c.property, fun hR ↦ ?_⟩
    -- The member `R` is a conjugate of the representative of its class.
    obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := ConjAct G) (y := R) rfl
    obtain ⟨g, rfl⟩ := ConjAct.toConjAct.surjective g
    rw [Subgroup.toConjAct_smul_eq_mulAut_conj_smul] at hg
    refine ⟨⟨Quotient.mk'' R, ?_⟩, g, hg⟩
    rw [eq_inv_smul_iff.2 hg, ← map_inv]
    exact h g⁻¹ hR

/-- The conjugates of the members of a family are finitely generated if and only if the members
are. -/
@[simp]
theorem hasFinitelyGeneratedMembers_familyConjugates_iff :
    (familyConjugates P).HasFinitelyGeneratedMembers ↔ ∀ i, IsMulFG (P i) := by
  refine hasFinitelyGeneratedMembers_iff.trans
    ⟨fun h i ↦ h _ (apply_mem_familyConjugates P i), fun h Q hQ ↦ ?_⟩
  obtain ⟨i, g, rfl⟩ := mem_familyConjugates_iff.1 hQ
  exact (isMulFG_congr (Subgroup.equivSMul (MulAut.conj g) (P i))).1 (h i)

end TauCeti
