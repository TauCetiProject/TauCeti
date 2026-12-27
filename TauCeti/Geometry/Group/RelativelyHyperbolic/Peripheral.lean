/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Infinite stabilizers and conjugates of a family of subgroups

A peripheral structure on a group is a set of subgroups that is closed under conjugation. This file
treats the two ways in which such sets are given for relatively hyperbolic groups. A group action
gives the set of its infinite point stabilizers. A family of subgroups gives the set of all
conjugates of its members. The family lists each conjugacy class of this set once if its members are
pairwise non-conjugate.

## Main definitions

* `TauCeti.infiniteStabilizers G X`: the infinite stabilizers of the points of `X`.
* `TauCeti.familyConjugates P`: the conjugates of the members of the family `P`.
* `TauCeti.PairwiseNotConj P`: no member of the family `P` is a conjugate of another one.

## Main results

* `TauCeti.infiniteStabilizers_eq_image_map`: an equivariant bijection identifies the sets of
  infinite stabilizers.
* `TauCeti.familyConjugates_congr`, `TauCeti.pairwiseNotConj_congr`: neither notion changes when
  the members of a family are replaced by conjugates.
-/

public section

open Function MulAction Set
open scoped Pointwise

namespace TauCeti

variable {G H X Y ι κ : Type*} [Group G] [Group H]

/-! ### Infinite stabilizers -/

section Stabilizers

variable [MulAction G X] [MulAction H Y]

/-- The set of infinite stabilizers of points of `X`. -/
def infiniteStabilizers (G X : Type*) [Group G] [MulAction G X] : Set (Subgroup G) :=
  {P | Infinite P ∧ ∃ x : X, stabilizer G x = P}

/-- Membership in the set of infinite stabilizers. -/
theorem mem_infiniteStabilizers_iff {P : Subgroup G} :
    P ∈ infiniteStabilizers G X ↔ Infinite P ∧ ∃ x : X, stabilizer G x = P := Iff.rfl

/-- The stabilizer of a point belongs to the set of infinite stabilizers when it is infinite. -/
@[simp]
theorem stabilizer_mem_infiniteStabilizers_iff {x : X} :
    stabilizer G x ∈ infiniteStabilizers G X ↔ Infinite (stabilizer G x) :=
  ⟨And.left, fun h ↦ ⟨h, x, rfl⟩⟩

/-- There are no infinite stabilizers exactly when all stabilizers are finite. -/
theorem infiniteStabilizers_eq_empty_iff :
    infiniteStabilizers G X = ∅ ↔ ∀ x : X, Finite (stabilizer G x) := by
  simp only [eq_empty_iff_forall_notMem, mem_infiniteStabilizers_iff, not_and, not_exists]
  refine ⟨fun h x ↦ not_infinite_iff_finite.1 fun hx ↦ h _ hx x rfl, ?_⟩
  rintro h _ hP x rfl
  exact not_finite_iff_infinite.2 hP (h x)

/-- A bijection that is equivariant along an isomorphism of the acting groups identifies the
infinite stabilizers. -/
theorem infiniteStabilizers_eq_image_map (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    infiniteStabilizers H Y = Subgroup.map φ.toMonoidHom '' infiniteStabilizers G X := by
  have hstab (x : X) : stabilizer H (e x) = (stabilizer G x).map φ.toMonoidHom :=
    MulAction.stabilizer_eq_map_of_injOn φ.surjective e.injective.injOn (fun _ ↦ mem_univ _)
      fun g ↦ by simp [he]
  have hinf (P : Subgroup G) : Infinite (P.map φ.toMonoidHom) ↔ Infinite P :=
    (φ.subgroupMap P).symm.toEquiv.infinite_iff
  ext Q
  simp only [mem_infiniteStabilizers_iff, e.surjective.exists, mem_image, hstab]
  constructor
  · rintro ⟨hQ, x, rfl⟩
    exact ⟨_, ⟨(hinf _).1 hQ, x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hP, x, rfl⟩, rfl⟩
    exact ⟨(hinf _).2 hP, x, rfl⟩

/-- The set of infinite stabilizers of an action is closed under conjugation. -/
@[simp]
theorem conj_smul_mem_infiniteStabilizers_iff (g : G) {P : Subgroup G} :
    MulAut.conj g • P ∈ infiniteStabilizers G X ↔ P ∈ infiniteStabilizers G X := by
  nth_rw 1 [infiniteStabilizers_eq_image_map (MulAut.conj g) (MulAction.toPerm (β := X) g)
    fun k x ↦ by simp [mul_smul], ← map_conj_eq_conj_smul]
  exact (Subgroup.map_injective (MulAut.conj g).injective).mem_set_image

end Stabilizers

/-! ### Conjugates of a family -/

variable {P Q : ι → Subgroup G}

/-- The set of all conjugates of the members of a family of subgroups. -/
def familyConjugates (P : ι → Subgroup G) : Set (Subgroup G) :=
  {Q | ∃ (i : ι) (g : G), MulAut.conj g • P i = Q}

/-- Membership in the set of conjugates of the members of a family. -/
theorem mem_familyConjugates_iff {R : Subgroup G} :
    R ∈ familyConjugates P ↔ ∃ (i : ι) (g : G), MulAut.conj g • P i = R := Iff.rfl

/-- The members of a family belong to its set of conjugates. -/
@[simp]
theorem apply_mem_familyConjugates (P : ι → Subgroup G) (i : ι) : P i ∈ familyConjugates P :=
  ⟨i, 1, by simp⟩

/-- The set of conjugates of a family is closed under conjugation. -/
@[simp]
theorem conj_smul_mem_familyConjugates_iff (g : G) {R : Subgroup G} :
    MulAut.conj g • R ∈ familyConjugates P ↔ R ∈ familyConjugates P := by
  refine exists_congr fun i ↦ ((Equiv.mulLeft g).exists_congr_right.symm.trans ?_)
  simp [mul_smul]

/-- The empty family has no conjugates. -/
@[simp]
theorem familyConjugates_of_isEmpty [IsEmpty ι] (P : ι → Subgroup G) : familyConjugates P = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ isEmptyElim i

/-- Reindexing a family along a surjection does not change its set of conjugates. -/
theorem familyConjugates_comp {f : κ → ι} (hf : Surjective f) (P : ι → Subgroup G) :
    familyConjugates (P ∘ f) = familyConjugates P := by
  ext R
  simp [mem_familyConjugates_iff, hf.exists]

/-- Replacing the members of a family by conjugates does not change its set of conjugates. -/
theorem familyConjugates_congr (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    familyConjugates P = familyConjugates Q := by
  choose g hg using h
  ext R
  refine exists_congr fun i ↦ ((Equiv.mulRight (g i)).exists_congr_left.trans ?_).symm
  simp [← hg, mul_smul]

/-- An isomorphism maps the conjugates of a family to the conjugates of the image family. -/
theorem image_map_familyConjugates (φ : G ≃* H) (P : ι → Subgroup G) :
    Subgroup.map φ.toMonoidHom '' familyConjugates P =
      familyConjugates fun i ↦ (P i).map φ.toMonoidHom := by
  ext R
  simp only [mem_image, mem_familyConjugates_iff, φ.surjective.exists, ← map_conj_eq_conj_smul,
    ← MulEquiv.toMonoidHom_eq_coe, ← φ.coe_toMonoidHom, ← Subgroup.map_map_conj]
  exact ⟨fun ⟨_, ⟨i, g, rfl⟩, hR⟩ ↦ ⟨i, g, hR⟩, fun ⟨i, g, hR⟩ ↦ ⟨_, ⟨i, g, rfl⟩, hR⟩⟩

/-- A family of subgroups is pairwise non-conjugate if no member is a conjugate of a member with a
different index. In particular, the family has no repetitions. -/
def PairwiseNotConj (P : ι → Subgroup G) : Prop :=
  Pairwise fun i j ↦ ∀ g : G, MulAut.conj g • P i ≠ P j

/-- In a pairwise non-conjugate family, conjugate members have the same index. -/
theorem pairwiseNotConj_iff :
    PairwiseNotConj P ↔ ∀ (i j : ι) (g : G), MulAut.conj g • P i = P j → i = j := by
  simp only [PairwiseNotConj, Pairwise, ne_eq]
  exact forall₂_congr fun i j ↦ ⟨fun h g hg ↦ by_contra fun hij ↦ h hij g hg,
    fun h hij g hg ↦ hij (h g hg)⟩

/-- Being pairwise non-conjugate does not change when the members of a family are replaced by
conjugates. -/
theorem pairwiseNotConj_congr (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    PairwiseNotConj P ↔ PairwiseNotConj Q := by
  choose g hg using h
  simp only [pairwiseNotConj_iff, ← hg]
  refine forall₂_congr fun i j ↦ ?_
  constructor
  · intro h k hk
    refine h ((g j)⁻¹ * k * g i) ?_
    rw [map_mul, map_mul, mul_smul, mul_smul, hk, map_inv, inv_smul_smul]
  · intro h k hk
    refine h (g j * k * (g i)⁻¹) ?_
    rw [map_mul, map_mul, mul_smul, mul_smul, map_inv, inv_smul_smul, hk]

/-- Being pairwise non-conjugate does not depend on how the family is indexed. -/
theorem pairwiseNotConj_comp_equiv (e : κ ≃ ι) : PairwiseNotConj (P ∘ e) ↔ PairwiseNotConj P :=
  e.bijective.pairwise_comp_iff (r := fun i j ↦ ∀ g : G, MulAut.conj g • P i ≠ P j)

/-- The members of a pairwise non-conjugate family are distinct. -/
theorem PairwiseNotConj.injective (h : PairwiseNotConj P) : Injective P := fun i j hij ↦
  pairwiseNotConj_iff.1 h i j 1 (by simpa using hij)

/-- The empty family is pairwise non-conjugate. -/
@[simp]
theorem pairwiseNotConj_of_isEmpty [IsEmpty ι] (P : ι → Subgroup G) : PairwiseNotConj P :=
  Subsingleton.pairwise

/-- An isomorphism preserves and reflects that a family is pairwise non-conjugate. -/
theorem pairwiseNotConj_map_iff (φ : G ≃* H) :
    PairwiseNotConj (fun i ↦ (P i).map φ.toMonoidHom) ↔ PairwiseNotConj P := by
  have hφ : Injective (Subgroup.map φ.toMonoidHom) := Subgroup.map_injective φ.injective
  simp only [pairwiseNotConj_iff, φ.surjective.forall, ← map_conj_eq_conj_smul,
    ← MulEquiv.toMonoidHom_eq_coe, ← φ.coe_toMonoidHom, ← Subgroup.map_map_conj, hφ.eq_iff]

end TauCeti
