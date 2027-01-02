/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate

/-!
# The type of a parabolic subgroup of a Tits system

Let `(B, N)` be a Tits system in a group `G`, with simple reflections `S`. A *parabolic subgroup*
of `G` is a subgroup containing a conjugate of `B`. Every subgroup containing `B` is a standard
parabolic `P_J` for exactly one subset `J ⊆ S`
(`TauCeti.TitsSystem.standardParabolicOrderIso`), and two conjugate subgroups containing `B` are
equal (`TauCeti.TitsSystem.conj_smul_eq_iff_of_subgroupB_le`). Hence every parabolic subgroup `P`
is conjugate to exactly one standard parabolic, and the index `J` of that standard parabolic is
the *type* of `P`.

We define the type `TauCeti.TitsSystem.parabolicType` of an arbitrary subgroup `P` as the set of
simple reflections `s` whose Bruhat cell `B s B` lies in some conjugate of `P` containing `B`. It
is invariant under conjugation, it is `J` on the standard parabolic `P_J`, and two parabolic
subgroups have the same type exactly when they are conjugate. For subgroups containing `B`,
inclusion is inclusion of types.

These are statements about an arbitrary Tits system, with no topology, field or finiteness. They
are the group-theoretic half of the classification of parabolic subgroups of a reductive group by
subsets of its simple reflections; the algebraic half is
`TauCeti.Algebra.AlgebraicGroup.Parabolic.TitsSystem`.

## Main declarations

* `TauCeti.TitsSystem.parabolicType`: the type of a subgroup.
* `TauCeti.TitsSystem.parabolicType_conj_smul`: the type is invariant under conjugation.
* `TauCeti.TitsSystem.mem_parabolicType_iff_of_subgroupB_le`: for a subgroup `P ⊇ B`, the type
  selects the simple cells contained in `P`, so it inverts the classification
  `TauCeti.TitsSystem.standardParabolicOrderIso` (`standardParabolicOrderIso_symm_apply`), and
  `P` is the standard parabolic of its type (`TauCeti.TitsSystem.standardParabolic_parabolicType`).
* `TauCeti.TitsSystem.parabolicType_standardParabolic`: the type of `P_J` is `J`.
* `TauCeti.TitsSystem.parabolicType_subset_parabolicType_iff`: for subgroups containing `B`,
  types are ordered as the subgroups are.
* `TauCeti.TitsSystem.parabolicType_eq_parabolicType_iff`: two parabolic subgroups have the same
  type exactly when they are conjugate.
* `TauCeti.TitsSystem.parabolicType_eq_iff_exists_conj_smul_eq`: a parabolic subgroup has type
  `J` exactly when it is conjugate to `P_J`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2, nos. 5--6.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §29.3 and §30.1.
* A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), Corollaire 5.18.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] (T : TitsSystem G)

/-- The **type** of a subgroup `P` of `G`: the simple reflections `s` whose Bruhat cell `B s B`
lies in some conjugate `g P g⁻¹` of `P` containing `B`. A parabolic subgroup, that is a conjugate
of a standard parabolic `P_J`, has type `J`
(`TauCeti.TitsSystem.parabolicType_eq_iff_exists_conj_smul_eq`); a subgroup containing no
conjugate of `B` has empty type. For the general-linear Tits system and a parabolic subgroup
scheme, `TauCeti.GeneralLinear.parabolicType` is the same type, labelled by adjacent coordinate
pairs. -/
def parabolicType (P : Subgroup G) : Set T.simple :=
  {s | ∃ g : G, T.subgroupB ≤ MulAut.conj g • P ∧
    T.bruhatCell (s : T.WeylGroup) ⊆ (MulAut.conj g • P : Subgroup G)}

/-- A simple reflection lies in the type of `P` when its Bruhat cell lies in a conjugate of `P`
containing `B`. -/
theorem mem_parabolicType_iff {P : Subgroup G} {s : T.simple} :
    s ∈ T.parabolicType P ↔ ∃ g : G, T.subgroupB ≤ MulAut.conj g • P ∧
      T.bruhatCell (s : T.WeylGroup) ⊆ (MulAut.conj g • P : Subgroup G) :=
  Iff.rfl

/-- The type of a subgroup is invariant under conjugation. -/
@[simp]
theorem parabolicType_conj_smul (g : G) (P : Subgroup G) :
    T.parabolicType (MulAut.conj g • P) = T.parabolicType P := by
  -- Conjugating by `h` after `g` is conjugating by `h * g`.
  have key (g : G) (P : Subgroup G) :
      T.parabolicType (MulAut.conj g • P) ⊆ T.parabolicType P := by
    rintro s ⟨h, hB, hs⟩
    rw [smul_smul, ← map_mul] at hB hs
    exact ⟨h * g, hB, hs⟩
  refine (key g P).antisymm ?_
  simpa only [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] using
    key g⁻¹ (MulAut.conj g • P)

/-- For a subgroup `P` containing `B`, the type of `P` selects exactly the simple reflections
whose Bruhat cells lie in `P`. -/
theorem mem_parabolicType_iff_of_subgroupB_le {P : Subgroup G} (hP : T.subgroupB ≤ P)
    {s : T.simple} :
    s ∈ T.parabolicType P ↔ T.bruhatCell (s : T.WeylGroup) ⊆ P := by
  refine ⟨fun ⟨g, hB, hs⟩ ↦ ?_, fun hs ↦ ⟨1, ?_, ?_⟩⟩
  · -- A conjugate of `P` containing `B` is `P` itself.
    rwa [← ((T.conj_smul_eq_iff_of_subgroupB_le hP hB).mp rfl).1] at hs
  · rwa [map_one, one_smul]
  · rwa [map_one, one_smul]

/-- On subgroups containing `B`, the type is the inverse of the classification
`TauCeti.TitsSystem.standardParabolicOrderIso` of such subgroups by standard parabolics. -/
theorem standardParabolicOrderIso_symm_apply (P : Set.Ici T.subgroupB) :
    T.standardParabolicOrderIso.symm P = T.parabolicType P := by
  ext s
  rw [mem_standardParabolicOrderIso_symm_apply, T.mem_parabolicType_iff_of_subgroupB_le P.property]

/-- A subgroup containing `B` is the standard parabolic of its type. -/
theorem standardParabolic_parabolicType {P : Subgroup G} (hP : T.subgroupB ≤ P) :
    T.standardParabolic (T.parabolicType P) = P := by
  rw [← T.standardParabolicOrderIso_symm_apply ⟨P, hP⟩, ← standardParabolicOrderIso_apply,
    OrderIso.apply_symm_apply]

/-- The type of the standard parabolic `P_J` is `J`. -/
@[simp]
theorem parabolicType_standardParabolic (J : Set T.simple) :
    T.parabolicType (T.standardParabolic J) = J := by
  ext s
  rw [T.mem_parabolicType_iff_of_subgroupB_le (T.subgroupB_le_standardParabolic J),
    bruhatCell_subset_standardParabolic_iff]

/-- The type of `B` is empty. -/
@[simp]
theorem parabolicType_subgroupB : T.parabolicType T.subgroupB = ∅ := by
  simpa only [standardParabolic_empty] using T.parabolicType_standardParabolic ∅

/-- The type of the ambient group is the set of all simple reflections. -/
@[simp]
theorem parabolicType_top : T.parabolicType ⊤ = Set.univ := by
  simpa only [standardParabolic_univ] using T.parabolicType_standardParabolic Set.univ

/-- A subgroup containing `B` has type `J` exactly when it is the standard parabolic `P_J`. -/
theorem parabolicType_eq_iff {P : Subgroup G} (hP : T.subgroupB ≤ P) (J : Set T.simple) :
    T.parabolicType P = J ↔ P = T.standardParabolic J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ T.parabolicType_standardParabolic J⟩
  rw [← h, T.standardParabolic_parabolicType hP]

/-- For subgroups `P` and `Q` containing `B`, the type of `P` is contained in that of `Q` exactly
when `P ≤ Q`. -/
theorem parabolicType_subset_parabolicType_iff {P Q : Subgroup G} (hP : T.subgroupB ≤ P)
    (hQ : T.subgroupB ≤ Q) :
    T.parabolicType P ⊆ T.parabolicType Q ↔ P ≤ Q := by
  conv_rhs => rw [← T.standardParabolic_parabolicType hP, ← T.standardParabolic_parabolicType hQ]
  exact (T.standardParabolic_le_standardParabolic_iff _ _).symm

/-- **Parabolic subgroups are classified up to conjugacy by their type.** Two subgroups, each
containing a conjugate of `B`, have the same type exactly when they are conjugate. -/
theorem parabolicType_eq_parabolicType_iff {P Q : Subgroup G}
    (hP : ∃ g : G, T.subgroupB ≤ MulAut.conj g • P)
    (hQ : ∃ g : G, T.subgroupB ≤ MulAut.conj g • Q) :
    T.parabolicType P = T.parabolicType Q ↔ ∃ g : G, MulAut.conj g • P = Q := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, parabolicType_conj_smul]⟩
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  -- The conjugates `a P a⁻¹` and `b Q b⁻¹` contain `B` and have the same type, so they are equal.
  have hab : MulAut.conj a • P = MulAut.conj b • Q := by
    rw [← T.standardParabolic_parabolicType ha, ← T.standardParabolic_parabolicType hb,
      parabolicType_conj_smul, parabolicType_conj_smul, h]
  refine ⟨b⁻¹ * a, ?_⟩
  rw [map_mul, mul_smul, hab, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- A subgroup containing a conjugate of `B` has type `J` exactly when it is conjugate to the
standard parabolic `P_J`. -/
theorem parabolicType_eq_iff_exists_conj_smul_eq {P : Subgroup G}
    (hP : ∃ g : G, T.subgroupB ≤ MulAut.conj g • P) (J : Set T.simple) :
    T.parabolicType P = J ↔ ∃ g : G, MulAut.conj g • P = T.standardParabolic J := by
  conv_lhs => rw [← T.parabolicType_standardParabolic J]
  exact T.parabolicType_eq_parabolicType_iff hP
    ⟨1, by simpa only [map_one, one_smul] using T.subgroupB_le_standardParabolic J⟩

end TauCeti.TitsSystem
