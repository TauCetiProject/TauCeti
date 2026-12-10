/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
public import TauCeti.GroupTheory.Solvable.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# The solvable radical of a group

`Subgroup.solvableRadical G` is the join of the normal solvable subgroups of `G`. It is
characteristic for every group. If its carrier is finitely generated, it is solvable, hence the
largest normal solvable subgroup. If its carrier is finite, it is trivial exactly when the group
has no abelian minimal normal subgroup. The quotient by any solvable radical has trivial
solvable radical, and surjective
homomorphisms with solvable kernel preserve the radical. These statements apply in particular to
every finite group.

A join of solvable subgroups is solvable when the first normalizes the second, by Mathlib's
`QuotientGroup.quotientInfEquivProdNormalizerQuotient` and
`Group.isSolvable_of_subgroup_quotient`. In particular, normal solvable subgroups are closed under
finite joins. Finite generation puts all generators of the radical into one such subgroup.
Finiteness also ensures that a nontrivial radical contains a minimal normal subgroup of the
ambient group.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The join of the normal solvable subgroups of `G`. It is solvable when its carrier is finitely
generated. -/
def solvableRadical (G : Type*) [Group G] : Subgroup G :=
  sSup {N | N.Normal ∧ Group.IsSolvable N}

/-- The defining supremum of the solvable radical. -/
theorem solvableRadical_def :
    solvableRadical G = sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} := (rfl)

/-- Bound the radical above by bounding every normal solvable subgroup above. -/
theorem solvableRadical_le_iff {K : Subgroup G} :
    solvableRadical G ≤ K ↔ ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ K := by
  rw [solvableRadical_def, sSup_le_iff]
  simp only [Set.mem_ofPred_eq, and_imp]

/-- An element lies in the radical exactly when it lies in a normal solvable subgroup. -/
theorem mem_solvableRadical_iff {x : G} :
    x ∈ solvableRadical G ↔ ∃ N : Subgroup G, N.Normal ∧ Group.IsSolvable N ∧ x ∈ N := by
  have hnonempty : Set.Nonempty {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} :=
    ⟨⊥, inferInstance, inferInstance⟩
  rw [solvableRadical_def,
    mem_sSup_of_directedOn hnonempty supClosed_normal_isSolvable.directedOn]
  simp only [Set.mem_ofPred_eq, and_assoc]

/-- Every normal solvable subgroup lies in the solvable radical. -/
theorem le_solvableRadical (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    N ≤ solvableRadical G :=
  le_sSup ⟨inferInstance, inferInstance⟩

/-- A surjective homomorphism maps the solvable radical into the solvable radical. -/
theorem _root_.MonoidHom.map_solvableRadical_le_of_surjective {K : Type*} [Group K] (f : G →* K)
    (hf : Function.Surjective f) : (solvableRadical G).map f ≤ solvableRadical K := by
  rw [map_le_iff_le_comap]
  refine solvableRadical_le_iff.2 fun N hnormal hsolv ↦ ?_
  let := hnormal
  let := hsolv
  have : (N.map f).Normal := hnormal.map f hf
  have : Group.IsSolvable (N.map f) :=
    Group.isSolvable_of_surjective (f.subgroupMap_surjective N)
  exact map_le_iff_le_comap.1 (le_solvableRadical (N.map f))

/-- A surjective homomorphism with solvable kernel maps the radical onto the radical. -/
theorem _root_.MonoidHom.map_solvableRadical_eq_of_surjective {K : Type*} [Group K]
    (f : G →* K) (hf : Function.Surjective f) [Group.IsSolvable f.ker] :
    (solvableRadical G).map f = solvableRadical K := by
  refine le_antisymm (f.map_solvableRadical_le_of_surjective hf) ?_
  refine solvableRadical_le_iff.2 fun N hnormal hsolv ↦ ?_
  let := hnormal
  let := hsolv
  have : (N.comap f).Normal := hnormal.comap f
  have := f.isSolvable_comap N
  have hN := map_mono (f := f) (le_solvableRadical (N.comap f))
  rwa [map_comap_eq_self_of_surjective hf] at hN

/-- An isomorphism maps the solvable radical onto the solvable radical. -/
@[simp]
theorem _root_.MulEquiv.map_solvableRadical {K : Type*} [Group K] (e : G ≃* K) :
    (solvableRadical G).map (e : G →* K) = solvableRadical K := by
  have : Group.IsSolvable e.toMonoidHom.ker := by
    rw [e.toMonoidHom.ker_eq_bot e.injective]
    infer_instance
  exact e.toMonoidHom.map_solvableRadical_eq_of_surjective e.surjective

/-- The solvable radical is characteristic, hence normal. -/
instance characteristic_solvableRadical : (solvableRadical G).Characteristic :=
  characteristic_iff_map_eq.2 fun e ↦ e.map_solvableRadical

/-- A finitely generated solvable radical is solvable. In particular this applies to every finite
group. -/
instance isSolvable_solvableRadical [IsMulFG (solvableRadical G)] :
    Group.IsSolvable (solvableRadical G) := by
  obtain ⟨S, hS⟩ := exists_of_isMulFG (solvableRadical G)
  let C := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}
  have hn : C.Nonempty := ⟨⊥, inferInstance, inferInstance⟩
  have hs : (↑S : Set G) ⊆ ⋃ N ∈ C, (N : Set G) := by
    intro x hx
    obtain ⟨N, hNn, hNs, hxN⟩ := mem_solvableRadical_iff.mp (hS ▸ subset_closure hx)
    exact Set.mem_iUnion₂_of_mem ⟨hNn, hNs⟩ hxN
  obtain ⟨N, hN, hSN⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun N : Subgroup G ↦ (N : Set G)) hn supClosed_normal_isSolvable.directedOn hs
  have hRN : solvableRadical G ≤ N := by
    rw [← hS]
    exact (closure_le N).mpr hSN
  let := hN.2
  exact Group.isSolvable_of_isSolvable_injective
    (f := inclusion hRN) (inclusion_injective hRN)

/-- A normal subgroup lies in a solvable radical exactly when it is solvable. -/
theorem le_solvableRadical_iff [Group.IsSolvable (solvableRadical G)] (N : Subgroup G)
    [N.Normal] : N ≤ solvableRadical G ↔ Group.IsSolvable N := by
  refine ⟨fun h ↦ Group.isSolvable_of_isSolvable_injective
    (f := inclusion h) (inclusion_injective h), fun _ ↦ le_solvableRadical N⟩

/-- A finite solvable radical is trivial exactly when the group has no abelian minimal normal
subgroup. The ambient group need not be finite. -/
theorem solvableRadical_eq_bot_iff [Finite (solvableRadical G)] :
    solvableRadical G = ⊥ ↔
      ∀ N : Subgroup G, N.IsMinimalNormal → ¬IsMulCommutative N := by
  refine ⟨fun h N hN hcomm ↦ ?_, fun h ↦ ?_⟩
  · let := hN.normal
    let := hcomm
    exact hN.ne_bot (le_bot_iff.1 (h ▸ le_solvableRadical N))
  · by_contra hR
    obtain ⟨N, hN, hNR⟩ := exists_isMinimalNormal_le hR
    have : Group.IsSolvable N :=
      Group.isSolvable_of_isSolvable_injective (f := inclusion hNR) (inclusion_injective hNR)
    exact h N hN hN.isMulCommutative

/-- A group with solvable radical is solvable exactly when its radical is the whole group.
In particular this applies to every finite group. -/
@[simp]
theorem solvableRadical_eq_top_iff [Group.IsSolvable (solvableRadical G)] :
    solvableRadical G = ⊤ ↔ Group.IsSolvable G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ top_le_iff.1 (le_solvableRadical (⊤ : Subgroup G))⟩
  have : Group.IsSolvable (⊤ : Subgroup G) := h ▸ inferInstance
  exact Subgroup.topEquiv.isSolvable_congr.mp inferInstance

/-- The quotient by a solvable radical has trivial solvable radical.
In particular this applies to every finite group. -/
@[simp]
theorem solvableRadical_quotient_eq_bot [Group.IsSolvable (solvableRadical G)] :
    solvableRadical (G ⧸ solvableRadical G) = ⊥ := by
  let π := QuotientGroup.mk' (solvableRadical G)
  have : Group.IsSolvable π.ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  have h := π.map_solvableRadical_eq_of_surjective (QuotientGroup.mk'_surjective _)
  rw [QuotientGroup.map_mk'_self] at h
  exact h.symm

end Subgroup
