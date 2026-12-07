/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable

/-!
# The solvable radical of a finite group

`Subgroup.solvableRadical G` is the join of the normal solvable subgroups of `G`. It is
characteristic for every group. For a finite group it is solvable, hence the largest normal
solvable subgroup, and the quotient by it has trivial solvable radical.

Solvability of a join follows from Noether's second isomorphism theorem and solvability of
extensions. Finiteness is used only to reduce the defining join to finitely many subgroups.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- Two solvable subgroups generate a solvable subgroup when the first normalizes the second. -/
theorem isSolvable_sup_of_le_normalizer (H N : Subgroup G) [Group.IsSolvable H]
    [Group.IsSolvable N] (hHN : H ≤ normalizer N) : Group.IsSolvable (H ⊔ N : Subgroup G) := by
  let := normal_subgroupOf_of_le_normalizer hHN
  let := normal_subgroupOf_sup_of_le_normalizer hHN
  let e := N.subgroupOfEquivOfLe (show N ≤ H ⊔ N from le_sup_right)
  have : Group.IsSolvable (N.subgroupOf (H ⊔ N)) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have : Group.IsSolvable ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
    Group.isSolvable_of_surjective
      (f := (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN).toMonoidHom)
      (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN).surjective
  exact Group.isSolvable_of_subgroup_quotient (N.subgroupOf (H ⊔ N))

/-- The join of the normal solvable subgroups of `G`. It is solvable when `G` is finite. -/
def solvableRadical (G : Type*) [Group G] : Subgroup G :=
  sSup {N | N.Normal ∧ Group.IsSolvable N}

/-- Every normal solvable subgroup lies in the solvable radical. -/
theorem le_solvableRadical (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    N ≤ solvableRadical G :=
  le_sSup ⟨inferInstance, inferInstance⟩

/-- A surjective homomorphism maps the solvable radical into the solvable radical. -/
theorem map_solvableRadical_le_of_surjective {K : Type*} [Group K] (f : G →* K)
    (hf : Function.Surjective f) : (solvableRadical G).map f ≤ solvableRadical K := by
  rw [map_le_iff_le_comap]
  refine sSup_le fun N hN ↦ ?_
  let := hN.1
  let := hN.2
  have : (N.map f).Normal := hN.1.map f hf
  have : Group.IsSolvable (N.map f) :=
    Group.isSolvable_of_surjective (f.subgroupMap_surjective N)
  exact map_le_iff_le_comap.1 (le_solvableRadical (N.map f))

/-- An isomorphism maps the solvable radical onto the solvable radical. -/
theorem map_solvableRadical {K : Type*} [Group K] (e : G ≃* K) :
    (solvableRadical G).map (e : G →* K) = solvableRadical K := by
  refine le_antisymm (map_solvableRadical_le_of_surjective e.toMonoidHom e.surjective) ?_
  have h := map_mono (f := e.toMonoidHom)
    (map_solvableRadical_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
  simpa [map_map] using h

/-- The solvable radical is characteristic, hence normal. -/
instance characteristic_solvableRadical : (solvableRadical G).Characteristic :=
  characteristic_iff_map_eq.2 map_solvableRadical

/-- The solvable radical of a finite group is solvable. -/
instance isSolvable_solvableRadical [Finite G] : Group.IsSolvable (solvableRadical G) := by
  classical
  suffices ∀ s : Set (Subgroup G), s.Finite →
      (∀ N ∈ s, N.Normal ∧ Group.IsSolvable N) → Group.IsSolvable (sSup s : Subgroup G) from
    this _ (Set.toFinite _) fun _ h ↦ h
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [sSup_empty]
    infer_instance
  | @insert N s _ _ ih =>
    intro h
    let := (h N (Set.mem_insert _ _)).2
    have hrest : ∀ M ∈ s, M.Normal ∧ Group.IsSolvable M :=
      fun M hM ↦ h M (Set.mem_insert_of_mem _ hM)
    have : (sSup s : Subgroup G).Normal := sSup_normal s fun M hM ↦ (hrest M hM).1
    have := ih hrest
    rw [sSup_insert]
    exact isSolvable_sup_of_le_normalizer N (sSup s) le_normalizer_of_normal

/-- A group with solvable radical is solvable exactly when its radical is the whole group.
In particular this applies to every finite group. -/
theorem solvableRadical_eq_top_iff [Group.IsSolvable (solvableRadical G)] :
    solvableRadical G = ⊤ ↔ Group.IsSolvable G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ top_le_iff.1 (le_solvableRadical (⊤ : Subgroup G))⟩
  have : Group.IsSolvable (⊤ : Subgroup G) := h ▸ inferInstance
  exact Group.isSolvable_of_surjective
    (f := (⊤ : Subgroup G).subtype) (by intro x; exact ⟨⟨x, mem_top x⟩, rfl⟩)

/-- The quotient by a solvable radical has trivial solvable radical.
In particular this applies to every finite group. -/
theorem solvableRadical_quotient_eq_bot [Group.IsSolvable (solvableRadical G)] :
    solvableRadical (G ⧸ solvableRadical G) = ⊥ := by
  classical
  refine eq_bot_iff.2 (sSup_le fun N hN ↦ ?_)
  let := hN.1
  let := hN.2
  let π := QuotientGroup.mk' (solvableRadical G)
  let M := N.comap π
  have hR : solvableRadical G ≤ M := QuotientGroup.le_comap_mk' _ _
  let f := inclusion hR
  let g := π.subgroupComap N
  have hker : g.ker ≤ f.range := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hπ : π (x : G) = 1 := congrArg (fun y : N ↦ (y : G ⧸ solvableRadical G)) hx
    have hxR : (x : G) ∈ solvableRadical G := (QuotientGroup.eq_one_iff _).mp hπ
    exact ⟨⟨x, hxR⟩, Subtype.ext rfl⟩
  have : Group.IsSolvable M := Group.isSolvable_of_ker_le_range f g hker
  have hM := map_mono (f := π) (le_solvableRadical M)
  simpa only [M, π, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
    QuotientGroup.map_mk'_self] using hM

end Subgroup
