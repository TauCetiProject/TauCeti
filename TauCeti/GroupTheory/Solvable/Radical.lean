/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
public import TauCeti.GroupTheory.Solvable.Basic
import Mathlib.Order.SupClosed

/-!
# The solvable radical of a finite group

`Subgroup.solvableRadical G` is the join of the normal solvable subgroups of `G`. It is
characteristic for every group. If its carrier is finite, it is solvable, hence the largest normal
solvable subgroup. It is then trivial exactly when the group has no abelian minimal normal
subgroup. The quotient by any solvable radical has trivial solvable radical, and surjective
homomorphisms with solvable kernel preserve the radical. These statements apply in particular to
every finite group.

A join of solvable subgroups is solvable when the first normalizes the second, by Mathlib's
`QuotientGroup.quotientInfEquivProdNormalizerQuotient` and
`Group.isSolvable_of_subgroup_quotient`. In particular, normal solvable subgroups are closed under
finite joins. Finiteness is used only to make the defining supremum a finite join.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The join of the normal solvable subgroups of `G`. It is solvable when `G` is finite. -/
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

private theorem normal_solvable_supClosed :
    SupClosed {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} := by
  rintro H ⟨hHn, hHs⟩ N ⟨hNn, hNs⟩
  let := hHn
  let := hHs
  let := hNn
  let := hNs
  exact ⟨inferInstance, isSolvable_sup_of_le_normalizer H N le_normalizer_of_normal⟩

/-- An element lies in the radical exactly when it lies in a normal solvable subgroup. -/
theorem mem_solvableRadical_iff {x : G} :
    x ∈ solvableRadical G ↔ ∃ N : Subgroup G, N.Normal ∧ Group.IsSolvable N ∧ x ∈ N := by
  have hnonempty : Set.Nonempty {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} :=
    ⟨⊥, inferInstance, inferInstance⟩
  rw [solvableRadical_def,
    mem_sSup_of_directedOn hnonempty normal_solvable_supClosed.directedOn]
  simp only [Set.mem_ofPred_eq, exists_prop, and_assoc]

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

/-- A surjective homomorphism with solvable kernel maps the radical onto the radical.
The preimage argument uses Mathlib's `Group.isSolvable_of_ker_le_range`. -/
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

/-- A finite solvable radical is solvable. In particular this applies to every finite group. -/
instance isSolvable_solvableRadical [Finite (solvableRadical G)] :
    Group.IsSolvable (solvableRadical G) := by
  let S := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}
  have hle (N : S) : (N : Subgroup G) ≤ solvableRadical G := by
    let := N.property.1
    let := N.property.2
    exact le_solvableRadical (N : Subgroup G)
  have : Finite S := Finite.of_injective
    (fun N : S ↦ (N : Subgroup G).subgroupOf (solvableRadical G)) fun N M h ↦ by
      apply Subtype.ext
      rwa [subgroupOf_inj, inf_of_le_left (hle N), inf_of_le_left (hle M)] at h
  have hbot : (⊥ : Subgroup G).Normal ∧ Group.IsSolvable (⊥ : Subgroup G) :=
    ⟨inferInstance, inferInstance⟩
  exact (normal_solvable_supClosed.sSup_mem (Set.toFinite S) hbot fun _ h ↦ h).2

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
In particular this applies to every finite group. The preimage step uses Mathlib's
`Group.isSolvable_of_ker_le_range`. -/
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
