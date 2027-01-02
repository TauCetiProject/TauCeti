/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Transporting permutation groups along an equivalence

An equivalence `e : α ≃ β` induces the group isomorphism `Equiv.permCongrHom e` from
`Equiv.Perm α` to `Equiv.Perm β`, and so carries a subgroup `G ≤ Equiv.Perm α` to the subgroup
`G.map e.permCongrHom.toMonoidHom ≤ Equiv.Perm β`. The two subgroups are the same permutation
group written in two numberings of the points. This file records that the invariants of a
permutation group which do not depend on the numbering are unchanged: containment in the
alternating group, transitivity, the number of orbits, primitivity, and full cycle types.
(The order is `Subgroup.card_map_of_injective`.) Transport along an order isomorphism also preserves
being increasing on the fibers of a map.

The same invariants may also be read off the image of a permutation representation instead of
the acting group: an action of `G` on `α` and the action of the subgroup
`(MulAction.toPermHom G α).range` of `Equiv.Perm α` have the same orbits, the same blocks and the
same orbits on tuples of distinct points.
For a faithful action, the permutation image also detects freeness.

## Main results

* `Equiv.permCongr_inv`: transport commutes with inversion.
* `Equiv.permCongr_eq_iff_semiconj`: transport along `e` carries `σ` to `τ` exactly when `e`
  intertwines them.
* `OrderIso.permCongr_strictMonoOn_fibers_iff`: a permutation transported along an order isomorphism
  `e` is increasing on the fibers of `f` exactly when the original one is increasing on the fibers
  of `f ∘ e`.
* `Equiv.map_permCongrHom_le_alternatingGroup_iff`: transport preserves evenness, and
  `Equiv.map_permCongrHom_alternatingGroup`: it carries the alternating group to the alternating
  group.
* `Equiv.conj_eq_permCongrHom`: conjugation by a permutation is transport along that
  permutation.
* `Equiv.permCongrHom_eq_trans_conj`: transports along two equivalences differ by conjugation by
  the renumbering permutation.
* `Equiv.isPretransitive_map_permCongrHom_iff`: transport preserves transitivity, and
  `Equiv.isPretransitive_map_conj_iff`: so does conjugation.
* `Equiv.card_orbitRelQuotient_map_permCongrHom`: transport preserves the number of orbits.
* `Equiv.map_inf_alternatingGroup_permCongrHom`: transport preserves the even part of a subgroup.
* `Equiv.isPretransitive_inf_alternatingGroup_map_permCongrHom_iff`: transport preserves
  transitivity of the even part of a subgroup.
* `Equiv.isPreprimitive_map_permCongrHom_iff`: transport preserves primitivity.
* `Equiv.image_fullCycleType_map_permCongrHom`: transport preserves the full cycle-type set.
* `MulAction.isPretransitive_range_toPermHom_iff`, `MulAction.isPreprimitive_range_toPermHom_iff`,
  `MulAction.isMultiplyPretransitive_range_toPermHom_iff`: a group action and its image in the
  permutations are transitive, primitive, respectively `n`-transitive, together.
* `MulAction.map_toPermHom_eq_range`: the permutation image of a subgroup is the image of its
  inherited action.
* `MulAction.isCancelSMul_range_toPermHom_iff`: a faithful action and its image in the
  permutations are free together.
-/

public section

open Equiv MulAction

namespace Equiv

variable {α β : Type*}

/-- The inverse of a transported permutation, evaluated at a point. -/
@[simp]
theorem symm_permCongr_apply (e : α ≃ β) (p : Perm α) (x : β) :
    (e.permCongr p).symm x = e (p.symm (e.symm x)) :=
  (rfl)

/-- Transport along an equivalence commutes with inversion. -/
@[simp]
theorem permCongr_inv (e : α ≃ β) (p : Perm α) : e.permCongr p⁻¹ = (e.permCongr p)⁻¹ := by
  simp only [← permCongrHom_coe, map_inv]

/-- Transport along `e` carries `σ` to `τ` iff `e` intertwines `σ` and `τ`. -/
theorem permCongr_eq_iff_semiconj (e : α ≃ β) {σ : Perm α} {τ : Perm β} :
    e.permCongr σ = τ ↔ Function.Semiconj e σ τ := by
  simp [Equiv.ext_iff, Function.Semiconj, e.symm.surjective.forall]

/-- **Transport along an order isomorphism `e` preserves being increasing on fibers**: the
transported permutation `e ∘ w ∘ e⁻¹` is strictly increasing on every fiber of `f` exactly when `w`
is strictly increasing on every fiber of `f ∘ e`. -/
theorem _root_.OrderIso.permCongr_strictMonoOn_fibers_iff {ι : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {f : β → ι} {w : Perm α} :
    (∀ ⦃a b⦄, a < b → f a = f b → e.toEquiv.permCongr w a < e.toEquiv.permCongr w b) ↔
      ∀ ⦃a b⦄, a < b → (f ∘ e) a = (f ∘ e) b → w a < w b := by
  simp [← e.toEquiv.forall_congr_right]

/-- Conjugation by a permutation is the transport automorphism induced by that permutation. -/
theorem conj_eq_permCongrHom (τ : Perm α) : MulAut.conj τ = τ.permCongrHom := by
  ext σ x
  simp [MulAut.conj_apply, permCongrHom_coe]

/-- The equivalence `e`, read as an equivariant map from the permutation representation of `G`
to that of its transport. -/
private def permCongrHomMulActionHom (e : α ≃ β) (G : Subgroup (Perm α)) :
    α →ₑ[e.permCongrHom.subgroupMap G] β where
  toFun := e
  map_smul' g x := by simp [Subgroup.smul_def, permCongrHom_coe]

/-- Transport along an equivalence preserves transitivity. -/
theorem isPretransitive_map_permCongrHom_iff (e : α ≃ β) (G : Subgroup (Perm α)) :
    IsPretransitive (G.map e.permCongrHom.toMonoidHom) β ↔ IsPretransitive G α :=
  (isPretransitive_congr (e.permCongrHom.subgroupMap G).surjective
    (f := permCongrHomMulActionHom e G) e.bijective).symm

/-- Transport along an equivalence preserves the number of orbits. -/
theorem card_orbitRelQuotient_map_permCongrHom (e : α ≃ β) (G : Subgroup (Perm α)) :
    Nat.card (orbitRel.Quotient (G.map e.permCongrHom.toMonoidHom) β) =
      Nat.card (orbitRel.Quotient G α) :=
  (Nat.card_congr (TauCeti.MulAction.orbitRelQuotientCongr (e.permCongrHom.subgroupMap G) e
    (permCongrHomMulActionHom e G).map_smul')).symm

/-- Conjugation in the symmetric group preserves transitivity. -/
@[simp]
theorem isPretransitive_map_conj_iff (τ : Perm α) (G : Subgroup (Perm α)) :
    IsPretransitive (G.map (MulAut.conj τ : Perm α →* Perm α)) α ↔ IsPretransitive G α := by
  rw [conj_eq_permCongrHom]
  exact isPretransitive_map_permCongrHom_iff τ G

/-- Transport along an equivalence preserves primitivity. -/
theorem isPreprimitive_map_permCongrHom_iff (e : α ≃ β) (G : Subgroup (Perm α)) :
    IsPreprimitive (G.map e.permCongrHom.toMonoidHom) β ↔ IsPreprimitive G α :=
  (isPreprimitive_congr (e.permCongrHom.subgroupMap G).surjective
    (f := permCongrHomMulActionHom e G) e.bijective).symm

/-- **Renumbering conjugates the transport.** Transporting permutations along `e'` is transporting
them along `e` and then conjugating by the renumbering permutation `e.symm.trans e'`. So the
transport of a permutation representation along two numberings of its points gives two
representations that differ by one conjugation. -/
theorem permCongrHom_eq_trans_conj (e e' : α ≃ β) :
    e'.permCongrHom = e.permCongrHom.trans (MulAut.conj (e.symm.trans e')) := by
  ext σ x
  simp [permCongrHom_coe, MulAut.conj_apply]

/-- **Reading a permutation group through two equivalences differs by exactly one conjugation**,
by the re-indexing permutation `e.symm.trans e'`. So the transported subgroup is well defined
only up to conjugacy, while the group itself is canonical. -/
theorem map_permCongrHom_eq_map_conj (e e' : α ≃ β) (G : Subgroup (Perm α)) :
    G.map e'.permCongrHom.toMonoidHom =
      Subgroup.map (MulAut.conj (e.symm.trans e')) (G.map e.permCongrHom.toMonoidHom) := by
  rw [Subgroup.map_map]
  congr 1
  ext σ x
  simp [permCongrHom_coe]

/-- A numbering carrying `G` to `Γ` exists exactly when one exists after transporting
`G` along `e`. -/
theorem exists_map_permCongrHom_eq_iff {γ : Type*} (e : α ≃ β) (G : Subgroup (Perm α))
    (Γ : Subgroup (Perm γ)) :
    (∃ i : α ≃ γ, G.map i.permCongrHom.toMonoidHom = Γ) ↔
      ∃ i : β ≃ γ, (G.map e.permCongrHom.toMonoidHom).map i.permCongrHom.toMonoidHom = Γ := by
  refine (e.equivCongr (Equiv.refl γ)).exists_congr' fun i ↦ ?_
  have hi : (e.equivCongr (Equiv.refl γ)).symm i = e.trans i := by
    ext
    simp
  simp only [hi, Subgroup.map_map, MulEquiv.toMonoidHom_eq_coe, ← MulEquiv.toMonoidHom_trans,
    permCongrHom_trans]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

-- Rewrite the complete cycle-type image before the subgroup-map coercion unfolds.
/-- Transporting a permutation subgroup along a numbering preserves its full cycle types,
including the parts contributed by fixed points. -/
@[simp↓]
theorem image_fullCycleType_map_permCongrHom (e : α ≃ β) (G : Subgroup (Perm α)) :
    Perm.fullCycleType '' (G.map e.permCongrHom.toMonoidHom : Set (Perm β)) =
      Perm.fullCycleType '' (G : Set (Perm α)) := by
  ext t
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, ht⟩
    exact ⟨σ, hσ, (Perm.fullCycleType_permCongr e σ).symm.trans ht⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨e.permCongrHom σ, ⟨σ, hσ, rfl⟩, Perm.fullCycleType_permCongr e σ⟩

/-- Transport along an equivalence carries the alternating group to the alternating group, since
it preserves the sign of every permutation. -/
@[simp]
theorem map_permCongrHom_alternatingGroup (e : α ≃ β) :
    (alternatingGroup α).map e.permCongrHom = alternatingGroup β := by
  simp [Subgroup.ext_iff, Subgroup.map_equiv_eq_comap_symm]

/-- Transport along an equivalence carries the even part of a permutation subgroup to the
even part of its transport. -/
@[simp]
theorem map_inf_alternatingGroup_permCongrHom (e : α ≃ β) (G : Subgroup (Perm α)) :
    ((G ⊓ alternatingGroup α) : Subgroup (Perm α)).map e.permCongrHom =
      G.map e.permCongrHom ⊓ alternatingGroup β := by
  simp only [← MulEquiv.toMonoidHom_eq_coe]
  rw [Subgroup.map_inf G (alternatingGroup α)
    e.permCongrHom.toMonoidHom e.permCongrHom.injective, MulEquiv.toMonoidHom_eq_coe,
    map_permCongrHom_alternatingGroup]

/-- Transport along an equivalence preserves transitivity of the intersection of a permutation
subgroup with the alternating group. -/
@[simp]
theorem isPretransitive_inf_alternatingGroup_map_permCongrHom_iff (e : α ≃ β)
    (G : Subgroup (Perm α)) :
    IsPretransitive ((G.map e.permCongrHom ⊓ alternatingGroup β) :
      Subgroup (Perm β)) β ↔
    IsPretransitive ((G ⊓ alternatingGroup α) : Subgroup (Perm α)) α := by
  rw [← map_inf_alternatingGroup_permCongrHom]
  have hmap : ((G ⊓ alternatingGroup α) : Subgroup (Perm α)).map
      e.permCongrHom.toMonoidHom =
      ((G ⊓ alternatingGroup α) : Subgroup (Perm α)).map e.permCongrHom := by
    simp only [MulEquiv.toMonoidHom_eq_coe]
  exact hmap ▸ isPretransitive_map_permCongrHom_iff e
    ((G ⊓ alternatingGroup α) : Subgroup (Perm α))

/-- Transport along an equivalence preserves containment in the alternating group, since it
preserves the sign of every permutation. -/
theorem map_permCongrHom_le_alternatingGroup_iff (e : α ≃ β) (G : Subgroup (Perm α)) :
    G.map e.permCongrHom.toMonoidHom ≤ alternatingGroup β ↔ G ≤ alternatingGroup α := by
  simp [IsMemLE.le_iff_mem_imp_mem, Perm.mem_alternatingGroup,
    permCongrHom_coe, Perm.sign_permCongr]

end Equiv

namespace MulAction

variable (G α : Type*) [Group G] [MulAction G α]

/-- The identity of `α`, read as an equivariant map from the action of `G` to the action of its
image in the permutations of `α`. -/
private def rangeToPermHomMulActionHom :
    α →ₑ[(toPermHom G α).rangeRestrict] α where
  toFun := id
  map_smul' g x := by simp [Subgroup.smul_def]

/-- A group action is transitive exactly when its image in the permutations is. -/
@[simp]
theorem isPretransitive_range_toPermHom_iff :
    IsPretransitive (toPermHom G α).range α ↔ IsPretransitive G α :=
  (isPretransitive_congr (toPermHom G α).rangeRestrict_surjective
    (f := rangeToPermHomMulActionHom G α) Function.bijective_id).symm

/-- A group action is primitive exactly when its image in the permutations is. -/
@[simp]
theorem isPreprimitive_range_toPermHom_iff :
    IsPreprimitive (toPermHom G α).range α ↔ IsPreprimitive G α :=
  (isPreprimitive_congr (toPermHom G α).rangeRestrict_surjective
    (f := rangeToPermHomMulActionHom G α) Function.bijective_id).symm

/-- A group action is `n`-pretransitive exactly when its image in the permutations is. -/
@[simp]
theorem isMultiplyPretransitive_range_toPermHom_iff {n : ℕ} :
    IsMultiplyPretransitive (toPermHom G α).range α n ↔ IsMultiplyPretransitive G α n :=
  (IsPretransitive.of_embedding_congr (toPermHom G α).rangeRestrict_surjective
    (f := rangeToPermHomMulActionHom G α) Function.bijective_id).symm

variable {G α}

/-- The image of a subgroup in the permutations is the image of its inherited action. -/
@[simp]
theorem map_toPermHom_eq_range (N : Subgroup G) :
    N.map (toPermHom G α) = (toPermHom N α).range := by
  ext σ
  exact ⟨fun ⟨g, hg, hσ⟩ ↦ ⟨⟨g, hg⟩, hσ⟩, fun ⟨g, hσ⟩ ↦ ⟨g, g.property, hσ⟩⟩

/-- A faithful group action is free exactly when its image in the permutations is. -/
@[simp]
theorem isCancelSMul_range_toPermHom_iff [FaithfulSMul G α] :
    IsCancelSMul (toPermHom G α).range α ↔ IsCancelSMul G α := by
  -- `toPermHom` is a bijection onto its image, by which the image acts as `G` does.
  let e := MonoidHom.ofInjective (f := toPermHom G α) toPerm_injective
  refine ⟨fun _ ↦ .of_smul_eq e e.injective rfl, fun _ ↦ .of_smul_eq e.symm e.symm.injective ?_⟩
  intro c x
  conv_rhs => rw [← e.apply_symm_apply c]
  rfl

end MulAction
