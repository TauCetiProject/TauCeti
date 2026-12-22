/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.NormalSubgroup.Socle
public import TauCeti.GroupTheory.Solvable.Radical
import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Almost simple groups

A group `G` is **almost simple** (`TauCeti.IsAlmostSimple G`) when it has a nonabelian simple normal
subgroup with trivial centralizer. Equivalently, `G` embeds in the automorphism group `MulAut S` of
a nonabelian simple group `S` with image containing the inner automorphisms of `S`
(`TauCeti.isAlmostSimple_iff`), so that `G` lies between `S` and `Aut(S)`.

A normal subgroup that is a simple group with trivial centralizer is the socle
(`Subgroup.socle_eq_of_centralizer_eq_bot`, in `TauCeti.GroupTheory.NormalSubgroup.Socle`). So the
simple normal subgroup of an almost simple group is its socle, and a group is almost simple exactly
when its socle is a nonabelian simple group with trivial centralizer
(`TauCeti.isAlmostSimple_iff_socle`). An almost simple group has trivial centre
(`TauCeti.IsAlmostSimple.center_eq_bot`), trivial solvable radical
(`TauCeti.IsAlmostSimple.solvableRadical_eq_bot`), and is nontrivial
(`TauCeti.IsAlmostSimple.nontrivial`), and a nonabelian simple group is almost simple
(`IsSimpleGroup.isAlmostSimple_of_not_isMulCommutative`).

The socle `T` of an almost simple group `G` controls its normal structure, with no finiteness
hypothesis: every nontrivial normal subgroup of `G` contains `T`
(`TauCeti.IsAlmostSimple.socle_le_of_normal`), so `T` is the only minimal normal subgroup of `G`
(`TauCeti.IsAlmostSimple.isMinimalNormal_iff`). Every subgroup of `G` containing `T` is almost
simple (`TauCeti.IsAlmostSimple.to_subgroup`), with socle `T`
(`TauCeti.IsAlmostSimple.socle_subgroup`). More generally, if a subgroup `T` of any group is a
nonabelian simple group with trivial centralizer, then every subgroup between `T` and its
normalizer is almost simple with socle `T` (`TauCeti.isAlmostSimple_of_le_normalizer`,
`TauCeti.socle_eq_subgroupOf_of_le_normalizer`). Conjugation embeds `G` in `MulAut T`
(`TauCeti.IsAlmostSimple.conjNormal_injective`), carrying `T` onto the inner automorphisms of `T`
(`MulAut.map_conjNormal_self_eq_range_conj`).

## Main definitions

* `TauCeti.IsAlmostSimple G`: `G` has a nonabelian simple normal subgroup with trivial centralizer.

## Main results

* `TauCeti.isAlmostSimple_iff`: `G` is almost simple exactly when it embeds in `MulAut S` for a
  nonabelian simple group `S`, with image containing the inner automorphisms of `S`.
* `TauCeti.isAlmostSimple_iff_socle`: `G` is almost simple exactly when its socle is a nonabelian
  simple group with trivial centralizer.
* `TauCeti.IsAlmostSimple.socle_le_of_normal`: every nontrivial normal subgroup of an almost
  simple group contains its socle.
* `TauCeti.IsAlmostSimple.isMinimalNormal_iff`: the socle is the only minimal normal subgroup.
* `TauCeti.IsAlmostSimple.solvableRadical_eq_bot`: an almost simple group has trivial solvable
  radical.
* `TauCeti.isAlmostSimple_of_le_normalizer`, `TauCeti.socle_eq_subgroupOf_of_le_normalizer`: a
  subgroup between a nonabelian simple subgroup with trivial centralizer and its normalizer is
  almost simple, with socle that simple subgroup.
* `TauCeti.IsAlmostSimple.to_subgroup`, `TauCeti.IsAlmostSimple.socle_subgroup`: a subgroup
  containing the socle is almost simple, with the same socle.
* `TauCeti.IsAlmostSimple.conjNormal_injective`: conjugation embeds an almost simple group in the
  automorphism group of its socle.
-/

public section

universe u

open Subgroup

namespace TauCeti

variable {G : Type u} [Group G]

variable (G) in
/-- A group is **almost simple** when it has a nonabelian simple normal subgroup with trivial
centralizer. -/
def IsAlmostSimple : Prop :=
  ∃ S : Subgroup G, S.Normal ∧ IsSimpleGroup S ∧ ¬IsMulCommutative S ∧
    centralizer (S : Set G) = ⊥

theorem isAlmostSimple_def : IsAlmostSimple G ↔ ∃ S : Subgroup G, S.Normal ∧ IsSimpleGroup S ∧
    ¬IsMulCommutative S ∧ centralizer (S : Set G) = ⊥ := by
  rw [IsAlmostSimple]

/-- A group is almost simple exactly when its socle is a nonabelian simple group with trivial
centralizer. -/
theorem isAlmostSimple_iff_socle : IsAlmostSimple G ↔ IsSimpleGroup (socle G) ∧
    ¬IsMulCommutative (socle G) ∧ centralizer (socle G : Set G) = ⊥ := by
  rw [isAlmostSimple_def]
  refine ⟨fun ⟨S, _, _, hS, hc⟩ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨socle G, inferInstance, h₁, h₂, h₃⟩⟩
  rw [socle_eq_of_centralizer_eq_bot hc]
  exact ⟨inferInstance, hS, hc⟩

/-- An almost simple group has trivial centre. -/
theorem IsAlmostSimple.center_eq_bot (h : IsAlmostSimple G) : center G = ⊥ := by
  obtain ⟨S, -, -, -, hS⟩ := isAlmostSimple_def.1 h
  exact eq_bot_iff.2 (hS ▸ center_le_centralizer _)

/-- An almost simple group is nontrivial. -/
theorem IsAlmostSimple.nontrivial (h : IsAlmostSimple G) : Nontrivial G := by
  obtain ⟨S, -, _, -, -⟩ := isAlmostSimple_def.1 h
  exact S.subtype_injective.nontrivial

/-- A nonabelian simple group is almost simple. -/
theorem _root_.IsSimpleGroup.isAlmostSimple_of_not_isMulCommutative [IsSimpleGroup G]
    (h : ¬IsMulCommutative G) : IsAlmostSimple G := by
  refine isAlmostSimple_def.2 ⟨⊤, inferInstance, topEquiv.isSimpleGroup_congr.2 inferInstance,
    fun hc ↦ h (topEquiv.isMulCommutative.1 hc), ?_⟩
  rw [coe_top, centralizer_univ]
  exact IsSimpleGroup.center_eq_bot_of_not_isMulCommutative h

/-- **Almost simple groups lie between a simple group and its automorphism group.** A group `G` is
almost simple exactly when it embeds in the automorphism group `MulAut S` of a nonabelian simple
group `S` with image containing the inner automorphisms of `S`. -/
theorem isAlmostSimple_iff :
    IsAlmostSimple G ↔ ∃ (S : Type u) (_ : Group S) (_ : IsSimpleGroup S)
      (_ : ¬IsMulCommutative S) (f : G →* MulAut S), Function.Injective f ∧
        (MulAut.conj : S →* MulAut S).range ≤ f.range := by
  rw [isAlmostSimple_def]
  constructor
  · rintro ⟨S, _, hsimple, hcomm, hcent⟩
    refine ⟨S, inferInstance, hsimple, hcomm, MulAut.conjNormal, ?_, ?_⟩
    · exact (MonoidHom.ker_eq_bot_iff _).1 ((MulAut.ker_conjNormal S).trans hcent)
    · exact (MulAut.map_conjNormal_self_eq_range_conj S).symm.le.trans (map_le_range _ _)
  · rintro ⟨S, _, _, hcomm, f, hf, hle⟩
    have hZ := IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hcomm
    -- The preimage `T` of the inner automorphisms is the required simple normal subgroup.
    set T := (MulAut.conj : S →* MulAut S).range.comap f with hT
    have hTn : T.Normal := by
      rw [hT]
      infer_instance
    have hmap : T.map f = (MulAut.conj : S →* MulAut S).range := by
      rw [hT]
      exact map_comap_eq_self hle
    let e : T ≃* S := (T.equivMapOfInjective f hf).trans
      ((MulEquiv.subgroupCongr hmap).trans
        (MonoidHom.ofInjective (MulAut.conj_injective_iff.2 hZ)).symm)
    refine ⟨T, hTn, e.isSimpleGroup_congr.2 inferInstance, fun h ↦ hcomm (e.isMulCommutative.1 h),
      eq_bot_iff.2 fun g hg ↦ mem_bot.2 (hf ?_)⟩
    -- `f g` commutes with every inner automorphism of `S`, so it is trivial.
    rw [map_one, ← mem_bot, ← MulAut.centralizer_range_conj_eq_bot hZ]
    refine mem_centralizer_iff.2 fun ψ hψ ↦ ?_
    obtain ⟨t, rfl⟩ := hle (SetLike.mem_coe.1 hψ)
    have ht : t ∈ T := by
      rw [hT]
      exact mem_comap.2 (SetLike.mem_coe.1 hψ)
    rw [← map_mul, ← map_mul, mem_centralizer_iff.1 hg t (SetLike.mem_coe.2 ht)]

/-- Let `T` be a subgroup of `G` that is a simple group with trivial centralizer in `G`. A subgroup
`H` of `G` lying between `T` and the normalizer of `T` has socle `T`. -/
theorem socle_eq_subgroupOf_of_le_normalizer {T H : Subgroup G} [IsSimpleGroup T]
    (hC : centralizer (T : Set G) = ⊥) (hTH : T ≤ H) (hHN : H ≤ normalizer (T : Set G)) :
    socle H = T.subgroupOf H :=
  have := (normal_subgroupOf_iff_le_normalizer hTH).2 hHN
  have := (subgroupOfEquivOfLe hTH).isSimpleGroup_congr.2 ‹IsSimpleGroup T›
  socle_eq_of_centralizer_eq_bot (centralizer_subgroupOf_eq_bot hTH hC)

/-- **Groups between a nonabelian simple group and its normalizer.** Let `T` be a subgroup of `G`
that is a nonabelian simple group with trivial centralizer in `G`. Every subgroup `H` of `G` lying
between `T` and the normalizer of `T` is almost simple; its socle is `T`, by
`TauCeti.socle_eq_subgroupOf_of_le_normalizer`. -/
theorem isAlmostSimple_of_le_normalizer {T H : Subgroup G} [IsSimpleGroup T]
    (hT : ¬IsMulCommutative T) (hC : centralizer (T : Set G) = ⊥) (hTH : T ≤ H)
    (hHN : H ≤ normalizer (T : Set G)) : IsAlmostSimple H :=
  isAlmostSimple_def.2 ⟨T.subgroupOf H, (normal_subgroupOf_iff_le_normalizer hTH).2 hHN,
    (subgroupOfEquivOfLe hTH).isSimpleGroup_congr.2 ‹IsSimpleGroup T›,
    fun hc ↦ hT ((subgroupOfEquivOfLe hTH).isMulCommutative.1 hc),
    centralizer_subgroupOf_eq_bot hTH hC⟩

namespace IsAlmostSimple

/-- The socle of an almost simple group is a simple group. -/
theorem isSimpleGroup_socle (h : IsAlmostSimple G) : IsSimpleGroup (socle G) :=
  (isAlmostSimple_iff_socle.1 h).1

/-- The socle of an almost simple group is not commutative. -/
theorem not_isMulCommutative_socle (h : IsAlmostSimple G) : ¬IsMulCommutative (socle G) :=
  (isAlmostSimple_iff_socle.1 h).2.1

/-- The socle of an almost simple group has trivial centralizer. -/
theorem centralizer_socle_eq_bot (h : IsAlmostSimple G) : centralizer (socle G : Set G) = ⊥ :=
  (isAlmostSimple_iff_socle.1 h).2.2

/-- The socle of an almost simple group is a minimal normal subgroup. -/
theorem isMinimalNormal_socle (h : IsAlmostSimple G) : (socle G).IsMinimalNormal :=
  have := h.isSimpleGroup_socle
  isMinimalNormal_of_isSimpleGroup _

/-- **Every nontrivial normal subgroup of an almost simple group contains its socle.** -/
theorem socle_le_of_normal (h : IsAlmostSimple G) {M : Subgroup G} (hM : M.Normal)
    (hM' : M ≠ ⊥) : socle G ≤ M :=
  h.isMinimalNormal_socle.le_of_centralizer_le (h.centralizer_socle_eq_bot ▸ bot_le) hM hM'

/-- **The socle of an almost simple group is its only minimal normal subgroup.** -/
theorem isMinimalNormal_iff (h : IsAlmostSimple G) {M : Subgroup G} :
    M.IsMinimalNormal ↔ M = socle G :=
  ⟨h.isMinimalNormal_socle.eq_of_centralizer_le (h.centralizer_socle_eq_bot ▸ bot_le),
    fun hM ↦ hM ▸ h.isMinimalNormal_socle⟩

/-- **An almost simple group has trivial solvable radical.** -/
theorem solvableRadical_eq_bot (h : IsAlmostSimple G) : solvableRadical G = ⊥ := by
  -- A nontrivial normal solvable subgroup would contain the socle, which is simple and not
  -- commutative, hence not solvable.
  refine le_bot_iff.1 (solvableRadical_le_iff.2 fun N hN _ ↦ le_bot_iff.2 ?_)
  by_contra hne
  have hle := h.socle_le_of_normal hN hne
  have : Group.IsSolvable (socle G) :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective hle)
  have := h.isSimpleGroup_socle
  exact h.not_isMulCommutative_socle (.of_comm (IsSimpleGroup.comm_iff_isSolvable.2 inferInstance))

/-- **Conjugation embeds an almost simple group in the automorphism group of its socle.** -/
theorem conjNormal_injective (h : IsAlmostSimple G) :
    Function.Injective (MulAut.conjNormal : G →* MulAut (socle G)) :=
  (MonoidHom.ker_eq_bot_iff _).1 ((MulAut.ker_conjNormal _).trans h.centralizer_socle_eq_bot)

/-- **A subgroup of an almost simple group `G` containing the socle of `G` has the same socle.** -/
theorem socle_subgroup (h : IsAlmostSimple G) {H : Subgroup G} (hH : socle G ≤ H) :
    socle H = (socle G).subgroupOf H :=
  have := h.isSimpleGroup_socle
  socle_eq_subgroupOf_of_le_normalizer h.centralizer_socle_eq_bot hH le_normalizer_of_normal

/-- **A subgroup of an almost simple group containing its socle is almost simple.** -/
theorem to_subgroup (h : IsAlmostSimple G) {H : Subgroup G} (hH : socle G ≤ H) :
    IsAlmostSimple H :=
  have := h.isSimpleGroup_socle
  isAlmostSimple_of_le_normalizer h.not_isMulCommutative_socle h.centralizer_socle_eq_bot hH
    le_normalizer_of_normal

end IsAlmostSimple

end TauCeti
