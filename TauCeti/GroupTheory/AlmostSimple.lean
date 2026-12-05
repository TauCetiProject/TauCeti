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
import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.DerivedCentralQuotient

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
(`TauCeti.IsAlmostSimple.center_eq_bot`) and is nontrivial
(`TauCeti.IsAlmostSimple.nontrivial`), and a nonabelian simple group is almost simple
(`IsSimpleGroup.isAlmostSimple_of_not_isMulCommutative`).

## Main definitions

* `TauCeti.IsAlmostSimple G`: `G` has a nonabelian simple normal subgroup with trivial centralizer.

## Main results

* `TauCeti.isAlmostSimple_iff`: `G` is almost simple exactly when it embeds in `MulAut S` for a
  nonabelian simple group `S`, with image containing the inner automorphisms of `S`.
* `TauCeti.isAlmostSimple_iff_socle`: `G` is almost simple exactly when its socle is a nonabelian
  simple group with trivial centralizer.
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
    · -- An element acting trivially on `S` by conjugation centralizes `S`.
      refine (injective_iff_map_eq_one _).2 fun g hg ↦ mem_bot.1 (hcent ▸ ?_)
      refine mem_centralizer_iff.2 fun s hs ↦ (mul_inv_eq_iff_eq_mul.1 ?_).symm
      simpa [MulAut.conjNormal_apply] using
        congr_arg (fun φ : MulAut S ↦ (φ ⟨s, SetLike.mem_coe.1 hs⟩ : G)) hg
    · rintro _ ⟨s, rfl⟩
      exact ⟨s, MulAut.conjNormal_val⟩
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

end TauCeti
