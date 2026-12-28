/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.GroupTheory.TitsSystem.FixedPoints.Basic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Geometry.Group.WordMetric.Basic

/-!
# Isomorphisms of groups with Tits systems

Let `(B, N)` and `(B', N')` be Tits systems in groups `G` and `H`, and let `F : G ≃* H` carry `B`
onto `B'` and `N` onto `N'`. Then `F` induces an isomorphism of Weyl groups. This isomorphism
carries simple reflections to simple reflections: the simple reflections of a Tits system are
determined by `B` and `N`, as the elements `w ≠ 1` for which `B ∪ B w B` is a subgroup. So it
preserves the length as well.

The main example is a group with a Tits system and an automorphism preserving `B` and `N`, such
as a Frobenius automorphism. The induced automorphism of the Weyl group is then a diagram
automorphism.

## Main declarations

* `TauCeti.TitsSystem.weylEquiv`: the isomorphism of Weyl groups induced by `F`.
* `TauCeti.TitsSystem.apply_mem_bruhatCell_weylEquiv_iff`: `F` carries the cell of `w` onto the cell
  of its image.
* `TauCeti.TitsSystem.weylEquiv_mem_simple_iff`: the induced isomorphism preserves and reflects
  simple reflections.
* `TauCeti.TitsSystem.exists_weylEquiv_coxeterSystem_simple_eq`: the same statement for the simple
  reflections of the Coxeter systems of the Weyl groups.
* `TauCeti.TitsSystem.wordLength_weylEquiv`: the induced isomorphism preserves the length.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2, no. 5, Theorem 3 and
  its corollary.
-/

public section

namespace TauCeti.TitsSystem

variable {G H : Type*} [Group G] [Group H] (T : TitsSystem G) (T' : TitsSystem H) (F : G ≃* H)
  (hB : T.subgroupB.map (F : G →* H) = T'.subgroupB)
  (hN : T.subgroupN.map (F : G →* H) = T'.subgroupN)

/-- The isomorphism of Weyl groups `N / (B ∩ N) ≃* N' / (B' ∩ N')` induced by an isomorphism of
the ambient groups that carries `B` onto `B'` and `N` onto `N'`. -/
def weylEquiv : T.WeylGroup ≃* T'.WeylGroup :=
  QuotientGroup.congr T.intersection T'.intersection (Subgroup.congrOfMapEq F hN) <| by
    ext n
    obtain ⟨n, rfl⟩ := (Subgroup.congrOfMapEq F hN).surjective n
    rw [mem_intersection, ← hB]
    simp [mem_intersection]

/-- The induced isomorphism sends the class of `n ∈ N` to the class of its image. -/
@[simp]
theorem weylEquiv_mk (n : T.subgroupN) :
    T.weylEquiv T' F hB hN (QuotientGroup.mk n) =
      QuotientGroup.mk (⟨F n, hN ▸ Subgroup.mem_map_of_mem _ n.property⟩ : T'.subgroupN) :=
  congrArg QuotientGroup.mk (Subtype.ext (Subgroup.coe_congrOfMapEq_apply F hN n))

/-- As a homomorphism, the isomorphism of Weyl groups induced by an isomorphism `F` is the
homomorphism `TauCeti.TitsSystem.weylMap` induced by `F`. -/
theorem weylMap_eq_weylEquiv :
    T.weylMap T' (F : G →* H) (fun _ hb ↦ hB ▸ Subgroup.mem_map_of_mem _ hb)
      (fun _ hn ↦ hN ▸ Subgroup.mem_map_of_mem _ hn) = (T.weylEquiv T' F hB hN : _ →* _) := by
  ext n
  simp

/-- An isomorphism carrying `B` onto `B'` and `N` onto `N'` carries the Bruhat cell of `w` onto
the cell of the image of `w`. -/
@[simp]
theorem apply_mem_bruhatCell_weylEquiv_iff {g : G} {w : T.WeylGroup} :
    F g ∈ T'.bruhatCell (T.weylEquiv T' F hB hN w) ↔ g ∈ T.bruhatCell w := by
  obtain ⟨v, hv, -⟩ := T.existsUnique_mem_bruhatCell g
  have hF := T.map_mem_bruhatCell_iff T' (F : G →* H)
    (fun _ hb ↦ hB ▸ Subgroup.mem_map_of_mem _ hb) (fun _ hn ↦ hN ▸ Subgroup.mem_map_of_mem _ hn)
    (v := T.weylEquiv T' F hB hN w) hv
  rw [weylMap_eq_weylEquiv T T' F hB hN] at hF
  refine hF.trans ((T.weylEquiv T' F hB hN).injective.eq_iff.trans ⟨fun h ↦ h ▸ hv, fun h ↦ ?_⟩)
  exact T.eq_of_mem_bruhatCell_of_mem hv h

/-- The inverse of the induced isomorphism of Weyl groups is induced by the inverse. -/
@[simp]
theorem weylEquiv_symm :
    (T.weylEquiv T' F hB hN).symm = T'.weylEquiv T F.symm
      ((Subgroup.map_symm_eq_iff_map_eq _).mpr hB)
      ((Subgroup.map_symm_eq_iff_map_eq _).mpr hN) := by
  refine MulEquiv.ext fun w ↦ (MulEquiv.symm_apply_eq _).mpr ?_
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  simp

private theorem weylEquiv_mem_simple {s : T.WeylGroup} (hs : s ∈ T.simple) :
    T.weylEquiv T' F hB hN s ∈ T'.simple := by
  -- The image `P` of the minimal parabolic `B ∪ B s B` contains no cell besides `B'` and the cell
  -- of the image of `s`. It is a standard parabolic other than `B'`, so it contains a simple cell.
  set P : Subgroup H := (T.standardParabolic {⟨s, hs⟩}).map (F : G →* H)
  have hP : T'.subgroupB ≤ P := hB ▸ Subgroup.map_mono (T.subgroupB_le_standardParabolic _)
  have hcell {v : T'.WeylGroup} (hv : T'.bruhatCell v ⊆ P) (hv1 : v ≠ 1) :
      T.weylEquiv T' F hB hN s = v := by
    obtain ⟨n, -, hn⟩ := T'.exists_mem_bruhatCell v
    obtain ⟨x, hx, hxn⟩ := hv hn
    obtain ⟨w, hw, hxw⟩ := T.mem_standardParabolic_iff.mp hx
    have hFw : T.weylEquiv T' F hB hN w = v :=
      T'.eq_of_mem_bruhatCell_of_mem
        ((T.apply_mem_bruhatCell_weylEquiv_iff T' F hB hN).mpr hxw) (hxn ▸ hn)
    rw [Set.image_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff_of_sq_eq_one
      (by rw [sq, T.simple_mul_simple_self hs])] at hw
    rcases hw with rfl | rfl
    · exact absurd (hFw.symm.trans (map_one _)) hv1
    · exact hFw
  obtain ⟨t, ht⟩ : ∃ t : T'.simple, T'.bruhatCell (t : T'.WeylGroup) ⊆ P := by
    by_contra! h
    have hPB : P = T'.subgroupB := by
      rw [← T'.standardParabolic_eq_of_subgroupB_le hP]
      exact (congrArg _ (Set.eq_empty_of_forall_notMem h)).trans T'.standardParabolic_empty
    have hs' : T.standardParabolic {⟨s, hs⟩} = T.standardParabolic ∅ :=
      (Subgroup.map_injective F.injective (hPB.trans hB.symm)).trans T.standardParabolic_empty.symm
    exact (T.standardParabolic_le_standardParabolic_iff _ _).mp hs'.le rfl
  exact hcell ht (T'.simple_ne_one t.property) ▸ t.property

/-- **The simple reflections are determined by `B` and `N`.** The isomorphism of Weyl groups
induced by an isomorphism carrying `B` onto `B'` and `N` onto `N'` preserves and reflects simple
reflections. -/
@[simp]
theorem weylEquiv_mem_simple_iff {s : T.WeylGroup} :
    T.weylEquiv T' F hB hN s ∈ T'.simple ↔ s ∈ T.simple := by
  refine ⟨fun h ↦ ?_, T.weylEquiv_mem_simple T' F hB hN⟩
  have := T'.weylEquiv_mem_simple T F.symm ((Subgroup.map_symm_eq_iff_map_eq _).mpr hB)
    ((Subgroup.map_symm_eq_iff_map_eq _).mpr hN) h
  rwa [← weylEquiv_symm, MulEquiv.symm_apply_apply] at this

/-- The isomorphism of Weyl groups induced by an isomorphism carrying `B` onto `B'` and `N` onto
`N'` sends the simple reflections of the Coxeter system of `(B, N)` to those of the Coxeter system
of `(B', N')`. -/
theorem exists_weylEquiv_coxeterSystem_simple_eq (s : T.simple) :
    ∃ t, T.weylEquiv T' F hB hN (T.coxeterSystem.simple s) = T'.coxeterSystem.simple t :=
  ⟨⟨_, (T.weylEquiv_mem_simple_iff T' F hB hN).mpr s.property⟩, by simp⟩

/-- The isomorphism of Weyl groups induced by an isomorphism carrying `B` onto `B'` and `N` onto
`N'` preserves the length. -/
@[simp]
theorem wordLength_weylEquiv (w : T.WeylGroup) :
    T'.simpleGenerators.wordLength (T.weylEquiv T' F hB hN w) =
      T.simpleGenerators.wordLength w := by
  rw [← T.simpleGenerators.wordLength_map_mulEquiv (T.weylEquiv T' F hB hN) w]
  refine T'.simpleGenerators.wordLength_eq_of_range_eq _ (Set.ext fun v ↦ ?_) _
  obtain ⟨v, rfl⟩ := (T.weylEquiv T' F hB hN).surjective v
  simp

end TauCeti.TitsSystem
