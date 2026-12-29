/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.TwistedReduction

/-!
# Reduction of Iwahori–Weyl group elements to minimal displacement

Let `P` be a reduced root datum with cocharacter lattice `N`, and let `b` be a base. Every element
of the Iwahori–Weyl group `N ⋊ W` acts by affine automorphisms on the rational coroot space of each
irreducible component of `P`. This file proves that every element `f` reduces, by conjugations with
simple reflections that do not increase the length, to an element `g` with the following property:
in every component there is a point `p` of the closed fundamental alcove whose displacement
`g p - p` is fixed by the linear part of `g`. Such a point has minimal displacement in its
component.

For an irreducible root system this is
`RootPairing.Base.exists_twistedReduces_linear_apply_sub_eq`. A simple reflection of one component
acts trivially on the others, and the length is the sum of the lengths over the components. So the
components can be treated one after the other.

The points of the components add up to a point `x` of the rational coroot space of `P`. The property
of `g` can be expressed by the values of the roots at `x`, without reference to the components.

## Main results

* `RootPairing.Base.exists_twistedReduces_linear_apply_sub_eq_component`: the reduction, in terms of
  the components.
* `RootPairing.Base.exists_twistedReduces_root'_eq`: the reduction, in terms of the values of the
  roots.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, §2.
-/

public section

open Module Set

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced]

/-- If the linear part of `h` fixes the displacement `h p - p`, and `h` carries the root functional
`αᵢ` to `αⱼ + m` and `αⱼ` to `αₖ + m'`, then `αᵢ` and `αⱼ` agree on the displacement. -/
private theorem root'_add_sub_eq_of_linear_apply_sub_eq {κ R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {Q : RootPairing κ R V W}
    {h : W ≃ᵃ[R] W} {p : W} (hp : h.linear (h p - p) = h p - p) {i j k : κ} {m m' : R}
    (h₁ : ∀ y, Q.root' i (h y) = Q.root' j y + m) (h₂ : ∀ y, Q.root' j (h y) = Q.root' k y + m') :
    Q.root' j p + m - Q.root' i p = Q.root' k p + m' - Q.root' j p := by
  have hv := h₁ (h p - p)
  have h0 := h₁ 0
  rw [AffineEquiv.apply_eq_linear_add, hp, map_add, h0, map_sub, map_sub, h₁, h₂, map_zero,
    zero_add] at hv
  exact add_right_cancel hv

namespace Base

variable (b : P.Base) [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- A reduction of the image of `f` in the extended affine Weyl group of a component `C` lifts to a
reduction of `f` that does not change the images in the other components. -/
private theorem exists_twistedReduces_of_component {C : P.rationalRootSystem.Component}
    {f : P.extendedAffineWeylGroup}
    {g' : (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup}
    (h : (MonoidHom.id _).TwistedReduces (b.rationalBase.componentBase C).extendedAffineLength
      (b.rationalBase.componentBase C).extendedAffineSimple
      (P.extendedAffineWeylGroupComponentHom C f) g') :
    ∃ g, (MonoidHom.id _).TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f g ∧
      P.extendedAffineWeylGroupComponentHom C g = g' ∧
      ∀ D ≠ C, P.extendedAffineWeylGroupComponentHom D g =
        P.extendedAffineWeylGroupComponentHom D f := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨f, .refl f, rfl, fun _ _ ↦ rfl⟩
  | tail _ hstep ih =>
    obtain ⟨g, hfg, rfl, hD⟩ := ih
    obtain ⟨k, rfl, hk⟩ := MonoidHom.twistedReductionStep_iff.1 hstep
    have hne {D} (hDC : D ≠ C) : P.extendedAffineWeylGroupComponentHom D
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple ⟨C, k⟩)) = 1 :=
      b.extendedAffineWeylGroupComponentHom_inclusion_simple_of_ne (s := ⟨C, k⟩) hDC
    refine ⟨_, hfg.conj ⟨C, k⟩ ?_, by simp, fun D hDC ↦ ?_⟩
    · rw [iwahoriWeylLength_eq_sum, iwahoriWeylLength_eq_sum]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      rcases eq_or_ne D C with rfl | hDC
      · simpa using hk
      · simp [hne hDC]
    · simp [hne hDC, hD D hDC]

/-- **Reduction to minimal displacement.** Every element `f` of the Iwahori–Weyl group of a reduced
root datum reduces, by conjugations with simple reflections that do not increase the length, to an
element `g` with the following property: in every irreducible component there is a point `p` of the
closed fundamental alcove whose displacement `g p - p` is fixed by the linear part of `g`. -/
theorem exists_twistedReduces_linear_apply_sub_eq_component (f : P.extendedAffineWeylGroup) :
    ∃ g, (MonoidHom.id _).TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f g ∧
      ∀ C, ∃ p ∈ closedFundamentalAlcove (P.rationalRootSystem.componentPairing C)
          (b.rationalBase.componentBase C),
        (P.extendedAffineWeylGroupComponentHom C g).val.linear
            ((P.extendedAffineWeylGroupComponentHom C g).val p - p) =
          (P.extendedAffineWeylGroupComponentHom C g).val p - p := by
  -- Reduce the images in the components one after the other.
  suffices h : ∀ S : Finset P.rationalRootSystem.Component, ∃ g,
      (MonoidHom.id _).TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f g ∧
      ∀ C ∈ S, ∃ p ∈ closedFundamentalAlcove (P.rationalRootSystem.componentPairing C)
          (b.rationalBase.componentBase C),
        (P.extendedAffineWeylGroupComponentHom C g).val.linear
            ((P.extendedAffineWeylGroupComponentHom C g).val p - p) =
          (P.extendedAffineWeylGroupComponentHom C g).val p - p by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨f, .refl f, by simp⟩
  | insert C S hC ih =>
    obtain ⟨g, hfg, hg⟩ := ih
    obtain ⟨g', hgg', hp⟩ :=
      (b.rationalBase.componentBase C).exists_twistedReduces_linear_apply_sub_eq (one_mem _)
        (P.extendedAffineWeylGroupComponentHom C g)
    have hone : ((P.rationalRootSystem.componentPairing C).conjExtendedAffineWeylGroup
        1).toMonoidHom = MonoidHom.id _ := MonoidHom.ext fun _ ↦ by simp
    rw [hone] at hgg'
    obtain ⟨h, hgh, rfl, hD⟩ := b.exists_twistedReduces_of_component hgg'
    refine ⟨h, hfg.trans hgh, Finset.forall_mem_insert _ _ _ |>.2 ⟨by simpa using hp, ?_⟩⟩
    intro D hDS
    rw [hD D (ne_of_mem_of_not_mem hDS hC)]
    exact hg D hDS

/-- **Reduction to minimal displacement, in terms of roots.** Every element `f` of the Iwahori–Weyl
group of a reduced root datum reduces, by conjugations with simple reflections that do not increase
the length, to an element `g` with the following property. There is a point `x` of the rational
coroot space at which the simple roots are nonnegative and all roots are at most `1`, and if `g`
carries the root functional `αᵢ` to `αⱼ + m` and `αⱼ` to `αₖ + m'`, then `αᵢ` and `αⱼ` take the same
value on the displacement of `x`: `αⱼ(x) + m - αᵢ(x) = αₖ(x) + m' - αⱼ(x)`. -/
theorem exists_twistedReduces_root'_eq (f : P.extendedAffineWeylGroup) :
    ∃ g, (MonoidHom.id _).TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f g ∧
      ∃ x : P.RationalCorootSpace,
        (∀ j ∈ b.support, 0 ≤ P.rationalRootSystem.root' j x) ∧
        (∀ j, P.rationalRootSystem.root' j x ≤ 1) ∧
        ∀ (i j k : ι) (m m' : ℤ), (∀ z, P.root' i (g.val z) = P.root' j z + m) →
          (∀ z, P.root' j (g.val z) = P.root' k z + m') →
          P.rationalRootSystem.root' j x + m - P.rationalRootSystem.root' i x =
            P.rationalRootSystem.root' k x + m' - P.rationalRootSystem.root' j x := by
  obtain ⟨g, hfg, hg⟩ := b.exists_twistedReduces_linear_apply_sub_eq_component f
  choose p hp hpg using hg
  let x : P.RationalCorootSpace := ∑ C, (p C : P.RationalCorootSpace)
  have hproj C : P.rationalRootSystem.corootComponentProj C x = p C := by
    rw [map_sum, Finset.sum_eq_single C]
    · exact P.rationalRootSystem.corootComponentProj_apply_of_mem C (p C).property
    · exact fun D _ hD ↦ P.rationalRootSystem.corootComponentProj_apply_of_ne hD (p D).property
    · simp
  have hx {C} (j : C.supp) : P.rationalRootSystem.root' j x =
      (P.rationalRootSystem.componentPairing C).root' j (p C) := by
    rw [← hproj, root'_corootComponentProj]
  refine ⟨g, hfg, x, fun j hj ↦ ?_, fun j ↦ ?_, fun i j k m m' hij hjk ↦ ?_⟩
  · rw [hx ⟨j, rfl⟩]
    exact ((mem_closedFundamentalAlcove _ _).1 (hp _)).1 _ <|
      (b.rationalBase.mem_support_componentBase _).2 (b.support_rationalBase ▸ hj)
  · rw [hx ⟨j, rfl⟩]
    exact (le_abs_self _).trans (abs_root'_le_one_of_mem_closedFundamentalAlcove (hp _) _)
  · obtain ⟨hj, h₁⟩ := exists_root'_extendedAffineWeylGroupComponentHom_apply_eq
      (C := P.rationalRootSystem.componentOf i) (j := ⟨i, rfl⟩) hij
    obtain ⟨hk, h₂⟩ := exists_root'_extendedAffineWeylGroupComponentHom_apply_eq
      (j := ⟨j, hj⟩) hjk
    rw [hx ⟨i, rfl⟩, hx ⟨j, hj⟩, hx ⟨k, hk⟩]
    exact root'_add_sub_eq_of_linear_apply_sub_eq (hpg _) h₁ h₂

end Base

end RootPairing
