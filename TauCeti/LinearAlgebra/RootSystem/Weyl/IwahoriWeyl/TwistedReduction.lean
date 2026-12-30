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

The reductions are also compared with the Bruhat order. If `f ≤ g`, and `g` reduces to `h` without
change of length, then `f` reduces to an element `f' ≤ h`. It follows that the end of a reduction
path from `f` reduces to an element below `f`. This holds for the conjugation twisted by any
endomorphism `σ` which carries simple reflections to simple reflections.

## Main results

* `RootPairing.Base.exists_twistedReduces_linear_apply_sub_eq_component`: the reduction, in terms of
  the components.
* `RootPairing.Base.exists_twistedReduces_root'_eq`: the reduction, in terms of the values of the
  roots.
* `RootPairing.Base.isTwistedTerminal_extendedAffineWeylGroupComponentHom`: the images of a terminal
  element in the components are terminal.
* `RootPairing.Base.IwahoriWeylBruhatLE.exists_twistedReduces_of_twistedReduces`: if `g` reduces to
  `h` without change of length, every `f ≤ g` reduces to an element `f' ≤ h`.
* `RootPairing.Base.IwahoriWeylBruhatLE.exists_twistedReduces_of_length_lt`: if
  `ℓ(s g σ(s)⁻¹) < ℓ(g)` for a simple reflection `s`, every `f ≤ g` reduces to an element
  `f' ≤ s g`.
* `RootPairing.Base.exists_twistedReduces_iwahoriWeylBruhatLE_of_hasReductionPath`: the end of a
  reduction path from `f` reduces to an element below `f`.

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
  have h₀ : Q.root' i (h 0) = m := by simpa using h₁ 0
  have hv : h (h p - p) = h p - p + h 0 := by rw [AffineEquiv.apply_eq_linear_add, hp]
  have key := h₁ (h p - p)
  rw [hv, map_add, h₀] at key
  simpa [h₁, h₂] using add_right_cancel key

namespace Base

variable (b : P.Base) [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- A reduction of the image of `f` in the extended affine Weyl group of a component `C` lifts to a
reduction of `f` that does not change the images in the other components. -/
theorem exists_twistedReduces_of_component {C : P.rationalRootSystem.Component}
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
    refine ⟨_, hfg.conj ⟨C, k⟩ ?_, by simp, fun D hDC ↦ ?_⟩
    · rw [iwahoriWeylLength_eq_sum, iwahoriWeylLength_eq_sum]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      rcases eq_or_ne D C with rfl | hDC
      · simpa using hk
      · simp [hDC]
    · simp [hDC, hD D hDC]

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

/-- The images of a terminal element in the extended affine Weyl groups of the components are
terminal. -/
theorem isTwistedTerminal_extendedAffineWeylGroupComponentHom {b : P.Base}
    {f : P.extendedAffineWeylGroup}
    (hf : (MonoidHom.id _).IsTwistedTerminal b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) f)
    (C : P.rationalRootSystem.Component) :
    (MonoidHom.id _).IsTwistedTerminal (b.rationalBase.componentBase C).extendedAffineLength
      (b.rationalBase.componentBase C).extendedAffineSimple
      (P.extendedAffineWeylGroupComponentHom C f) := by
  refine MonoidHom.isTwistedTerminal_iff.mpr fun g' h ↦ ?_
  obtain ⟨g, hfg, rfl, hD⟩ := b.exists_twistedReduces_of_component h
  have hsum : ∑ D ∈ Finset.univ.erase C, (b.rationalBase.componentBase D).extendedAffineLength
        (P.extendedAffineWeylGroupComponentHom D g) =
      ∑ D ∈ Finset.univ.erase C, (b.rationalBase.componentBase D).extendedAffineLength
        (P.extendedAffineWeylGroupComponentHom D f) :=
    Finset.sum_congr rfl fun D hDC ↦ by rw [hD D (Finset.ne_of_mem_erase hDC)]
  have hle := MonoidHom.isTwistedTerminal_iff.mp hf g hfg
  rw [iwahoriWeylLength_eq_sum, iwahoriWeylLength_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ C),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ C), hsum] at hle
  exact Nat.add_le_add_iff_right.mp hle

/-! ### Reductions and the Bruhat order -/

section Bruhat

/- The twist `σ` carries simple reflections to simple reflections. Examples are the identity, the
conjugation by a based automorphism, and its composition with the conjugation by an element of
length zero (`RootPairing.Base.exists_diagramAut_eq_conj`). -/
variable {b} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  (hσ : ∀ s, ∃ t, σ (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s)) =
    Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple t))
  {f g h : P.extendedAffineWeylGroup}
include hσ

namespace IwahoriWeylBruhatLE

/-- Let `s` be a simple reflection with `ℓ(s g σ(s)⁻¹) < ℓ(g)`. Every `f ≤ g` reduces to an element
`f' ≤ s g`. Here `σ` is a twist which carries simple reflections to simple reflections. -/
theorem exists_twistedReduces_of_length_lt (hfg : b.IwahoriWeylBruhatLE f g)
    {s : b.AffineDynkinNode}
    (hs : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g *
        (σ (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)))⁻¹) < b.iwahoriWeylLength g) :
    ∃ f', σ.TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f f' ∧
      b.IwahoriWeylBruhatLE f' (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g) := by
  obtain ⟨t, ht⟩ := hσ s
  rw [ht, inv_inclusion_simple] at hs
  rcases hfg.iwahoriWeylBruhatLE_or_mul_mul_of_length_lt hs with h | ⟨hf, h⟩
  · exact ⟨f, .refl f, h⟩
  · rw [← ht] at hf h
    exact ⟨_, (MonoidHom.TwistedReduces.refl f).conj_of_mul_self_eq_one
      (b.inclusion_simple_mul_self s) hf, h⟩

/-- **Reductions that preserve the length are compatible with the Bruhat order**: if `g` reduces to
an element `h` of the same length, then every `f ≤ g` reduces to an element `f' ≤ h`. The reductions
are for a twist `σ` which carries simple reflections to simple reflections. -/
theorem exists_twistedReduces_of_twistedReduces (hfg : b.IwahoriWeylBruhatLE f g)
    (hgh : σ.TwistedReduces b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) g h)
    (hle : b.iwahoriWeylLength g ≤ b.iwahoriWeylLength h) :
    ∃ f', σ.TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) f f' ∧
      b.IwahoriWeylBruhatLE f' h := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at hgh
  induction hgh with
  | refl => exact ⟨f, .refl f, hfg⟩
  | @tail k h hgk hstep ih =>
    have hkg := (MonoidHom.twistedReduces_iff_reflTransGen.mpr hgk).length_le
    obtain ⟨s, rfl, hs⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    obtain ⟨f', hff', hf'⟩ := ih (hle.trans hs)
    obtain ⟨t, ht⟩ := hσ s
    have hlen := hs.antisymm (hkg.trans hle)
    rw [ht, inv_inclusion_simple] at hlen ⊢
    rcases hf'.iwahoriWeylBruhatLE_or_mul_mul_of_length_eq hlen with h | ⟨hf, h⟩
    · exact ⟨f', hff', h⟩
    · refine ⟨_, hff'.conj_of_mul_self_eq_one (b.inclusion_simple_mul_self s) ?_, ?_⟩ <;>
        rwa [ht]

end IwahoriWeylBruhatLE

/-- **The end of a reduction path from `f` reduces to an element below `f`** in the Bruhat order,
for a twist `σ` which carries simple reflections to simple reflections. -/
theorem exists_twistedReduces_iwahoriWeylBruhatLE_of_hasReductionPath {n : ℕ}
    (h : σ.HasReductionPath b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) n f g) :
    ∃ g', σ.TwistedReduces b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) g g' ∧
      b.IwahoriWeylBruhatLE g' f := by
  induction h with
  | refl f => exact ⟨f, .refl f, b.iwahoriWeylBruhatLE_refl f⟩
  | @conj _ f _ s hs _ ih =>
    obtain ⟨g', hg, hle⟩ := ih
    -- Conjugating by `s` once more leads back to `f`.
    have hf := σ.mul_mul_mul_inv_mul_inv_of_mul_self_eq_one (b.inclusion_simple_mul_self s) f
    have hred := (MonoidHom.TwistedReduces.refl (τ := σ) (ℓ := b.iwahoriWeylLength)
      (s := fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) _).conj s ((congrArg _ hf).trans hs.symm).le
    rw [hf] at hred
    obtain ⟨g'', hg', hle'⟩ := hle.exists_twistedReduces_of_twistedReduces hσ hred hs.le
    exact ⟨g'', hg.trans hg', hle'⟩
  | mul s hs _ _ ih =>
    exact ih.imp fun _ ⟨hg, hle⟩ ↦
      ⟨hg, hle.trans (b.inclusion_simple_mul_iwahoriWeylBruhatLE (Nat.lt_of_succ_le hs.le))⟩
  | conj_of_lt s hs hs' _ ih =>
    refine ih.imp fun _ ⟨hg, hle⟩ ↦ ⟨hg, (hle.trans ?_).trans
      (b.inclusion_simple_mul_iwahoriWeylBruhatLE (Nat.lt_of_succ_le hs.le))⟩
    obtain ⟨t, ht⟩ := hσ s
    rw [ht, inv_inclusion_simple] at hs' ⊢
    exact b.mul_inclusion_simple_iwahoriWeylBruhatLE (Nat.lt_of_succ_le hs'.le)

end Bruhat

end Base

end RootPairing
