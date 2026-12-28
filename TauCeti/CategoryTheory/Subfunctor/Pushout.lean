/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.CategoryTheory.Subfunctor.Pullback
import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Pushout squares of subfunctors

## Main results

* `CategoryTheory.Subfunctor.isPushout_preimage`: for `u : V' ⟶ Y` injective off `u⁻¹ U`, the
  square of `u⁻¹ U ⟶ V'`, `U ⟶ range u ⊔ U` and the maps induced by `u` is a pushout.
* `CategoryTheory.Subfunctor.isPushout_of_preimage_eq`: the same square for subfunctors equal to
  `u⁻¹ U` and `range u ⊔ U`.
* `CategoryTheory.Subfunctor.exists_extension_of_le_sup_range`: under the same injectivity
  hypothesis, a map on `U` compatible with a map on the source of `u` extends to any subfunctor `W`
  with `U ≤ W ≤ U ⊔ range u`.

## References

The pushout-square approach follows a first Tau Ceti formalization by weiwensangsang (https://github.com/TauCetiProject/TauCeti/pull/53079).
-/

public section

universe w v u

open CategoryTheory

/-- Let `u : V' ⟶ Y` be injective off `u⁻¹ U` for a subfunctor `U` of `Y` (e.g. a monomorphism).
The square with top the inclusion `u⁻¹ U ⟶ V'`, left the restriction `u⁻¹ U ⟶ U` of `u`, right the
factorization `lift u _ : V' ⟶ range u ⊔ U` of `u` and bottom the inclusion `U ⟶ range u ⊔ U` is a
pushout. -/
theorem CategoryTheory.Subfunctor.isPushout_preimage {C : Type u} [Category.{v} C]
    {Y V' : Functor C (Type w)} (U : Subfunctor Y) (u : V' ⟶ Y)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    IsPushout (U.preimage u).ι (U.fromPreimage u) (lift u (le_sup_left : range u ≤ range u ⊔ U))
      (homOfLe (le_sup_right : U ≤ range u ⊔ U)) :=
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have hsurj : Set.range ((homOfLe (le_sup_right : U ≤ range u ⊔ U)).app c) ⊔
        Set.range ((lift u (le_sup_left : range u ≤ range u ⊔ U)).app c) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      rw [max_obj, range_obj] at hx
      obtain ⟨y, rfl⟩ | hx := hx
      exacts [Or.inr ⟨y, rfl⟩, Or.inl ⟨⟨x, hx⟩, rfl⟩]
    exact (Limits.Types.isPushout_of_isPullback_of_mono ((U.isPullback_fromPreimage u).app c).flip
      (NatTrans.congr_app (homOfLe_ι _) c) (NatTrans.congr_app (lift_ι _ _) c) hsurj
      fun x y hx hy ↦ hu c (fun h ↦ hx ⟨⟨x, h⟩, rfl⟩) fun h ↦ hy ⟨⟨y, h⟩, rfl⟩).flip

/-- The pushout square of `CategoryTheory.Subfunctor.isPushout_preimage`, for subfunctors `Q` and
`W` equal to the preimage `u⁻¹ U` and to the union `range u ⊔ U`. -/
lemma CategoryTheory.Subfunctor.isPushout_of_preimage_eq {C : Type u} [Category.{v} C]
    {Y V' : Functor C (Type w)} {U W : Subfunctor Y} {Q : Subfunctor V'} (u : V' ⟶ Y)
    (hu : ∀ c, Set.InjOn (u.app c) (Q.obj c)ᶜ) (hQ : U.preimage u = Q) (hW : range u ⊔ U = W) :
    IsPushout Q.ι
      (lift (Q.ι ≫ u) (by rw [range_comp, range_ι, image_le_iff, hQ]) : _ ⟶ U.toFunctor)
      (lift u (le_sup_left.trans hW.le)) (homOfLe (le_sup_right.trans hW.le)) := by
  subst hQ hW
  exact isPushout_preimage U u hu

/-- A map on a subfunctor `U` extends to any subfunctor between `U` and `U ⊔ range u` if
it agrees with a map on the source of `u` along the preimage of `U`, and `u` is pointwise
injective outside that preimage. -/
lemma CategoryTheory.Subfunctor.exists_extension_of_le_sup_range {J : Type u} [Category.{v} J]
    {Y V Z : Functor J (Type w)} (U : Subfunctor Y) {W : Subfunctor Y} (u : V ⟶ Y)
    (hu : ∀ d, Set.InjOn (u.app d) ((U.preimage u).obj d)ᶜ)
    (hUW : U ≤ W) (hW : W ≤ U ⊔ range u) (g : U.toFunctor ⟶ Z) (ψ : V ⟶ Z)
    (hψ : ∀ (d : J) (x : V.obj d) (hx : u.app d x ∈ U.obj d),
      ψ.app d x = g.app d ⟨_, hx⟩) :
    ∃ g' : W.toFunctor ⟶ Z, homOfLe hUW ≫ g' = g := by
  have sq := isPushout_preimage U u hu
  refine ⟨homOfLe (hW.trans (sup_comm _ _).le) ≫ sq.desc ψ g ?_, ?_⟩
  · ext d : 2
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
    have hu' : (U.fromPreimage u).app d ⟨x, hx⟩ = ⟨u.app d x, hx⟩ :=
      Subtype.ext (by simp [fromPreimage])
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hu', ← hψ d x hx]
    simp
  · rw [← Category.assoc, homOfLe_comp_homOfLe]
    exact sq.inr_desc _ _ _
