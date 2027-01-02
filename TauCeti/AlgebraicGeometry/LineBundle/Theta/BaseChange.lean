/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Scalars
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Pullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections

/-!
# Base change of theta groups

Let `G` be a group scheme over `S` with a sheaf of modules `M`, and let `G'` be the base change of
`G` along `f : S' ⟶ S`, with the pullback `M'` of `M`. This file constructs the homomorphism
`G(M) → G(M')` between the theta groups of `M` and `M'` which sends `(x, ψ)` to the base changes of
`x` and `ψ` (`thetaGroupPullback`).

An element of the theta group of `M` is an automorphism of the pair `(G, M)`, as an object of the
Grothendieck construction of `X ↦ X.Modules`, which lies over the translation by an `S`-point of
`G` (`thetaGroupHom`). The base change of `G` and `M` is given by a morphism
`q : (G', M') ⟶ (G, M)` of this category whose underlying morphism of schemes is the projection of a
fibre product compatible with the multiplications, and whose module part `M' ⟶ q^* M` is an
isomorphism. Such a `q` is strongly cartesian, so an automorphism `a` of `(G, M)` over the
translation by `x` has a unique lift `a'` with `a' ≫ q = q ≫ a` over the translation by the base
change of `x`. This characterizes the base change (`eq_thetaGroupPullback_iff`), and it gives the
compatibilities with products, and with composites and identities of base changes, without any
computation with the isomorphisms `f^* g^* ≅ (g ≫ f)^*`.

Base change of theta groups restricts to pullback of units on the scalars
(`thetaGroupPullback_unitsToThetaGroup`).

## Main definitions

* `TauCeti.AlgebraicGeometry.thetaGroupPullback`: the base change homomorphism of theta groups.

## Main results

* `TauCeti.AlgebraicGeometry.eq_thetaGroupPullback_iff`: the characterization of the base change of
  an element.
* `TauCeti.AlgebraicGeometry.thetaGroupPoint_thetaGroupPullback`: the point of the base change is
  the base change of the point.
* `TauCeti.AlgebraicGeometry.thetaGroupPullback_id` and
  `TauCeti.AlgebraicGeometry.thetaGroupPullback_comp`: base change along identities and composites.
* `TauCeti.AlgebraicGeometry.thetaGroupPullback_unitsToThetaGroup`: the base change of a scalar.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : G.left.Modules}

section Pullback

variable {S' : Scheme.{u}} {f : S' ⟶ S} {G' : Over S'} [GrpObj G'] {M' : G'.left.Modules}
  (q : (⟨G'.left, M'⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶ ⟨G.left, M⟩)

omit [GrpObj G] in
/-- Elements of the theta group of the base change `M'` are determined by their composites with the
projection `q : (G', M') ⟶ (G, M)`. -/
theorem thetaGroup_ext_of_comp [IsIso q.fiber] (hq : IsPullback q.base G'.hom G.hom f)
    {a b : thetaGroup M'} (h : thetaGroupHom a ≫ q = thetaGroupHom b ≫ q) : a = b :=
  thetaGroupHom_injective (CoGrothendieck.hom_ext_of_isPullback hq h (by
    rw [thetaGroupHom_base, thetaGroupHom_base, Over.w, Over.w]))

/-- An element of the theta group of `M` lifts along the projection `q : (G', M') ⟶ (G, M)`, over
the base change of its point. -/
private theorem exists_thetaGroupHom_comp_eq [IsIso q.fiber] (hq : IsPullback q.base G'.hom G.hom f)
    (hμ : μ[G'].left ≫ q.base =
      pullback.map _ _ _ _ q.base q.base f hq.w.symm hq.w.symm ≫ μ[G].left) (a : thetaGroup M) :
    ∃ a' : thetaGroup M', thetaGroupHom a' ≫ q = q ≫ thetaGroupHom a ∧
      thetaGroupPoint a' = Over.sectionsPullback hq hμ (thetaGroupPoint a) := by
  let x' := Over.sectionsPullback hq hμ (thetaGroupPoint a)
  have ht : (leftTranslation x').hom.left ≫ q.base =
      q.base ≫ (leftTranslation (thetaGroupPoint a)).hom.left := by
    simpa only [leftTranslation_hom] using MonObj.mulLeft_left_comp_of_mul_left_comp q.base hq.w hμ
      (Over.sectionsPullback_left_comp hq hμ (thetaGroupPoint a))
  have hw : (q ≫ thetaGroupHom a).base ≫ G.hom = G'.hom ≫ f := by
    rw [CoGrothendieck.categoryStruct_comp_base, thetaGroupHom_base, Category.assoc, Over.w, hq.w]
  let χ := CoGrothendieck.liftOfIsPullback hq (q ≫ thetaGroupHom a) G'.hom hw
  have hχq : χ ≫ q = q ≫ thetaGroupHom a := CoGrothendieck.liftOfIsPullback_comp ..
  have hχ : χ.base = (leftTranslation x').hom.left := by
    rw [CoGrothendieck.liftOfIsPullback_base]
    refine hq.hom_ext ?_ ?_
    · rw [hq.lift_fst, ht, CoGrothendieck.categoryStruct_comp_base, thetaGroupHom_base]
    · rw [hq.lift_snd, Over.w]
  have : IsIso χ.base := by
    rw [hχ, ← Over.forget_map]
    exact Functor.map_isIso (Over.forget S') (leftTranslation x').hom
  have : IsIso (χ ≫ q).fiber := by
    rw [hχq]
    have : IsIso (thetaGroupHom a).fiber := CoGrothendieck.isIso_fiber (thetaGroupHom a)
    exact CoGrothendieck.isIso_comp_fiber q (thetaGroupHom a)
  have : IsIso χ.fiber := CoGrothendieck.isIso_fiber_of_isIso_comp_fiber χ q
  have : IsIso χ := CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber χ
  obtain ⟨a', ha, ha'⟩ := exists_thetaGroupHom_eq (M := M') hχ
  exact ⟨a', ha ▸ hχq, ha'⟩

/-- **Base change of theta groups.** Let `q : (G', M') ⟶ (G, M)` be a morphism which exhibits `G'`
as the base change of the group scheme `G` along `f : S' ⟶ S` and `M'` as the pullback of `M`. The
element `(x, ψ)` is sent to its base change along `f`, the only element `a'` of the theta group of
`M'` with `a' ≫ q = q ≫ (x, ψ)`. -/
noncomputable def thetaGroupPullback [IsIso q.fiber] (hq : IsPullback q.base G'.hom G.hom f)
    (hμ : μ[G'].left ≫ q.base =
      pullback.map _ _ _ _ q.base q.base f hq.w.symm hq.w.symm ≫ μ[G].left) :
    thetaGroup M →* thetaGroup M' :=
  .mk' (fun a ↦ (exists_thetaGroupHom_comp_eq q hq hμ a).choose) fun a b ↦ by
    have ha := (exists_thetaGroupHom_comp_eq q hq hμ a).choose_spec.1
    have hb := (exists_thetaGroupHom_comp_eq q hq hμ b).choose_spec.1
    refine thetaGroup_ext_of_comp q hq
      ((exists_thetaGroupHom_comp_eq q hq hμ (a * b)).choose_spec.1.trans ?_)
    rw [thetaGroupHom_mul, thetaGroupHom_mul, Category.assoc, hb, reassoc_of% ha]

variable [IsIso q.fiber] (hq : IsPullback q.base G'.hom G.hom f)
    (hμ : μ[G'].left ≫ q.base =
      pullback.map _ _ _ _ q.base q.base f hq.w.symm hq.w.symm ≫ μ[G].left)

/-- The base change of `a` lies over `a`. -/
@[reassoc (attr := simp)]
theorem thetaGroupHom_thetaGroupPullback_comp (a : thetaGroup M) :
    thetaGroupHom (thetaGroupPullback q hq hμ a) ≫ q = q ≫ thetaGroupHom a :=
  (exists_thetaGroupHom_comp_eq q hq hμ a).choose_spec.1

/-- The point of the base change of `a` is the base change of the point of `a`. -/
@[simp]
theorem thetaGroupPoint_thetaGroupPullback (a : thetaGroup M) :
    thetaGroupPoint (thetaGroupPullback q hq hμ a) =
      Over.sectionsPullback hq hμ (thetaGroupPoint a) :=
  (exists_thetaGroupHom_comp_eq q hq hμ a).choose_spec.2

/-- The base change of `a` is the only element lying over `a`. -/
theorem eq_thetaGroupPullback_iff {a : thetaGroup M} {a' : thetaGroup M'} :
    a' = thetaGroupPullback q hq hμ a ↔ thetaGroupHom a' ≫ q = q ≫ thetaGroupHom a :=
  ⟨fun h ↦ h ▸ thetaGroupHom_thetaGroupPullback_comp q hq hμ a,
    fun h ↦ thetaGroup_ext_of_comp q hq
      (h.trans (thetaGroupHom_thetaGroupPullback_comp q hq hμ a).symm)⟩

/-- Base change along the identity. -/
@[simp]
theorem thetaGroupPullback_id (a : thetaGroup M) :
    haveI := CoGrothendieck.isIso_fiber (𝟙 (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}))
    thetaGroupPullback (𝟙 (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}))
      (.id_horiz G.hom) (by simp) a = a :=
  haveI := CoGrothendieck.isIso_fiber (𝟙 (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}))
  ((eq_thetaGroupPullback_iff (𝟙 _) _ _).2
    ((Category.comp_id _).trans (Category.id_comp _).symm)).symm

/-- Base change along a composite. -/
theorem thetaGroupPullback_comp {S'' : Scheme.{u}} {f' : S'' ⟶ S'} {G'' : Over S''} [GrpObj G'']
    {M'' : G''.left.Modules}
    (q' : (⟨G''.left, M''⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶ ⟨G'.left, M'⟩)
    [IsIso q'.fiber] (hq' : IsPullback q'.base G''.hom G'.hom f')
    (hμ' : μ[G''].left ≫ q'.base =
      pullback.map _ _ _ _ q'.base q'.base f' hq'.w.symm hq'.w.symm ≫ μ[G'].left)
    (a : thetaGroup M) :
    haveI := CoGrothendieck.isIso_comp_fiber q' q
    thetaGroupPullback (q' ≫ q) (hq'.paste_horiz hq)
        (Over.mul_left_comp_paste hq.w hμ hq'.w hμ') a =
      thetaGroupPullback q' hq' hμ' (thetaGroupPullback q hq hμ a) :=
  haveI := CoGrothendieck.isIso_comp_fiber q' q
  ((eq_thetaGroupPullback_iff (q' ≫ q) _ _).2 (by simp)).symm

end Pullback

/-- The base change of the scalar `u` is the scalar given by the pullback of `u`. -/
@[simp]
theorem thetaGroupPullback_unitsToThetaGroup {S' : Scheme.{u}} {f : S' ⟶ S} {G' : Over S'}
    [GrpObj G'] {M' : G'.left.Modules}
    (q : (⟨G'.left, M'⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶ ⟨G.left, M⟩) [IsIso q.fiber]
    (hq : IsPullback q.base G'.hom G.hom f)
    (hμ : μ[G'].left ≫ q.base =
      pullback.map _ _ _ _ q.base q.base f hq.w.symm hq.w.symm ≫ μ[G].left) (u : Γ(S, ⊤)ˣ) :
    thetaGroupPullback q hq hμ (unitsToThetaGroup M u) =
      unitsToThetaGroup M' (Units.map f.appTop.hom.toMonoidHom u) :=
  ((eq_thetaGroupPullback_iff q hq hμ).2 (thetaGroupHom_unitsToThetaGroup_comp q hq.w u)).symm

end TauCeti.AlgebraicGeometry
