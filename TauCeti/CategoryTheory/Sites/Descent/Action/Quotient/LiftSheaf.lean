/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.LiftPresheaf
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack

/-!
# The sheaf of lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a subcanonical topology
`J`, let `π : X ⟶ [X/G]` be the projection to the quotient, and let `a` be an object of `[X/G]`
over `T`. `LiftPresheaf.lean` assembles the lifts of `a` along `π` into a presheaf of sets
`liftPresheaf J a` on the slice over `T`. This file proves that it is a sheaf for `J.over T`.

Separatedness comes from the simply transitive action of the sections of `G`: two lifts differ
by a section of `G`, which is trivial locally and hence trivial since `G` is a sheaf. Gluing
glues the maps to `X` in the sheaf represented by `X`, and the isomorphisms to `a` in the
prestack `[X/G]` (Mathlib's `Pseudofunctor.IsPrestack`, through
`Pseudofunctor.IsPrestack.exists_map_eq`); the glued morphism is an isomorphism because the
fibres of `[X/G]` are groupoids. Together with the action of `G` on the lifts
(`liftPresheaf_bijective_smul_prod`, `exists_covering_nonempty_liftPresheaf`) this is the
torsor property of `π` (Stacks, Lemma 78.22.2 (04M9) for the groupoid of the action); packaging
it as a torsor under the sheaf of points of `G` on the slice is not done here.

## Main definitions and results

* `ModObj.actionQuotient.Lift.ext_of_pullback`: lifts that agree locally are equal.
* `ModObj.actionQuotient.Lift.exists_pullback_eq`: a family of lifts over a covering sieve that
  is compatible under restriction glues to a lift.
* `ModObj.actionQuotient.isSheaf_liftPresheaf`, `ModObj.actionQuotient.liftSheaf`: the presheaf
  of lifts is a sheaf on the slice.

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T Y : C}

namespace Lift

variable {J}

/-- The action of the sections of `G` on lifts is free: a section fixing a lift is `1`. -/
theorem eq_one_of_smul_eq {c : (actionQuotient G X J).obj (.mk (op T))} {g : T ⟶ G}
    {l : Lift J c} (h : g • l = l) : g = 1 := by
  rw [← label_smul g l, h, ← label_smul 1 l, _root_.one_smul]

/-- Equal lifts have the same isomorphism, compared at a common point `y` of their maps. -/
theorem iso_hom_congr {c : (actionQuotient G X J).obj (.mk (op T))} {l l' : Lift J c}
    (hl : l = l') {y : T ⟶ X} (hy : y = l.x) (hy' : y = l'.x) :
    eqToHom (congrArg (point J (G := G)) hy) ≫ l.iso.hom =
      eqToHom (congrArg (point J (G := G)) hy') ≫ l'.iso.hom := by
  subst hl
  rfl

variable [J.Subcanonical]

/-- Lifts whose restrictions along the arrows of a covering sieve agree are equal. -/
theorem ext_of_pullback {c : (actionQuotient G X J).obj (.mk (op T))} {R : Sieve T}
    (hR : R ∈ J T) {l l' : Lift J c}
    (h : ∀ ⦃V : C⦄ (g : V ⟶ T), R g → pullback g l = pullback g l') : l = l' := by
  rw [← label_smul_self l l']
  suffices hlabel : label l l' = 1 by rw [hlabel, _root_.one_smul]
  have hsh := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj G) R hR
  refine hsh.isSeparatedFor.ext fun V g hg ↦ ?_
  change g ≫ label l l' = g ≫ 1
  rw [MonObj.comp_one]
  refine eq_one_of_smul_eq (l := pullback g l) ?_
  rw [← pullback_smul, label_smul_self, h g hg]

/-- **Gluing of lifts.** A family of lifts of the restrictions of `b` along the arrows of a
covering sieve which is compatible under restriction (up to the composition isomorphisms of
`[X/G]`) is the family of restrictions of a lift of `b`. -/
theorem exists_pullback_eq {b : (actionQuotient G X J).obj (.mk (op Y))} {R : Sieve Y}
    (hR : R ∈ J Y)
    (l : ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      Lift J (((actionQuotient G X J).map g.op.toLoc).toFunctor.obj b))
    (hl : ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g) ⦃W : C⦄ (h : W ⟶ V),
      (pullback h (l g hg)).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp'
        g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc)).app b).symm = l (h ≫ g) (R.downward_closed hg h)) :
    ∃ L : Lift J b, ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g), pullback g L = l g hg := by
  let Q := actionQuotient G X J
  -- Glue the maps to `X`.
  let xs : Presieve.FamilyOfElements (yoneda.obj X) R.arrows := fun _ g hg ↦ (l g hg).x
  have hxs : xs.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W g h hg
    exact (congrArg Lift.x (hl g hg h)).symm
  obtain ⟨x, hx, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj X) R hR xs hxs
  have hx' : ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g), g ≫ x = (l g hg).x := hx
  -- Glue the isomorphisms.
  let s : ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      ((Q.map g.op.toLoc).toFunctor.obj (point J x) ⟶ (Q.map g.op.toLoc).toFunctor.obj b) :=
    fun _ g hg ↦ (pointPullbackIso J x g).hom ≫ eqToHom (congrArg (point J (G := G)) (hx' g hg)) ≫
      (l g hg).iso.hom
  obtain ⟨φ, hφ⟩ := Pseudofunctor.IsPrestack.exists_map_eq (J := J) hR s (by
    intro V g hg W h g' hg' e
    subst e
    let N := Cat.Hom.toNatIso (Q.mapComp' g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc)
    let Mh := (Q.map h.op.toLoc).toFunctor
    have key : ∀ (y : V ⟶ X) (p : g ≫ x = y),
        N.hom.app (point J x) ≫ Mh.map ((pointPullbackIso J x g).hom ≫
          eqToHom (congrArg (point J (G := G)) p)) =
        (pointPullbackIso J x (h ≫ g)).hom ≫
          eqToHom (congrArg (point J (G := G)) (by rw [Category.assoc, p])) ≫
            (pointPullbackIso J y h).inv := by
      rintro y rfl
      have hcomp : (pointPullbackIso J x (h ≫ g)).inv ≫ N.hom.app _ =
          eqToHom (congrArg (point J (G := G)) (Category.assoc h g x)) ≫
            (pointPullbackIso J (g ≫ x) h).inv ≫ Mh.map (pointPullbackIso J x g).inv :=
        pointPullbackIso_inv_comp_mapComp' J x g h
      rw [eqToHom_refl, Category.comp_id, ← Iso.inv_comp_eq, ← Category.assoc, hcomp]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    have hrhs := iso_hom_congr (hl g hg h) (y := (h ≫ g) ≫ x)
      (by rw [Category.assoc, hx' g hg]; rfl) (hx' (h ≫ g) hg')
    have key' := key _ (hx' g hg)
    rw [Functor.map_comp] at key'
    change _ = (pointPullbackIso J x (h ≫ g)).hom ≫
      (eqToHom _ ≫ (l (h ≫ g) hg').iso.hom)
    rw [← hrhs]
    simp only [pullHom, s, Functor.map_comp, Category.assoc]
    refine ((reassoc_of% key') _).trans ?_
    congr 2
    exact (Category.assoc _ _ _).symm)
  refine ⟨⟨x, asIso φ⟩, fun V g hg ↦ ext (hx' g hg) ?_⟩
  change (pointPullbackIso J x g).inv ≫ (Q.map g.op.toLoc).toFunctor.map φ = _
  rw [hφ g hg]
  simp only [s, Iso.inv_hom_id_assoc]
  rfl

end Lift

variable [J.Subcanonical]

/-- The presheaf of lifts of an object of `[X/G]` is a sheaf on the slice. -/
theorem isSheaf_liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    Presheaf.IsSheaf (J.over T) (liftPresheaf J a) := by
  let Q := actionQuotient G X J
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS x hx
  let u := U.hom
  let b := (Q.map u.op.toLoc).toFunctor.obj a
  let R := Sieve.overEquiv U S
  have hR : R ∈ J U.left := (GrothendieckTopology.mem_over_iff J S).1 hS
  let e : ∀ {V : C} (g : V ⟶ U.left),
      (Q.map (g ≫ u).op.toLoc).toFunctor.obj a ≅ (Q.map g.op.toLoc).toFunctor.obj b := fun g ↦
    (Cat.Hom.toNatIso (Q.mapComp' u.op.toLoc g.op.toLoc (g ≫ u).op.toLoc)).app a
  have hS' : ∀ {V : C} (g : V ⟶ U.left), R g → S (Over.homMk g : Over.mk (g ≫ u) ⟶ U) :=
    fun g hg ↦ (Sieve.overEquiv_iff S g).1 hg
  let l : ∀ ⦃V : C⦄ (g : V ⟶ U.left), R g → Lift J ((Q.map g.op.toLoc).toFunctor.obj b) :=
    fun _ g hg ↦ (x (Over.homMk g : Over.mk (g ≫ u) ⟶ U) (hS' g hg)).map (e g)
  have hxcongr : ∀ {V : Over T} (f₁ f₂ : V ⟶ U) (_ : f₁ = f₂) (h₁ : S f₁) (h₂ : S f₂),
      x f₁ h₁ = x f₂ h₂ := by
    rintro _ _ _ rfl _ _
    rfl
  have hl : ∀ ⦃V : C⦄ (g : V ⟶ U.left) (hg : R g) ⦃W : C⦄ (h : W ⟶ V),
      (Lift.pullback h (l g hg)).map ((Cat.Hom.toNatIso (Q.mapComp'
        g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc)).app b).symm =
          l (h ≫ g) (R.downward_closed hg h) := by
    intro V g hg W h
    have h1 : x (Over.homMk (h ≫ g) : Over.mk ((h ≫ g) ≫ u) ⟶ U)
        (hS' _ (R.downward_closed hg h)) = (liftPresheaf J a).map
          (Over.homMk h (by simp) : Over.mk ((h ≫ g) ≫ u) ⟶ Over.mk (g ≫ u)).op
            (x (Over.homMk g) (hS' g hg)) := by
      rw [← hx.to_sieveCompatible]
      exact hxcongr _ _ (by ext; rfl) _ _
    simp only [l]
    rw [h1, liftPresheaf_map_apply]
    refine (congrArg (Lift.map _) (Lift.pullback_map h (e g) _)).trans ?_
    rw [Lift.map_map, Lift.map_map]
    refine Lift.map_congr (Iso.ext ?_) _
    have key := Q.mapComp'_hom_app_comp_map_mapComp'_hom_app u.op.toLoc g.op.toLoc h.op.toLoc
      (g ≫ u).op.toLoc (h ≫ g).op.toLoc ((h ≫ g) ≫ u).op.toLoc rfl rfl
      (congrArg (fun k ↦ k.op.toLoc) (Category.assoc h g u).symm) rfl a
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
    refine (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 ?_ |>.trans (Category.assoc _ _ _).symm)
    exact key
  obtain ⟨L, hL⟩ := Lift.exists_pullback_eq hR l hl
  -- Restricting `L` along `g` and transporting gives the given section over `g ≫ u`.
  have hpb : ∀ ⦃V : C⦄ (g : V ⟶ U.left) (L' : Lift J b), Lift.pullback g L' =
      ((liftPresheaf J a).map (Over.homMk g : Over.mk (g ≫ u) ⟶ U).op L').map (e g) := by
    intro V g L'
    change _ = Lift.map (e g) (Lift.map (e g).symm (Lift.pullback g L'))
    rw [Lift.map_map]
    exact ((Lift.map_congr (Iso.symm_self_id _) _).trans (Lift.map_refl _)).symm
  have hLx : ∀ ⦃V : C⦄ (g : V ⟶ U.left) (hg : R g),
      (liftPresheaf J a).map (Over.homMk g : Over.mk (g ≫ u) ⟶ U).op L =
        x (Over.homMk g) (hS' g hg) := by
    intro V g hg
    change Lift.map (e g).symm (Lift.pullback g L) = _
    refine (congrArg _ (hL g hg)).trans ?_
    exact (Lift.map_map _ _ _).trans ((Lift.map_congr (Iso.self_symm_id _) _).trans
      (Lift.map_refl _))
  refine ⟨L, fun V f hf ↦ ?_, fun L' hL' ↦ ?_⟩
  · let k' : Over.mk (f.left ≫ u) ⟶ V :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f).symm)
    have hg : R f.left := (Sieve.overEquiv_iff S f.left).2 (by
      convert S.downward_closed hf k' using 1
      ext
      simp [k'])
    let k : V ⟶ Over.mk (f.left ≫ u) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))
    have hfk : f = k ≫ Over.homMk f.left := by
      ext
      simp [k]
    calc (liftPresheaf J a).map f.op L
        = (liftPresheaf J a).map k.op
            ((liftPresheaf J a).map (Over.homMk f.left : Over.mk (f.left ≫ u) ⟶ U).op L) :=
          by conv_lhs => rw [hfk, op_comp]; erw [Functor.map_comp_apply]
      _ = (liftPresheaf J a).map k.op (x _ (hS' _ hg)) := by rw [hLx _ hg]
      _ = x (k ≫ Over.homMk f.left) (S.downward_closed (hS' _ hg) k) :=
          (hx.to_sieveCompatible _ _ _).symm
      _ = x f hf := hxcongr _ _ hfk.symm _ _
  · refine Lift.ext_of_pullback hR fun V g hg ↦ ?_
    rw [hpb g L', hpb g L, hL' _ (hS' g hg), hLx g hg]

/-- The sheaf of lifts of an object `a` of `[X/G]` over `T` on the slice over `T`, see
`liftPresheaf`. -/
@[expose] def liftSheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    Sheaf (J.over T) (Type v) where
  obj := liftPresheaf J a
  property := isSheaf_liftPresheaf J a

@[simp]
theorem liftSheaf_obj (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftSheaf J a).obj = liftPresheaf J a :=
  (rfl)

end CategoryTheory.ModObj.actionQuotient
