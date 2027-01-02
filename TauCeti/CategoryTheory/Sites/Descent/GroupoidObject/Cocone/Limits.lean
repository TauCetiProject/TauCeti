/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence

/-!
# Limits of cocones under a groupoid

Let `G = (X, R, s, t, e, c, i)` be a groupoid in presheaves and `H` a pseudofunctor to categories.
A cocone under `G` is a strong transformation `h : X ⟶ H` with an invertible modification
`s^* h ≅ t^* h` which satisfies the cocycle condition, that is, an object of `H` over `X` with
descent data. Consider a diagram `D` of cocones. If the underlying diagram of strong transformations
has a limit which is preserved by precomposition with `s` and `t`, and by precomposition with the
target of the second arrow on the presheaf `R ×_X R` of composable pairs of arrows, then the
isomorphisms `s^* D_j ≅ t^* D_j` induce one of the limit, and it satisfies the cocycle condition. So
`D` has a limit, and it is preserved by the functor which forgets the descent data.

For quasi-coherent modules the conditions hold for finite limits when `s` and `t` are flat.

## Main declarations

In the namespace `TauCeti.CategoryTheory.GroupoidObject.Cocone`:

* `forget G H`: the functor from cocones to strong transformations.
* `limitCone hs ht hpq hq` and `isLimitLimitCone`: the limit of a diagram of cocones.
* `hasLimit_of_preservesLimit` and `preservesLimit_forget`: limits of cocones exist and are
  preserved by `forget`.
-/

public section

universe w' w v u v₁ u₁

open CategoryTheory Opposite Bicategory Pseudofunctor Limits
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

namespace Cocone

variable {G : GroupoidObject.{w} C} {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}

variable (G H) in
/-- The functor sending a cocone to its underlying strong transformation. -/
@[expose, simps]
def forget : Cocone.{w'} G H ⥤ (ofPresheaf.{w'} G.X ⟶ H) where
  obj c := c.hom
  map f := f.hom

/-- A morphism of cocones is determined by the underlying modification. -/
instance faithful_forget : (forget.{w'} G H).Faithful where
  map_injective h := hom_ext h

/-- A morphism of cocones is an isomorphism if the underlying modification is. -/
instance reflectsIsomorphisms_forget : (forget.{w'} G H).ReflectsIsomorphisms where
  reflects {c c'} f _ := by
    have : IsIso f.hom := ‹IsIso ((forget.{w'} G H).map f)›
    have h : f = (isoMk (asIso f.hom) f.comm).hom := hom_ext rfl
    exact h ▸ inferInstance

section Limit

variable {J : Type u₁} [Category.{v₁} J] {D : J ⥤ Cocone.{w'} G H} {c : Cone (D ⋙ forget.{w'} G H)}
  (hs : IsLimit ((precomp H (ofPresheafMap.{w'} G.s)).mapCone c))
  (ht : IsLimit ((precomp H (ofPresheafMap.{w'} G.t)).mapCone c))

variable (D) in
/-- The isomorphisms of the cocones of a diagram, as an isomorphism of functors. -/
private def isoNatIso : (D ⋙ forget.{w'} G H) ⋙ precomp H (ofPresheafMap.{w'} G.s) ≅
    (D ⋙ forget.{w'} G H) ⋙ precomp H (ofPresheafMap.{w'} G.t) :=
  NatIso.ofComponents (fun j ↦ (D.obj j).iso) fun {i j} f ↦ by
    ext a r
    have := (D.map f).comm (a := a) (ofPresheaf.objEquiv a.as r)
    rw [cellApp_def, cellApp_def] at this
    exact this.symm

/-- The isomorphism between the two pullbacks of a limit of cocones. -/
private noncomputable def limitIso :
    ofPresheafMap.{w'} G.s ≫ c.pt ≅ ofPresheafMap.{w'} G.t ≫ c.pt :=
  hs.conePointsIsoOfNatIso ht (isoNatIso D)

/-- The components of the projections of a limit of cocones are compatible with the
isomorphisms. -/
private lemma cellApp_limitIso_comp (j : J) {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as) :
    cellApp (limitIso hs ht).hom r ≫ modApp (c.π.app j) (G.t.app a.as r) =
      modApp (c.π.app j) (G.s.app a.as r) ≫ cellApp (D.obj j).iso.hom r := by
  have h := congrArg (fun m ↦ (sectionEvaluation.{w'} H r).map m)
    (hs.conePointsIsoOfNatIso_hom_comp ht (isoNatIso D) j)
  rw [cellApp_def, cellApp_def]
  exact h

private lemma arrowApp_limitIso_comp (j : J) {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as)
    {x y : G.X.obj a.as} (hr : G.s.app a.as r = x) (hr' : G.t.app a.as r = y) :
    arrowApp (limitIso hs ht).hom r hr hr' ≫ modApp (c.π.app j) y =
      modApp (c.π.app j) x ≫ arrowApp (D.obj j).iso.hom r hr hr' := by
  subst hr hr'
  rw [arrowApp_rfl, arrowApp_rfl]
  exact cellApp_limitIso_comp hs ht j r

/-- The values of a composite of morphisms of presheaves. -/
private lemma app_app_of_comp_eq {P Q R : Cᵒᵖ ⥤ Type w} {ρ : P ⟶ Q} {σ : Q ⟶ R} {τ : P ⟶ R}
    (h : ρ ≫ σ = τ) {U : Cᵒᵖ} (x : P.obj U) : σ.app U (ρ.app U x) = τ.app U x := by
  rw [← h]
  rfl

section Pull

-- The binders of this section are variables, so that their universe levels are determined before
-- the statements are elaborated.
variable {h : ofPresheaf.{w'} G.X ⟶ H}
  (β : ofPresheafMap.{w'} G.s ≫ h ≅ ofPresheafMap.{w'} G.t ≫ h) {Q : Cᵒᵖ ⥤ Type w}
  (ρ : Q ⟶ G.R) {s' t' : Q ⟶ G.X} (hs' : ρ ≫ G.s = s') (ht' : ρ ≫ G.t = t')

/-- The isomorphism between the pullbacks of `h` along `ρ ≫ G.s` and `ρ ≫ G.t` induced by an
isomorphism between its pullbacks along `G.s` and `G.t`. -/
private noncomputable def pullIso : ofPresheafMap.{w'} s' ≫ h ≅ ofPresheafMap.{w'} t' ≫ h :=
  isoOfCells h (fun a r ↦ asIso (arrowApp β.hom (ρ.app a.as r) (app_app_of_comp_eq hs' r)
    (app_app_of_comp_eq ht' r))) fun a b f r ↦ by
      have h₁ := arrowApp_map β.hom f (ρ.app a.as r) (app_app_of_comp_eq hs' r)
        (app_app_of_comp_eq ht' r)
      rw [asIso_hom, asIso_hom, arrowApp_comp_objAppMap_assoc, ← h₁,
        objAppMap_comp_arrowApp_assoc]
      exact congrArg (· ≫ _) (arrowApp_congr β.hom (NatTrans.naturality_apply ρ f.as r) _ _)

private lemma pullIso_hom_as_app {a : LocallyDiscrete Cᵒᵖ} (r : Q.obj a.as) :
    ((pullIso β ρ hs' ht').hom.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm r) =
      arrowApp β.hom (ρ.app a.as r) (app_app_of_comp_eq hs' r) (app_app_of_comp_eq ht' r) :=
  (cellApp_def _ _).symm.trans (cellApp_isoOfCells_hom h _ _ r)

end Pull

/-- The two arrows given by an element of a presheaf of composable pairs are composable. -/
private lemma app_app_eq {Q : Cᵒᵖ ⥤ Type w} {p q : Q ⟶ G.R} (w : p ≫ G.t = q ≫ G.s) {U : Cᵒᵖ}
    (x : Q.obj U) : G.t.app U (p.app U x) = G.s.app U (q.app U x) :=
  (app_app_of_comp_eq w x).trans (app_app_of_comp_eq rfl x).symm

variable {Q : Cᵒᵖ ⥤ Type w} {p q : Q ⟶ G.R} (w : p ≫ G.t = q ≫ G.s)

/-- The composition of arrows, as a morphism from a presheaf with two composable arrows. -/
private def compArrow : Q ⟶ G.R where
  app a := ↾fun x ↦ G.c (p.app a x) (q.app a x) (app_app_eq w x)
  naturality a b f := by
    ext x
    have := G.map_c f (p.app a x) (q.app a x) (app_app_eq w x)
    simp [this]

private lemma compArrow_app {a : Cᵒᵖ} (x : Q.obj a) :
    (compArrow w).app a x = G.c (p.app a x) (q.app a x) (app_app_eq w x) :=
  rfl

include w in
/-- The isomorphism of a limit of cocones satisfies the cocycle condition, for the pairs of arrows
which come from `Q`. -/
private lemma arrowApp_limitIso_compArrow
    (hq : IsLimit ((precomp H (ofPresheafMap.{w'} (q ≫ G.t))).mapCone c))
    {a : LocallyDiscrete Cᵒᵖ} (x : Q.obj a.as) :
    arrowApp (limitIso hs ht).hom (G.c (p.app a.as x) (q.app a.as x) (app_app_eq w x))
        (G.s_c _ _ _) (G.t_c _ _ _) =
      arrowApp (limitIso hs ht).hom (p.app a.as x) rfl (app_app_eq w x) ≫
        arrowApp (limitIso hs ht).hom (q.app a.as x) rfl rfl := by
  let β := limitIso hs ht
  let m := (pullIso β (compArrow w) (s' := p ≫ G.s) (t' := q ≫ G.t)
    (by ext a x; exact G.s_c _ _ _) (by ext a x; exact G.t_c _ _ _)).hom
  let n := (pullIso β p (s' := p ≫ G.s) rfl w).hom ≫
    (pullIso β q (t' := q ≫ G.t) rfl rfl).hom
  have key : m = n := hq.hom_ext fun j ↦ by
    ext b y
    have hm := pullIso_hom_as_app β (compArrow w) (s' := p ≫ G.s) (t' := q ≫ G.t)
      (by ext a x; exact G.s_c _ _ _) (by ext a x; exact G.t_c _ _ _)
      (ofPresheaf.objEquiv b.as y)
    have hp := pullIso_hom_as_app β p (s' := p ≫ G.s) rfl w (ofPresheaf.objEquiv b.as y)
    have hq' := pullIso_hom_as_app β q (t' := q ≫ G.t) rfl rfl (ofPresheaf.objEquiv b.as y)
    have h₁ := arrowApp_limitIso_comp hs ht j (a := b)
      (G.c (p.app b.as (ofPresheaf.objEquiv b.as y)) (q.app b.as (ofPresheaf.objEquiv b.as y))
        (app_app_eq w (ofPresheaf.objEquiv b.as y))) (G.s_c _ _ _) (G.t_c _ _ _)
    have h₂ := arrowApp_limitIso_comp hs ht j (a := b) (p.app b.as (ofPresheaf.objEquiv b.as y))
      rfl (app_app_eq w (ofPresheaf.objEquiv b.as y))
    have h₃ := arrowApp_limitIso_comp hs ht j (a := b) (q.app b.as (ofPresheaf.objEquiv b.as y))
      rfl rfl
    have h₄ := (D.obj j).arrowApp_c (a := b) (r := p.app b.as (ofPresheaf.objEquiv b.as y))
      (r' := q.app b.as (ofPresheaf.objEquiv b.as y)) rfl
      (app_app_eq w (ofPresheaf.objEquiv b.as y)) rfl rfl (G.s_c _ _ _) (G.t_c _ _ _) rfl
    have h₅ := h₁.trans ((congrArg (_ ≫ ·) h₄).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₃.symm).trans (Category.assoc _ _ _).symm)))))
    exact (congrArg (· ≫ _) hm).trans (h₅.trans (congrArg (· ≫ _)
      (congrArg₂ (· ≫ ·) hp.symm hq'.symm)))
  have h := congrArg (fun m ↦ (sectionEvaluation.{w'} H x).map m) key
  exact (pullIso_hom_as_app β (compArrow w) (s' := p ≫ G.s) (t' := q ≫ G.t) _ _ x).symm.trans
    (h.trans (congrArg₂ (· ≫ ·) (pullIso_hom_as_app β p (s' := p ≫ G.s) rfl w x)
      (pullIso_hom_as_app β q (t' := q ≫ G.t) rfl rfl x)))

variable (hpq : IsPullback p q G.t G.s)
  (hq : IsLimit ((precomp H (ofPresheafMap.{w'} (q ≫ G.t))).mapCone c))

/-- The cocone on a limit of the strong transformations underlying a diagram of cocones. -/
private noncomputable def limitPt : Cocone.{w'} G H where
  hom := c.pt
  iso := limitIso hs ht
  cellApp_c {a} r r' h := by
    obtain ⟨x, rfl, rfl⟩ := Types.exists_of_isPullback
      (hpq.map ((CategoryTheory.evaluation _ _).obj a.as)) r r' h
    refine (arrowApp_limitIso_compArrow hs ht hpq.w hq x).trans ?_
    rw [arrowApp_def, arrowApp_rfl, objAppMap_rfl, Category.id_comp, Category.assoc]
    rfl

/-- The cone of cocones on a limit `c` of the strong transformations underlying a diagram `D` of
cocones, if precomposition with the source and the target of the arrows, and with the target of the
second arrow of a composable pair, preserves the limit `c`. -/
noncomputable def limitCone : Cone D where
  pt := limitPt hs ht hpq hq
  π :=
    { app j := { hom := c.π.app j, comm r := cellApp_limitIso_comp hs ht j r }
      naturality _ _ f := hom_ext (c.π.naturality f) }

/-- The underlying strong transformations of `limitCone` are the given limit cone. -/
@[simp]
lemma forget_mapCone_limitCone : (forget.{w'} G H).mapCone (limitCone hs ht hpq hq) = c :=
  (rfl)

/-- The diagram chase behind `comp_precomp_map_eq_of_isLimit`. -/
private lemma comp_comp_eq_of_fac {D : Type*} [Category* D] {A A' A'' B B' B'' : D} {f : A ⟶ B}
    {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} {l : A ⟶ A'} {l' : B ⟶ B'} {π : A' ⟶ A''} {π' : B' ⟶ B''}
    {m : A ⟶ A''} {m' : B ⟶ B''} (h : l ≫ π = m) (h' : l' ≫ π' = m')
    (hm : f ≫ m' = m ≫ f'') (hπ : f' ≫ π' = π ≫ f'') : (f ≫ l') ≫ π' = (l ≫ f') ≫ π' := by
  rw [Category.assoc, h', hm, ← h, Category.assoc, Category.assoc, hπ]

section Lift

-- As above, the binders are variables to determine their universe levels first.
variable {e e' e'' : ofPresheaf.{w'} G.X ⟶ H}
  {β : ofPresheafMap.{w'} G.s ≫ e ≅ ofPresheafMap.{w'} G.t ≫ e}
  {β' : ofPresheafMap.{w'} G.s ≫ e' ≅ ofPresheafMap.{w'} G.t ≫ e'} {l : e ⟶ e'}

private lemma modApp_comp_modApp {l' : e' ⟶ e''} {m : e ⟶ e''} (h : l ≫ l' = m)
    {a : LocallyDiscrete Cᵒᵖ} (x : G.X.obj a.as) : modApp l x ≫ modApp l' x = modApp m x :=
  congrArg (fun t ↦ (sectionEvaluation.{w'} H x).map t) h

private lemma cellApp_comp_modApp_of_eq
    (h : β.hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map l =
      (precomp H (ofPresheafMap.{w'} G.s)).map l ≫ β'.hom)
    {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as) :
    cellApp β.hom r ≫ modApp l (G.t.app a.as r) =
      modApp l (G.s.app a.as r) ≫ cellApp β'.hom r := by
  rw [cellApp_def, cellApp_def]
  exact congrArg (fun t ↦ (sectionEvaluation.{w'} H r).map t) h

variable {l : e ⟶ c.pt} {m : ∀ j, e ⟶ (D.obj j).hom}

/-- A morphism of strong transformations to a limit of cocones is compatible with the isomorphisms
if its composites with the projections are. -/
private lemma comp_precomp_map_eq_of_isLimit (hm : ∀ j, l ≫ c.π.app j = m j)
    (comm : ∀ (j : J) {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as),
      cellApp β.hom r ≫ modApp (m j) (G.t.app a.as r) =
        modApp (m j) (G.s.app a.as r) ≫ cellApp (D.obj j).iso.hom r) :
    β.hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map l =
      (precomp H (ofPresheafMap.{w'} G.s)).map l ≫ (limitIso hs ht).hom :=
  ht.hom_ext fun j ↦ by
    ext b y
    have h := comp_comp_eq_of_fac (modApp_comp_modApp (hm j) _) (modApp_comp_modApp (hm j) _)
      (comm j (ofPresheaf.objEquiv b.as y))
      (cellApp_limitIso_comp hs ht j (a := b) (ofPresheaf.objEquiv b.as y))
    rw [cellApp_def, cellApp_def] at h
    exact h

end Lift

/-- The cone `limitCone` is a limit. -/
noncomputable def isLimitLimitCone (hc : IsLimit c) : IsLimit (limitCone hs ht hpq hq) where
  lift s :=
    { hom := hc.lift ((forget.{w'} G H).mapCone s)
      comm := cellApp_comp_modApp_of_eq <| comp_precomp_map_eq_of_isLimit hs ht
        (m := fun j ↦ (s.π.app j).hom) (hc.fac ((forget.{w'} G H).mapCone s))
          fun j ↦ (s.π.app j).comm }
  fac s j := hom_ext (hc.fac ((forget.{w'} G H).mapCone s) j)
  uniq s m hm := hom_ext <| hc.uniq ((forget.{w'} G H).mapCone s) m.hom fun j ↦
    congrArg Hom.hom (hm j)

end Limit

section Instances

variable {J : Type u₁} [Category.{v₁} J] (D : J ⥤ Cocone.{w'} G H)
  [HasLimit (D ⋙ forget.{w'} G H)]
  [PreservesLimit (D ⋙ forget.{w'} G H) (precomp H (ofPresheafMap.{w'} G.s))]
  [PreservesLimit (D ⋙ forget.{w'} G H) (precomp H (ofPresheafMap.{w'} G.t))]
  {Q : Cᵒᵖ ⥤ Type w} {p q : Q ⟶ G.R} (hpq : IsPullback p q G.t G.s)
  [PreservesLimit (D ⋙ forget.{w'} G H) (precomp H (ofPresheafMap.{w'} (q ≫ G.t)))]

include hpq

/-- **Limits of cocones under a groupoid**: a diagram of cocones has a limit if the underlying
strong transformations have a limit which is preserved by precomposition with the source and the
target of the arrows and with the target of the second arrow of a composable pair. -/
theorem hasLimit_of_preservesLimit : HasLimit D :=
  ⟨⟨_, isLimitLimitCone (isLimitOfPreserves _ (limit.isLimit _))
    (isLimitOfPreserves _ (limit.isLimit _)) hpq (isLimitOfPreserves _ (limit.isLimit _))
      (limit.isLimit _)⟩⟩

/-- Under the hypotheses of `hasLimit_of_preservesLimit`, the limit of a diagram of cocones is the
limit of the underlying strong transformations. -/
theorem preservesLimit_forget : PreservesLimit D (forget.{w'} G H) :=
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone (isLimitOfPreserves _ (limit.isLimit _))
    (isLimitOfPreserves _ (limit.isLimit _)) hpq (isLimitOfPreserves _ (limit.isLimit _))
      (limit.isLimit _)) (limit.isLimit _)

end Instances

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
