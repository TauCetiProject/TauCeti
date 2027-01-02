/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence

import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
import TauCeti.CategoryTheory.Sites.GroupoidObject.Comp

/-!
# Limits of cocones under a groupoid

Let `G = (X, R, s, t, e, c, i)` be a groupoid in presheaves and `H` a pseudofunctor to categories.
A cocone under `G` is a strong transformation `h : X ⟶ H` with an invertible modification
`s^* h ≅ t^* h` which satisfies the cocycle condition, that is, an object of `H` over `X` with
descent data. Consider a diagram `D` of cocones. If the underlying diagram of strong transformations
has a limit which is preserved by precomposition with `s`, and by precomposition with the target of
the second arrow on the presheaf `R ×_X R` of composable pairs of arrows, then the isomorphisms
`s^* D_j ≅ t^* D_j` induce one of the limit, and it satisfies the cocycle condition. So `D` has a
limit, and it is preserved by the functor which forgets the descent data. Precomposition with `t`
preserves the limit too, since `t` is the composite of the inverse, an isomorphism, and `s`.

For quasi-coherent modules the conditions hold for finite limits when `s` is flat.

## Main declarations

In the namespace `TauCeti.CategoryTheory.GroupoidObject.Cocone`:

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

section Limit

variable {J : Type u₁} [Category.{v₁} J] {D : J ⥤ Cocone.{w'} G H} {c : Cone (D ⋙ forget.{w'} G H)}
  (hs : IsLimit ((precomp H (ofPresheafMap.{w'} G.s)).mapCone c))
  (ht : IsLimit ((precomp H (ofPresheafMap.{w'} G.t)).mapCone c))

variable (D) in
/-- The isomorphisms of the cocones of a diagram, as an isomorphism of functors. -/
private def isoNatIso : (D ⋙ forget.{w'} G H) ⋙ precomp H (ofPresheafMap.{w'} G.s) ≅
    (D ⋙ forget.{w'} G H) ⋙ precomp H (ofPresheafMap.{w'} G.t) :=
  NatIso.ofComponents (fun j ↦ (D.obj j).iso) fun f ↦
    ((comp_precomp_map_eq_iff _ _ _).2 fun _ r ↦ (D.map f).comm r).symm

/-- The isomorphism between the two pullbacks of a limit of cocones. -/
private noncomputable def limitIso :
    ofPresheafMap.{w'} G.s ≫ c.pt ≅ ofPresheafMap.{w'} G.t ≫ c.pt :=
  hs.conePointsIsoOfNatIso ht (isoNatIso D)

/-- The projections of a limit of cocones are compatible with the isomorphisms. -/
private lemma limitIso_hom_comp (j : J) :
    (limitIso hs ht).hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map (c.π.app j) =
      (precomp H (ofPresheafMap.{w'} G.s)).map (c.π.app j) ≫ (D.obj j).iso.hom :=
  hs.conePointsIsoOfNatIso_hom_comp ht (isoNatIso D) j

section Pull

-- The binders of this section are variables, so that their universe levels are determined before
-- the statements are elaborated.
variable {h h' : ofPresheaf.{w'} G.X ⟶ H}
  (β : ofPresheafMap.{w'} G.s ≫ h ≅ ofPresheafMap.{w'} G.t ≫ h)
  (β' : ofPresheafMap.{w'} G.s ≫ h' ≅ ofPresheafMap.{w'} G.t ≫ h') {l : h ⟶ h'}
  {Q : Cᵒᵖ ⥤ Type w} (ρ : Q ⟶ G.R) {s' t' : Q ⟶ G.X} (hs' : ρ ≫ G.s = s') (ht' : ρ ≫ G.t = t')

/-- The isomorphism between the pullbacks of `h` along `ρ ≫ G.s` and `ρ ≫ G.t` induced by an
isomorphism between its pullbacks along `G.s` and `G.t`. -/
private noncomputable def pullIso : ofPresheafMap.{w'} s' ≫ h ≅ ofPresheafMap.{w'} t' ≫ h :=
  isoOfCells h (fun a r ↦ asIso (arrowApp β.hom (ρ.app a.as r)
    (ConcreteCategory.congr_hom (congr_app hs' a.as) r)
    (ConcreteCategory.congr_hom (congr_app ht' a.as) r))) fun a b f r ↦ by
      rw [asIso_hom, asIso_hom, arrowApp_comp_objAppMap_assoc,
        ← arrowApp_map β.hom f (ρ.app a.as r) (ConcreteCategory.congr_hom (congr_app hs' a.as) r)
          (ConcreteCategory.congr_hom (congr_app ht' a.as) r), objAppMap_comp_arrowApp_assoc,
        arrowApp_congr β.hom (NatTrans.naturality_apply ρ f.as r)]

private lemma cellApp_pullIso_hom {a : LocallyDiscrete Cᵒᵖ} (r : Q.obj a.as) :
    cellApp (pullIso β ρ hs' ht').hom r =
      arrowApp β.hom (ρ.app a.as r) (ConcreteCategory.congr_hom (congr_app hs' a.as) r)
        (ConcreteCategory.congr_hom (congr_app ht' a.as) r) :=
  cellApp_isoOfCells_hom h _ _ r

variable {β β'} in
/-- The isomorphisms `pullIso` are natural for the modifications compatible with the given
isomorphisms. -/
private lemma pullIso_hom_comp
    (w : β.hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map l =
      (precomp H (ofPresheafMap.{w'} G.s)).map l ≫ β'.hom) :
    (pullIso β ρ hs' ht').hom ≫ (precomp H (ofPresheafMap.{w'} t')).map l =
      (precomp H (ofPresheafMap.{w'} s')).map l ≫ (pullIso β' ρ hs' ht').hom := by
  refine (comp_precomp_map_eq_iff _ _ _).2 fun a r ↦ ?_
  rw [cellApp_pullIso_hom, cellApp_pullIso_hom]
  exact (arrowApp_comp_modApp_iff _ _ _ _ _ _).2 ((comp_precomp_map_eq_iff _ _ _).1 w _)

variable {p q : Q ⟶ G.R} (w : p ≫ G.t = q ≫ G.s)

/-- The cocycle condition for the pairs of arrows which come from `Q`, as an equation between
modifications. -/
private lemma pullIso_compArrows_hom_eq_iff :
    (pullIso β (G.compArrows p q w) (G.compArrows_comp_s p q w) (G.compArrows_comp_t p q w)).hom =
        (pullIso β p rfl w).hom ≫ (pullIso β q rfl rfl).hom ↔
      ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (x : Q.obj a.as),
        arrowApp β.hom (G.c (p.app a.as x) (q.app a.as x)
            (ConcreteCategory.congr_hom (congr_app w a.as) x)) (G.s_c _ _ _) (G.t_c _ _ _) =
          arrowApp β.hom (p.app a.as x) rfl (ConcreteCategory.congr_hom (congr_app w a.as) x) ≫
            arrowApp β.hom (q.app a.as x) rfl rfl := by
  have h₁ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (x : Q.obj a.as) :=
    (cellApp_pullIso_hom β (G.compArrows p q w) (G.compArrows_comp_s p q w)
      (G.compArrows_comp_t p q w) x).trans
        (arrowApp_congr β.hom (G.compArrows_app_apply p q w x) _ _)
  have h₂ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (x : Q.obj a.as) :=
    (cellApp_comp (pullIso β p rfl w).hom (pullIso β q rfl rfl).hom x).trans
      (congrArg₂ (· ≫ ·) (cellApp_pullIso_hom β p rfl w x) (cellApp_pullIso_hom β q rfl rfl x))
  exact ⟨fun e a x ↦ (h₁ x).symm.trans ((congrArg (cellApp · x) e).trans (h₂ x)),
    fun e ↦ hom_ext_cellApp fun a x ↦ (h₁ x).trans ((e x).trans (h₂ x).symm)⟩

end Pull

/-- Two commuting squares paste to a square along composites: if `k ≫ π₃ = π₁ ≫ k'` and `k'` is the
composite `f' ≫ g'`, then `k` and `f ≫ g` agree after composition with `π₃`. -/
private lemma comp_eq_comp_comp_of_paste {E : Type*} [Category* E] {A₁ A₂ A₃ B₁ B₂ B₃ : E}
    {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃} {k : A₁ ⟶ A₃} {f' : B₁ ⟶ B₂} {g' : B₂ ⟶ B₃} {k' : B₁ ⟶ B₃}
    {π₁ : A₁ ⟶ B₁} {π₂ : A₂ ⟶ B₂} {π₃ : A₃ ⟶ B₃} (hk : k ≫ π₃ = π₁ ≫ k') (hk' : k' = f' ≫ g')
    (hf : f ≫ π₂ = π₁ ≫ f') (hg : g ≫ π₃ = π₂ ≫ g') : k ≫ π₃ = (f ≫ g) ≫ π₃ := by
  rw [hk, hk', Category.assoc, hg, reassoc_of% hf]

variable {Q : Cᵒᵖ ⥤ Type w} {p q : Q ⟶ G.R} (w : p ≫ G.t = q ≫ G.s)

include w in
/-- The isomorphism of a limit of cocones satisfies the cocycle condition, for the pairs of arrows
which come from `Q`. The condition is an equation between modifications to the pullback of the limit
along `q ≫ G.t`, which holds after each projection since the cocones `D.obj j` satisfy it. -/
private lemma arrowApp_limitIso_c
    (hq : IsLimit ((precomp H (ofPresheafMap.{w'} (q ≫ G.t))).mapCone c))
    {a : LocallyDiscrete Cᵒᵖ} (x : Q.obj a.as) :
    arrowApp (limitIso hs ht).hom (G.c (p.app a.as x) (q.app a.as x)
        (ConcreteCategory.congr_hom (congr_app w a.as) x)) (G.s_c _ _ _) (G.t_c _ _ _) =
      arrowApp (limitIso hs ht).hom (p.app a.as x) rfl
          (ConcreteCategory.congr_hom (congr_app w a.as) x) ≫
        arrowApp (limitIso hs ht).hom (q.app a.as x) rfl rfl := by
  -- The projections carry the three isomorphisms `pullIso` of the limit to those of `D.obj j`. The
  -- pasting is a lemma because the objects of the diagram are `ofPresheafMap σ ≫ h` on one side and
  -- `(precomp H (ofPresheafMap σ)).obj h` on the other, which `rw` does not identify.
  refine (pullIso_compArrows_hom_eq_iff (limitIso hs ht) w).1 (hq.hom_ext fun j ↦ ?_) x
  have hj := (pullIso_compArrows_hom_eq_iff (D.obj j).iso w).2 fun _ _ ↦
    (D.obj j).arrowApp_c _ _ _ _ _ _ rfl
  have hπ := limitIso_hom_comp hs ht j
  exact comp_eq_comp_comp_of_paste (pullIso_hom_comp _ _ _ hπ) hj (pullIso_hom_comp _ _ _ hπ)
    (pullIso_hom_comp _ _ _ hπ)

variable (hpq : IsPullback p q G.t G.s)
  (hq : IsLimit ((precomp H (ofPresheafMap.{w'} (q ≫ G.t))).mapCone c))

/-- The cocone on a limit of the strong transformations underlying a diagram of cocones. -/
private noncomputable def limitPt : Cocone.{w'} G H where
  hom := c.pt
  iso := limitIso hs ht
  cellApp_c {a} r r' h := by
    obtain ⟨x, rfl, rfl⟩ : ∃ x : Q.obj a.as, p.app a.as x = r ∧ q.app a.as x = r' :=
      Types.exists_of_isPullback (hpq.map ((CategoryTheory.evaluation _ _).obj a.as)) r r' h
    rw [arrowApp_limitIso_c hs ht hpq.w hq x, arrowApp_def, arrowApp_rfl, objAppMap_rfl,
      Category.id_comp, Category.assoc]

/-- The cone of cocones on a limit `c` of the strong transformations underlying a diagram `D` of
cocones, if precomposition with the source and the target of the arrows, and with the target of the
second arrow of a composable pair, preserves the limit `c`. -/
noncomputable def limitCone : Cone D where
  pt := limitPt hs ht hpq hq
  π :=
    { app j :=
        { hom := c.π.app j
          comm r := (comp_precomp_map_eq_iff _ _ _).1 (limitIso_hom_comp hs ht j) r }
      naturality _ _ f := hom_ext (c.π.naturality f) }

/-- The underlying strong transformations of `limitCone` are the given limit cone. -/
@[simp]
lemma forget_mapCone_limitCone : (forget.{w'} G H).mapCone (limitCone hs ht hpq hq) = c :=
  (rfl)

section Lift

-- As above, the binders are variables to determine their universe levels first.
variable {e : ofPresheaf.{w'} G.X ⟶ H} {β : ofPresheafMap.{w'} G.s ≫ e ≅ ofPresheafMap.{w'} G.t ≫ e}
  {l : e ⟶ c.pt} {m : ∀ j, e ⟶ (D.obj j).hom}

/-- The diagram chase behind `comp_precomp_map_eq_of_isLimit`: two morphisms to the source of `π'`
agree after composition with `π'`. -/
private lemma comp_comp_eq_of_fac {E : Type*} [Category* E] {A A' A'' B B' B'' : E} {f : A ⟶ B}
    {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} {l : A ⟶ A'} {l' : B ⟶ B'} {π : A' ⟶ A''} {π' : B' ⟶ B''}
    {m : A ⟶ A''} {m' : B ⟶ B''} (h : l ≫ π = m) (h' : l' ≫ π' = m')
    (hm : f ≫ m' = m ≫ f'') (hπ : f' ≫ π' = π ≫ f'') : (f ≫ l') ≫ π' = (l ≫ f') ≫ π' := by
  rw [Category.assoc, h', hm, ← h, Category.assoc, Category.assoc, hπ]

/-- A morphism of strong transformations to a limit of cocones is compatible with the isomorphisms
if its composites with the projections are. -/
private lemma comp_precomp_map_eq_of_isLimit (hm : ∀ j, l ≫ c.π.app j = m j)
    (comm : ∀ j, β.hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map (m j) =
      (precomp H (ofPresheafMap.{w'} G.s)).map (m j) ≫ (D.obj j).iso.hom) :
    β.hom ≫ (precomp H (ofPresheafMap.{w'} G.t)).map l =
      (precomp H (ofPresheafMap.{w'} G.s)).map l ≫ (limitIso hs ht).hom :=
  ht.hom_ext fun j ↦ comp_comp_eq_of_fac
    (((precomp H (ofPresheafMap.{w'} G.s)).map_comp _ _).symm.trans (congrArg _ (hm j)))
    (((precomp H (ofPresheafMap.{w'} G.t)).map_comp _ _).symm.trans (congrArg _ (hm j)))
    (comm j) (limitIso_hom_comp hs ht j)

end Lift

/-- The cone `limitCone` is a limit. -/
noncomputable def isLimitLimitCone (hc : IsLimit c) : IsLimit (limitCone hs ht hpq hq) where
  lift s :=
    { hom := hc.lift ((forget.{w'} G H).mapCone s)
      comm {_} r := (comp_precomp_map_eq_iff _ _ _).1 (comp_precomp_map_eq_of_isLimit hs ht
        (β := s.pt.iso) (m := fun j ↦ (s.π.app j).hom) (hc.fac ((forget.{w'} G H).mapCone s))
          fun j ↦ (comp_precomp_map_eq_iff _ _ _).2 fun _ r ↦ (s.π.app j).comm r) r }
  fac s j := hom_ext (hc.fac ((forget.{w'} G H).mapCone s) j)
  uniq s m hm := hom_ext <| hc.uniq ((forget.{w'} G H).mapCone s) m.hom fun j ↦
    congrArg Hom.hom (hm j)

end Limit

section Instances

/-- In a bicategory, if `i` is an involution up to isomorphism and `i ≫ s ≅ t`, then precomposition
with `t` preserves the limits which precomposition with `s` preserves. -/
private lemma preservesLimit_precomp_of_involution {B : Type*} [Bicategory B] {a b c : B}
    {i : a ⟶ a} {s t : a ⟶ b} (e : i ≫ i ≅ 𝟙 a) (e' : i ≫ s ≅ t) {J : Type*} [Category* J]
    (K : J ⥤ (b ⟶ c)) [PreservesLimit K (precomp c s)] : PreservesLimit K (precomp c t) :=
  have : (precomp c i).IsEquivalence :=
    (Equivalence.mkOfAdjointifyCounit e.symm e).isEquivalence_precomp c
  let φ : precomp c s ⋙ precomp c i ≅ precomp c t :=
    (associatorNatIsoRight i s c).symm ≪≫ (precomposing a b c).mapIso e'
  preservesLimit_of_natIso K φ

/-- Precomposition with the target of the arrows preserves the limits which precomposition with the
source preserves: the target is the composite of the inverse, an involution, and the source. -/
private lemma preservesLimit_precomp_t {J : Type u₁} [Category.{v₁} J]
    (K : J ⥤ (ofPresheaf.{w'} G.X ⟶ H))
    [PreservesLimit K (precomp H (ofPresheafMap.{w'} G.s))] :
    PreservesLimit K (precomp H (ofPresheafMap.{w'} G.t)) :=
  preservesLimit_precomp_of_involution (i := ofPresheafMap.{w'} G.i)
    ((ofPresheafMapComp.{w'} G.i G.i).symm ≪≫ eqToIso (by rw [G.i_comp_i]) ≪≫
      ofPresheafMapId.{w'} G.R)
    ((ofPresheafMapComp.{w'} G.i G.s).symm ≪≫ eqToIso (by rw [G.i_comp_s])) K

variable {J : Type u₁} [Category.{v₁} J] (D : J ⥤ Cocone.{w'} G H)
  [HasLimit (D ⋙ forget.{w'} G H)]
  [PreservesLimit (D ⋙ forget.{w'} G H) (precomp H (ofPresheafMap.{w'} G.s))]
  {Q : Cᵒᵖ ⥤ Type w} {p q : Q ⟶ G.R} (hpq : IsPullback p q G.t G.s)
  [PreservesLimit (D ⋙ forget.{w'} G H) (precomp H (ofPresheafMap.{w'} (q ≫ G.t)))]

include hpq

/-- **Limits of cocones under a groupoid**: a diagram of cocones has a limit if the underlying
strong transformations have a limit which is preserved by precomposition with the source of the
arrows and with the target of the second arrow of a composable pair. -/
theorem hasLimit_of_preservesLimit : HasLimit D :=
  have := preservesLimit_precomp_t (D ⋙ forget.{w'} G H)
  ⟨⟨_, isLimitLimitCone (isLimitOfPreserves _ (limit.isLimit _))
    (isLimitOfPreserves _ (limit.isLimit _)) hpq (isLimitOfPreserves _ (limit.isLimit _))
      (limit.isLimit _)⟩⟩

/-- Under the hypotheses of `hasLimit_of_preservesLimit`, the limit of a diagram of cocones is the
limit of the underlying strong transformations. -/
theorem preservesLimit_forget : PreservesLimit D (forget.{w'} G H) :=
  have := preservesLimit_precomp_t (D ⋙ forget.{w'} G H)
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone (isLimitOfPreserves _ (limit.isLimit _))
    (isLimitOfPreserves _ (limit.isLimit _)) hpq (isLimitOfPreserves _ (limit.isLimit _))
      (limit.isLimit _)) (limit.isLimit _)

end Instances

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
