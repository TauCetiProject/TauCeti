/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Groupoid
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

import TauCeti.CategoryTheory.Category.Basic
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Torsors with an equivariant map

Let `G` be a sheaf of groups on a site `(C, J)` and `X` a sheaf of sets with an action of `G`
(`CategoryTheory.Sheaf.MulActionSheaf G`). Over `U : C`, a *torsor with a map to `X`* is a torsor
`P` under the restriction `G.over U` of `G` to the slice site, with a `G`-equivariant morphism of
sheaves `P ⟶ X.over U`. A morphism is a morphism of torsors that commutes with the maps to `X`. So
the category `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap X U` of these is the category of
costructured arrows from the functor `Torsor.toMulActionSheaf (G.over U)` to `X.over U`; it is a
groupoid, because torsors form one.

Restricting along `V ⟶ U` (`TorsorWithMap.overMapPullback`) makes these groupoids the fibres of a
pseudofunctor `MulActionSheaf.torsorWithMapPseudofunctor X`, which lies over the pseudofunctor of
torsors `CategoryTheory.Sheaf.torsorPseudofunctor G` by the strong transformation
`MulActionSheaf.torsorWithMapForget X` that forgets the map. Its pullback functors, unit and
composition isomorphisms are those of the pseudofunctor of torsors on the underlying torsors.

This is the site-theoretic analogue of the stack `[[X/G]]` of the Stacks Project, Section 95.15
(04UV), there for a group algebraic space over `B` acting on an algebraic space over `B`, for the
fppf topology. An object of `[[X/G]]` over `U` also includes a morphism `b : U ⟶ B`, and
`TorsorWithMap X U` is the analogue of the part of the fibre over a fixed `b`.

If `C : Type u` has pullbacks and morphisms in `Type v`, and the sheaves have values in
`Type (max u v w)`, the pseudofunctor is equivalent to the quotient stack `TauCeti.Stack.quotient`
of the action groupoid of `X`, the analogue of Proposition 95.15.3 (04WM);
this is proved in `TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor`.

The comparison of restricting with forgetting the map
(`TorsorWithMap.overMapPullbackCompToTorsor`), the pseudofunctor
`MulActionSheaf.torsorWithMapPseudofunctor` with the lemmas on its unit and
composition isomorphisms, and `MulActionSheaf.torsorWithMapForget` follow the constructions
`Torsor.overMapPullbackCompToSheaf`, `torsorPseudofunctor` and `torsorPseudofunctorForget` for
torsors, in `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap X U`: torsors under `G.over U` with an
  equivariant map to `X.over U`, a groupoid. For the trivial action on the terminal sheaf
  `MulActionSheaf.point G`, forgetting the map is an equivalence.
* `TorsorWithMap.injective_hom_hom_hom_app`: the map on sections is injective wherever the
  target action is free.
* `TorsorWithMap.mono_overMapPullback_obj_hom_hom_hom`: restriction preserves monicity of
  the underlying map of presheaves.
* `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap.trivial X x`: the trivial torsor with the orbit
  map of a section `x` of `X`. The morphisms from it to `A` are the sections of `A` with image `x`
  (`TorsorWithMap.trivialHomEquiv`); for `A = trivial X y` these are the sections `g` of `G` with
  `g • x = y` (`TorsorWithMap.trivialHomTrivialEquiv`). A torsor with a map whose torsor has a
  section is of this form (`TorsorWithMap.nonempty_trivial_iso_of_section`).
* `CategoryTheory.Sheaf.MulActionSheaf.trivialTorsorHomEquiv X U`: evaluation at the unit
  identifies equivariant maps from the trivial torsor over `U` to `X.over U` with sections
  of `X` over `U`, naturally in `X`.
* `CategoryTheory.Sheaf.MulActionSheaf.torsorWithMapPseudofunctor X`: the pseudofunctor
  `U ↦ TorsorWithMap X U`.
* `CategoryTheory.Sheaf.MulActionSheaf.torsorWithMapForget X`: the strong transformation to
  `torsorPseudofunctor G` that forgets the map.

## References

* [Stacks Project, Section 95.15](https://stacks.math.columbia.edu/tag/04UV)
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf

open Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  (X : MulActionSheaf G)

/-- The category of *torsors with a map to `X`* over `U`: torsors under the restriction `G.over U`
of `G` to the slice site, with a `G`-equivariant morphism of sheaves to the restriction `X.over U`
of `X`. Its morphisms are the morphisms of torsors that commute with the maps to `X`. This is the
site-theoretic analogue of the fibres of the stack `[[X/G]]` of the Stacks Project, Section 95.15
(04UV): there, for a group algebraic space over `B`, an object over `U` also includes a morphism
`b : U ⟶ B`, and the analogue is the part of the fibre over a fixed `b`. -/
abbrev TorsorWithMap (U : C) :=
  CostructuredArrow (Torsor.toMulActionSheaf (G.over U)) (X.over U)

namespace TorsorWithMap

variable {X} {U : C}

/-- Every morphism of torsors with a map to `X` is an isomorphism, since every morphism of torsors
is one. -/
instance : IsGroupoid (TorsorWithMap X U) :=
  inferInstanceAs (IsGroupoid (Comma _ _))

/-- Equivariance on the slice in terms of the original action on `X`. The type ascription
selects this action on the same section. -/
lemma map_smul_app {K : Sheaf J GrpCat.{w}} {i : K ⟶ G}
    (A : TorsorWithMap ((compHomFunctor i).obj X) U)
    (T : (Over U)ᵒᵖ) (k : (K.over U).obj.obj T)
    (p : A.left.sheaf.obj.obj T) :
    A.hom.hom.hom.app T (k • p) = i.hom.app (op T.unop.left) k •
      (show X.sheaf.obj.obj (op T.unop.left) from A.hom.hom.hom.app T p) := by
  rw [A.hom.map_smul, over_smul, compHomFunctor_obj_smul]

/-- A torsor map to an action free on sections over the given object is injective there. -/
lemma injective_hom_hom_hom_app (A : TorsorWithMap X U) (T : (Over U)ᵒᵖ)
    [IsCancelSMul (G.obj.obj (op T.unop.left)) (X.sheaf.obj.obj (op T.unop.left))] :
    Function.Injective (A.hom.hom.hom.app T) :=
  MulAction.injective_of_map_smul
    (M := (G.over U).obj.obj T) (N := G.obj.obj (op T.unop.left))
    (X := A.left.sheaf.obj.obj T) (Y := X.sheaf.obj.obj (op T.unop.left))
    (fun g ↦ g) (A.hom.hom.hom.app T) (fun _ _ h ↦ h) (A.hom.map_smul T)

/-- A torsor map to an action free on sections is monic on underlying presheaves. -/
lemma mono_hom_hom_hom (A : TorsorWithMap X U)
    [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)] :
    Mono A.hom.hom.hom :=
  (NatTrans.mono_iff_mono_app _).2 fun T ↦
    (mono_iff_injective _).2 (injective_hom_hom_hom_app A T)

variable {A B : TorsorWithMap X U}

/-- A morphism of torsors with a map to `X` commutes with the underlying morphisms of sheaves. -/
@[simp]
lemma left_hom_comp_hom_hom (f : A ⟶ B) : f.left.hom ≫ B.hom.hom = A.hom.hom :=
  congrArg Hom.hom (CostructuredArrow.w f)

/-- For an action free on sections, there is at most one morphism between two torsors with a map
to `X`, because the maps to `X` are monic. -/
instance [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)] :
    Quiver.IsThin (TorsorWithMap X U) := fun _ B ↦ ⟨fun f g ↦ by
  have := mono_hom_hom_hom B
  refine CostructuredArrow.hom_ext _ _ (Torsor.hom_ext (ObjectProperty.hom_ext _ ?_))
  rw [← cancel_mono B.hom.hom.hom, ← ObjectProperty.FullSubcategory.comp_hom,
    ← ObjectProperty.FullSubcategory.comp_hom, left_hom_comp_hom_hom, left_hom_comp_hom_hom]⟩

variable (X U) in
/-- Forgetting the map to `X`, a functor to torsors. -/
abbrev toTorsor : TorsorWithMap X U ⥤ Torsor (G.over U) :=
  CostructuredArrow.proj _ _

section Point

/-- **Torsors with a map to the point are torsors**: for the trivial action of `G` on the terminal
sheaf, forgetting the map is an equivalence. -/
instance (G : Sheaf J GrpCat.{w}) (U : C) : (toTorsor (point G) U).IsEquivalence where
  full := ⟨fun f ↦ ⟨CostructuredArrow.homMk f (Subsingleton.elim (α := _ ⟶ (point G).over U) _ _),
    rfl⟩⟩
  essSurj := ⟨fun P ↦ ⟨CostructuredArrow.mk (Y := P) (default : _ ⟶ (point G).over U),
    ⟨Iso.refl _⟩⟩⟩

end Point

variable {V W : C}

/-- The restriction of a torsor with a map to `X` along `a : V ⟶ U`: the restriction of the
torsor (`CategoryTheory.Sheaf.Torsor.overMapPullback`), with the restriction of the map, whose
target is `X.over V` by definition.

The body is exposed because the torsor of the restriction is, by definition, the restriction of
the torsor; the pseudofunctor of torsors with a map to `X` lies over that of torsors through it. -/
@[expose]
def overMapPullback (a : V ⟶ U) : TorsorWithMap X U ⥤ TorsorWithMap X V :=
  (toTorsor X U ⋙ Torsor.overMapPullback a).toCostructuredArrow _ _
    (fun A ↦ (MulActionSheaf.overMapPullback a).map A.hom) (fun {B _} f ↦ by
      refine hom_ext ((congrArg (· ≫ (J.overMapPullback (Type w) a).map B.hom.hom)
        (Torsor.overMapPullback_map_hom a f.left)).trans ?_)
      -- Restriction preserves the composite `f.left.hom ≫ B.hom.hom`, the map of the source of `f`.
      exact ((J.overMapPullback (Type w) a).map_comp _ _).symm.trans
        (congrArg (J.overMapPullback (Type w) a).map (left_hom_comp_hom_hom f)))

/-- The torsor of the restriction is the restriction of the torsor. -/
@[simp]
lemma overMapPullback_obj_left (a : V ⟶ U) (A : TorsorWithMap X U) :
    ((overMapPullback a).obj A).left = (Torsor.overMapPullback a).obj A.left :=
  (rfl)

/-- The map of the restriction is the restriction `MulActionSheaf.overMapPullback` of the map. -/
@[simp]
lemma overMapPullback_obj_hom (a : V ⟶ U) (A : TorsorWithMap X U) :
    ((overMapPullback a).obj A).hom = (MulActionSheaf.overMapPullback a).map A.hom :=
  (rfl)

/-- Restriction to a smaller slice preserves monicity of the underlying map of presheaves. -/
lemma mono_overMapPullback_obj_hom_hom_hom (a : V ⟶ U) (A : TorsorWithMap X U)
    [hA : Mono A.hom.hom.hom] : Mono ((overMapPullback a).obj A).hom.hom.hom := by
  rw [overMapPullback_obj_hom, MulActionSheaf.overMapPullback_map_hom]
  exact (NatTrans.mono_iff_mono_app _).2 fun T ↦
    (NatTrans.mono_iff_mono_app A.hom.hom.hom).1 hA ((Over.map a).op.obj T)

/-- The underlying morphism of torsors of the restriction of a morphism is the restriction of the
underlying morphism of torsors. -/
@[simp]
lemma overMapPullback_map_left (a : V ⟶ U) {A B : TorsorWithMap X U} (f : A ⟶ B) :
    ((overMapPullback a).map f).left = (Torsor.overMapPullback a).map f.left :=
  (rfl)

variable (X) in
/-- The restriction along an identity is the identity, through `Torsor.overMapPullbackId`. -/
def overMapPullbackId (U : C) : overMapPullback (X := X) (𝟙 U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A ↦ CostructuredArrow.isoMk ((Torsor.overMapPullbackId G U).app A.left)
    (hom_ext (by
      ext ⟨T⟩ p
      obtain ⟨Z, g, rfl⟩ := Over.mk_surjective T
      refine (congrArg (fun k ↦ A.hom.hom.hom.app _ (k.hom.app (op (Over.mk g)) p))
        (Torsor.overMapPullbackId_hom_app_hom U A.left)).trans ?_
      exact Sheaf.over_hom_app_map_apply_of_left_eq_id X.sheaf A.hom.hom
        ((Over.mapId U).inv.app (Over.mk g)) rfl p)))
    (fun f ↦ CostructuredArrow.hom_ext _ _ ((Torsor.overMapPullbackId G U).hom.naturality f.left))

variable (X) in
/-- The restriction along a composite `b ≫ a = ab` is the restriction along `a` followed by the
restriction along `b`, through `Torsor.overMapPullbackCompSymm`. -/
def overMapPullbackCompSymm (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    overMapPullback (X := X) ab ≅ overMapPullback a ⋙ overMapPullback b :=
  NatIso.ofComponents (fun A ↦ CostructuredArrow.isoMk
      ((Torsor.overMapPullbackCompSymm G a b ab h).app A.left) (hom_ext (by
        ext ⟨T⟩ p
        obtain ⟨Z, g, rfl⟩ := Over.mk_surjective T
        refine (congrArg (fun k ↦ A.hom.hom.hom.app _ (k.hom.app (op (Over.mk g)) p))
          (Torsor.overMapPullbackCompSymm_hom_app_hom a b ab h A.left)).trans ?_
        refine (congrArg (A.hom.hom.hom.app _) (ConcreteCategory.congr_hom
          (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h A.left.sheaf
            (Over.mk g)) p)).trans ?_
        exact Sheaf.over_hom_app_map_apply_of_left_eq_id X.sheaf A.hom.hom
          (Over.homMk (𝟙 Z) (by simp [← h]) :
            (Over.map a).obj ((Over.map b).obj (Over.mk g)) ⟶ (Over.map ab).obj (Over.mk g))
          rfl p)))
    (fun f ↦ CostructuredArrow.hom_ext _ _
      ((Torsor.overMapPullbackCompSymm G a b ab h).hom.naturality f.left))

@[simp]
lemma overMapPullbackId_hom_app_left (A : TorsorWithMap X U) :
    ((overMapPullbackId X U).hom.app A).left = (Torsor.overMapPullbackId G U).hom.app A.left :=
  (rfl)

@[simp]
lemma overMapPullbackCompSymm_hom_app_left (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (A : TorsorWithMap X U) :
    ((overMapPullbackCompSymm X a b ab h).hom.app A).left =
      (Torsor.overMapPullbackCompSymm G a b ab h).hom.app A.left :=
  (rfl)

@[simp]
lemma overMapPullbackId_inv_app_left (A : TorsorWithMap X U) :
    ((overMapPullbackId X U).inv.app A).left = (Torsor.overMapPullbackId G U).inv.app A.left :=
  (rfl)

@[simp]
lemma overMapPullbackCompSymm_inv_app_left (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (A : TorsorWithMap X U) :
    ((overMapPullbackCompSymm X a b ab h).inv.app A).left =
      (Torsor.overMapPullbackCompSymm G a b ab h).inv.app A.left :=
  (rfl)

/-- Restricting and then forgetting the map is forgetting the map and then restricting, through
identities. -/
def overMapPullbackCompToTorsor (a : V ⟶ U) :
    overMapPullback a ⋙ toTorsor X V ≅ toTorsor X U ⋙ Torsor.overMapPullback a :=
  Functor.toCostructuredArrowCompProj _ _ _ _ _

@[simp]
lemma overMapPullbackCompToTorsor_hom_app (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompToTorsor a).hom.app A = 𝟙 ((Torsor.overMapPullback a).obj A.left) :=
  (rfl)

@[simp]
lemma overMapPullbackCompToTorsor_inv_app (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompToTorsor a).inv.app A = 𝟙 ((Torsor.overMapPullback a).obj A.left) :=
  (rfl)

/-- The composition isomorphisms of the restriction are associative, as those of torsors are. -/
lemma overMapPullbackCompSymm_assoc {U₀ U₁ U₂ U₃ : C} (a : U₁ ⟶ U₀) (b : U₂ ⟶ U₁) (c : U₃ ⟶ U₂)
    (ab : U₂ ⟶ U₀) (bc : U₃ ⟶ U₁) (abc : U₃ ⟶ U₀) (hab : b ≫ a = ab) (hbc : c ≫ b = bc)
    (habc : c ≫ ab = abc) (A : TorsorWithMap X U₀) :
    (overMapPullbackCompSymm X ab c abc habc).hom.app A ≫
        (overMapPullback c).map ((overMapPullbackCompSymm X a b ab hab).hom.app A) =
      (overMapPullbackCompSymm X a bc abc (by rw [← hbc, Category.assoc, hab, habc])).hom.app A ≫
        (overMapPullbackCompSymm X b c bc hbc).hom.app ((overMapPullback a).obj A) :=
  CostructuredArrow.hom_ext _ _ (by
    simp only [CostructuredArrow.comp_left, overMapPullbackCompSymm_hom_app_left,
      overMapPullback_map_left]
    exact Torsor.overMapPullbackCompSymm_assoc a b c ab bc abc hab hbc habc A.left)

/-- The unit law of the composition isomorphisms of the restriction for a composite `a ≫ 𝟙 U`. -/
lemma overMapPullbackCompSymm_comp_id (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompSymm X (𝟙 U) a a (Category.comp_id a)).hom.app A ≫
      (overMapPullback a).map ((overMapPullbackId X U).hom.app A) = 𝟙 _ :=
  CostructuredArrow.hom_ext _ _ (by
    simp only [CostructuredArrow.comp_left, overMapPullbackCompSymm_hom_app_left,
      overMapPullback_map_left, overMapPullbackId_hom_app_left, CostructuredArrow.id_left]
    exact Torsor.overMapPullbackCompSymm_comp_id a A.left)

/-- The unit law of the composition isomorphisms of the restriction for a composite `𝟙 V ≫ a`. -/
lemma overMapPullbackCompSymm_id_comp (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompSymm X a (𝟙 V) a (Category.id_comp a)).hom.app A ≫
      (overMapPullbackId X V).hom.app ((overMapPullback a).obj A) = 𝟙 _ :=
  CostructuredArrow.hom_ext _ _ (by
    simp only [CostructuredArrow.comp_left, overMapPullbackCompSymm_hom_app_left,
      overMapPullbackId_hom_app_left, CostructuredArrow.id_left]
    exact Torsor.overMapPullbackCompSymm_id_comp a A.left)

section Trivial

variable {U : C}

variable (X) in
/-- The trivial torsor under `G.over U` with the orbit map of a section `x` of `X` over `U`, which
sends a section `g` over `T` to `g • x|_T`. These are the torsors with a map to `X` that come from
the sections of `X`.

The body is exposed so that the torsor of `trivial X x` is the trivial torsor by definition, whose
sections are those of `G`. -/
@[expose] def trivial (x : X.sheaf.obj.obj (op U)) : TorsorWithMap X U :=
  CostructuredArrow.mk (Y := Torsor.trivial (G.over U))
    { hom := ObjectProperty.homMk
        { app T := ↾fun g : G.obj.obj (op T.unop.left) ↦ g • X.sheaf.obj.map T.unop.hom.op x
          naturality T T' f := by
            ext (g : G.obj.obj (op T.unop.left))
            refine (congrArg (G.obj.map f.unop.left.op g • ·) ?_).trans
              (X.map_smul f.unop.left.op g _).symm
            rw [← Functor.map_comp_apply, ← op_comp, Over.w f.unop] }
      map_smul _ g p := mul_smul g p _ }

/-- The torsor of `trivial X x` is the trivial torsor. -/
@[simp]
lemma trivial_left (x : X.sheaf.obj.obj (op U)) :
    (trivial X x).left = Torsor.trivial (G.over U) :=
  (rfl)

/-- The map of `trivial X x` sends a section `g` over `T` to `g • x|_T`. -/
@[simp]
lemma trivial_hom_hom_hom_app (x : X.sheaf.obj.obj (op U)) (T : (Over U)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    dsimp% only [Torsor.toMulActionSheaf_obj_sheaf] (trivial X x).hom.hom.hom.app T g =
      g • X.sheaf.obj.map T.unop.hom.op x :=
  (rfl)

/-- Morphisms from `trivial X x` agree if they agree on the sections of `G`. -/
private lemma trivial_hom_ext {x : X.sheaf.obj.obj (op U)} {A : TorsorWithMap X U}
    {f f' : trivial X x ⟶ A}
    (h : ∀ (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)),
      f.left.hom.hom.app T p = f'.left.hom.hom.app T p) : f = f' :=
  CostructuredArrow.hom_ext _ _ (Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun T ↦ ConcreteCategory.hom_ext _ _ (h T)))))

/-- If the image of `s` in `X` is `x`, the morphism of torsors given by `s` commutes with the orbit
map of `x`. -/
private lemma map_trivialHomEquivOfIsTerminal_symm_comp_hom (x : X.sheaf.obj.obj (op U))
    (A : TorsorWithMap X U) (s : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U))))
    (hs : A.hom.hom.hom.app _ s = x) :
    (Torsor.toMulActionSheaf _).map
        ((A.left.trivialHomEquivOfIsTerminal Over.mkIdTerminal).symm s) ≫ A.hom =
      (trivial X x).hom := by
  refine hom_ext ?_
  ext T (p : G.obj.obj (op T.unop.left))
  have hT : (Over.mkIdTerminal.from T.unop).left = T.unop.hom := by simp
  refine (congrArg (A.hom.hom.hom.app T)
    (A.left.trivialHomEquivOfIsTerminal_symm_apply_hom_hom_app Over.mkIdTerminal s T p)).trans
    ((A.hom.map_smul T p _).trans (Eq.trans ?_ (trivial_hom_hom_hom_app x T p).symm))
  refine congrArg (fun y : X.sheaf.obj.obj (op T.unop.left) ↦ p • y)
    ((NatTrans.naturality_apply A.hom.hom.hom (Over.mkIdTerminal.from T.unop).op s).trans
      ((congrArg _ hs).trans ((Sheaf.over_obj_map_apply X.sheaf _ _).trans ?_)))
  exact congrArg (fun a : T.unop.left ⟶ U ↦ X.sheaf.obj.map a.op x) hT

/-- **Morphisms out of a trivial torsor with a map**: the morphisms `trivial X x ⟶ A` are the
sections `s` of the torsor of `A` over the terminal object `Over.mk (𝟙 U)` whose image in `X` is
`x`. A morphism goes to the image of the unit section, and `s` gives `p ↦ p • s`. On the underlying
torsors this is `Torsor.trivialHomEquivOfIsTerminal`. -/
def trivialHomEquiv (x : X.sheaf.obj.obj (op U)) (A : TorsorWithMap X U) :
    (trivial X x ⟶ A) ≃
      {s : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U))) // A.hom.hom.hom.app _ s = x} where
  toFun f := ⟨f.left.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)),
    (congrArg (fun φ : (trivial X x).left.sheaf ⟶ (X.over U).sheaf ↦
      φ.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))) (left_hom_comp_hom_hom f)).trans
        ((trivial_hom_hom_hom_app x _ _).trans ((one_smul (G.obj.obj (op U))
          (show X.sheaf.obj.obj (op U) from X.sheaf.obj.map (𝟙 U).op x)).trans
            (Functor.map_id_apply X.sheaf.obj (op U) x)))⟩
  invFun s := CostructuredArrow.homMk
    ((A.left.trivialHomEquivOfIsTerminal Over.mkIdTerminal).symm s.val)
    (map_trivialHomEquivOfIsTerminal_symm_comp_hom x A s.val s.property)
  left_inv f := CostructuredArrow.hom_ext _ _ ((Equiv.symm_apply_eq _).2
    (Torsor.trivialHomEquivOfIsTerminal_apply A.left Over.mkIdTerminal f.left).symm)
  right_inv s := Subtype.ext
    ((Torsor.trivialHomEquivOfIsTerminal_apply A.left Over.mkIdTerminal _).symm.trans
      (Equiv.apply_symm_apply _ s.val))

/-- The section given by a morphism `f` out of `trivial X x` is the image under `f` of the unit
section over the terminal object `Over.mk (𝟙 U)`. -/
@[simp]
lemma trivialHomEquiv_apply_coe (x : X.sheaf.obj.obj (op U)) (A : TorsorWithMap X U)
    (f : trivial X x ⟶ A) :
    (trivialHomEquiv x A f : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U)))) =
      f.left.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)) :=
  (rfl)

/-- The morphism given by a section `s` of `A` sends a section `p` of `G` over `T` to `p • s|_T`. -/
@[simp]
lemma trivialHomEquiv_symm_apply_left_hom_hom_app (x : X.sheaf.obj.obj (op U))
    (A : TorsorWithMap X U)
    (s : {s : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U))) // A.hom.hom.hom.app _ s = x})
    (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    ((trivialHomEquiv x A).symm s).left.hom.hom.app T p =
      HSMul.hSMul (α := (G.over U).obj.obj T) (β := A.left.sheaf.obj.obj T) p
        (A.left.sheaf.obj.map (Over.mkIdTerminal.from T.unop).op s.val) :=
  A.left.trivialHomEquivOfIsTerminal_symm_apply_hom_hom_app Over.mkIdTerminal s.val T p

/-- The image in `X` of a section `s` of the trivial torsor with the orbit map of `y` is `x` if and
only if `s⁻¹ • x = y`. -/
private lemma trivial_hom_hom_hom_app_eq_iff {x y : X.sheaf.obj.obj (op U)}
    (s : G.obj.obj (op U)) :
    (trivial X y).hom.hom.hom.app (op (Over.mk (𝟙 U))) s = x ↔ s⁻¹ • x = y := by
  have h : (trivial X y).hom.hom.hom.app (op (Over.mk (𝟙 U))) s = s • y :=
    (trivial_hom_hom_hom_app y (op (Over.mk (𝟙 U))) s).trans
      (congrArg (fun z : X.sheaf.obj.obj (op U) ↦ s • z) (Functor.map_id_apply X.sheaf.obj _ y))
  have h' : s⁻¹ • x = y ↔ x = s • y := inv_smul_eq_iff
  exact (Eq.congr_left h).trans (eq_comm.trans h'.symm)

variable (X) in
/-- The morphisms `trivial X x ⟶ trivial X y` are the sections `g` of `G` over `U` with
`g • x = y`: this is `trivialHomEquiv` for the section `g⁻¹` of the trivial torsor. -/
def trivialHomTrivialEquiv (x y : X.sheaf.obj.obj (op U)) :
    (trivial X x ⟶ trivial X y) ≃ {g : G.obj.obj (op U) // g • x = y} :=
  (trivialHomEquiv x (trivial X y)).trans
    ((Equiv.inv (G.obj.obj (op U))).subtypeEquiv trivial_hom_hom_hom_app_eq_iff)

/-- The section given by a morphism `f` is the inverse of the image under `f` of the unit section
over the terminal object `Over.mk (𝟙 U)`. -/
lemma trivialHomTrivialEquiv_apply_coe (x y : X.sheaf.obj.obj (op U))
    (f : trivial X x ⟶ trivial X y) :
    (trivialHomTrivialEquiv X x y f : G.obj.obj (op U)) =
      (show G.obj.obj (op U) from
        f.left.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)))⁻¹ :=
  (rfl)

/-- The morphism `trivial X x ⟶ trivial X y` given by a section `g` of `G` over `U` with
`g • x = y`: the right multiplication by the restrictions of `g⁻¹`
(`trivialHom_left_hom_hom_app`). -/
def trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U)) (h : g • x = y) :
    trivial X x ⟶ trivial X y :=
  (trivialHomTrivialEquiv X x y).symm ⟨g, h⟩

/-- The morphism given by a section `g` with `g • x = y` is `trivialHom`. -/
@[simp]
lemma trivialHomTrivialEquiv_symm_apply (x y : X.sheaf.obj.obj (op U))
    (g : {g : G.obj.obj (op U) // g • x = y}) :
    (trivialHomTrivialEquiv X x y).symm g = trivialHom g.val g.property :=
  (rfl)

/-- The morphism `trivialHom g h` is the right multiplication by the restrictions of `g⁻¹`. -/
@[simp]
lemma trivialHom_left_hom_hom_app {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    (trivialHom g h).left.hom.hom.app T p = p * G.obj.map T.unop.hom.op g⁻¹ := by
  have hT : (Over.mkIdTerminal.from T.unop).left = T.unop.hom := by simp
  exact (trivialHomEquiv_symm_apply_left_hom_hom_app x (trivial X y)
    ⟨(g⁻¹ : G.obj.obj (op U)), (trivial_hom_hom_hom_app_eq_iff _).2 (by rwa [inv_inv])⟩ T p).trans
      (congrArg (fun a : T.unop.left ⟶ U ↦ p * G.obj.map a.op g⁻¹) hT)

/-- The morphism of torsors of `trivialHom g h` is the endomorphism of the trivial torsor given by
`g`. -/
lemma trivialHom_left {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) :
    (trivialHom g h).left = ((Torsor.trivialOverEndEquiv G U).symm g).asHom :=
  Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ (trivialHom_left_hom_hom_app g h T p).trans
      (Torsor.trivialOverEndEquiv_symm_apply_asHom_hom_hom_app g T p).symm)))

/-- The morphism of `trivialHom` for the unit is the identity. -/
@[simp]
lemma trivialHom_one (x : X.sheaf.obj.obj (op U)) : trivialHom (1 : G.obj.obj (op U))
    (one_smul _ x) = 𝟙 (trivial X x) :=
  CostructuredArrow.hom_ext _ _ ((trivialHom_left _ _).trans
    (congrArg End.asHom (map_one (Torsor.trivialOverEndEquiv G U).symm)))

/-- The morphisms `trivialHom` compose by multiplication, in the opposite order. -/
@[reassoc (attr := simp)]
lemma trivialHom_comp {x y z : X.sheaf.obj.obj (op U)} (g g' : G.obj.obj (op U)) (h : g • x = y)
    (h' : g' • y = z) :
    trivialHom g h ≫ trivialHom g' h' = trivialHom (g' * g) (by rw [mul_smul, h, h']) :=
  CostructuredArrow.hom_ext _ _ ((congrArg₂ (· ≫ ·) (trivialHom_left g h)
    (trivialHom_left g' h')).trans ((congrArg End.asHom
      (map_mul (Torsor.trivialOverEndEquiv G U).symm g' g)).symm.trans (trivialHom_left _ _).symm))

/-- The section given by `trivialHom g h` is `g`. -/
@[simp]
lemma trivialHomTrivialEquiv_trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) : (trivialHomTrivialEquiv X x y (trivialHom g h) : G.obj.obj (op U)) = g :=
  congrArg Subtype.val ((trivialHomTrivialEquiv X x y).apply_symm_apply ⟨g, h⟩)

/-- Two morphisms `trivialHom` given by equal sections are equal. -/
lemma trivialHom_congr {x y : X.sheaf.obj.obj (op U)} {g g' : G.obj.obj (op U)} (h : g • x = y)
    (h' : g' • x = y) (e : g = g') : trivialHom g h = trivialHom g' h' := by
  subst e
  rfl

/-- The restriction of `trivial X x` along `a : V ⟶ U` is `trivial X y` for `y = x|_V`, through
the identification `Torsor.restrictTrivialIso` of the trivial torsor under `G.over V` with the
restriction of that under `G.over U`, which is the identity on sections
(`trivialOverMapPullbackIso_hom_left_hom_hom_app`). -/
def trivialOverMapPullbackIso (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) :
    trivial X y ≅ (overMapPullback a).obj (trivial X x) :=
  CostructuredArrow.isoMk (Torsor.restrictTrivialIso (J.over V) (Over.map a) (G.over U)).symm
    (hom_ext (by
      ext T (g : G.obj.obj (op T.unop.left))
      refine (congrArg (((overMapPullback a).obj (trivial X x)).hom.hom.hom.app T)
        (Torsor.restrictTrivialIso_inv_hom_hom_app (J.over V) (Over.map a) (G := G.over U) T
          g)).trans ?_
      refine (trivial_hom_hom_hom_app x (op ((Over.map a).obj T.unop)) g).trans
        (Eq.trans ?_ (trivial_hom_hom_hom_app y T g).symm)
      rw [← h, ← Functor.map_comp_apply, ← op_comp, Over.map_obj_hom]))

/-- The isomorphism `trivialOverMapPullbackIso` is the identity on sections. -/
@[simp]
lemma trivialOverMapPullbackIso_hom_left_hom_hom_app (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) (T : (Over V)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    (trivialOverMapPullbackIso a x y h).hom.left.hom.hom.app T g = g :=
  Torsor.restrictTrivialIso_inv_hom_hom_app (J.over V) (Over.map a) (G := G.over U) T g

/-- The inverse of the isomorphism `trivialOverMapPullbackIso` is the identity on sections. -/
@[simp]
lemma trivialOverMapPullbackIso_inv_left_hom_hom_app (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) (T : (Over V)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    (trivialOverMapPullbackIso a x y h).inv.left.hom.hom.app T g = g :=
  Torsor.restrictTrivialIso_hom_hom_app (J.over V) (Over.map a) (G := G.over U) T g

/-- On the sections of a trivial torsor, a composite of morphisms is the composite of the functions
on sections. -/
private lemma trivial_comp_left_hom_hom_app {x : X.sheaf.obj.obj (op U)} {A B : TorsorWithMap X U}
    (f : trivial X x ⟶ A) (f' : A ⟶ B) (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    (f ≫ f').left.hom.hom.app T p = f'.left.hom.hom.app T (f.left.hom.hom.app T p) :=
  rfl

/-- The restriction of `trivialHom g h` along `a` is the right multiplication by the restrictions of
`g⁻¹`. -/
private lemma overMapPullback_map_trivialHom_left_hom_hom_app (a : V ⟶ U)
    {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U)) (h : g • x = y) (T : (Over V)ᵒᵖ)
    (p : G.obj.obj (op T.unop.left)) :
    ((overMapPullback a).map (trivialHom g h)).left.hom.hom.app T p =
      p * G.obj.map T.unop.hom.op (G.obj.map a.op g⁻¹) := by
  rw [← Functor.map_comp_apply, ← op_comp, ← Over.map_obj_hom]
  exact (Torsor.overMapPullback_map_hom_hom_app a (trivialHom g h).left T p).trans
    (trivialHom_left_hom_hom_app g h (op ((Over.map a).obj T.unop)) p)

/-- The restriction of `trivialOverMapPullbackIso` along `b` is the identity on sections. -/
private lemma overMapPullback_map_trivialOverMapPullbackIso_hom_left_hom_hom_app (a : V ⟶ U)
    (b : W ⟶ V) (x : X.sheaf.obj.obj (op U)) (y : X.sheaf.obj.obj (op V))
    (h : X.sheaf.obj.map a.op x = y) (T : (Over W)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    ((overMapPullback b).map (trivialOverMapPullbackIso a x y h).hom).left.hom.hom.app T p = p :=
  (Torsor.overMapPullback_map_hom_hom_app b (trivialOverMapPullbackIso a x y h).hom.left T p).trans
    (trivialOverMapPullbackIso_hom_left_hom_hom_app a x y h (op ((Over.map b).obj T.unop)) p)

/-- The isomorphisms `trivialOverMapPullbackIso` are natural: they carry the restriction of
`trivialHom g` along `a : V ⟶ U` to `trivialHom` of the restriction of `g`. -/
@[reassoc]
lemma trivialHom_comp_trivialOverMapPullbackIso_hom (a : V ⟶ U) {x y : X.sheaf.obj.obj (op U)}
    {x' y' : X.sheaf.obj.obj (op V)} (hx : X.sheaf.obj.map a.op x = x')
    (hy : X.sheaf.obj.map a.op y = y') (g : G.obj.obj (op U)) (h : g • x = y) :
    trivialHom (G.obj.map a.op g) (by rw [← hx, ← hy, ← h, X.map_smul]) ≫
        (trivialOverMapPullbackIso a y y' hy).hom =
      (trivialOverMapPullbackIso a x x' hx).hom ≫ (overMapPullback a).map (trivialHom g h) :=
  trivial_hom_ext fun T p ↦ by
    simp only [trivial_comp_left_hom_hom_app, trivialOverMapPullbackIso_hom_left_hom_hom_app,
      trivialHom_left_hom_hom_app, overMapPullback_map_trivialHom_left_hom_hom_app, map_inv]
    -- The two sides agree, as sections of `G` and of its restriction.
    rfl

/-- The unit coherence of `trivialOverMapPullbackIso`: restricting `trivial X x` along the
identity and then applying `overMapPullbackId` is `trivialHom 1`. -/
lemma trivialOverMapPullbackIso_hom_comp_overMapPullbackId_hom_app (x y : X.sheaf.obj.obj (op U))
    (h : X.sheaf.obj.map (𝟙 U).op x = y) :
    (trivialOverMapPullbackIso (𝟙 U) x y h).hom ≫ (overMapPullbackId X U).hom.app (trivial X x) =
      trivialHom 1 (by rw [one_smul, ← h, op_id, Functor.map_id_apply]) :=
  trivial_hom_ext (A := trivial X x) fun T p ↦ by
    simp only [trivialHom_left_hom_hom_app, inv_one, map_one, mul_one,
      trivial_comp_left_hom_hom_app, trivialOverMapPullbackIso_hom_left_hom_hom_app]
    exact Torsor.overMapPullbackId_hom_app_trivial_hom_hom_app U T p

/-- The composition coherence of `trivialOverMapPullbackIso`: restricting `trivial X x` along a
composite `b ≫ a` and then applying `overMapPullbackCompSymm` is restricting it along `a` and
then along `b`, after `trivialHom 1`. -/
lemma trivialOverMapPullbackIso_hom_comp_overMapPullbackCompSymm_hom_app (a : V ⟶ U) (b : W ⟶ V)
    (x : X.sheaf.obj.obj (op U)) (y : X.sheaf.obj.obj (op V)) (z z' : X.sheaf.obj.obj (op W))
    (hy : X.sheaf.obj.map a.op x = y) (hz : X.sheaf.obj.map (b ≫ a).op x = z)
    (hz' : X.sheaf.obj.map b.op y = z') :
    (trivialOverMapPullbackIso (b ≫ a) x z hz).hom ≫
        (overMapPullbackCompSymm X a b (b ≫ a) rfl).hom.app (trivial X x) =
      trivialHom 1 (by rw [one_smul, ← hz, ← hz', ← hy, op_comp, Functor.map_comp_apply]) ≫
        (trivialOverMapPullbackIso b y z' hz').hom ≫
          (overMapPullback b).map (trivialOverMapPullbackIso a x y hy).hom :=
  trivial_hom_ext fun T p ↦ by
    simp only [trivial_comp_left_hom_hom_app, trivialOverMapPullbackIso_hom_left_hom_hom_app,
      trivialHom_left_hom_hom_app, inv_one, map_one, mul_one]
    exact (Torsor.overMapPullbackCompSymm_hom_app_trivial_hom_hom_app a b (b ≫ a) rfl T p).trans
      (overMapPullback_map_trivialOverMapPullbackIso_hom_left_hom_hom_app a b x y hy T p).symm

/-- A torsor with a map to `X` that has a section `s` over the terminal object `Over.mk (𝟙 U)` is
the trivial torsor with the orbit map of the image of `s` in `X`, by `trivialHomEquiv`. -/
lemma nonempty_trivial_iso_of_section (A : TorsorWithMap X U)
    (s : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U)))) :
    Nonempty (trivial X (show X.sheaf.obj.obj (op U) from A.hom.hom.hom.app _ s) ≅ A) :=
  let f := (trivialHomEquiv _ A).symm ⟨s, rfl⟩
  have := IsGroupoid.all_isIso f
  ⟨asIso f⟩

end Trivial

end TorsorWithMap

section TrivialTorsorHomEquiv

variable (U : C)

local notation "A" => Torsor.toMulActionSheaf (G.over U)

/-- Evaluation at the unit identifies equivariant maps from the trivial torsor over
`U` to `X.over U` with sections of `X` over `U`. The inverse takes the orbit map. -/
def trivialTorsorHomEquiv :
    ((A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) ≃
      X.sheaf.obj.obj (op U) where
  toFun f := f.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))
  invFun x := (TorsorWithMap.trivial X x).hom
  left_inv f := by
    let B : TorsorWithMap X U := CostructuredArrow.mk (Y := Torsor.trivial (G.over U)) f
    let x : X.sheaf.obj.obj (op U) :=
      B.hom.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))
    let i : TorsorWithMap.trivial X x ⟶ B :=
      (TorsorWithMap.trivialHomEquiv x B).symm ⟨(1 : G.obj.obj (op U)), rfl⟩
    have hi : i.left = 𝟙 (Torsor.trivial (G.over U)) := by
      apply ((Torsor.trivial (G.over U)).trivialHomEquivOfIsTerminal Over.mkIdTerminal).injective
      refine (Torsor.trivialHomEquivOfIsTerminal_apply (Torsor.trivial (G.over U))
        Over.mkIdTerminal i.left).trans (Eq.trans ?_
          (Torsor.trivialHomEquivOfIsTerminal_apply (Torsor.trivial (G.over U))
            Over.mkIdTerminal (𝟙 _)).symm)
      refine (TorsorWithMap.trivialHomEquiv_apply_coe x B i).symm.trans ?_
      exact congrArg Subtype.val ((TorsorWithMap.trivialHomEquiv x B).apply_symm_apply
        ⟨(1 : G.obj.obj (op U)), rfl⟩)
    have h := CostructuredArrow.w i
    -- The endpoints of i.left reduce to the trivial torsor through CostructuredArrow.mk.
    erw [hi, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm
  right_inv x := by
    exact (TorsorWithMap.trivial_hom_hom_hom_app x (op (Over.mk (𝟙 U))) 1).trans
      ((one_smul (G.obj.obj (op U)) (X.sheaf.obj.map (𝟙 (op U)) x)).trans
        (Functor.map_id_apply X.sheaf.obj _ x))

/-- Evaluation uses the unit of the trivial torsor over the identity of `U`. -/
-- Keep the equivalence intact for naturality and cancellation.
lemma trivialTorsorHomEquiv_apply
    (f : (A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) :
    trivialTorsorHomEquiv X U f =
      f.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)) :=
  (rfl)

/-- A section gives its orbit map on the trivial torsor. -/
-- Keep the inverse intact so simp can cancel the equivalence.
lemma trivialTorsorHomEquiv_symm_apply (x : X.sheaf.obj.obj (op U)) :
    (trivialTorsorHomEquiv X U).symm x = (TorsorWithMap.trivial X x).hom :=
  (rfl)

variable {X U}

/-- Evaluation on the trivial torsor commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma trivialTorsorHomEquiv_naturality {Y : MulActionSheaf G} (k : X ⟶ Y)
    (f : (A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) :
    trivialTorsorHomEquiv Y U (f ≫ (overFunctor U).map k) =
      k.hom.hom.app (op U) (trivialTorsorHomEquiv X U f) := by
  rw [trivialTorsorHomEquiv_apply, trivialTorsorHomEquiv_apply]
  -- Restriction along the forgetful functor evaluates k at the domain of the identity.
  exact (rfl)

end TrivialTorsorHomEquiv

open TorsorWithMap

/-- **The pseudofunctor of torsors with a map to `X`**: its fibre over `U` is the groupoid of
torsors under `G.over U` with an equivariant map to `X.over U`, and its pullback along `V ⟶ U` is
the restriction `TorsorWithMap.overMapPullback`. It lies over the pseudofunctor of torsors
(`MulActionSheaf.torsorWithMapForget`). -/
-- The body is exposed so that the fibre over `U` is definitionally `TorsorWithMap X U.as.unop`.
@[expose] def torsorWithMapPseudofunctor :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v w, max u v (w + 1)} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun U ↦ Cat.of (TorsorWithMap X U.unop))
    (fun f ↦ TorsorWithMap.overMapPullback f.unop)
    (fun U ↦ TorsorWithMap.overMapPullbackId X U.unop)
    (fun f g fg h ↦ TorsorWithMap.overMapPullbackCompSymm X f.unop g.unop fg.unop (by simp [← h]))
    (fun f g h fg gh fgh hfg hgh hfgh A ↦ TorsorWithMap.overMapPullbackCompSymm_assoc f.unop
      g.unop h.unop fg.unop gh.unop fgh.unop (Quiver.Hom.op_inj hfg) (Quiver.Hom.op_inj hgh)
      (Quiver.Hom.op_inj hfgh) A)
    (fun f A ↦ TorsorWithMap.overMapPullbackCompSymm_comp_id f.unop A)
    (fun f A ↦ TorsorWithMap.overMapPullbackCompSymm_id_comp f.unop A)

/-- The fibre over `U` is the groupoid of torsors under `G.over U` with a map to `X.over U`. -/
@[simp]
lemma torsorWithMapPseudofunctor_obj (U : LocallyDiscrete Cᵒᵖ) :
    (torsorWithMapPseudofunctor X).obj U = Cat.of (TorsorWithMap X U.as.unop) :=
  (rfl)

instance (U : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((torsorWithMapPseudofunctor X).obj U) :=
  inferInstanceAs (IsGroupoid (TorsorWithMap X U.as.unop))

/-- The pullback functors are the restrictions of torsors with a map to `X`. -/
@[simp]
lemma torsorWithMapPseudofunctor_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((torsorWithMapPseudofunctor X).map f).toFunctor = TorsorWithMap.overMapPullback f.as.unop :=
  (rfl)

/-- The pullback of a morphism of torsors with a map to `X` lies over the pullback of its
underlying morphism of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_map_toFunctor_map_left {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {A B : TorsorWithMap X U.as.unop} (φ : A ⟶ B) :
    (((torsorWithMapPseudofunctor X).map f).toFunctor.map φ).left =
      ((torsorPseudofunctor G).map f).toFunctor.map φ.left :=
  (rfl)

/-- The unit isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapId_hom_app_left (U : LocallyDiscrete Cᵒᵖ)
    (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapId U).hom.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapId U).hom.toNatTrans.app A.left :=
  (rfl)

/-- The inverses of the unit isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapId_inv_app_left (U : LocallyDiscrete Cᵒᵖ)
    (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapId U).inv.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapId U).inv.toNatTrans.app A.left :=
  (rfl)

/-- The composition isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp'_hom_app_left {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp' f g fg h).hom.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapComp' f g fg h).hom.toNatTrans.app A.left := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The inverses of the composition isomorphisms lie over those of the pseudofunctor of
torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp'_inv_app_left {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp' f g fg h).inv.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapComp' f g fg h).inv.toNatTrans.app A.left := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The ordinary composition isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp_hom_app_left {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp f g).hom.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapComp f g).hom.toNatTrans.app A.left := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorWithMapPseudofunctor_mapComp'_hom_app_left X f g (f ≫ g) rfl A

/-- The inverses of the ordinary composition isomorphisms lie over those of the pseudofunctor of
torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp_inv_app_left {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp f g).inv.toNatTrans.app A).left =
      ((torsorPseudofunctor G).mapComp f g).inv.toNatTrans.app A.left := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorWithMapPseudofunctor_mapComp'_inv_app_left X f g (f ≫ g) rfl A

/-- **Forgetting the map to `X`**: the strong transformation from the pseudofunctor of torsors
with a map to `X` to the pseudofunctor of torsors, with identity naturality isomorphisms. -/
-- The body is exposed so that the components send a torsor with a map to its torsor by definition,
-- which the descent data of torsors with a map use.
@[expose] def torsorWithMapForget :
    torsorWithMapPseudofunctor X ⟶ torsorPseudofunctor G :=
  Pseudofunctor.StrongTrans.ofComponents (F := torsorWithMapPseudofunctor X)
    (H := torsorPseudofunctor G)
    (fun U ↦ toTorsor X U.as.unop)
    (by intro _ _ f; exact overMapPullbackCompToTorsor f.as.unop)
    (fun U A ↦ by
      rw [overMapPullbackCompToTorsor_hom_app _ A]
      exact (Category.id_comp _).trans (torsorWithMapPseudofunctor_mapId_hom_app_left X U A).symm)
    (fun f g A ↦ by
      -- The naturality isomorphisms are identities.
      refine Category.comp_eq_comp_comp_of_eq_id (overMapPullbackCompToTorsor_hom_app _ A)
        (overMapPullbackCompToTorsor_hom_app _ _) ?_
        (torsorWithMapPseudofunctor_mapComp_hom_app_left X f g A)
      rw [overMapPullbackCompToTorsor_hom_app _ A]
      exact Functor.map_id _ _)

/-- The components of the forgetful strong transformation send a torsor with a map to `X` to its
torsor. -/
@[simp]
lemma torsorWithMapForget_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorWithMapForget X).app U).toFunctor = toTorsor X U.as.unop :=
  (rfl)

/-- The naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorWithMapForget_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapForget X).naturality f).hom.toNatTrans.app A =
      𝟙 ((Torsor.overMapPullback f.as.unop).obj A.left) :=
  (rfl)

/-- The inverse naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorWithMapForget_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapForget X).naturality f).inv.toNatTrans.app A =
      𝟙 ((Torsor.overMapPullback f.as.unop).obj A.left) :=
  (rfl)

/-- Forgetting the maps to `X` sends a morphism between restrictions of torsors with a map to its
underlying morphism of torsors, since the naturality isomorphisms of `torsorWithMapForget` are
identities. -/
@[simp]
lemma torsorWithMapForget_mapPullHom {X₁ X₂ Z : C}
    {A : (torsorWithMapPseudofunctor X).obj (.mk (op X₁))}
    {B : (torsorWithMapPseudofunctor X).obj (.mk (op X₂))} {f₁ : Z ⟶ X₁} {f₂ : Z ⟶ X₂}
    (φ : ((torsorWithMapPseudofunctor X).map f₁.op.toLoc).toFunctor.obj A ⟶
      ((torsorWithMapPseudofunctor X).map f₂.op.toLoc).toFunctor.obj B) :
    (torsorWithMapForget X).mapPullHom φ = φ.left := by
  rw [Pseudofunctor.StrongTrans.mapPullHom_def,
    torsorWithMapForget_naturality_inv_toNatTrans_app X f₁.op.toLoc A,
    torsorWithMapForget_naturality_hom_toNatTrans_app X f₂.op.toLoc B]
  -- The forgetful transformation sends morphisms to their underlying morphisms of torsors.
  exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.Sheaf.MulActionSheaf
