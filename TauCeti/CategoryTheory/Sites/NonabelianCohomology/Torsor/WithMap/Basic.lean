/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Groupoid
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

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
* `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap.trivial X x`: the trivial torsor with the orbit
  map of a section `x` of `X`, whose morphisms are described by `TorsorWithMap.trivialHomEquiv`. A
  torsor with a map whose torsor has a section is of this form
  (`TorsorWithMap.nonempty_trivial_iso_of_section`).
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

variable {A B : TorsorWithMap X U}

/-- A morphism of torsors with a map to `X` commutes with the underlying morphisms of sheaves. -/
@[simp]
lemma left_hom_comp_hom_hom (f : A ⟶ B) : f.left.hom ≫ B.hom.hom = A.hom.hom :=
  congrArg Hom.hom (CostructuredArrow.w f)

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
    (fun A ↦ (MulActionSheaf.overMapPullback a).map A.hom) (fun {B A} f ↦ by
      ext T (p : A.left.sheaf.obj.obj (op ((Over.map a).obj T.unop)))
      exact (congrArg (B.hom.hom.hom.app (op ((Over.map a).obj T.unop)))
        (Torsor.overMapPullback_map_hom_hom_app a f.left T p)).trans
          (congrArg (fun k : A.left.sheaf ⟶ (X.over U).sheaf ↦
            k.hom.app (op ((Over.map a).obj T.unop)) p) (left_hom_comp_hom_hom f)))

/-- The torsor of the restriction is the restriction of the torsor. -/
@[simp]
lemma overMapPullback_obj_left (a : V ⟶ U) (A : TorsorWithMap X U) :
    ((overMapPullback a).obj A).left = (Torsor.overMapPullback a).obj A.left :=
  (rfl)

/-- The map of the restriction is the restriction of the map: its component at `T` is the
component of the map at `(Over.map a).obj T`. -/
@[simp]
lemma overMapPullback_obj_hom_hom_hom_app (a : V ⟶ U) (A : TorsorWithMap X U) (T : (Over V)ᵒᵖ)
    (p : ((overMapPullback a).obj A).left.sheaf.obj.obj T) :
    ((overMapPullback a).obj A).hom.hom.hom.app T p =
      A.hom.hom.hom.app (op ((Over.map a).obj T.unop)) p :=
  (rfl)

/-- The underlying morphism of torsors of the restriction of a morphism is the restriction of the
underlying morphism of torsors. -/
@[simp]
lemma overMapPullback_map_left (a : V ⟶ U) {A B : TorsorWithMap X U} (f : A ⟶ B) :
    ((overMapPullback a).map f).left = (Torsor.overMapPullback a).map f.left :=
  (rfl)

/-- On sections, the restriction of a morphism `f` along `a` is `f` over the image under
`Over.map a`. -/
lemma overMapPullback_map_left_hom_hom_app (a : V ⟶ U) {A B : TorsorWithMap X U} (f : A ⟶ B)
    (T : (Over V)ᵒᵖ) (p : A.left.sheaf.obj.obj (op ((Over.map a).obj T.unop))) :
    ((overMapPullback a).map f).left.hom.hom.app T p =
      f.left.hom.hom.app (op ((Over.map a).obj T.unop)) p :=
  Torsor.overMapPullback_map_hom_hom_app a f.left T p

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
    (trivial X x).hom.hom.hom.app T g = g • X.sheaf.obj.map T.unop.hom.op x :=
  (rfl)

/-- An endomorphism of the trivial torsor commutes with the orbit maps of `x` and `y` if and only
if the section `g` attached to it satisfies `g • x = y`. -/
private lemma trivialOverEndEquiv_symm_comp_eq_iff {x y : X.sheaf.obj.obj (op U)}
    (g : G.obj.obj (op U)) :
    (Torsor.toMulActionSheaf _).map ((Torsor.trivialOverEndEquiv G U).symm g) ≫ (trivial X y).hom =
      (trivial X x).hom ↔ g • x = y := by
  have h (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
      (trivial X y).hom.hom.hom.app T
        (((Torsor.trivialOverEndEquiv G U).symm g).hom.hom.app T p) =
          p • X.sheaf.obj.map T.unop.hom.op (g⁻¹ • y) := by
    rw [Torsor.trivialOverEndEquiv_symm_hom_hom_app]
    refine (trivial_hom_hom_hom_app y T _).trans ?_
    rw [mul_smul, X.map_smul]
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · -- Evaluate at the unit section over the terminal object `Over.mk (𝟙 U)`.
    have h₁ := (h (op (Over.mk (𝟙 U))) 1).symm.trans
      ((congrArg (fun φ : (Torsor.toMulActionSheaf _).obj (Torsor.trivial (G.over U)) ⟶ X.over U ↦
        φ.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))) hf).trans
          (trivial_hom_hom_hom_app x _ _))
    simp only [Over.mk_hom, one_smul] at h₁
    have hid (z : X.sheaf.obj.obj (op U)) : X.sheaf.obj.map (𝟙 U).op z = z :=
      Functor.map_id_apply X.sheaf.obj (op U) z
    exact inv_smul_eq_iff.1 ((hid _).symm.trans (h₁.trans (hid x))) |>.symm
  · refine hom_ext ?_
    ext T (p : G.obj.obj (op T.unop.left))
    refine (h T p).trans ?_
    rw [← hg, inv_smul_smul]
    exact (trivial_hom_hom_hom_app x T p).symm

/-- The morphism `trivial X x ⟶ trivial X y` given by a section `g` of `G` over `U` with
`g • x = y`: the right multiplication by the restrictions of `g⁻¹`
(`trivialHom_left_hom_hom_app`). -/
def trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U)) (h : g • x = y) :
    trivial X x ⟶ trivial X y :=
  CostructuredArrow.homMk ((Torsor.trivialOverEndEquiv G U).symm g)
    ((trivialOverEndEquiv_symm_comp_eq_iff g).2 h)

/-- The morphism `trivialHom g h` is the right multiplication by the restrictions of `g⁻¹`. -/
@[simp]
lemma trivialHom_left_hom_hom_app {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    (trivialHom g h).left.hom.hom.app T p = p * G.obj.map T.unop.hom.op g⁻¹ :=
  Torsor.trivialOverEndEquiv_symm_hom_hom_app g T p

/-- Morphisms from `trivial X x` agree if they agree on the sections of `G`. -/
private lemma trivial_hom_ext {x : X.sheaf.obj.obj (op U)} {A : TorsorWithMap X U}
    {f f' : trivial X x ⟶ A}
    (h : ∀ (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)),
      f.left.hom.hom.app T p = f'.left.hom.hom.app T p) : f = f' :=
  CostructuredArrow.hom_ext _ _ (Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun T ↦ ConcreteCategory.hom_ext _ _ (h T)))))

/-- The morphism of `trivialHom` for the unit is the identity. -/
@[simp]
lemma trivialHom_one (x : X.sheaf.obj.obj (op U)) : trivialHom (1 : G.obj.obj (op U))
    (one_smul _ x) = 𝟙 (trivial X x) :=
  CostructuredArrow.hom_ext _ _ Torsor.trivialOverEndEquiv_symm_one

/-- The morphisms `trivialHom` compose by multiplication, in the opposite order. -/
@[reassoc (attr := simp)]
lemma trivialHom_comp {x y z : X.sheaf.obj.obj (op U)} (g g' : G.obj.obj (op U)) (h : g • x = y)
    (h' : g' • y = z) :
    trivialHom g h ≫ trivialHom g' h' = trivialHom (g' * g) (by rw [mul_smul, h, h']) :=
  CostructuredArrow.hom_ext _ _ (Torsor.trivialOverEndEquiv_symm_mul g' g).symm

variable (X) in
/-- The morphisms `trivial X x ⟶ trivial X y` are the sections `g` of `G` over `U` with
`g • x = y`, by `trivialHom`. -/
def trivialHomEquiv (x y : X.sheaf.obj.obj (op U)) :
    (trivial X x ⟶ trivial X y) ≃ {g : G.obj.obj (op U) // g • x = y} where
  toFun f := ⟨Torsor.trivialOverEndEquiv G U f.left,
    (trivialOverEndEquiv_symm_comp_eq_iff _).1
      ((congrArg (fun k ↦ (Torsor.toMulActionSheaf _).map k ≫ (trivial X y).hom)
        ((Torsor.trivialOverEndEquiv G U).symm_apply_apply f.left)).trans (CostructuredArrow.w f))⟩
  invFun g := trivialHom g.val g.property
  left_inv f := CostructuredArrow.hom_ext _ _
    ((Torsor.trivialOverEndEquiv G U).symm_apply_apply f.left)
  right_inv g := Subtype.ext ((Torsor.trivialOverEndEquiv G U).apply_symm_apply g.val)

/-- The section given by a morphism `f` is the inverse of the image under `f` of the unit section
over the terminal object `Over.mk (𝟙 U)`. -/
lemma trivialHomEquiv_apply_coe (x y : X.sheaf.obj.obj (op U)) (f : trivial X x ⟶ trivial X y) :
    (trivialHomEquiv X x y f : G.obj.obj (op U)) =
      (show G.obj.obj (op U) from
        f.left.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)))⁻¹ :=
  Torsor.trivialOverEndEquiv_apply f.left

/-- The morphism given by a section `g` with `g • x = y` is `trivialHom`. -/
@[simp]
lemma trivialHomEquiv_symm_apply (x y : X.sheaf.obj.obj (op U))
    (g : {g : G.obj.obj (op U) // g • x = y}) :
    (trivialHomEquiv X x y).symm g = trivialHom g.val g.property :=
  (rfl)

/-- The section given by `trivialHom g h` is `g`. -/
@[simp]
lemma trivialHomEquiv_trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) : (trivialHomEquiv X x y (trivialHom g h) : G.obj.obj (op U)) = g :=
  congrArg Subtype.val ((trivialHomEquiv X x y).apply_symm_apply ⟨g, h⟩)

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
  exact (overMapPullback_map_left_hom_hom_app a (trivialHom g h) T p).trans
    (trivialHom_left_hom_hom_app g h (op ((Over.map a).obj T.unop)) p)

/-- The restriction of `trivialOverMapPullbackIso` along `b` is the identity on sections. -/
private lemma overMapPullback_map_trivialOverMapPullbackIso_hom_left_hom_hom_app (a : V ⟶ U)
    (b : W ⟶ V) (x : X.sheaf.obj.obj (op U)) (y : X.sheaf.obj.obj (op V))
    (h : X.sheaf.obj.map a.op x = y) (T : (Over W)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    ((overMapPullback b).map (trivialOverMapPullbackIso a x y h).hom).left.hom.hom.app T p = p :=
  (overMapPullback_map_left_hom_hom_app b (trivialOverMapPullbackIso a x y h).hom T p).trans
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

open Limits in
/-- A torsor with a map to `X` that has a section `s` over the terminal object `Over.mk (𝟙 U)` is
the trivial torsor with the orbit map of the image of `s` in `X`. -/
lemma nonempty_trivial_iso_of_section (A : TorsorWithMap X U)
    (s : A.left.sheaf.obj.obj (op (Over.mk (𝟙 U)))) :
    Nonempty (trivial X (show X.sheaf.obj.obj (op U) from A.hom.hom.hom.app _ s) ≅ A) := by
  let hU : IsInitial (op (Over.mk (𝟙 U))) := initialOpOfTerminal Over.mkIdTerminal
  let σ : A.left.sheaf.obj.sections :=
    Types.sectionOfCone (coneOfDiagramInitial hU A.left.sheaf.obj) s
  let f : Torsor.trivial (G.over U) ⟶ A.left := (Torsor.trivialHomEquiv A.left).symm σ
  refine ⟨CostructuredArrow.isoMk (@asIso _ _ _ _ f (IsGroupoid.all_isIso f)) (hom_ext ?_)⟩
  ext T (g : G.obj.obj (op T.unop.left))
  have hT : (hU.to T).unop.left = T.unop.hom := by simpa using Over.w (hU.to T).unop
  -- The value of `σ` over `T` is the restriction of `s`.
  have hσ : σ.val T = A.left.sheaf.obj.map (hU.to T) s := rfl
  refine (congrArg (A.hom.hom.hom.app T)
    (Torsor.trivialHomEquiv_symm_apply_hom_app A.left σ T g)).trans
      ((A.hom.map_smul T g _).trans ?_)
  rw [hσ]
  refine Eq.trans ?_ (trivial_hom_hom_hom_app _ T g).symm
  refine congrArg (fun y : X.sheaf.obj.obj (op T.unop.left) ↦ g • y)
    ((NatTrans.naturality_apply A.hom.hom.hom (hU.to T) s).trans
      ((Sheaf.over_obj_map_apply X.sheaf _ _).trans ?_))
  exact congrArg (fun a : T.unop.left ⟶ U ↦
    X.sheaf.obj.map a.op (show X.sheaf.obj.obj (op U) from A.hom.hom.hom.app _ s)) hT

end Trivial

end TorsorWithMap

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

/-- Composites with identities, for morphisms equal to identities. -/
private lemma comp_eq_comp_comp_of_eq_id {D : Type*} [Category* D] {A B : D} {i : A ⟶ A}
    {f g : A ⟶ B} {j k : B ⟶ B} (hi : i = 𝟙 A) (hj : j = 𝟙 B) (hk : k = 𝟙 B) (h : g = f) :
    i ≫ f = g ≫ j ≫ k := by
  simp [hi, hj, hk, h]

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
      refine comp_eq_comp_comp_of_eq_id (overMapPullbackCompToTorsor_hom_app _ A)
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

end CategoryTheory.Sheaf.MulActionSheaf
