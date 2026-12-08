/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.Aut.Conjugation
public import TauCeti.CategoryTheory.Endomorphism

import Mathlib.CategoryTheory.Bicategory.Functor.Cat

/-!
# Prelax functors and locally discrete bicategories

In a locally discrete bicategory every `2`-morphism `η : f ⟶ g` forces `f = g`, so a prelax
functor (in particular a pseudofunctor) sends `η` to an `eqToHom`. This lets the coherence
data of a pseudofunctor out of `LocallyDiscrete B₀`, such as `F.map₂ (α_ f g h).hom`, be
computed componentwise.

Dually, the unit and composition comparisons of a pseudofunctor `P` into a locally discrete
bicategory are determined by equalities of `1`-morphisms. So the comparisons of a composite
`P.comp F` are the flexible comparisons `F.mapId'` and `F.mapComp'` of `F` at the images of
`P`, for instance for `P = Functor.toPseudofunctor ψ` induced by a functor of categories.
Consequently, pulling `F : LocallyDiscrete Λ ⥤ᵖ C` back along the identity functor, or along a
composite `f ⋙ g` instead of first along `g` and then along `f`, does not change its unit and
composition comparisons. The restriction `F.over U` of `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` to the
slice `Over U` is the instance `P = (Over.forget U).op.toPseudofunctor` of such a composite, and
the restriction `F.restrictFiber p` of `F : LocallyDiscrete (Γ × D) ⥤ᵖ B` to the strict fiber of
the first projection at `p` is the instance `P = (Prod.sectR p D).toPseudofunctor`.
The constant pseudofunctor `CategoryTheory.Pseudofunctor.constant C D` on `C` with fibre a
category `D` is Mathlib's `Functor.toPseudofunctor'` of the constant functor at `D`: its pullback
functors and its unit and composition isomorphisms are identities.

Finally, `CategoryTheory.LocallyDiscrete.mkCatPseudofunctor` builds a pseudofunctor
`LocallyDiscrete B₀ ⥤ᵖ Cat` from functors, unit isomorphisms and composition isomorphisms
`map fg ≅ map f ⋙ map g` given at arbitrary factorizations `f ≫ g = fg`, from componentwise
associativity and unit laws. The comparisons of a pseudofunctor `LocallyDiscrete B₀ ⥤ᵖ Cat`
satisfy these laws (`CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_map_mapComp'_hom_app`),
the unit laws even at `1`-morphisms that are only propositionally identities
(`CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_map_mapId'_hom_app` and
`CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_mapId'_hom_app`). For unexposed downstream use,
`CategoryTheory.Pseudofunctor.compIso` and `CategoryTheory.Pseudofunctor.idIso` package these
comparison isomorphisms objectwise together with their naturality, associativity, and unit laws.
-/

@[expose] public section

namespace CategoryTheory.PrelaxFunctor

open Bicategory

/-- A prelax functor out of a locally discrete bicategory sends every `2`-morphism to an
`eqToHom`. -/
lemma map₂_eq_eqToHom {B C : Type*} [Bicategory B] [IsLocallyDiscrete B] [Bicategory C]
    (F : PrelaxFunctor B C) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η = eqToHom (by rw [obj_ext_of_isDiscrete η]) := by
  obtain rfl := obj_ext_of_isDiscrete η
  rw [Subsingleton.elim η (𝟙 f)]
  simp

/-- A prelax functor out of a locally discrete bicategory sends a composite of two `2`-morphisms
to the image of any `2`-morphism with the same source and target. -/
@[reassoc]
lemma map₂_comp_map₂ {B C : Type*} [Bicategory B] [IsLocallyDiscrete B] [Bicategory C]
    (F : PrelaxFunctor B C) {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (ι : f ⟶ h) :
    F.map₂ η ≫ F.map₂ θ = F.map₂ ι := by
  simp [map₂_eq_eqToHom]

end CategoryTheory.PrelaxFunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B₀ : Type*} [Bicategory B₀] {B₁ : Type*} [Bicategory B₁] [IsLocallyDiscrete B₁]
  {C : Type*} [Bicategory C] (P : B₀ ⥤ᵖ B₁) (F : B₁ ⥤ᵖ C)

/-- The unit comparison of the composite of a pseudofunctor `P` into a locally discrete
bicategory with `F` is the unit comparison of `F` at the `1`-morphism `P.map (𝟙 a)`, which
equals `𝟙 (P.obj a)`. -/
lemma comp_mapId_eq_mapId' (a : B₀) :
    (P.comp F).mapId a = F.mapId' (P.map (𝟙 a)) (obj_ext_of_isDiscrete (P.mapId a).hom) := by
  have h : P.mapId a = eqToIso (obj_ext_of_isDiscrete (P.mapId a).hom) :=
    Iso.ext (Subsingleton.elim _ _)
  rw [comp_mapId, h]
  -- `F.mapId' u hu` is by definition `F.map₂Iso (eqToIso _) ≪≫ F.mapId _`.
  rfl

/-- The composition comparison of the composite of a pseudofunctor `P` into a locally discrete
bicategory with `F` is the composition comparison of `F` at the factorization
`P.map f ≫ P.map g = P.map (f ≫ g)`. -/
lemma comp_mapComp_eq_mapComp' {a b c : B₀} (f : a ⟶ b) (g : b ⟶ c) :
    (P.comp F).mapComp f g = F.mapComp' (P.map f) (P.map g) (P.map (f ≫ g))
      (obj_ext_of_isDiscrete (P.mapComp f g).hom).symm := by
  have h : P.mapComp f g = eqToIso (obj_ext_of_isDiscrete (P.mapComp f g).hom) :=
    Iso.ext (Subsingleton.elim _ _)
  rw [comp_mapComp, h]
  -- `F.mapComp' u v w huv` is by definition `F.map₂Iso (eqToIso _) ≪≫ F.mapComp u v`.
  rfl

/-- The flexible unit comparison of the composite of a pseudofunctor `P` into a locally discrete
bicategory with `F`, at a `1`-morphism `u` equal to an identity, is the flexible unit comparison
of `F` at `P.map u`. -/
lemma comp_mapId'_eq_mapId' {a : B₀} (u : a ⟶ a) (hu : u = 𝟙 a) :
    (P.comp F).mapId' u hu =
      F.mapId' (P.map u) (by subst hu; exact obj_ext_of_isDiscrete (P.mapId a).hom) := by
  subst hu
  rw [mapId'_eq_mapId, comp_mapId_eq_mapId']

/-- The flexible composition comparison of the composite of a pseudofunctor `P` into a locally
discrete bicategory with `F` is the flexible composition comparison of `F` at the images under
`P`. -/
lemma comp_mapComp'_eq_mapComp' {a b c : B₀} (u : a ⟶ b) (v : b ⟶ c) (uv : a ⟶ c)
    (huv : u ≫ v = uv) :
    (P.comp F).mapComp' u v uv huv = F.mapComp' (P.map u) (P.map v) (P.map uv)
      (by subst huv; exact (obj_ext_of_isDiscrete (P.mapComp u v).hom).symm) := by
  subst huv
  rw [mapComp'_eq_mapComp, comp_mapComp_eq_mapComp']

/-- If the composition comparisons of `F : LocallyDiscrete Γ ⥤ᵖ B` agree at each composite `g ≫ h`
with a factorization-indexed family `c`, then its flexible comparisons `F.mapComp'` agree with `c`
at every factorization `g ≫ h = k`. -/
lemma mapComp'_eq_of_mapComp {Γ : Type*} [Category* Γ] {B : Type*} [Bicategory B]
    (F : LocallyDiscrete Γ ⥤ᵖ B)
    (c : ∀ {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r), g ≫ h = gh →
      (F.map gh.toLoc ≅ F.map g.toLoc ≫ F.map h.toLoc))
    (hc : ∀ {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r),
      F.mapComp g.toLoc h.toLoc = c g h (g ≫ h) rfl)
    {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (k : p ⟶ r) (hk : g ≫ h = k) :
    F.mapComp' g.toLoc h.toLoc k.toLoc (Discrete.ext hk) = c g h k hk := by
  subst hk
  exact (F.mapComp'_eq_mapComp g.toLoc h.toLoc).trans (hc g h)

/-! ### Pulling back along identities and composites of functors -/

section ToPseudofunctor

variable {Γ : Type*} [Category Γ] {Λ : Type*} [Category Λ] {Λ' : Type*} [Category Λ']
  {C : Type*} [Bicategory C]

-- The two sides of the following four lemmas have definitionally equal, but not syntactically
-- equal, types: `((𝟭 Γ).toPseudofunctor.comp F).obj x` unfolds to `F.obj x`, and similarly for
-- the composite functor.

/-- Pulling back along the identity functor does not change the unit comparisons. -/
lemma toPseudofunctor_id_comp_mapId (F : LocallyDiscrete Γ ⥤ᵖ C) (x : LocallyDiscrete Γ) :
    ((𝟭 Γ).toPseudofunctor.comp F).mapId x = F.mapId x := by
  rw [comp_mapId_eq_mapId']
  exact F.mapId'_eq_mapId x

/-- Pulling back along the identity functor does not change the composition comparisons. -/
lemma toPseudofunctor_id_comp_mapComp (F : LocallyDiscrete Γ ⥤ᵖ C) {x y z : LocallyDiscrete Γ}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    ((𝟭 Γ).toPseudofunctor.comp F).mapComp φ ψ = F.mapComp φ ψ := by
  rw [comp_mapComp_eq_mapComp']
  exact F.mapComp'_eq_mapComp φ ψ

/-- Pulling back along a composite functor `f ⋙ g` has the same unit comparisons as pulling back
along `g` and then along `f`. -/
lemma toPseudofunctor_comp_comp_mapId (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ C)
    (x : LocallyDiscrete Γ) :
    ((f ⋙ g).toPseudofunctor.comp F).mapId x =
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)).mapId x := by
  rw [comp_mapId_eq_mapId', comp_mapId_eq_mapId', comp_mapId'_eq_mapId']
  -- Both sides are `F.mapId'` at the same arrow `(g.map (f.map (𝟙 x.as))).toLoc`.
  rfl

/-- Pulling back along a composite functor `f ⋙ g` has the same composition comparisons as
pulling back along `g` and then along `f`. -/
lemma toPseudofunctor_comp_comp_mapComp (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ C)
    {x y z : LocallyDiscrete Γ} (φ : x ⟶ y) (ψ : y ⟶ z) :
    ((f ⋙ g).toPseudofunctor.comp F).mapComp φ ψ =
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)).mapComp φ ψ := by
  rw [comp_mapComp_eq_mapComp', comp_mapComp_eq_mapComp', comp_mapComp'_eq_mapComp']
  -- Both sides are `F.mapComp'` at the same arrows of `LocallyDiscrete Λ'`.
  rfl

end ToPseudofunctor

/-! ### Restriction to a slice -/

section Over

universe v' u'

variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (U : C)

/-- The restriction of a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` to the slice `Over U`,
that is `F` precomposed with `(Over.forget U).op`. Its fibre over `X : Over U` is the fibre of
`F` over `X.left`, and its pullback along `g : X ⟶ Y` is the pullback of `F` along `g.left`. -/
abbrev over : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  (Over.forget U).op.toPseudofunctor.comp F

end Over

/-! ### Restriction to a strict fiber of a product -/

section RestrictFiber

open CategoryTheory.Prod

variable {Γ : Type*} [Category* Γ] {D : Type*} [Category* D] {B : Type*} [Bicategory B]

/-- The restriction of a pseudofunctor `F` out of `LocallyDiscrete (Γ × D)` to the strict fiber
of the first projection at `p`, that is, its composite with `Prod.sectR p D`. Its value at `d : D`
is `F.obj ⟨(p, d)⟩` and its value at `f : d₁ ⟶ d₂` is `F.map (𝟙 p ×ₘ f.as).toLoc`. -/
abbrev restrictFiber (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) : LocallyDiscrete D ⥤ᵖ B :=
  (Prod.sectR p D).toPseudofunctor.comp F

@[simp]
lemma restrictFiber_obj (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) (d : LocallyDiscrete D) :
    (F.restrictFiber p).obj d = F.obj ⟨(p, d.as)⟩ :=
  rfl

@[simp]
lemma restrictFiber_map (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ)
    {d₁ d₂ : LocallyDiscrete D} (f : d₁ ⟶ d₂) :
    (F.restrictFiber p).map f = F.map (𝟙 p ×ₘ f.as).toLoc :=
  rfl

-- Not `@[simp]`: since `restrictFiber` is an `abbrev` for `Pseudofunctor.comp`, the `simpNF`
-- linter rejects `@[simp]` here because `Pseudofunctor.comp_mapId` and
-- `Functor.toPseudofunctor_mapId` (resp. `comp_mapComp` and `toPseudofunctor_mapComp`) already
-- simplify the left-hand side; making `restrictFiber` a `def` breaks implicit-transparency
-- matching with `whiskerLeft` on `(Prod.sectR p _).toPseudofunctor.comp F`.
lemma restrictFiber_mapId (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) (d : LocallyDiscrete D) :
    (F.restrictFiber p).mapId d = F.mapId' (𝟙 p ×ₘ 𝟙 d.as).toLoc :=
  comp_mapId_eq_mapId' ..

lemma restrictFiber_mapComp (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ)
    {d₁ d₂ d₃ : LocallyDiscrete D} (f : d₁ ⟶ d₂) (g : d₂ ⟶ d₃) :
    (F.restrictFiber p).mapComp f g =
      F.mapComp' (𝟙 p ×ₘ f.as).toLoc (𝟙 p ×ₘ g.as).toLoc (𝟙 p ×ₘ (f.as ≫ g.as)).toLoc
        (by simp [← Quiver.Hom.comp_toLoc]) :=
  comp_mapComp_eq_mapComp' ..

/-- Precomposing `ψ × 𝟭` with `Prod.sectR l D` agrees with `Prod.sectR (ψ.obj l) D` on arrows. -/
lemma _root_.CategoryTheory.Prod.sectR_comp_prod_id_map {Λ : Type*} [Category* Λ] (ψ : Λ ⥤ Γ)
    (l : Λ) {a b : D} (f : a ⟶ b) :
    (Prod.sectR l D ⋙ ψ.prod (𝟭 D)).map f = (Prod.sectR (ψ.obj l) D).map f :=
  Prod.hom_ext (ψ.map_id l) rfl

/-- Precomposing `ψ × 𝟭` with `Prod.sectR l D` equals `Prod.sectR (ψ.obj l) D`. -/
lemma _root_.CategoryTheory.Prod.sectR_comp_prod_id_eq {Λ : Type*} [Category* Λ] (ψ : Λ ⥤ Γ)
    (l : Λ) :
    Prod.sectR l D ⋙ ψ.prod (𝟭 D) = Prod.sectR (ψ.obj l) D :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (Prod.sectR_comp_prod_id_map ψ l f))

/-- The restriction to the strict fiber at `l` of the composite of `F` with `ψ × 𝟭` has the same
values on objects as the restriction of `F` to the strict fiber at `ψ l`. -/
lemma restrictFiber_comp_prod_obj {Λ : Type*} [Category* Λ] (F : LocallyDiscrete (Γ × D) ⥤ᵖ B)
    (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l).obj a =
      (F.restrictFiber (ψ.obj l)).obj a :=
  rfl

/-- The restriction to the strict fiber at `l` of the composite of `F` with `ψ × 𝟭` has the same
values on arrows as the restriction of `F` to the strict fiber at `ψ l`. -/
lemma restrictFiber_comp_prod_map {Λ : Type*} [Category* Λ] (F : LocallyDiscrete (Γ × D) ⥤ᵖ B)
    (ψ : Λ ⥤ Γ) (l : Λ) {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l).map f =
      (F.restrictFiber (ψ.obj l)).map f :=
  congrArg F.map (congrArg Quiver.Hom.toLoc (Prod.sectR_comp_prod_id_map ψ l f.as))

end RestrictFiber

/-! ### The constant pseudofunctor -/

section Constant

universe v u v' u'

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]

/-- The **constant pseudofunctor** on `C` with fibre `D`: every fibre is `D` and every pullback
functor is the identity. -/
def constant : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  ((Functor.const Cᵒᵖ).obj (Cat.of D)).toPseudofunctor'

variable {C D}

-- Not `@[simp]`: `simp` would rewrite the fibre inside the types of objects and arrows of the
-- fibres, such as those of central sections, so left-hand sides mentioning them would not be in
-- normal form.
/-- The fibres of the constant pseudofunctor are `D`. -/
theorem constant_obj (X : LocallyDiscrete Cᵒᵖ) : (constant C D).obj X = Cat.of D :=
  rfl

/-- The pullback functors of the constant pseudofunctor are the identity. -/
@[simp]
theorem constant_map {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (constant C D).map f = 𝟙 (Cat.of D) :=
  rfl

/-- The unit isomorphisms of the constant pseudofunctor are identities. -/
@[simp]
theorem constant_mapId (X : LocallyDiscrete Cᵒᵖ) : (constant C D).mapId X = Iso.refl _ :=
  rfl

/-- The composition isomorphisms of the constant pseudofunctor are identities. -/
@[simp]
theorem constant_mapComp {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (constant C D).mapComp f g = Iso.refl _ :=
  rfl

end Constant

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.LocallyDiscrete

open Bicategory

universe v u

variable {B₀ : Type*} [Category B₀] {obj : B₀ → Cat.{v, u}}
  {map : ∀ {b b' : B₀}, (b ⟶ b') → (obj b ⥤ obj b')}

/-- Associativity of composition isomorphisms `map f ⋙ map g ≅ map fg` of a family of functors,
given at arbitrary factorizations, implies the associativity of their inverses. -/
@[reassoc]
lemma inv_associativity_of_hom_associativity
    (mapComp : ∀ {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂), f ≫ g = fg →
      (map f ⋙ map g ≅ map fg))
    (associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
      (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (x : obj b₀),
      (map h).map ((mapComp f g fg hfg).hom.app x) ≫ (mapComp fg h fgh hfgh).hom.app x =
        (mapComp g h gh hgh).hom.app ((map f).obj x) ≫ (mapComp f gh fgh hfgh').hom.app x)
    {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
    (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (x : obj b₀) :
    (mapComp fg h fgh hfgh).inv.app x ≫ (map h).map ((mapComp f g fg hfg).inv.app x) =
      (mapComp f gh fgh hfgh').inv.app x ≫ (mapComp g h gh hgh).inv.app ((map f).obj x) := by
  have := congrArg Iso.inv (Iso.ext (associativity f g h fg gh fgh hfg hgh hfgh hfgh' x) :
    (map h).mapIso ((mapComp f g fg hfg).app x) ≪≫ (mapComp fg h fgh hfgh).app x =
      (mapComp g h gh hgh).app ((map f).obj x) ≪≫ (mapComp f gh fgh hfgh').app x)
  simpa using this

variable (map) (mapId : ∀ b : B₀, map (𝟙 b) ≅ 𝟭 (obj b))
  (mapComp : ∀ {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂), f ≫ g = fg →
    (map fg ≅ map f ⋙ map g))

-- The three lemmas below are the coherence conditions of `mkCatPseudofunctor`, and componentwise
-- of other pseudofunctors out of `LocallyDiscrete B₀` built from such families of functors. In
-- them the composite arrows of `B₀` appear in two forms that agree only propositionally (for
-- instance `(f ≫ g) ≫ h` and `f ≫ g ≫ h`), so they are stated for arbitrary composites, related
-- by `eqToHom`.

/-- Associativity of composition isomorphisms `map fg ≅ map f ⋙ map g`, given at arbitrary
factorizations, in the form of the associativity condition of a pseudofunctor: the two
composites `fgh` and `fgh'` of `f`, `g` and `h` are related by `eqToHom`. -/
lemma mapComp_associativity_eqToHom
    (associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
      (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (x : obj b₀),
      (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
        (mapComp f gh fgh hfgh').hom.app x ≫ (mapComp g h gh hgh).hom.app ((map f).obj x))
    {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (fg : b₀ ⟶ b₂)
    (gh : b₁ ⟶ b₃) (fgh fgh' : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh') (x : obj b₀)
    (hx : (map fgh).obj x = (map fgh').obj x) :
    (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) ≫
        (mapComp g h gh hgh).inv.app ((map f).obj x) ≫ (mapComp f gh fgh' hfgh').inv.app x =
      eqToHom hx := by
  obtain rfl : fgh' = fgh := by rw [← hfgh', ← hfgh, ← hfg, ← hgh, Category.assoc]
  rw [← Category.assoc, associativity f g h fg gh fgh' hfg hgh hfgh hfgh' x]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, eqToHom_refl]

/-- Left unitality of composition isomorphisms `map fg ≅ map f ⋙ map g`, in the form of the left
unitality condition of a pseudofunctor, for a composite `k` of `𝟙 b₀` and `f`. -/
lemma mapComp_left_unitality_eqToHom
    (left_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : 𝟙 b₀ ≫ f = f) (x : obj b₀),
      (mapComp (𝟙 b₀) f f hf).hom.app x ≫ (map f).map ((mapId b₀).hom.app x) = 𝟙 _)
    {b₀ b₁ : B₀} (f k : b₀ ⟶ b₁) (hk : 𝟙 b₀ ≫ f = k) (x : obj b₀)
    (hx : (map k).obj x = (map f).obj x) :
    (mapComp (𝟙 b₀) f k hk).hom.app x ≫ (map f).map ((mapId b₀).hom.app x) = eqToHom hx := by
  obtain rfl : k = f := hk.symm.trans (Category.id_comp f)
  rw [left_unitality, eqToHom_refl]

/-- Right unitality of composition isomorphisms `map fg ≅ map f ⋙ map g`, in the form of the
right unitality condition of a pseudofunctor, for a composite `k` of `f` and `𝟙 b₁`. -/
lemma mapComp_right_unitality_eqToHom
    (right_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : f ≫ 𝟙 b₁ = f) (x : obj b₀),
      (mapComp f (𝟙 b₁) f hf).hom.app x ≫ (mapId b₁).hom.app ((map f).obj x) = 𝟙 _)
    {b₀ b₁ : B₀} (f k : b₀ ⟶ b₁) (hk : f ≫ 𝟙 b₁ = k) (x : obj b₀)
    (hx : (map k).obj x = (map f).obj x) :
    (mapComp f (𝟙 b₁) k hk).hom.app x ≫ (mapId b₁).hom.app ((map f).obj x) = eqToHom hx := by
  obtain rfl : k = f := hk.symm.trans (Category.comp_id f)
  rw [right_unitality, eqToHom_refl]

/-- Constructor for pseudofunctors `LocallyDiscrete B₀ ⥤ᵖ Cat` with value `obj b` at `b`, from
functors `map f`, unit isomorphisms `map (𝟙 b) ≅ 𝟭` and composition isomorphisms
`map fg ≅ map f ⋙ map g` at arbitrary factorizations `f ≫ g = fg`. Since the coherence
conditions are required at arbitrary factorizations, they are stated componentwise without the
`eqToHom` relating `(f ≫ g) ≫ h` and `f ≫ g ≫ h`. -/
def mkCatPseudofunctor
    (associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
      (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (x : obj b₀),
      (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
        (mapComp f gh fgh hfgh').hom.app x ≫ (mapComp g h gh hgh).hom.app ((map f).obj x))
    (left_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : 𝟙 b₀ ≫ f = f) (x : obj b₀),
      (mapComp (𝟙 b₀) f f hf).hom.app x ≫ (map f).map ((mapId b₀).hom.app x) = 𝟙 _)
    (right_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : f ≫ 𝟙 b₁ = f) (x : obj b₀),
      (mapComp f (𝟙 b₁) f hf).hom.app x ≫ (mapId b₁).hom.app ((map f).obj x) = 𝟙 _) :
    LocallyDiscrete B₀ ⥤ᵖ Cat.{v, u} :=
  mkPseudofunctor obj (fun f ↦ (map f).toCatHom) (fun b ↦ Cat.Hom.isoMk (mapId b))
    (fun f g ↦ Cat.Hom.isoMk (mapComp f g (f ≫ g) rfl))
    (fun f g h ↦ by
      ext x
      simp only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
        Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp,
        Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Functor.comp_obj]
      exact mapComp_associativity_eqToHom map mapComp associativity _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun f ↦ by
      ext x
      simp only [Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
        Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans,
        eqToHom_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Functor.comp_obj, Cat.Hom.id_toFunctor]
      -- The left unitor of `Cat` contributes an identity whose object is only definitionally
      -- that of the goal, so it is removed through `congrArg` rather than by `rw`.
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (mapComp_left_unitality_eqToHom map mapId mapComp left_unitality _ _ _ _ _))
    (fun f ↦ by
      ext x
      simp only [Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
        Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans, NatTrans.comp_app,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans,
        eqToHom_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Functor.comp_obj, Cat.Hom.id_toFunctor]
      -- As for the left unitor.
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (mapComp_right_unitality_eqToHom map mapId mapComp right_unitality _ _ _ _ _))

section

variable {mapId mapComp}
  {associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
    (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (x : obj b₀),
    (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
      (mapComp f gh fgh hfgh').hom.app x ≫ (mapComp g h gh hgh).hom.app ((map f).obj x)}
  {left_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : 𝟙 b₀ ≫ f = f) (x : obj b₀),
    (mapComp (𝟙 b₀) f f hf).hom.app x ≫ (map f).map ((mapId b₀).hom.app x) = 𝟙 _}
  {right_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (hf : f ≫ 𝟙 b₁ = f) (x : obj b₀),
    (mapComp f (𝟙 b₁) f hf).hom.app x ≫ (mapId b₁).hom.app ((map f).obj x) = 𝟙 _}

@[simp]
lemma mkCatPseudofunctor_obj (b : LocallyDiscrete B₀) :
    (mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).obj b =
      obj b.as :=
  rfl

@[simp]
lemma mkCatPseudofunctor_map_toFunctor {b b' : LocallyDiscrete B₀} (f : b ⟶ b') :
    ((mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).map
      f).toFunctor = map f.as :=
  rfl

@[simp]
lemma mkCatPseudofunctor_mapId_hom_toNatTrans_app (b : LocallyDiscrete B₀) (x : obj b.as) :
    ((mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).mapId
      b).hom.toNatTrans.app x = (mapId b.as).hom.app x :=
  rfl

@[simp]
lemma mkCatPseudofunctor_mapId_inv_toNatTrans_app (b : LocallyDiscrete B₀) (x : obj b.as) :
    ((mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).mapId
      b).inv.toNatTrans.app x = (mapId b.as).inv.app x :=
  rfl

@[simp]
lemma mkCatPseudofunctor_mapComp_hom_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (x : obj b₀.as) :
    ((mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).mapComp
      f g).hom.toNatTrans.app x = (mapComp f.as g.as (f.as ≫ g.as) rfl).hom.app x :=
  rfl

@[simp]
lemma mkCatPseudofunctor_mapComp_inv_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (x : obj b₀.as) :
    ((mkCatPseudofunctor map mapId mapComp associativity left_unitality right_unitality).mapComp
      f g).inv.toNatTrans.app x = (mapComp f.as g.as (f.as ≫ g.as) rfl).inv.app x :=
  rfl

end

end CategoryTheory.LocallyDiscrete

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe v u

variable {B₀ : Type*} [Category B₀] (P : LocallyDiscrete B₀ ⥤ᵖ Cat.{v, u})

/-- The associativity law of the comparisons of a pseudofunctor into `Cat`, componentwise and at
arbitrary factorizations, in the form of the associativity condition of
`CategoryTheory.LocallyDiscrete.mkCatPseudofunctor`. This is
`mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app` with the identity associator removed. -/
@[reassoc]
lemma mapComp'_hom_app_comp_map_mapComp'_hom_app {X₀ X₁ X₂ X₃ : LocallyDiscrete B₀}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (x : P.obj X₀) :
    (P.mapComp' fg h fgh hfgh).hom.toNatTrans.app x ≫
        (P.map h).toFunctor.map ((P.mapComp' f g fg hfg).hom.toNatTrans.app x) =
      (P.mapComp' f gh fgh hfgh').hom.toNatTrans.app x ≫
        (P.mapComp' g h gh hgh).hom.toNatTrans.app ((P.map f).toFunctor.obj x) := by
  simpa using P.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app f g h fg gh fgh hfg hgh hfgh x

/-- The left unit law of the comparisons of a pseudofunctor into `Cat`, componentwise and at a
`1`-morphism `e` equal to an identity. -/
@[reassoc]
lemma mapComp'_hom_app_comp_map_mapId'_hom_app {X Y : LocallyDiscrete B₀} (e : X ⟶ X)
    (he : e = 𝟙 X) (f : X ⟶ Y) (h : e ≫ f = f) (x : P.obj X) :
    (P.mapComp' e f f h).hom.toNatTrans.app x ≫
        (P.map f).toFunctor.map ((P.mapId' e he).hom.toNatTrans.app x) = 𝟙 _ := by
  subst he
  simp [mapId'_eq_mapId, mapComp'_id_comp_hom_app, ← Functor.map_comp]

/-- The right unit law of the comparisons of a pseudofunctor into `Cat`, componentwise and at a
`1`-morphism `e` equal to an identity. -/
@[reassoc]
lemma mapComp'_hom_app_comp_mapId'_hom_app {X Y : LocallyDiscrete B₀} (e : Y ⟶ Y)
    (he : e = 𝟙 Y) (f : X ⟶ Y) (h : f ≫ e = f) (x : P.obj X) :
    (P.mapComp' f e f h).hom.toNatTrans.app x ≫
        (P.mapId' e he).hom.toNatTrans.app ((P.map f).toFunctor.obj x) = 𝟙 _ := by
  subst he
  simp [mapId'_eq_mapId, mapComp'_comp_id_hom_app]

/-- The associativity law `mapComp'_hom_app_comp_map_mapComp'_hom_app` with the comparison along
`f ≫ g` inverted. -/
@[reassoc]
lemma mapComp'_hom_app_comp_map_mapComp'_inv_app {X₀ X₁ X₂ X₃ : LocallyDiscrete B₀}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (x : P.obj X₀) :
    (P.mapComp' g h gh hgh).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
        (P.map h).toFunctor.map ((P.mapComp' f g fg hfg).inv.toNatTrans.app x) =
      (P.mapComp' f gh fgh hfgh').inv.toNatTrans.app x ≫
        (P.mapComp' fg h fgh hfgh).hom.toNatTrans.app x := by
  rw [← cancel_epi ((P.mapComp' f gh fgh hfgh').hom.toNatTrans.app x),
    ← P.mapComp'_hom_app_comp_map_mapComp'_hom_app_assoc f g h fg gh fgh hfg hgh hfgh hfgh' x,
    ← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app, Functor.map_id]
  simp

/-- The associativity law `mapComp'_hom_app_comp_map_mapComp'_hom_app` with the comparison along
`g ≫ h` inverted. -/
@[reassoc]
lemma map_mapComp'_hom_app_comp_mapComp'_inv_app {X₀ X₁ X₂ X₃ : LocallyDiscrete B₀}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (x : P.obj X₀) :
    (P.map h).toFunctor.map ((P.mapComp' f g fg hfg).hom.toNatTrans.app x) ≫
        (P.mapComp' g h gh hgh).inv.toNatTrans.app ((P.map f).toFunctor.obj x) =
      (P.mapComp' fg h fgh hfgh).inv.toNatTrans.app x ≫
        (P.mapComp' f gh fgh hfgh').hom.toNatTrans.app x := by
  rw [← cancel_epi ((P.mapComp' fg h fgh hfgh).hom.toNatTrans.app x),
    P.mapComp'_hom_app_comp_map_mapComp'_hom_app_assoc f g h fg gh fgh hfg hgh hfgh hfgh' x,
    Cat.Hom.hom_inv_id_toNatTrans_app]
  simp

/-- A morphism is the identity if its image under `P.map e` is, for `e` equal to an identity. -/
lemma eq_id_of_map_id {b : LocallyDiscrete B₀} {e : b ⟶ b} (he : e = 𝟙 b) {x : P.obj b}
    {φ : x ⟶ x} (hφ : (P.map e).toFunctor.map φ = 𝟙 _) : φ = 𝟙 x := by
  rw [← cancel_epi ((P.mapId' e he).hom.toNatTrans.app x), ← mapId'_hom_naturality, hφ]
  simp

end CategoryTheory.Pseudofunctor

namespace Quiver.Hom

open CategoryTheory Opposite

/-- A factorization `x ≫ y = z` in `C` gives the factorization `y.op.toLoc ≫ x.op.toLoc =
z.op.toLoc` in `LocallyDiscrete Cᵒᵖ`. -/
lemma op_toLoc_comp_op_toLoc {C : Type*} [Category C] {X Y Z : C} {x : X ⟶ Y} {y : Y ⟶ Z}
    {z : X ⟶ Z} (e : x ≫ y = z) : y.op.toLoc ≫ x.op.toLoc = z.op.toLoc :=
  congrArg (fun k ↦ k.op.toLoc) e

end Quiver.Hom

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe v u

variable {B₀ : Type*} [Category B₀] (P : LocallyDiscrete B₀ ⥤ᵖ Cat.{v, u})

/-- Objectwise composition comparison isomorphism `fg_* M ≅ g_* (f_* M)` for a factorization
`f ≫ g = fg` in `B₀`. -/
def compIso {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg)
    (M : P.obj (.mk A)) :
    (P.map fg.toLoc).toFunctor.obj M ≅
      (P.map g.toLoc).toFunctor.obj ((P.map f.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (P.mapComp' f.toLoc g.toLoc fg.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, h]))).app M

/-- The forward morphism of `Pseudofunctor.compIso`. -/
lemma compIso_hom {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg)
    (M : P.obj (.mk A)) :
    (P.compIso f g fg h M).hom =
      (P.mapComp' f.toLoc g.toLoc fg.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, h])).hom.toNatTrans.app M :=
  rfl

/-- The inverse morphism of `Pseudofunctor.compIso`. -/
lemma compIso_inv {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg)
    (M : P.obj (.mk A)) :
    (P.compIso f g fg h M).inv =
      (P.mapComp' f.toLoc g.toLoc fg.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, h])).inv.toNatTrans.app M :=
  rfl

/-- Objectwise unit comparison isomorphism `(𝟙 A)_* M ≅ M`. -/
def idIso {A : B₀} (M : P.obj (.mk A)) :
    (P.map (𝟙 A).toLoc).toFunctor.obj M ≅ M :=
  (Cat.Hom.toNatIso (P.mapId (.mk A))).app M

/-- The forward morphism of `Pseudofunctor.idIso`. -/
lemma idIso_hom {A : B₀} (M : P.obj (.mk A)) :
    (P.idIso M).hom = (P.mapId (.mk A)).hom.toNatTrans.app M :=
  rfl

/-- The inverse morphism of `Pseudofunctor.idIso`. -/
lemma idIso_inv {A : B₀} (M : P.obj (.mk A)) :
    (P.idIso M).inv = (P.mapId (.mk A)).inv.toNatTrans.app M :=
  rfl

/-- Naturality of the forward morphism of `Pseudofunctor.compIso`. -/
@[reassoc]
lemma compIso_hom_naturality {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D)
    (h : f ≫ g = fg) {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.map fg.toLoc).toFunctor.map φ ≫ (P.compIso f g fg h N).hom =
      (P.compIso f g fg h M).hom ≫
        (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map φ) := by
  simpa only [compIso_hom] using
    P.mapComp'_hom_naturality f.toLoc g.toLoc fg.toLoc (by simp [← Quiver.Hom.comp_toLoc, h]) φ

/-- Naturality of the inverse morphism of `Pseudofunctor.compIso`. -/
@[reassoc]
lemma compIso_inv_naturality {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D)
    (h : f ≫ g = fg) {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map φ) ≫
        (P.compIso f g fg h N).inv =
      (P.compIso f g fg h M).inv ≫ (P.map fg.toLoc).toFunctor.map φ := by
  simpa only [compIso_inv] using
    P.mapComp'_inv_naturality f.toLoc g.toLoc fg.toLoc (by simp [← Quiver.Hom.comp_toLoc, h]) φ

/-- Conjugation by `Pseudofunctor.compIso` recovers the iterated functor map along `f` and `g` (in
particular, iterated pullback when `B₀` is an opposite category). -/
@[reassoc]
lemma compIso_naturality_1 {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D)
    (h : f ≫ g = fg) {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.compIso f g fg h M).inv ≫ (P.map fg.toLoc).toFunctor.map φ ≫
        (P.compIso f g fg h N).hom =
      (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map φ) := by
  simpa only [compIso_hom, compIso_inv] using
    P.mapComp'_naturality_1 f.toLoc g.toLoc fg.toLoc (by simp [← Quiver.Hom.comp_toLoc, h]) φ

/-- Iterated transport of an automorphism is conjugation of its transport along the composite
by the composition comparison isomorphism. -/
lemma mapAut_mapAut {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D)
    (h : f ≫ g = fg) (M : P.obj (.mk A)) (a : Aut M) :
    (P.map g.toLoc).toFunctor.mapAut _ ((P.map f.toLoc).toFunctor.mapAut M a) =
      Aut.autMulEquivOfIso (P.compIso f g fg h M)
        ((P.map fg.toLoc).toFunctor.mapAut M a) := by
  simpa only [compIso, Cat.Hom.comp_toFunctor, Functor.comp_mapAut] using
    Functor.mapAut_eq_autMulEquivOfIso_app
      (Cat.Hom.toNatIso (P.mapComp' f.toLoc g.toLoc fg.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, h]))) M a

/-- Conjugation of the iterated functor map along `f` and `g` by `Pseudofunctor.compIso` recovers
the functor map along `fg` (in particular, pullback when `B₀` is an opposite category). -/
@[reassoc]
lemma compIso_naturality_2 {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D)
    (h : f ≫ g = fg) {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.compIso f g fg h M).hom ≫
        (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map φ) ≫
        (P.compIso f g fg h N).inv =
      (P.map fg.toLoc).toFunctor.map φ := by
  simpa only [compIso_hom, compIso_inv] using
    P.mapComp'_naturality_2 f.toLoc g.toLoc fg.toLoc (by simp [← Quiver.Hom.comp_toLoc, h]) φ

/-- Naturality of the forward morphism of `Pseudofunctor.idIso`. -/
@[reassoc]
lemma idIso_hom_naturality {A : B₀} {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.map (𝟙 A).toLoc).toFunctor.map φ ≫ (P.idIso N).hom = (P.idIso M).hom ≫ φ := by
  rw [idIso_hom, idIso_hom]
  exact (Cat.Hom.toNatIso (P.mapId (.mk A))).hom.naturality φ

/-- Naturality of the inverse morphism of `Pseudofunctor.idIso`. -/
@[reassoc]
lemma idIso_inv_naturality {A : B₀} {M N : P.obj (.mk A)} (φ : M ⟶ N) :
    (P.idIso M).inv ≫ (P.map (𝟙 A).toLoc).toFunctor.map φ = φ ≫ (P.idIso N).inv := by
  rw [idIso_inv, idIso_inv]
  exact ((Cat.Hom.toNatIso (P.mapId (.mk A))).inv.naturality φ).symm

/-- Associativity of `Pseudofunctor.compIso` across arbitrary factorizations. -/
@[reassoc]
lemma compIso_hom_comp_map_compIso_hom {A B D E : B₀} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
    (fg : A ⟶ D) (gh : B ⟶ E) (fgh : A ⟶ E) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (M : P.obj (.mk A)) :
    (P.compIso fg h fgh hfgh M).hom ≫
        (P.map h.toLoc).toFunctor.map (P.compIso f g fg hfg M).hom =
      (P.compIso f gh fgh hfgh' M).hom ≫
        (P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M)).hom := by
  simpa only [compIso_hom] using P.mapComp'_hom_app_comp_map_mapComp'_hom_app
    f.toLoc g.toLoc h.toLoc fg.toLoc gh.toLoc fgh.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, hfg]) (by simp [← Quiver.Hom.comp_toLoc, hgh])
    (by simp [← Quiver.Hom.comp_toLoc, hfgh]) (by simp [← Quiver.Hom.comp_toLoc, hfgh']) M

/-- Inverse associativity of `Pseudofunctor.compIso` across arbitrary factorizations. -/
@[reassoc]
lemma map_compIso_inv_comp_compIso_inv {A B D E : B₀} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
    (fg : A ⟶ D) (gh : B ⟶ E) (fgh : A ⟶ E) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (M : P.obj (.mk A)) :
    (P.map h.toLoc).toFunctor.map (P.compIso f g fg hfg M).inv ≫
        (P.compIso fg h fgh hfgh M).inv =
      (P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M)).inv ≫
        (P.compIso f gh fgh hfgh' M).inv := by
  have := congrArg Iso.inv (Iso.ext
    (P.compIso_hom_comp_map_compIso_hom f g h fg gh fgh hfg hgh hfgh hfgh' M) :
    P.compIso fg h fgh hfgh M ≪≫ (P.map h.toLoc).toFunctor.mapIso (P.compIso f g fg hfg M) =
      P.compIso f gh fgh hfgh' M ≪≫ P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M))
  simpa using this

/-- Left unit law expressing `compIso (𝟙 A) f` in terms of `idIso`. -/
lemma compIso_id_comp {A B : B₀} (f : A ⟶ B) (h : 𝟙 A ≫ f = f := by cat_disch)
    (M : P.obj (.mk A)) :
    P.compIso (𝟙 A) f f h M = (P.map f.toLoc).toFunctor.mapIso (P.idIso M).symm := by
  ext
  rw [compIso_hom, Functor.mapIso_hom, Iso.symm_hom, idIso_inv]
  simp [Quiver.Hom.id_toLoc, P.mapComp'_id_comp_hom_app]

/-- The forward morphism of `compIso (𝟙 A) f` is `f_* (idIso M).inv`. -/
@[simp]
lemma compIso_id_comp_hom {A B : B₀} (f : A ⟶ B) (h : 𝟙 A ≫ f = f := by cat_disch)
    (M : P.obj (.mk A)) :
    (P.compIso (𝟙 A) f f h M).hom = (P.map f.toLoc).toFunctor.map (P.idIso M).inv := by
  rw [P.compIso_id_comp f h M]
  rfl

/-- The inverse morphism of `compIso (𝟙 A) f` is `f_* (idIso M).hom`. -/
@[simp]
lemma compIso_id_comp_inv {A B : B₀} (f : A ⟶ B) (h : 𝟙 A ≫ f = f := by cat_disch)
    (M : P.obj (.mk A)) :
    (P.compIso (𝟙 A) f f h M).inv = (P.map f.toLoc).toFunctor.map (P.idIso M).hom := by
  rw [P.compIso_id_comp f h M]
  rfl

/-- Right unit law expressing `compIso f (𝟙 B)` in terms of `idIso`. -/
lemma compIso_comp_id {A B : B₀} (f : A ⟶ B) (h : f ≫ 𝟙 B = f := by cat_disch)
    (M : P.obj (.mk A)) :
    P.compIso f (𝟙 B) f h M = (P.idIso ((P.map f.toLoc).toFunctor.obj M)).symm := by
  ext
  rw [compIso_hom, Iso.symm_hom, idIso_inv]
  simp [Quiver.Hom.id_toLoc, P.mapComp'_comp_id_hom_app]

/-- The forward morphism of `compIso f (𝟙 B)` is `(idIso (f_* M)).inv`. -/
@[simp]
lemma compIso_comp_id_hom {A B : B₀} (f : A ⟶ B) (h : f ≫ 𝟙 B = f := by cat_disch)
    (M : P.obj (.mk A)) :
    (P.compIso f (𝟙 B) f h M).hom = (P.idIso ((P.map f.toLoc).toFunctor.obj M)).inv := by
  rw [P.compIso_comp_id f h M]
  rfl

/-- The inverse morphism of `compIso f (𝟙 B)` is `(idIso (f_* M)).hom`. -/
@[simp]
lemma compIso_comp_id_inv {A B : B₀} (f : A ⟶ B) (h : f ≫ 𝟙 B = f := by cat_disch)
    (M : P.obj (.mk A)) :
    (P.compIso f (𝟙 B) f h M).inv = (P.idIso ((P.map f.toLoc).toFunctor.obj M)).hom := by
  rw [P.compIso_comp_id f h M]
  rfl

/-- Two morphisms `M ⟶ N` in `P.obj (.mk X)` have equal iterated images under `P.map` along
`f : X ⟶ Y` and `g : Y ⟶ Z` if and only if they have equal images along `f ≫ g` (in particular,
for pullbacks when `B₀` is an opposite category). -/
@[simp]
lemma map_map_eq_iff_map_comp {X Y Z : B₀} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M N : P.obj (.mk X)} {φ ψ : M ⟶ N} :
    (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map φ) =
      (P.map g.toLoc).toFunctor.map ((P.map f.toLoc).toFunctor.map ψ) ↔
      (P.map (f ≫ g).toLoc).toFunctor.map φ =
        (P.map (f ≫ g).toLoc).toFunctor.map ψ := by
  rw [← P.compIso_naturality_1 f g (f ≫ g) rfl φ,
    ← P.compIso_naturality_1 f g (f ≫ g) rfl ψ, cancel_epi, cancel_mono]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Functor

open Bicategory

/-- Composing the locally discrete promotion with the promoted identity of the strict target
recovers the direct promotion. The comparison is propositional because composition introduces
additional unit and composition isomorphisms. -/
theorem toPseudofunctor_comp_id_eq_toPseudofunctor' {D B : Type*} [Category* D]
    [Bicategory B] [Strict B] (F : D ⥤ B) :
    F.toPseudofunctor.comp (𝟭 B).toPseudofunctor' = F.toPseudofunctor' := by
  have hext (P Q : LocallyDiscrete D ⥤ᵖ B)
      (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
      (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
      P = Q := by
    cases P
    cases Q
    rw [@Pseudofunctor.mk.injEq]
    exact ⟨h, hi, hc⟩
  apply hext
  · -- The object and arrow maps agree. Local discreteness then determines all 2-cell maps.
    have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete D) B)
        (h : P.toPrelaxFunctorStruct.toPrefunctor = Q.toPrelaxFunctorStruct.toPrefunctor) :
        P = Q := by
      cases P with
      | mk ps pi pc =>
        cases Q with
        | mk qs qi qc =>
          cases ps
          cases qs
          rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
          obtain rfl := h
          refine ⟨rfl, heq_of_eq ?_⟩
          funext a b f g η
          obtain rfl := LocallyDiscrete.eq_of_hom η
          rw [Subsingleton.elim η (𝟙 f)]
          exact (pi f).trans (qi f).symm
    exact prelaxExt _ _ rfl
  · apply heq_of_eq
    funext a
    apply Iso.ext
    obtain ⟨a⟩ := a
    rw [Pseudofunctor.comp_mapId_eq_mapId']
    simp only [Pseudofunctor.mapId', PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapId,
      eqToIso.hom]
    exact Category.comp_id _
  · apply heq_of_eq
    funext a b c f g
    apply Iso.ext
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
      Functor.toPseudofunctor'_mapComp, eqToIso.hom]
    exact Category.comp_id _

end CategoryTheory.Functor
