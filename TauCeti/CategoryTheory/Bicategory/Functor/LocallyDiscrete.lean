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
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Category.Basic

import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.Prelax
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Products.Basic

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
composition comparisons. The restriction `F.over U` of `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ B` to the
slice `Over U` is the instance `P = (Over.forget U).op.toPseudofunctor` of such a composite, and
the restriction `F.restrictFiber p` of `F : LocallyDiscrete (Γ × D) ⥤ᵖ B` to the strict fiber of
the first projection at `p` is the instance `P = (Prod.sectR p D).toPseudofunctor`.
The constant pseudofunctor `CategoryTheory.Pseudofunctor.constant C D` on `C` with fibre a
category `D` is Mathlib's `Functor.toPseudofunctor'` of the constant functor at `D`: its pullback
functors and its unit and composition isomorphisms are identities.

Finally, `CategoryTheory.LocallyDiscrete.mkCatPseudofunctor` builds a pseudofunctor
`LocallyDiscrete B₀ ⥤ᵖ Cat` from functors, unit isomorphisms and composition isomorphisms
`map fg ≅ map f ⋙ map g` given at arbitrary factorizations `f ≫ g = fg`, from componentwise
associativity and unit laws. For unexposed downstream use, `CategoryTheory.Pseudofunctor.compIso`
and `CategoryTheory.Pseudofunctor.idIso` package these comparison isomorphisms objectwise together
with their naturality, associativity, and unit laws. The condition that isomorphisms between the
pullbacks of a family of objects are compatible with the composition comparisons is
`CategoryTheory.Pseudofunctor.IsMapCompCompatible`. For functors `F : C ⥤ D` and `G : D ⥤ B`
into a strict bicategory `B`, `CategoryTheory.Functor.toPseudofunctor_comp_toPseudofunctor'`
identifies `F.toPseudofunctor.comp G.toPseudofunctor'` with `(F ⋙ G).toPseudofunctor'`. For a
strict diagram of categories `K : J ⥤ Cat`, the comparison isomorphisms `compIso` of
`K.toPseudofunctor'` are identities of objects
(`CategoryTheory.Functor.toPseudofunctor'_compIso_hom`).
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

variable {C : Type*} [Category* C] {B : Type*} [Bicategory B]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ B) (U : C)

/-- The restriction of a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ B` to the slice `Over U`,
that is `F` precomposed with `(Over.forget U).op`. Its value at `X : Over U` is the value of `F`
at `X.left`, and its action on `g : X ⟶ Y` is the action of `F` on `g.left`. -/
abbrev over : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ B :=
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
at a given triple of composable arrows and factorizations, implies the associativity of their
inverses. -/
@[reassoc]
lemma inv_associativity_of_hom_associativity
    (mapComp : ∀ {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂), f ≫ g = fg →
      (map f ⋙ map g ≅ map fg))
    {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
    (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (x : obj b₀)
    (hassoc : (map h).map ((mapComp f g fg hfg).hom.app x) ≫ (mapComp fg h fgh hfgh).hom.app x =
      (mapComp g h gh hgh).hom.app ((map f).obj x) ≫
        (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app x) :
    (mapComp fg h fgh hfgh).inv.app x ≫ (map h).map ((mapComp f g fg hfg).inv.app x) =
      (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).inv.app x ≫
        (mapComp g h gh hgh).inv.app ((map f).obj x) := by
  have := congrArg Iso.inv (Iso.ext hassoc :
    (map h).mapIso ((mapComp f g fg hfg).app x) ≪≫ (mapComp fg h fgh hfgh).app x =
      (mapComp g h gh hgh).app ((map f).obj x) ≪≫
        (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).app x)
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
    {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (fg : b₀ ⟶ b₂)
    (gh : b₁ ⟶ b₃) (fgh fgh' : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh') (x : obj b₀)
    (hassoc : (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
      (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app x ≫
        (mapComp g h gh hgh).hom.app ((map f).obj x)) :
    (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) ≫
        (mapComp g h gh hgh).inv.app ((map f).obj x) ≫ (mapComp f gh fgh' hfgh').inv.app x =
      eqToHom (by rw [← hfgh', Category.comp_eq_of_comp_eq hfg hgh hfgh]) := by
  obtain rfl : fgh' = fgh := hfgh'.symm.trans (Category.comp_eq_of_comp_eq hfg hgh hfgh)
  rw [← Category.assoc, hassoc]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, eqToHom_refl]

/-- Left unitality of composition isomorphisms `map fg ≅ map f ⋙ map g`, in the form of the left
unitality condition of a pseudofunctor, for a composite `k` of `𝟙 b₀` and `f`. -/
lemma mapComp_left_unitality_eqToHom
    {b₀ b₁ : B₀} (f k : b₀ ⟶ b₁) (hk : 𝟙 b₀ ≫ f = k) (x : obj b₀)
    (h : (mapComp (𝟙 b₀) f f (Category.id_comp f)).hom.app x ≫
      (map f).map ((mapId b₀).hom.app x) = 𝟙 _) :
    (mapComp (𝟙 b₀) f k hk).hom.app x ≫ (map f).map ((mapId b₀).hom.app x) =
      eqToHom (by simp [← hk]) := by
  obtain rfl : k = f := hk.symm.trans (Category.id_comp f)
  rw [h, eqToHom_refl]

/-- Right unitality of composition isomorphisms `map fg ≅ map f ⋙ map g`, in the form of the
right unitality condition of a pseudofunctor, for a composite `k` of `f` and `𝟙 b₁`. -/
lemma mapComp_right_unitality_eqToHom
    {b₀ b₁ : B₀} (f k : b₀ ⟶ b₁) (hk : f ≫ 𝟙 b₁ = k) (x : obj b₀)
    (h : (mapComp f (𝟙 b₁) f (Category.comp_id f)).hom.app x ≫
      (mapId b₁).hom.app ((map f).obj x) = 𝟙 _) :
    (mapComp f (𝟙 b₁) k hk).hom.app x ≫ (mapId b₁).hom.app ((map f).obj x) =
      eqToHom (by simp [← hk]) := by
  obtain rfl : k = f := hk.symm.trans (Category.comp_id f)
  rw [h, eqToHom_refl]

/-- Constructor for pseudofunctors `LocallyDiscrete B₀ ⥤ᵖ Cat` with value `obj b` at `b`, from
functors `map f`, unit isomorphisms `map (𝟙 b) ≅ 𝟭` and composition isomorphisms
`map fg ≅ map f ⋙ map g` at arbitrary factorizations `f ≫ g = fg`. Since the coherence
conditions are required at arbitrary factorizations, they are stated componentwise without the
`eqToHom` relating `(f ≫ g) ≫ h` and `f ≫ g ≫ h`. -/
def mkCatPseudofunctor
    (associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
      (hfgh : fg ≫ h = fgh) (x : obj b₀),
      (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
        (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app x ≫
          (mapComp g h gh hgh).hom.app ((map f).obj x))
    (left_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (x : obj b₀),
      (mapComp (𝟙 b₀) f f (Category.id_comp f)).hom.app x ≫
        (map f).map ((mapId b₀).hom.app x) = 𝟙 _)
    (right_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (x : obj b₀),
      (mapComp f (𝟙 b₁) f (Category.comp_id f)).hom.app x ≫
        (mapId b₁).hom.app ((map f).obj x) = 𝟙 _) :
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
      exact mapComp_associativity_eqToHom map mapComp f g h (f ≫ g) (g ≫ h) ((f ≫ g) ≫ h)
        (f ≫ g ≫ h) rfl rfl rfl rfl x (associativity _ _ _ _ _ _ _ _ _ _))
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
        (mapComp_left_unitality_eqToHom map mapId mapComp f (𝟙 _ ≫ f) rfl x
          (left_unitality _ _)))
    (fun f ↦ by
      ext x
      simp only [Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
        Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans, NatTrans.comp_app,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans,
        eqToHom_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Functor.comp_obj, Cat.Hom.id_toFunctor]
      -- As for the left unitor.
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (mapComp_right_unitality_eqToHom map mapId mapComp f (f ≫ 𝟙 _) rfl x
          (right_unitality _ _)))

section

variable {mapId mapComp}
  {associativity : ∀ {b₀ b₁ b₂ b₃ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
    (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (x : obj b₀),
    (mapComp fg h fgh hfgh).hom.app x ≫ (map h).map ((mapComp f g fg hfg).hom.app x) =
      (mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app x ≫
          (mapComp g h gh hgh).hom.app ((map f).obj x)}
  {left_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (x : obj b₀),
    (mapComp (𝟙 b₀) f f (Category.id_comp f)).hom.app x ≫
        (map f).map ((mapId b₀).hom.app x) = 𝟙 _}
  {right_unitality : ∀ {b₀ b₁ : B₀} (f : b₀ ⟶ b₁) (x : obj b₀),
    (mapComp f (𝟙 b₁) f (Category.comp_id f)).hom.app x ≫
        (mapId b₁).hom.app ((map f).obj x) = 𝟙 _}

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

namespace Quiver.Hom

open CategoryTheory Opposite

/-- A factorization `x ≫ y = z` in `C` gives the factorization `y.op.toLoc ≫ x.op.toLoc =
z.op.toLoc` in `LocallyDiscrete Cᵒᵖ`. -/
lemma op_toLoc_comp_op_toLoc {C : Type*} [CategoryStruct C] {X Y Z : C} {x : X ⟶ Y} {y : Y ⟶ Z}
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

/-- For the composite `f ≫ g` itself, the forward morphism of `Pseudofunctor.compIso` is the
component of the composition comparison `Pseudofunctor.mapComp`. -/
lemma compIso_hom_eq_mapComp {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (M : P.obj (.mk A)) :
    (P.compIso f g (f ≫ g) rfl M).hom = (P.mapComp f.toLoc g.toLoc).hom.toNatTrans.app M := by
  rw [compIso_hom, ← P.mapComp'_eq_mapComp]
  -- The two sides differ only in the index `(f ≫ g).toLoc` against `f.toLoc ≫ g.toLoc` of
  -- `mapComp'`, which are equal by definition of the composition in `LocallyDiscrete B₀`.
  rfl

/-- For the composite `f ≫ g` itself, the inverse morphism of `Pseudofunctor.compIso` is the
component of the inverse composition comparison `Pseudofunctor.mapComp`. -/
lemma compIso_inv_eq_mapComp {A B D : B₀} (f : A ⟶ B) (g : B ⟶ D) (M : P.obj (.mk A)) :
    (P.compIso f g (f ≫ g) rfl M).inv = (P.mapComp f.toLoc g.toLoc).inv.toNatTrans.app M := by
  rw [compIso_inv, ← P.mapComp'_eq_mapComp]
  -- As in `compIso_hom_eq_mapComp`, only the index of `mapComp'` differs, by definition.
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
    (hfgh : fg ≫ h = fgh) (M : P.obj (.mk A)) :
    (P.compIso fg h fgh hfgh M).hom ≫
        (P.map h.toLoc).toFunctor.map (P.compIso f g fg hfg M).hom =
      (P.compIso f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh) M).hom ≫
        (P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M)).hom := by
  simpa only [compIso_hom] using P.mapComp'_hom_app_comp_map_mapComp'_hom_app
    f.toLoc g.toLoc h.toLoc fg.toLoc gh.toLoc fgh.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, hfg]) (by simp [← Quiver.Hom.comp_toLoc, hgh])
    (by simp [← Quiver.Hom.comp_toLoc, hfgh]) M

/-- Inverse associativity of `Pseudofunctor.compIso` across arbitrary factorizations. -/
@[reassoc]
lemma map_compIso_inv_comp_compIso_inv {A B D E : B₀} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
    (fg : A ⟶ D) (gh : B ⟶ E) (fgh : A ⟶ E) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (M : P.obj (.mk A)) :
    (P.map h.toLoc).toFunctor.map (P.compIso f g fg hfg M).inv ≫
        (P.compIso fg h fgh hfgh M).inv =
      (P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M)).inv ≫
        (P.compIso f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh) M).inv := by
  simpa [compIso_inv] using P.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app
    f.toLoc g.toLoc h.toLoc fg.toLoc gh.toLoc fgh.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, hfg]) (by simp [← Quiver.Hom.comp_toLoc, hgh])
    (by simp [← Quiver.Hom.comp_toLoc, hfgh]) M

/-- Left unit law expressing `compIso (𝟙 A) f` in terms of `idIso`. -/
lemma compIso_id_comp {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    P.compIso (𝟙 A) f f (Category.id_comp f) M =
      (P.map f.toLoc).toFunctor.mapIso (P.idIso M).symm := by
  ext
  rw [compIso_hom, Functor.mapIso_hom, Iso.symm_hom, idIso_inv]
  simp [Quiver.Hom.id_toLoc, P.mapComp'_id_comp_hom_app]

/-- The forward morphism of `compIso (𝟙 A) f` is `f_* (idIso M).inv`. -/
@[simp]
lemma compIso_id_comp_hom {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    (P.compIso (𝟙 A) f f (Category.id_comp f) M).hom =
      (P.map f.toLoc).toFunctor.map (P.idIso M).inv := by
  rw [P.compIso_id_comp f M]
  rfl

/-- The inverse morphism of `compIso (𝟙 A) f` is `f_* (idIso M).hom`. -/
@[simp]
lemma compIso_id_comp_inv {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    (P.compIso (𝟙 A) f f (Category.id_comp f) M).inv =
      (P.map f.toLoc).toFunctor.map (P.idIso M).hom := by
  rw [P.compIso_id_comp f M]
  rfl

/-- Right unit law expressing `compIso f (𝟙 B)` in terms of `idIso`. -/
lemma compIso_comp_id {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    P.compIso f (𝟙 B) f (Category.comp_id f) M =
      (P.idIso ((P.map f.toLoc).toFunctor.obj M)).symm := by
  ext
  rw [compIso_hom, Iso.symm_hom, idIso_inv]
  simp [Quiver.Hom.id_toLoc, P.mapComp'_comp_id_hom_app]

/-- The forward morphism of `compIso f (𝟙 B)` is `(idIso (f_* M)).inv`. -/
@[simp]
lemma compIso_comp_id_hom {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    (P.compIso f (𝟙 B) f (Category.comp_id f) M).hom =
      (P.idIso ((P.map f.toLoc).toFunctor.obj M)).inv := by
  rw [P.compIso_comp_id f M]
  rfl

/-- The inverse morphism of `compIso f (𝟙 B)` is `(idIso (f_* M)).hom`. -/
@[simp]
lemma compIso_comp_id_inv {A B : B₀} (f : A ⟶ B) (M : P.obj (.mk A)) :
    (P.compIso f (𝟙 B) f (Category.comp_id f) M).inv =
      (P.idIso ((P.map f.toLoc).toFunctor.obj M)).hom := by
  rw [P.compIso_comp_id f M]
  rfl

open Opposite in
/-- For objects `x U` in the fibres of a pseudofunctor `F` and isomorphisms `m a` from the pullback
of `x U` along `a : V ⟶ U` to `x V`: the condition that the isomorphisms `m a` are compatible with
the composition isomorphisms of `F`. -/
structure IsMapCompCompatible (F : LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{v, u})
    (x : ∀ U : B₀, F.obj (.mk (op U)))
    (m : ∀ {U V : B₀} (a : V ⟶ U), (F.map a.op.toLoc).toFunctor.obj (x U) ≅ x V) : Prop where
  -- The hypothesis `h` is the one that `mapComp'` takes. For specific `F`, the kernel is slow to
  -- apply the statement with `b ≫ a = ab` instead.
  /-- The isomorphisms `m a` are compatible with the composition isomorphism of `a` and `b`. -/
  mapComp'_hom_app_comp ⦃U V W : B₀⦄ (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U)
    (h : a.op.toLoc ≫ b.op.toLoc = ab.op.toLoc) :
    (F.mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc h).hom.toNatTrans.app (x U) ≫
        (F.map b.op.toLoc).toFunctor.map (m a).hom ≫ (m b).hom = (m ab).hom

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Functor

open Bicategory

/-- Composing the locally discrete promotion of `F : C ⥤ D` with the strict-target promotion of
`G : D ⥤ B` recovers the direct promotion of `F ⋙ G`. The comparison is propositional because
composition introduces additional unit and composition isomorphisms. -/
theorem toPseudofunctor_comp_toPseudofunctor' {C D B : Type*} [Category* C] [Category* D]
    [Bicategory B] [Strict B] (F : C ⥤ D) (G : D ⥤ B) :
    F.toPseudofunctor.comp G.toPseudofunctor' = (F ⋙ G).toPseudofunctor' := by
  refine Pseudofunctor.hext
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b f g} η ↦ ?_)
    (fun ⟨a⟩ ↦ heq_of_eq (Iso.ext ?_)) (fun {a b c} ⟨f⟩ ⟨g⟩ ↦ heq_of_eq (Iso.ext ?_))
  · obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 f), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    rfl
  · rw [Pseudofunctor.comp_mapId_eq_mapId']
    simp only [Pseudofunctor.mapId', PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapId,
      eqToIso.hom]
    exact eqToHom_trans (congrArg G.map (F.map_id a)) (G.map_id (F.obj a))
  · rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
      Functor.toPseudofunctor'_mapComp, eqToIso.hom]
    exact eqToHom_trans (congrArg G.map (F.map_comp f g)) (G.map_comp (F.map f) (F.map g))

section CompIso

open Pseudofunctor

variable {J : Type*} [Category* J] (K : J ⥤ Cat.{v, u})

/-- The coherence isomorphisms of the pseudofunctor of a strict diagram of categories are
identities of objects. -/
@[simp]
theorem toPseudofunctor'_compIso_hom {i j k : J} (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k)
    (h : a ≫ b = ab) (X : K.toPseudofunctor'.obj (.mk i)) :
    (K.toPseudofunctor'.compIso a b ab h X).hom =
      eqToHom (by subst h; exact congrArg (fun F ↦ F.toFunctor.obj X) (K.map_comp a b)) := by
  subst h
  rw [compIso_hom_eq_mapComp]
  simp only [Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor, Functor.toPseudofunctor'_mapComp,
    eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans]
  exact eqToHom_app _ _

/-- The inverse coherence isomorphisms of the pseudofunctor of a strict diagram of categories are
identities of objects. -/
@[simp]
theorem toPseudofunctor'_compIso_inv {i j k : J} (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k)
    (h : a ≫ b = ab) (X : K.toPseudofunctor'.obj (.mk i)) :
    (K.toPseudofunctor'.compIso a b ab h X).inv =
      eqToHom (by subst h; exact congrArg (fun F ↦ F.toFunctor.obj X) (K.map_comp a b).symm) := by
  rw [← cancel_epi (K.toPseudofunctor'.compIso a b ab h X).hom, Iso.hom_inv_id,
    toPseudofunctor'_compIso_hom, eqToHom_trans, eqToHom_refl]

end CompIso

end CategoryTheory.Functor
