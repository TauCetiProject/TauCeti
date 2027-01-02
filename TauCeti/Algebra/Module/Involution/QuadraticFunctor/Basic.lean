/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import TauCeti.Algebra.Module.Involution.FormDual
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Quadratic functors with cross-effect the pairings

Let `J` be a module with involution on `M` over a ring `R`, and let `S` be a class of `R`-modules.
This file defines the contravariant functors `F` from `S` to abelian groups which are quadratic,
with the `M`-valued pairings as their cross-effect. Following Schlichting, the structure on `F`
consists of natural additive maps

`{pairings on P} --transfer--> F(P) --restriction--> {pairings on P}`,

the first invariant under transposition and the second with symmetric values, whose composite is the
symmetrization `φ ↦ φ + φᵀ`, and such that the deviation of `F` from additivity is given by

`F(u + v) x = F(u) x + F(v) x + transfer (restriction x ∘ (u, v))`.

For the two projections `u` and `v` of `P ⊕ P'`, this formula shows that an element of `F(P ⊕ P')`
which vanishes on `P` and on `P'` is the transfer of a pairing between `P` and `P'`. In this sense
the pairings are the cross-effect of `F`, and `F` is polynomial of degree two because they are
biadditive. This file works with the transfer and the restriction throughout, so that `S` need not
be closed under direct sums. The basic examples are the functors of hermitian forms with values in a
form parameter. On finitely generated projective modules there are no others
(`TauCeti.Algebra.Module.Involution.QuadraticFunctor.Equivalence`).

## Main definitions

* `TauCeti.ModuleWithInvolution.QuadraticStructure J F`: the structure of a quadratic functor on
  `F`, with cross-effect the pairings with values in `J`.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor J S`: the category of quadratic functors on `S`.

## Main results

* `TauCeti.ModuleWithInvolution.QuadraticFunctor.Hom.app_injective_of_sum_comp_eq_id` and
  `TauCeti.ModuleWithInvolution.QuadraticFunctor.Hom.app_surjective_of_sum_comp_eq_id`: a morphism
  of quadratic functors which is injective, or surjective, at modules `X i` is so at every module
  whose identity is a finite sum of maps which factor through the `X i`.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor.isIso_iff_bijective_app`: the isomorphisms are the
  morphisms which are bijective at every module of `S`.

## References

* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273, Definition 2.1 (form categories).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
-/

public section

universe w t v u

open CategoryTheory Opposite

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommMonoid M] [Module R M]
  (J : ModuleWithInvolution R M) {S : ObjectProperty (ModuleCat.{t} R)}

/-- The structure of a quadratic functor on a contravariant functor `F` from a class of modules to
abelian groups, with cross-effect the pairings with values in `J`: natural additive maps from and
to the pairings, compatible with transposition, whose composite is the symmetrization and which
determine the deviation of `F` from additivity. -/
@[ext]
structure QuadraticStructure (F : S.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}) where
  /-- The map from the pairings on a module to the value of the functor. -/
  transfer (P : S.FullSubcategory) : (P.obj →ₗ[R] J.FormDual P.obj) →+ F.obj (op P)
  /-- The map from the value of the functor to the pairings on the module. -/
  restriction (P : S.FullSubcategory) : F.obj (op P) →+ (P.obj →ₗ[R] J.FormDual P.obj)
  transfer_formTranspose (P : S.FullSubcategory) (φ : P.obj →ₗ[R] J.FormDual P.obj) :
    transfer P (J.formTranspose φ) = transfer P φ
  formTranspose_restriction (P : S.FullSubcategory) (x : F.obj (op P)) :
    J.formTranspose (restriction P x) = restriction P x
  restriction_transfer (P : S.FullSubcategory) (φ : P.obj →ₗ[R] J.FormDual P.obj) :
    restriction P (transfer P φ) = φ + J.formTranspose φ
  map_transfer {P P' : S.FullSubcategory} (u : P ⟶ P') (φ : P'.obj →ₗ[R] J.FormDual P'.obj) :
    F.map u.op (transfer P' φ) = transfer P (J.formDualMap u.hom.hom ∘ₗ φ ∘ₗ u.hom.hom)
  restriction_map {P P' : S.FullSubcategory} (u : P ⟶ P') (x : F.obj (op P')) :
    restriction P (F.map u.op x) = J.formDualMap u.hom.hom ∘ₗ restriction P' x ∘ₗ u.hom.hom
  map_add_apply {P P' : S.FullSubcategory} (u v : P ⟶ P') (x : F.obj (op P')) :
    F.map (u + v).op x = F.map u.op x + F.map v.op x +
      transfer P (J.formDualMap v.hom.hom ∘ₗ restriction P' x ∘ₗ u.hom.hom)

namespace QuadraticStructure

attribute [simp] transfer_formTranspose formTranspose_restriction restriction_transfer map_transfer
  restriction_map

variable {J} {F : S.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}} (q : J.QuadraticStructure F)

include q in
/-- A quadratic functor is reduced: it sends zero maps to zero. -/
theorem map_zero_apply {P P' : S.FullSubcategory} (x : F.obj (op P')) :
    F.map (0 : P ⟶ P').op x = 0 := by
  simpa using q.map_add_apply (0 : P ⟶ P') 0 x

include q in
/-- A quadratic functor preserves zero morphisms. -/
theorem preservesZeroMorphisms : F.PreservesZeroMorphisms where
  map_zero P P' := by
    ext x
    simpa using q.map_zero_apply (P := P'.unop) (P' := P.unop) x

/-- The restriction of a quadratic structure along an inclusion of classes of modules. -/
@[expose]
def restrict {S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S) :
    J.QuadraticStructure ((ObjectProperty.ιOfLE h).op ⋙ F) where
  transfer P := q.transfer ((ObjectProperty.ιOfLE h).obj P)
  restriction P := q.restriction ((ObjectProperty.ιOfLE h).obj P)
  transfer_formTranspose P := q.transfer_formTranspose ((ObjectProperty.ιOfLE h).obj P)
  formTranspose_restriction P := q.formTranspose_restriction ((ObjectProperty.ιOfLE h).obj P)
  restriction_transfer P := q.restriction_transfer ((ObjectProperty.ιOfLE h).obj P)
  map_transfer u := q.map_transfer ((ObjectProperty.ιOfLE h).map u)
  restriction_map u := q.restriction_map ((ObjectProperty.ιOfLE h).map u)
  map_add_apply u v x := by
    rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, Functor.map_add]
    exact q.map_add_apply ((ObjectProperty.ιOfLE h).map u) ((ObjectProperty.ιOfLE h).map v) x

@[simp]
theorem restrict_transfer {S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S)
    (P : S'.FullSubcategory) :
    (q.restrict h).transfer P = q.transfer ((ObjectProperty.ιOfLE h).obj P) :=
  (rfl)

@[simp]
theorem restrict_restriction {S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S)
    (P : S'.FullSubcategory) :
    (q.restrict h).restriction P = q.restriction ((ObjectProperty.ιOfLE h).obj P) :=
  (rfl)

end QuadraticStructure

variable (S) in
/-- The category of quadratic functors on a class `S` of `R`-modules, with cross-effect the pairings
with values in `J`. -/
structure QuadraticFunctor where
  /-- The underlying functor. -/
  functor : S.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}
  /-- The quadratic structure of the underlying functor. -/
  str : J.QuadraticStructure functor

namespace QuadraticFunctor

variable {J}

/-- A morphism of quadratic functors: a natural transformation compatible with the maps from and to
the pairings. -/
@[ext]
structure Hom (F G : QuadraticFunctor.{w} J S) where
  /-- The underlying natural transformation. -/
  hom : F.functor ⟶ G.functor
  app_transfer (P : S.FullSubcategory) (φ : P.obj →ₗ[R] J.FormDual P.obj) :
    hom.app (op P) (F.str.transfer P φ) = G.str.transfer P φ
  restriction_app (P : S.FullSubcategory) (x : F.functor.obj (op P)) :
    G.str.restriction P (hom.app (op P) x) = F.str.restriction P x

attribute [simp] Hom.app_transfer Hom.restriction_app

instance : Category (QuadraticFunctor.{w} J S) where
  Hom F G := Hom F G
  id F := { hom := 𝟙 _, app_transfer := by simp, restriction_app := by simp }
  comp α β :=
    { hom := α.hom ≫ β.hom
      app_transfer := by simp
      restriction_app := by simp }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {F G : QuadraticFunctor.{w} J S} {α β : F ⟶ G} (h : α.hom = β.hom) : α = β :=
  Hom.ext h

@[simp]
theorem id_hom (F : QuadraticFunctor.{w} J S) : Hom.hom (𝟙 F) = 𝟙 F.functor :=
  (rfl)

@[simp]
theorem comp_hom {F G H : QuadraticFunctor.{w} J S} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom :=
  (rfl)

instance (F : QuadraticFunctor.{w} J S) : F.functor.PreservesZeroMorphisms :=
  F.str.preservesZeroMorphisms

/-! ### Decompositions of the identity -/

namespace Hom

variable {F G : QuadraticFunctor.{w} J S} (α : F.Hom G) {P : S.FullSubcategory} {ι : Type*}
  [Fintype ι] {X : ι → S.FullSubcategory} {p : ∀ i, P ⟶ X i} {q : ∀ i, X i ⟶ P}

/-- If the identity of `P` is a finite sum of maps which factor through modules `X i`, then a
morphism of quadratic functors which is injective at every `X i` is injective at `P`. -/
theorem app_injective_of_sum_comp_eq_id (hpq : ∑ i, p i ≫ q i = 𝟙 P)
    (hα : ∀ i, Function.Injective (α.hom.app (op (X i)))) :
    Function.Injective (α.hom.app (op P)) := by
  intro x y hxy
  have hρ : F.str.restriction P x = F.str.restriction P y := by
    rw [← α.restriction_app, hxy, α.restriction_app]
  -- `x` and `y` have the same pullbacks along the maps through the `X i`, so along their sum.
  have h : F.functor.map (∑ i, p i ≫ q i).op x = F.functor.map (∑ i, p i ≫ q i).op y := by
    refine Finset.sum_induction _ (fun w : P ⟶ P ↦ F.functor.map w.op x = F.functor.map w.op y)
      (fun w w' hw hw' ↦ ?_) ?_ fun i _ ↦ ?_
    · rw [F.str.map_add_apply, F.str.map_add_apply, hw, hw', hρ]
    · rw [F.str.map_zero_apply, F.str.map_zero_apply]
    · have hq : F.functor.map (q i).op x = F.functor.map (q i).op y :=
        hα i <| by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
      simp [hq]
  simpa [hpq] using h

/-- If the identity of `P` is a finite sum of maps which factor through modules `X i`, then a
morphism of quadratic functors which is surjective at every `X i` is surjective at `P`. -/
theorem app_surjective_of_sum_comp_eq_id (hpq : ∑ i, p i ≫ q i = 𝟙 P)
    (hα : ∀ i, Function.Surjective (α.hom.app (op (X i)))) :
    Function.Surjective (α.hom.app (op P)) := by
  intro y
  -- The pullbacks of `y` along the maps through the `X i` are in the image, so along their sum.
  have h : ∃ x, α.hom.app (op P) x = G.functor.map (∑ i, p i ≫ q i).op y := by
    refine Finset.sum_induction _
      (fun w : P ⟶ P ↦ ∃ x, α.hom.app (op P) x = G.functor.map w.op y) ?_ ?_ fun i _ ↦ ?_
    · rintro w w' ⟨x, hx⟩ ⟨x', hx'⟩
      refine ⟨x + x' + F.str.transfer P
        (J.formDualMap w'.hom.hom ∘ₗ G.str.restriction P y ∘ₗ w.hom.hom), ?_⟩
      rw [G.str.map_add_apply]
      simp [hx, hx']
    · exact ⟨0, by rw [map_zero, G.str.map_zero_apply]⟩
    · obtain ⟨x, hx⟩ := hα i (G.functor.map (q i).op y)
      exact ⟨F.functor.map (p i).op x, by simp [NatTrans.naturality_apply, hx]⟩
  simpa [hpq] using h

end Hom

/-! ### Isomorphisms -/

/-- The isomorphisms of quadratic functors are the morphisms which are bijective at every module. -/
theorem isIso_iff_bijective_app {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G) :
    IsIso α ↔ ∀ P, Function.Bijective (α.hom.app (op P)) := by
  refine ⟨fun _ P ↦ ?_, fun h ↦ ?_⟩
  · have : IsIso α.hom := ⟨(inv α).hom, by rw [← comp_hom, IsIso.hom_inv_id, id_hom],
      by rw [← comp_hom, IsIso.inv_hom_id, id_hom]⟩
    exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  · have (P : S.FullSubcategoryᵒᵖ) : IsIso (α.hom.app P) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (h P.unop)
    have : IsIso α.hom := NatIso.isIso_of_isIso_app _
    have hinv (P : S.FullSubcategory) (y : G.functor.obj (op P)) :
        α.hom.app (op P) ((inv α.hom).app (op P) y) = y := by simp
    let β : G ⟶ F :=
      { hom := inv α.hom
        app_transfer P φ := (h P).injective <| by rw [hinv, α.app_transfer]
        restriction_app P y := by rw [← α.restriction_app, hinv] }
    exact ⟨β, hom_ext (by rw [comp_hom, IsIso.hom_inv_id, id_hom]),
      hom_ext (by rw [comp_hom, IsIso.inv_hom_id, id_hom])⟩

/-! ### Restriction to a smaller class of modules -/

/-- The restriction of quadratic functors along an inclusion of classes of modules. -/
@[expose]
def restrict {S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S) :
    QuadraticFunctor.{w} J S ⥤ QuadraticFunctor.{w} J S' where
  obj F := ⟨(ObjectProperty.ιOfLE h).op ⋙ F.functor, F.str.restrict h⟩
  map α :=
    { hom := Functor.whiskerLeft (ObjectProperty.ιOfLE h).op α.hom
      app_transfer := by simp
      restriction_app := by simp }

section restrict

variable {S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S)

@[simp]
theorem restrict_obj_functor (F : QuadraticFunctor.{w} J S) :
    ((restrict h).obj F).functor = (ObjectProperty.ιOfLE h).op ⋙ F.functor :=
  rfl

@[simp]
theorem restrict_obj_str (F : QuadraticFunctor.{w} J S) :
    ((restrict h).obj F).str = F.str.restrict h :=
  rfl

@[simp]
theorem restrict_map_hom {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G) :
    ((restrict h).map α).hom = Functor.whiskerLeft (ObjectProperty.ιOfLE h).op α.hom :=
  rfl

end restrict

end QuadraticFunctor

end TauCeti.ModuleWithInvolution
