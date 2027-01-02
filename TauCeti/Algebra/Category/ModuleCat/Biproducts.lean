/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Category.ModuleCat.DirectSum
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic

/-!
# The carrier of a biproduct in `ModuleCat`

For an additive functor `F` to modules and a finite biproduct `⨁ f`, an element of `F.obj (⨁ f)` is
the sum of the images of its components, and `F.obj (⨁ f)` is the product of the modules
`F.obj (f j)`, so `F` has finitely generated value on a finite biproduct of objects with finitely
generated values.

A finite biproduct in `ModuleCat A` is the dependent function type `∀ i, P i`, through its
biproduct projections (Mathlib's `ModuleCat.biproductIsoPi` records this for index types in
`Type`). Over a finite index type the external direct sum `⨁ i, P i` is the same module
(`DirectSum.linearEquivFunOnFintype`), so a finite biproduct, indexed by a finite type in any
universe, is also the external direct sum of the carriers of its summands. We obtain this
identification by specializing the functorial equivalence to the identity functor. Its components
are the biproduct projections, and it sends each biproduct inclusion to the corresponding
direct-sum inclusion.

This is the transport along which results about `DirectSum` decompositions of a module — the
Krull-Schmidt theorem among them — can be read as results about biproducts in `ModuleCat A`.

For a binary biproduct, Mathlib's `ModuleCat.biprodIsoProd` identifies `M ⊞ N` with the product
module `M × N`; this file also records that it reads off the two biproduct projections and
carries the biproduct inclusions to `LinearMap.inl` and `LinearMap.inr`. A finite biproduct of
finitely generated modules over an arbitrary ring is finitely generated
(`ModuleCat.finite_biproduct`), and so is each summand of a finitely generated biproduct
(`ModuleCat.finite_of_finite_biproduct`).

## Main definitions

* `CategoryTheory.Functor.mapBiprodLinearEquiv`: for a functor preserving a binary biproduct,
  identify its value on the biproduct with the product of its values on the summands.
* `CategoryTheory.Functor.mapBiproductDirectSumEquiv`: for a functor preserving a biproduct,
  identify its value on the biproduct with the external direct sum of its values on the summands.
* `CategoryTheory.Functor.mapBiproductLinearEquiv`: for a functor preserving a finite biproduct,
  identify its value on the biproduct with the product of its values on the summands.
* `CategoryTheory.Functor.mapBiprodIsoProd`: for a functor out of `ModuleCat R` preserving the
  biproduct of `M` and `N`, identify the biproduct of its values on `M` and `N` with its value on
  the product module `M × N`.

* `TauCeti.biproductDirectSumEquiv`: the carrier of a finite biproduct in `ModuleCat A` is the
  external direct sum of the carriers of the summands.

## Main results

* `CategoryTheory.Functor.map_π_map_ι_apply`: the biproduct identity `ιₖ ≫ πⱼ = δₖⱼ` on elements of
  the values of a functor to modules that preserves zero morphisms.
* `CategoryTheory.Functor.sum_map_ι_map_π_apply`: for an additive functor `F` to modules and a
  finite biproduct `⨁ f`, an element of `F.obj (⨁ f)` is the sum of the images of its components.
* `CategoryTheory.Functor.bijective_map_biproduct_π`: for an additive functor `F` to modules and a
  finite biproduct `⨁ f`, the projections identify `F.obj (⨁ f)` with the product of the
  `F.obj (f j)`. In particular an element is determined by its images under the projections
  (`CategoryTheory.Functor.ext_map_π_apply`).
* `CategoryTheory.Functor.finite_obj_biproduct`: such a functor has finitely generated value on a
  finite biproduct of objects with finitely generated values.
* `CategoryTheory.Functor.map_biproductDesc_map_ι_apply`: for a functor to modules,
  `biproduct.desc g` after the `j`-th inclusion acts on values as `g j`.
* `CategoryTheory.Functor.component_mapBiproductDirectSumEquiv`: the `i`-th component of
  `mapBiproductDirectSumEquiv` is the value on the `i`-th biproduct projection.
* `CategoryTheory.Functor.map_biproductDesc_comp_mapBiproductDirectSumEquiv_symm`: under
  `mapBiproductDirectSumEquiv`, the value on `biproduct.desc g` is the sum of the values on the
  components `g j`.

* `TauCeti.component_biproductDirectSumEquiv`: its `i`-th component is the `i`-th biproduct
  projection.
* `TauCeti.biproductDirectSumEquiv_ι`: it carries the `i`-th biproduct inclusion to the `i`-th
  direct-sum inclusion.
* `ModuleCat.biprodIsoProd_hom_apply`: the coordinates of `ModuleCat.biprodIsoProd` are the
  biproduct projections.
* `ModuleCat.biprod_lift_apply_eq_zero_iff`: `biprod.lift f g` vanishes at an element exactly
  when `f` and `g` do.
* `ModuleCat.inl_comp_biprodIsoProd_hom`, `ModuleCat.inr_comp_biprodIsoProd_hom`: under
  `ModuleCat.biprodIsoProd`, the binary biproduct inclusions are `LinearMap.inl` and
  `LinearMap.inr`.
* `CategoryTheory.Functor.inl_comp_mapBiprodIsoProd_hom`,
  `CategoryTheory.Functor.inr_comp_mapBiprodIsoProd_hom`: under
  `CategoryTheory.Functor.mapBiprodIsoProd`, the binary biproduct inclusions are the values of the
  functor on `LinearMap.inl` and `LinearMap.inr`.
* `ModuleCat.biprod_lift_comp_biprodIsoProd_hom`, `ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod`:
  under `ModuleCat.biprodIsoProd`, `biprod.lift f g` and `biprod.desc f g` are the pair map
  `f.hom.prod g.hom` and the sum map `f.hom.coprod g.hom`.
* `ModuleCat.finite_biproduct`: a finite biproduct of finitely generated modules is finitely
  generated.
* `ModuleCat.finite_of_finite_biproduct`: the summands of a finitely generated biproduct are
  finitely generated.

* `ModuleCat.biprod_inl_fst_apply`, `ModuleCat.biprod_inr_fst_apply`,
  `ModuleCat.biprod_inl_snd_apply`, `ModuleCat.biprod_inr_snd_apply` and
  `ModuleCat.biprod_inl_fst_add_inr_snd_apply`: the binary biproduct projections and inclusions on
  elements.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] {R : Type*} [Ring R] (F : C ⥤ ModuleCat R)

/-- For a functor to modules, a morphism out of a biproduct, applied after the `j`-th inclusion on
values, acts as its `j`-th component. -/
@[simp]
theorem map_biproductDesc_map_ι_apply [HasZeroMorphisms C] {ι : Type*} {f : ι → C}
    [HasBiproduct f] {Y : C} (g : ∀ j, f j ⟶ Y) (j : ι) (v : F.obj (f j)) :
    (F.map (biproduct.desc g)).hom ((F.map (biproduct.ι f j)).hom v) = (F.map (g j)).hom v := by
  rw [← ModuleCat.comp_apply, ← F.map_comp, biproduct.ι_desc]

/-- The identity `ιₖ ≫ πⱼ = δₖⱼ` of a biproduct, on elements of the values of a functor to modules
that preserves zero morphisms. -/
theorem map_π_map_ι_apply [HasZeroMorphisms C] [F.PreservesZeroMorphisms] {ι : Type*}
    [DecidableEq ι] (f : ι → C) [HasBiproduct f] (j k : ι) (x : F.obj (f k)) :
    (F.map (biproduct.π f j)).hom ((F.map (biproduct.ι f k)).hom x) =
      Pi.single (M := fun i ↦ F.obj (f i)) k x j := by
  rw [← ModuleCat.comp_apply, ← F.map_comp]
  rcases eq_or_ne k j with rfl | h
  · simp
  · simp [biproduct.ι_π_ne f h, Pi.single_eq_of_ne h.symm]

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [Ring R] (F : C ⥤ ModuleCat R)
  [F.Additive]

/-- For an additive functor to modules, an element of the value on a finite biproduct is the sum
of the images of its components. -/
theorem sum_map_ι_map_π_apply {ι : Type*} [Fintype ι] (f : ι → C) [HasBiproduct f]
    (v : F.obj (⨁ f)) :
    ∑ j, (F.map (biproduct.ι f j)).hom ((F.map (biproduct.π f j)).hom v) = v := by
  have := congrArg (fun φ ↦ (F.map φ).hom v) (biproduct.total (f := f))
  simp only [F.map_sum, F.map_comp, F.map_id, ModuleCat.hom_sum, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at this
  exact this

/-- For an additive functor to modules, the projections identify the value on a finite biproduct
with the product of the values on the summands. -/
theorem bijective_map_biproduct_π {ι : Type*} [Finite ι] (f : ι → C) [HasBiproduct f] :
    Function.Bijective fun (v : F.obj (⨁ f)) j ↦ (F.map (biproduct.π f j)).hom v := by
  classical
  have := Fintype.ofFinite ι
  refine Function.bijective_iff_has_inverse.2 ⟨fun w ↦ ∑ j, (F.map (biproduct.ι f j)).hom (w j),
    F.sum_map_ι_map_π_apply f, fun w ↦ funext fun k ↦ ?_⟩
  simp [map_π_map_ι_apply]

/-- For an additive functor to modules, an element of the value on a finite biproduct is determined
by its images under the projections. -/
theorem ext_map_π_apply {ι : Type*} [Finite ι] {f : ι → C} [HasBiproduct f] {v v' : F.obj (⨁ f)}
    (h : ∀ j, (F.map (biproduct.π f j)).hom v = (F.map (biproduct.π f j)).hom v') :
    v = v' :=
  (F.bijective_map_biproduct_π f).injective (funext h)

/-- An additive functor to modules has finitely generated value on a finite biproduct of objects
with finitely generated values. -/
instance finite_obj_biproduct {ι : Type*} [Finite ι] (f : ι → C) [HasBiproduct f]
    [∀ j, Module.Finite R (F.obj (f j))] : Module.Finite R (F.obj (⨁ f)) := by
  have := Fintype.ofFinite ι
  refine Module.Finite.of_surjective
    (∑ j, (F.map (biproduct.ι f j)).hom ∘ₗ LinearMap.proj (R := R) j) fun v ↦ ?_
  refine ⟨fun j ↦ (F.map (biproduct.π f j)).hom v, ?_⟩
  simpa using F.sum_map_ι_map_π_apply f v

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) [F.PreservesZeroMorphisms]

section Family

variable {ι : Type*} (f : ι → C) [HasBiproduct f] [PreservesBiproduct f F]

/-- The value of a biproduct-preserving functor on a biproduct, as the external direct sum
of its values on the summands. -/
noncomputable def mapBiproductDirectSumEquiv :
    F.obj (⨁ f) ≃ₗ[R] DirectSum ι fun i ↦ F.obj (f i) := by
  letI : DecidableEq ι := Classical.typeDecidableEq ι
  exact (TauCeti.ModuleCat.directSumEquivOfIsColimit (X := fun i ↦ F.obj (f i))
    (isBilimitOfPreserves F (biproduct.isBilimit f)).isColimit).symm

/-- The inverse of `mapBiproductDirectSumEquiv` is the image of the biproduct inclusion
on each summand. -/
@[simp]
theorem mapBiproductDirectSumEquiv_symm_lof [dec : DecidableEq ι] (i : ι) (x : F.obj (f i)) :
    (F.mapBiproductDirectSumEquiv f).symm (DirectSum.lof R ι (fun i ↦ F.obj (f i)) i x) =
      F.map (biproduct.ι f i) x := by
  have he : dec = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst dec
  let : DecidableEq ι := Classical.typeDecidableEq ι
  unfold mapBiproductDirectSumEquiv
  refine (TauCeti.ModuleCat.directSumEquivOfIsColimit_lof
    (isBilimitOfPreserves F (biproduct.isBilimit f)).isColimit i x).trans ?_
  rw [Bicone.toCocone_inj, mapBicone_ι, biproduct.bicone_ι]
  -- Application of a ModuleCat morphism is application of its underlying linear map.
  rfl

/-- The image of each biproduct inclusion corresponds to the direct-sum inclusion. -/
@[simp]
theorem mapBiproductDirectSumEquiv_map_ι [DecidableEq ι] (i : ι) (x : F.obj (f i)) :
    F.mapBiproductDirectSumEquiv f (F.map (biproduct.ι f i) x) =
      DirectSum.lof R ι (fun i ↦ F.obj (f i)) i x :=
  (F.mapBiproductDirectSumEquiv f).symm_apply_eq.mp
    (F.mapBiproductDirectSumEquiv_symm_lof f i x) |>.symm

/-- Each component of the equivalence is the image of the corresponding projection. -/
@[simp]
theorem component_mapBiproductDirectSumEquiv (v : F.obj (⨁ f)) (i : ι) :
    DirectSum.component R ι (fun i ↦ F.obj (f i)) i (F.mapBiproductDirectSumEquiv f v) =
      F.map (biproduct.π f i) v := by
  classical
  have h : DirectSum.component R ι (fun i ↦ F.obj (f i)) i =
      (F.map (biproduct.π f i)).hom ∘ₗ (F.mapBiproductDirectSumEquiv f).symm.toLinearMap := by
    refine DirectSum.linearMap_ext _ fun j ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      mapBiproductDirectSumEquiv_symm_lof, F.map_π_map_ι_apply f i j x]
    rcases eq_or_ne j i with rfl | hji
    · rw [DirectSum.component.lof_self, Pi.single_eq_same]
    · rw [DirectSum.component.of, dite_eq_right hji, Pi.single_eq_of_ne hji.symm]
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The value of a functor preserving a finite biproduct on this biproduct, as the product of its
values on the summands. -/
noncomputable def mapBiproductLinearEquiv [Finite ι] : F.obj (⨁ f) ≃ₗ[R] ∀ i, F.obj (f i) :=
  letI := Fintype.ofFinite ι
  (F.mapBiproductDirectSumEquiv f).trans
    (DirectSum.linearEquivFunOnFintype R ι fun i ↦ F.obj (f i))

/-- The components of `mapBiproductLinearEquiv` are the images of the projections. -/
@[simp]
theorem mapBiproductLinearEquiv_apply [Finite ι] (v : F.obj (⨁ f)) (i : ι) :
    F.mapBiproductLinearEquiv f v i = F.map (biproduct.π f i) v := by
  rw [mapBiproductLinearEquiv, LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply,
    DirectSum.apply_eq_component R, component_mapBiproductDirectSumEquiv]

/-- The inverse of `mapBiproductLinearEquiv` is the sum of the images of the inclusions. -/
@[simp]
theorem mapBiproductLinearEquiv_symm_apply [Fintype ι] (w : ∀ i, F.obj (f i)) :
    (F.mapBiproductLinearEquiv f).symm w = ∑ i, F.map (biproduct.ι f i) (w i) := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  ext j
  simp [map_π_map_ι_apply]

variable [DecidableEq ι]

variable {f} in
/-- The value of a biproduct-preserving functor on `biproduct.desc g` is the sum of its
values on the components of `g`. -/
theorem map_biproductDesc_comp_mapBiproductDirectSumEquiv_symm {Y : C} (g : ∀ i, f i ⟶ Y) :
    (F.map (biproduct.desc g)).hom ∘ₗ (F.mapBiproductDirectSumEquiv f).symm.toLinearMap =
      DirectSum.toModule R ι (F.obj Y) fun i ↦ (F.map (g i)).hom := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.toModule_lof,
    mapBiproductDirectSumEquiv_symm_lof]
  exact F.map_biproductDesc_map_ι_apply g i x

end Family

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory CategoryTheory.Limits DirectSum

universe u v

variable {A : Type u} [Ring A] {ι : Type*} [Finite ι] (P : ι → ModuleCat.{v} A)

/-- **The carrier of a finite biproduct in `ModuleCat A` is the external direct sum of the carriers
of the summands.** -/
noncomputable def biproductDirectSumEquiv :
    (biproduct P : ModuleCat.{v} A) ≃ₗ[A] ⨁ i, (P i : Type v) :=
  (𝟭 (ModuleCat.{v} A)).mapBiproductDirectSumEquiv P

/-- The `i`-th component of `TauCeti.biproductDirectSumEquiv` is the `i`-th biproduct projection. -/
@[simp]
theorem component_biproductDirectSumEquiv (x : (biproduct P : ModuleCat.{v} A)) (i : ι) :
    DirectSum.component A ι (fun i ↦ (P i : Type v)) i (biproductDirectSumEquiv P x) =
      (biproduct.π P i).hom x :=
  (𝟭 (ModuleCat.{v} A)).component_mapBiproductDirectSumEquiv P x i

/-- `TauCeti.biproductDirectSumEquiv` carries the `i`-th biproduct inclusion to the `i`-th
direct-sum inclusion. -/
@[simp]
theorem biproductDirectSumEquiv_ι [DecidableEq ι] (i : ι) (y : (P i : Type v)) :
    biproductDirectSumEquiv P ((biproduct.ι P i).hom y) =
      DirectSum.lof A ι (fun i ↦ (P i : Type v)) i y :=
  (𝟭 (ModuleCat.{v} A)).mapBiproductDirectSumEquiv_map_ι P i y

end TauCeti

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R] (M N : ModuleCat.{v} R)

/-- The identification of the biproduct with the product module has the two biproduct
projections as its coordinates. -/
@[simp]
theorem biprodIsoProd_hom_apply (x : ↑(M ⊞ N)) :
    (biprodIsoProd M N).hom x = ((biprod.fst : M ⊞ N ⟶ M) x, (biprod.snd : M ⊞ N ⟶ N) x) := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (biprodIsoProd M N).inv).2 x
  ext <;> simp [← ConcreteCategory.comp_apply]

variable {M N} in
/-- A map into a binary biproduct of modules vanishes at an element exactly when both of its
components do. -/
theorem biprod_lift_apply_eq_zero_iff {X : ModuleCat.{v} R} (f : X ⟶ M) (g : X ⟶ N) (x : X) :
    biprod.lift f g x = 0 ↔ f x = 0 ∧ g x = 0 := by
  rw [← (ConcreteCategory.bijective_of_isIso (biprodIsoProd M N).hom).1.eq_iff' (map_zero _),
    biprodIsoProd_hom_apply, Prod.mk_eq_zero]
  simp only [← ConcreteCategory.comp_apply, biprod.lift_fst, biprod.lift_snd]

/-- The first biproduct inclusion followed by the identification of the biproduct with the product
module is the first inclusion `LinearMap.inl` into the product. -/
@[reassoc (attr := simp)]
theorem inl_comp_biprodIsoProd_hom :
    biprod.inl ≫ (biprodIsoProd M N).hom = ofHom (LinearMap.inl R M N) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

/-- The second biproduct inclusion followed by the identification of the biproduct with the
product module is the second inclusion `LinearMap.inr` into the product. -/
@[reassoc (attr := simp)]
theorem inr_comp_biprodIsoProd_hom :
    biprod.inr ≫ (biprodIsoProd M N).hom = ofHom (LinearMap.inr R M N) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

variable {M N} in
/-- The map `biprod.lift f g` into a biproduct, followed by the identification of the biproduct
with the product module, is the pair map `f.hom.prod g.hom`. -/
theorem biprod_lift_comp_biprodIsoProd_hom {X : ModuleCat.{v} R} (f : X ⟶ M) (g : X ⟶ N) :
    biprod.lift f g ≫ (biprodIsoProd M N).hom = ofHom (f.hom.prod g.hom) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

variable {M N} in
/-- The identification of the biproduct with the product module, followed by the sum map
`f.hom.coprod g.hom`, is the map `biprod.desc f g` out of the biproduct. -/
theorem biprodIsoProd_hom_comp_ofHom_coprod {Z : ModuleCat.{v} R} (f : M ⟶ Z) (g : N ⟶ Z) :
    (biprodIsoProd M N).hom ≫ ofHom (f.hom.coprod g.hom) = biprod.desc f g := by
  apply biprod.hom_ext' <;> ext x <;> simp

variable {M N}

@[simp]
theorem biprod_inl_fst_apply (x : M) :
    (biprod.fst : M ⊞ N ⟶ M) ((biprod.inl : M ⟶ M ⊞ N) x) = x := by
  rw [← ConcreteCategory.comp_apply, biprod.inl_fst, id_apply]

@[simp]
theorem biprod_inr_fst_apply (y : N) :
    (biprod.fst : M ⊞ N ⟶ M) ((biprod.inr : N ⟶ M ⊞ N) y) = 0 := by
  simp [← ConcreteCategory.comp_apply]

@[simp]
theorem biprod_inl_snd_apply (x : M) :
    (biprod.snd : M ⊞ N ⟶ N) ((biprod.inl : M ⟶ M ⊞ N) x) = 0 := by
  simp [← ConcreteCategory.comp_apply]

@[simp]
theorem biprod_inr_snd_apply (y : N) :
    (biprod.snd : M ⊞ N ⟶ N) ((biprod.inr : N ⟶ M ⊞ N) y) = y := by
  rw [← ConcreteCategory.comp_apply, biprod.inr_snd, id_apply]

/-- An element of a binary biproduct is the sum of the inclusions of its two components. -/
theorem biprod_inl_fst_add_inr_snd_apply (x : ↑(M ⊞ N)) :
    (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) x) +
      (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) x) = x := by
  simpa only [hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply, id_apply] using
    ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) x

/-- A finite biproduct of finitely generated modules in `ModuleCat R` is finitely generated. -/
theorem finite_biproduct {ι : Type*} [Finite ι] (V : ι → ModuleCat.{v} R)
    [∀ i, Module.Finite R (V i)] :
    Module.Finite R (⨁ V : ModuleCat.{v} R) :=
  have (i : ι) : Module.Finite R ((𝟭 (ModuleCat.{v} R)).obj (V i)) :=
    inferInstanceAs (Module.Finite R (V i))
  (𝟭 (ModuleCat.{v} R)).finite_obj_biproduct V

/-- A summand of a finitely generated biproduct in `ModuleCat R` is finitely generated: it is the
image of the projection onto it. -/
theorem finite_of_finite_biproduct {ι : Type*} (V : ι → ModuleCat.{v} R) [HasBiproduct V]
    [Module.Finite R (⨁ V : ModuleCat.{v} R)] (i : ι) : Module.Finite R (V i) :=
  Module.Finite.of_surjective (biproduct.π V i).hom fun x ↦
    ⟨(biproduct.ι V i).hom x, by rw [← ConcreteCategory.comp_apply, biproduct.ι_π_self, id_apply]⟩

/-- The `j`-th biproduct injection, followed by the comparison `biproductIsoPi f` with the product
module, is the inclusion `LinearMap.single` of the `j`-th coordinate. -/
@[simp]
theorem ι_biproductIsoPi_hom {J : Type} [Finite J] [DecidableEq J] (f : J → ModuleCat.{v} R)
    (j : J) :
    biproduct.ι f j ≫ (biproductIsoPi f).hom = ofHom (LinearMap.single R (fun j ↦ f j) j) := by
  rw [← Iso.eq_comp_inv]
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, biproductIsoPi_inv_comp_π]
  by_cases h : i = j
  · subst i
    rw [biproduct.ι_π_self, ← ofHom_comp, LinearMap.proj_comp_single_same]
    rfl
  · rw [biproduct.ι_π_ne _ (Ne.symm h), ← ofHom_comp, LinearMap.proj_comp_single_ne _ _ _ _ h]
    rfl

end ModuleCat

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) [F.PreservesZeroMorphisms] (X Y : C)
    [HasBinaryBiproduct X Y] [PreservesBinaryBiproduct X Y F]

/-- Express the value of a biproduct-preserving functor in product coordinates. -/
noncomputable def mapBiprodLinearEquiv : F.obj (X ⊞ Y) ≃ₗ[R] F.obj X × F.obj Y :=
  (F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

@[simp] theorem mapBiprodLinearEquiv_apply (v : F.obj (X ⊞ Y)) :
    F.mapBiprodLinearEquiv X Y v = (F.map biprod.fst v, F.map biprod.snd v) := by
  have h : (F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom ((F.map biprod.fst).hom.prod (F.map biprod.snd).hom) := by
    rw [Iso.trans_hom, mapBiprod_hom]
    exact ModuleCat.biprod_lift_comp_biprodIsoProd_hom _ _
  exact congr($h v)

@[simp] theorem mapBiprodLinearEquiv_symm_apply (p : F.obj X × F.obj Y) :
    (F.mapBiprodLinearEquiv X Y).symm p = F.map biprod.inl p.1 + F.map biprod.inr p.2 := by
  apply (F.mapBiprodLinearEquiv X Y).injective
  rw [LinearEquiv.apply_symm_apply, mapBiprodLinearEquiv_apply]
  simp [← ModuleCat.comp_apply, ← F.map_comp]

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R] {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : ModuleCat.{v} R ⥤ D) [F.PreservesZeroMorphisms] (M N : ModuleCat.{v} R)
    [PreservesBinaryBiproduct M N F]

/-- For a functor `F` out of the category of modules which preserves the biproduct of `M` and `N`,
the biproduct of `F.obj M` and `F.obj N` is the value of `F` on the product module `M × N`. -/
noncomputable def mapBiprodIsoProd :
    haveI := hasBinaryBiproduct_of_preserves F M N
    F.obj M ⊞ F.obj N ≅ F.obj (.of R (M × N)) :=
  (F.mapBiprod M N).symm ≪≫ F.mapIso (ModuleCat.biprodIsoProd M N)

/-- The first biproduct inclusion followed by `F.mapBiprodIsoProd M N` is the value of `F` on the
first inclusion `LinearMap.inl` into the product. -/
@[reassoc (attr := simp)]
theorem inl_comp_mapBiprodIsoProd_hom :
    haveI := hasBinaryBiproduct_of_preserves F M N
    biprod.inl ≫ (F.mapBiprodIsoProd M N).hom =
      F.map (ModuleCat.ofHom (LinearMap.inl R M N)) := by
  rw [mapBiprodIsoProd, Iso.trans_hom, Iso.symm_hom, mapBiprod_inv, biprod.inl_desc_assoc,
    mapIso_hom, ← F.map_comp, ModuleCat.inl_comp_biprodIsoProd_hom]

/-- The second biproduct inclusion followed by `F.mapBiprodIsoProd M N` is the value of `F` on the
second inclusion `LinearMap.inr` into the product. -/
@[reassoc (attr := simp)]
theorem inr_comp_mapBiprodIsoProd_hom :
    haveI := hasBinaryBiproduct_of_preserves F M N
    biprod.inr ≫ (F.mapBiprodIsoProd M N).hom =
      F.map (ModuleCat.ofHom (LinearMap.inr R M N)) := by
  rw [mapBiprodIsoProd, Iso.trans_hom, Iso.symm_hom, mapBiprod_inv, biprod.inr_desc_assoc,
    mapIso_hom, ← F.map_comp, ModuleCat.inr_comp_biprodIsoProd_hom]

end CategoryTheory.Functor
