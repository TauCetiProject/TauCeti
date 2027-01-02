/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.Coalgebra.Comodule.Zero

/-!
# Finitely generated comodules

This file packages finitely generated right comodules over a coalgebra as a full subcategory
of `ComoduleCat`. An object of `FGComoduleCat R C` is a right `C`-comodule whose underlying
`R`-module is finitely generated; over a field this is the category of finite-dimensional
comodules.

Morphisms inherit their additive monoid and `R`-module structures from the ambient comodule
category through the full-subcategory hom equivalence. The resulting `homLinearEquiv` exposes
this identification as a linear equivalence over a commutative semiring.

## Main definitions

* `TauCeti.ComoduleCat.isFG`: the finite-generation object property on `ComoduleCat`.
* `TauCeti.ComoduleCat.isFG_isStableUnderRetracts`: retracts of finitely generated comodules are
  finitely generated, so the property is also invariant under isomorphisms.
* `TauCeti.FGComoduleCat`: finitely generated right comodules as a full subcategory.
* `TauCeti.FGComoduleCat.incl`: the inclusion into all comodules.
* `TauCeti.FGComoduleCat.homLinearEquiv`: the linear identification with ambient morphisms.
* `forget₂ (FGComoduleCat R C) (ComoduleCat R C)`: the forgetful functor to all comodules.
* `forget₂ (FGComoduleCat R C) (SemimoduleCat R)`: the forgetful functor to semimodules.
* `TauCeti.FGComoduleCat.of`: build a finitely generated bundled comodule from unbundled data.
* `TauCeti.FGComoduleCat.ofHom`: lift an unbundled comodule morphism between finitely generated
  comodules.
* `TauCeti.FGComoduleCat.isoOfLinearEquiv`: build an isomorphism from a coaction-compatible
  linear equivalence.
* `TauCeti.ComoduleCat.isFG_containsZero`: the zero comodule is finitely generated, so the
  property `isFG` contains zero; Mathlib's `ObjectProperty.ContainsZero` API then gives
  `HasZeroObject (FGComoduleCat R C)`.

## Main results

* `TauCeti.FGComoduleCat.isZero_of_subsingleton`: comodules with one element are zero objects.
* `TauCeti.FGComoduleCat.isZero_iff_subsingleton`: the zero objects are the comodules with one
  element.
* `TauCeti.FGComoduleCat.exact_toLinearMap_iff`: exactness in terms of the underlying linear maps.
* `TauCeti.FGComoduleCat.exact_comp_iff_of_injective`: exactness after an injective morphism.
* `TauCeti.FGComoduleCat.exact_map_of_retract`: a retract of a functor sends a sequence to an exact
  one if the functor does.
* `TauCeti.FGComoduleCat.exact_zero_iff_surjective`: surjectivity in terms of exactness.
* `TauCeti.FGComoduleCat.isSplitMono_forget₂_map_iff`: the forgetful functor to semimodules sends a
  morphism to a split monomorphism exactly when the morphism has a linear retraction. Then the
  morphism stays injective after the tensor product with every module
  (`TauCeti.FGComoduleCat.rTensor_injective_of_isSplitMono_forget₂_map`).

## References

The construction follows Mathlib's `FGModuleCat` pattern: finite objects are a full subcategory
defined by the object property `Module.Finite`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

section Semiring

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

namespace ComoduleCat

/-- Finite-generation as an object property on the category of right comodules. -/
def isFG : ObjectProperty (ComoduleCat.{u, v, w} R C) :=
  fun M => Module.Finite R M

/-- The finitely generated comodule property is exactly finite generation of the underlying
module. -/
theorem isFG_iff (M : ComoduleCat.{u, v, w} R C) :
    isFG (R := R) (C := C) M ↔ Module.Finite R M :=
  Iff.rfl

/-- A retract of a finitely generated comodule is finitely generated. In particular, finite
generation is preserved by isomorphisms of comodules. -/
instance isFG_isStableUnderRetracts :
    (isFG (R := R) (C := C) :
      ObjectProperty (ComoduleCat.{u, v, w} R C)).IsStableUnderRetracts where
  of_retract {M N} r hN := by
    rw [isFG_iff] at hN ⊢
    exact .of_surjective r.r.toLinearMap fun m ↦ ⟨r.i m, ConcreteCategory.congr_hom r.retract m⟩

/-- The zero comodule is finitely generated. -/
theorem finite_zero : Module.Finite R (zero R C : ComoduleCat.{u, v, w} R C) := by
  rw [zero]
  infer_instance

/-- The finite-generation property contains the zero comodule. -/
instance isFG_containsZero : (isFG (R := R) (C := C)).ContainsZero where
  exists_zero := ⟨zero R C, isZero_zero R C, finite_zero R C⟩

end ComoduleCat

/-- The category of finitely generated right comodules over a fixed coalgebra.

For a field base, this is the category of finite-dimensional right comodules. -/
abbrev FGComoduleCat : Type _ :=
  (ComoduleCat.isFG.{u, v, w} R C).FullSubcategory

namespace FGComoduleCat

variable {R C}

/-- The underlying type of a finitely generated comodule. -/
@[reducible]
def carrier (M : FGComoduleCat.{u, v, w} R C) : Type w :=
  M.obj

instance : CoeSort (FGComoduleCat.{u, v, w} R C) (Type w) :=
  ⟨carrier⟩

attribute [coe] carrier

instance (M : FGComoduleCat.{u, v, w} R C) : AddCommMonoid M :=
  inferInstanceAs (AddCommMonoid M.obj)

instance (M : FGComoduleCat.{u, v, w} R C) : Module R M :=
  inferInstanceAs (Module R M.obj)

instance (M : FGComoduleCat.{u, v, w} R C) : Comodule R C M :=
  inferInstanceAs (Comodule R C M.obj)

/-- The underlying module of a finitely generated comodule is finitely generated. -/
instance (M : FGComoduleCat.{u, v, w} R C) : Module.Finite R M :=
  M.property

/-- Morphisms of finitely generated comodules inherit their additive monoid structure
from the ambient comodule category. -/
instance homAddCommMonoid (M N : FGComoduleCat.{u, v, w} R C) : AddCommMonoid (M ⟶ N) :=
  (InducedCategory.homEquiv (X := M) (Y := N)).addCommMonoid

/-- Morphisms of finitely generated comodules inherit their module structure
from the ambient comodule category. -/
instance homModule (M N : FGComoduleCat.{u, v, w} R C) : Module R (M ⟶ N) :=
  (InducedCategory.homEquiv (X := M) (Y := N)).addEquiv.module R

/-- Morphisms between finitely generated comodules are linearly equivalent to their
underlying morphisms in the ambient comodule category. -/
@[no_expose]
def homLinearEquiv (M N : FGComoduleCat.{u, v, w} R C) :
    (M ⟶ N) ≃ₗ[R] (M.obj ⟶ N.obj) :=
  AddEquiv.linearEquiv R (α := M ⟶ N) (β := M.obj ⟶ N.obj)
    (InducedCategory.homEquiv (X := M) (Y := N)).addEquiv

/-- The ambient morphism of the zero morphism is zero. -/
@[simp]
theorem hom_zero {M N : FGComoduleCat.{u, v, w} R C} : (0 : M ⟶ N).hom = 0 :=
  rfl

/-- Taking the ambient morphism preserves addition. -/
@[simp]
theorem hom_add {M N : FGComoduleCat.{u, v, w} R C} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom :=
  rfl

/-- Taking the ambient morphism preserves scalar multiplication. -/
-- Rewrite the induced-category projection before simp descends into its scalar-action wrapper.
@[simp↓]
theorem hom_smul {M N : FGComoduleCat.{u, v, w} R C} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom :=
  rfl

/-- The forward morphism identification forgets the finite-generation wrapper. -/
@[simp]
theorem homLinearEquiv_apply {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    homLinearEquiv M N f = f.hom :=
  (rfl)

/-- The inverse morphism identification restores the finite-generation wrapper. -/
@[simp]
theorem homLinearEquiv_symm_apply {M N : FGComoduleCat.{u, v, w} R C} (f : M.obj ⟶ N.obj) :
    (homLinearEquiv M N).symm f = ObjectProperty.homMk f :=
  (rfl)

/-- The inclusion from finitely generated comodules to all comodules. -/
abbrev incl : FGComoduleCat.{u, v, w} R C ⥤ ComoduleCat.{u, v, w} R C :=
  (ComoduleCat.isFG (R := R) (C := C)).ι

/-- Forget a finitely generated comodule to its underlying semimodule. -/
instance hasForgetToSemimoduleCat :
    HasForget₂ (FGComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R) :=
  HasForget₂.trans (FGComoduleCat.{u, v, w} R C) (ComoduleCat.{u, v, w} R C)
    (SemimoduleCat.{w} R)

/-- Forgetting a finitely generated comodule to semimodules agrees with forgetting its ambient
comodule. -/
@[simp]
theorem forget₂_semimoduleCat_obj (M : FGComoduleCat.{u, v, w} R C) :
    (forget₂ (FGComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).obj M =
      (forget₂ (ComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).obj M.obj :=
  rfl

/-- Forgetting a finitely generated comodule morphism to semimodules agrees with forgetting its
ambient comodule morphism. -/
@[simp]
theorem forget₂_semimoduleCat_map {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (forget₂ (FGComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).map f =
      (forget₂ (ComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).map f.hom :=
  rfl

/-- Lift an unbundled finitely generated right comodule to `FGComoduleCat`. -/
abbrev of (M : Type w) [AddCommMonoid M] [Module R M] [Comodule R C M]
    [Module.Finite R M] : FGComoduleCat.{u, v, w} R C :=
  ⟨ComoduleCat.of R C M, inferInstanceAs (Module.Finite R M)⟩

/-- The object of `ComoduleCat` underlying `FGComoduleCat.of` is `ComoduleCat.of`. -/
@[simp]
theorem of_obj (M : Type w) [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.Finite R M] :
    (of (R := R) (C := C) M).obj = ComoduleCat.of R C M :=
  rfl

/-- The coaction on `FGComoduleCat.of` is the original unbundled coaction. -/
@[simp]
theorem of_coact {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.Finite R M] :
    Comodule.coact (R := R) (C := C) (M := of (R := R) (C := C) M) =
      Comodule.coact (R := R) (C := C) (M := M) :=
  rfl

/-- Typecheck an unbundled comodule morphism between finitely generated comodules as a
categorical morphism in `FGComoduleCat`. -/
abbrev ofHom {M N : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    [Module.Finite R M] [AddCommMonoid N] [Module R N] [Comodule R C N]
    [Module.Finite R N] (f : Comodule.Hom R C M N) :
    of (R := R) (C := C) M ⟶ of (R := R) (C := C) N :=
  ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) f)

/-- Turning an unbundled comodule morphism into an `FGComoduleCat` morphism and projecting to
the ambient comodule category recovers the original bundled morphism. -/
@[simp]
theorem ofHom_hom {M N : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    [Module.Finite R M] [AddCommMonoid N] [Module R N] [Comodule R C N]
    [Module.Finite R N] (f : Comodule.Hom R C M N) :
    (ofHom (R := R) (C := C) f).hom = ComoduleCat.ofHom (R := R) (C := C) f :=
  rfl

/-- The categorical identity on a finitely generated bundled comodule is the bundled form of
the identity comodule morphism. -/
theorem ofHom_id {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.Finite R M] :
    ofHom (R := R) (C := C) (Comodule.Hom.id R C M) = 𝟙 (of (R := R) (C := C) M) :=
  rfl

/-- Categorical composition of finitely generated bundled comodule morphisms is the bundled
form of composition of comodule morphisms. -/
theorem ofHom_comp {M N P : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    [Module.Finite R M] [AddCommMonoid N] [Module R N] [Comodule R C N]
    [Module.Finite R N] [AddCommMonoid P] [Module R P] [Comodule R C P]
    [Module.Finite R P] (f : Comodule.Hom R C M N) (g : Comodule.Hom R C N P) :
    ofHom (R := R) (C := C) (Comodule.Hom.comp g f) =
      ofHom (R := R) (C := C) f ≫ ofHom (R := R) (C := C) g :=
  rfl

/-- The `FGComoduleCat` morphism induced by an unbundled morphism applies as that morphism. -/
@[simp]
theorem ofHom_apply {M N : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    [Module.Finite R M] [AddCommMonoid N] [Module R N] [Comodule R C N]
    [Module.Finite R N] (f : Comodule.Hom R C M N) (m : M) :
    ofHom (R := R) (C := C) f m = f m :=
  rfl

/-- The underlying linear map of a finite-comodule morphism acts as that morphism. -/
-- Use explicitly: global simp rewriting competes with the ambient category's coercion normal form.
theorem hom_toLinearMap_apply {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (m : M) :
    f.hom.toLinearMap m = f m :=
  rfl

/-- The identity morphism of a finitely generated comodule has the identity linear map
underneath. -/
@[simp]
theorem toLinearMap_id (M : FGComoduleCat.{u, v, w} R C) :
    (𝟙 M : M ⟶ M).hom.toLinearMap = LinearMap.id :=
  rfl

/-- Composition in `FGComoduleCat` is composition of the underlying linear maps. -/
@[simp]
theorem toLinearMap_comp {M N P : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom.toLinearMap = g.hom.toLinearMap ∘ₗ f.hom.toLinearMap :=
  rfl

/-- Two morphisms of finitely generated comodules are equal when their underlying linear maps are
equal. -/
theorem hom_ext_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} {f g : M ⟶ N}
    (h : f.hom.toLinearMap = g.hom.toLinearMap) : f = g :=
  ObjectProperty.hom_ext _ (Comodule.Hom.toLinearMap_injective h)

/-- A finitely generated comodule whose underlying type is subsingleton is a zero object. -/
theorem isZero_of_subsingleton (M : FGComoduleCat.{u, v, w} R C) [Subsingleton M] :
    Limits.IsZero M :=
  .of_full_of_faithful_of_isZero incl M (ComoduleCat.isZero_of_subsingleton R C M.obj)

/-- The zero objects among the finite comodules are those whose underlying module is trivial. -/
theorem isZero_iff_subsingleton {M : FGComoduleCat.{u, v, w} R C} : IsZero M ↔ Subsingleton M := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_, fun _ ↦ isZero_of_subsingleton M⟩
  have hm := congrArg (fun f ↦ f.hom.toLinearMap m) (h.eq_of_src (𝟙 M) 0)
  simpa using hm

/-- Exactness of a sequence of finitely generated comodules, in terms of the underlying linear
maps. -/
theorem exact_toLinearMap_iff {X Y Z : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Function.Exact f.hom.toLinearMap g.hom.toLinearMap ↔ Function.Exact f g := by
  rw [funext (hom_toLinearMap_apply f), funext (hom_toLinearMap_apply g)]

/-- Exactness at the middle term does not change if the second morphism is followed by an injective
morphism. -/
theorem exact_comp_iff_of_injective {X Y Z W : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {i : Z ⟶ W} (hi : Function.Injective i) :
    Function.Exact f (g ≫ i) ↔ Function.Exact f g := by
  rw [← exact_toLinearMap_iff, ← exact_toLinearMap_iff, toLinearMap_comp]
  exact Function.Injective.comp_exact_iff_exact (i := i.hom.toLinearMap) hi

/-- If a functor `F` to finitely generated comodules sends a sequence to an exact one, then so does
every retract of `F`, for instance every isomorphic functor. -/
theorem exact_map_of_retract {𝒜 : Type*} [Category* 𝒜] {F G : 𝒜 ⥤ FGComoduleCat.{u, v, w} R C}
    (ρ : Retract G F) {X Y Z : 𝒜} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Function.Exact (F.map f) (F.map g)) :
    Function.Exact (G.map f) (G.map g) := by
  have hi {X Y : 𝒜} (f : X ⟶ Y) (x : G.obj X) : ρ.i.app Y (G.map f x) = F.map f (ρ.i.app X x) :=
    ConcreteCategory.congr_hom (ρ.i.naturality f) x
  have hρ {X : 𝒜} (x : G.obj X) : ρ.r.app X (ρ.i.app X x) = x :=
    ConcreteCategory.congr_hom (ρ.retract_app X) x
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h _).mp ((hi g y).symm.trans ((congrArg _ hy).trans (map_zero _)))
    exact ⟨ρ.r.app X x, (ConcreteCategory.congr_hom (ρ.r.naturality f) x).symm.trans
      ((congrArg (ρ.r.app Y) hx).trans (hρ y))⟩
  · rintro ⟨x, rfl⟩
    refine Function.LeftInverse.injective hρ ?_
    rw [hi, hi, h.apply_apply_eq_zero, map_zero]

/-- The forgetful functor to semimodules sends a morphism of finitely generated comodules to a split
monomorphism exactly when the morphism has a linear retraction. The retraction need not be a
morphism of comodules. -/
theorem isSplitMono_forget₂_map_iff {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    IsSplitMono ((forget₂ (FGComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).map f) ↔
      ∃ r : N →ₗ[R] M, r ∘ₗ f.hom.toLinearMap = LinearMap.id :=
  -- The linear map underlying the image of `f` is `f.hom.toLinearMap` by definition of `forget₂`.
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨s.retraction.hom, congrArg SemimoduleCat.Hom.hom s.id⟩,
    fun ⟨r, hr⟩ ↦ .mk' ⟨SemimoduleCat.ofHom r, SemimoduleCat.hom_ext hr⟩⟩

/-- A morphism of finitely generated comodules with a linear retraction stays injective after the
tensor product with an arbitrary module. -/
theorem rTensor_injective_of_isSplitMono_forget₂_map {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N)
    [h : IsSplitMono ((forget₂ (FGComoduleCat.{u, v, w} R C) (SemimoduleCat.{w} R)).map f)]
    (Q : Type*) [AddCommMonoid Q] [Module R Q] :
    Function.Injective (f.hom.toLinearMap.rTensor Q) := by
  obtain ⟨r, hr⟩ := (isSplitMono_forget₂_map_iff f).mp h
  refine Function.LeftInverse.injective (g := r.rTensor Q) fun x ↦ ?_
  rw [← LinearMap.rTensor_comp_apply, hr, LinearMap.rTensor_id_apply]

/-- The zero morphism acts as the zero function. -/
@[simp]
theorem zero_apply {M N : FGComoduleCat.{u, v, w} R C} (m : M) : (0 : M ⟶ N) m = 0 :=
  rfl

/-- A morphism is surjective exactly when the sequence with a zero morphism after it is exact. So a
functor which preserves zero morphisms and exact sequences preserves surjections. -/
@[simp]
theorem exact_zero_iff_surjective {X Y Z : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y} :
    Function.Exact f (0 : Y ⟶ Z) ↔ Function.Surjective f :=
  forall_congr' fun y ↦ iff_true_left (FGComoduleCat.zero_apply y)

/-- Addition of morphisms acts by pointwise addition. -/
@[simp]
theorem add_apply {M N : FGComoduleCat.{u, v, w} R C} (f g : M ⟶ N) (m : M) :
    (f + g) m = f m + g m :=
  rfl

/-- Scalar multiplication of morphisms acts pointwise. -/
@[simp]
theorem smul_apply {M N : FGComoduleCat.{u, v, w} R C} (r : R) (f : M ⟶ N) (m : M) :
    (r • f) m = r • f m :=
  rfl

/-- A finite sum of morphisms acts by the pointwise sum. -/
@[simp]
theorem sum_apply {ι : Type*} {M N : FGComoduleCat.{u, v, w} R C} (s : Finset ι)
    (f : ι → (M ⟶ N)) (m : M) : (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
  -- Evaluation at `m` is additive in the morphism, by `zero_apply` and `add_apply`.
  map_sum ({ toFun g := g m, map_zero' := zero_apply m, map_add' g g' := add_apply g g' m } :
    (M ⟶ N) →+ N) f s

/-- Build an isomorphism of finitely generated comodules from a linear equivalence of the
underlying modules whose *forward* map respects the coactions.

Compatibility of the inverse is automatic, and is supplied by
`TauCeti.ComoduleCat.isoOfLinearEquiv`; being a full subcategory, `FGComoduleCat` then inherits
the isomorphism from `ComoduleCat`. -/
def isoOfLinearEquiv {M N : FGComoduleCat.{u, v, w} R C} (e : M ≃ₗ[R] N)
    (h : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := C) (M := M) =
      Comodule.coact (R := R) (C := C) (M := N) ∘ₗ e.toLinearMap) :
    M ≅ N :=
  (ComoduleCat.isFG (R := R) (C := C)).isoMk
    (ComoduleCat.isoOfLinearEquiv (R := R) (C := C) e h)

/-- The forward morphism of `FGComoduleCat.isoOfLinearEquiv` has the original linear equivalence
underneath. -/
@[simp]
theorem isoOfLinearEquiv_hom_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} (e : M ≃ₗ[R] N)
    (h : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := C) (M := M) =
      Comodule.coact (R := R) (C := C) (M := N) ∘ₗ e.toLinearMap) :
    (isoOfLinearEquiv e h).hom.hom.toLinearMap = e.toLinearMap :=
  rfl

/-- The inverse morphism of `FGComoduleCat.isoOfLinearEquiv` has the inverse linear equivalence
underneath. -/
@[simp]
theorem isoOfLinearEquiv_inv_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} (e : M ≃ₗ[R] N)
    (h : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := C) (M := M) =
      Comodule.coact (R := R) (C := C) (M := N) ∘ₗ e.toLinearMap) :
    (isoOfLinearEquiv e h).inv.hom.toLinearMap = e.symm.toLinearMap :=
  rfl

/-- The forward map of `FGComoduleCat.isoOfLinearEquiv` is the given linear equivalence. -/
@[simp]
theorem isoOfLinearEquiv_hom_apply {M N : FGComoduleCat.{u, v, w} R C} (e : M ≃ₗ[R] N)
    (h : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := C) (M := M) =
      Comodule.coact (R := R) (C := C) (M := N) ∘ₗ e.toLinearMap) (m : M) :
    (isoOfLinearEquiv e h).hom m = e m :=
  rfl

/-- The inverse map of `FGComoduleCat.isoOfLinearEquiv` is the inverse linear equivalence. -/
@[simp]
theorem isoOfLinearEquiv_inv_apply {M N : FGComoduleCat.{u, v, w} R C} (e : M ≃ₗ[R] N)
    (h : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := C) (M := M) =
      Comodule.coact (R := R) (C := C) (M := N) ∘ₗ e.toLinearMap) (n : N) :
    (isoOfLinearEquiv e h).inv n = e.symm n :=
  rfl

end FGComoduleCat

end Semiring

section Ring

variable (R : Type u) [CommRing R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {R C}

namespace FGComoduleCat

instance (M : FGComoduleCat.{u, v, w} R C) : AddCommGroup M :=
  Module.addCommMonoidToAddCommGroup R

end FGComoduleCat

end Ring

end TauCeti
