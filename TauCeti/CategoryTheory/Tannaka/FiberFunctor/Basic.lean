/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Faithful
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Groupoid
import TauCeti.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit

/-!
# Fiber functors over a commutative algebra

Let `k` be a field, `C` a `k`-linear abelian symmetric monoidal category and `R` a commutative
`k`-algebra. A **fiber functor** on `C` over `R` is a `k`-linear exact symmetric monoidal functor
`ω : C ⥤ ModuleCat R` whose values are finite projective `R`-modules. For `R = k` these are the
fibre functors of a neutral Tannakian category. Over a general `R` they are the `R`-valued points
of the family of all fiber functors on `C`: a Tannakian category need not have a fiber functor over
`k`, only over some nonzero `k`-algebra.

`TauCeti.FiberFunctor k C R` bundles these functors. Its morphisms are the monoidal natural
transformations. The structure is stated for a braided `C`, as nothing here uses the symmetry.

## Properties

* If `C` is rigid, the values of an exact `k`-linear braided functor are dualizable, so they are
  automatically finite projective (`TauCeti.FiberFunctor.ofExact`), and every morphism of fiber
  functors is an isomorphism (an instance of `CategoryTheory.IsGroupoid`).
* If `C` is rigid with simple unit and `R` is nonzero, a fiber functor is faithful (an instance),
  so it reflects zero objects and isomorphisms. The unit is simple when `End (𝟙_ C)` is `k`, as in
  the definition of a tensor category (`TauCeti.simple_tensorUnit_of_bijective_algebraMap`).
* Faithfulness is not part of the definition, because it fails over the zero ring. There `C` has
  the fiber functor `TauCeti.FiberFunctor.ofSubsingleton`, and between any two fiber functors there
  is exactly one morphism. So the fiber functors over the zero ring form a category equivalent to
  the point, as they must for fiber functors to satisfy descent for the empty cover.

## Main declarations

* `TauCeti.FiberFunctor`: fiber functors on `C` over `R`, with their category structure and the
  constructors `TauCeti.FiberFunctor.homMk` and `TauCeti.FiberFunctor.isoMk`.
* `TauCeti.FiberFunctor.ofExact`: exact `k`-linear braided functors on a rigid category.
* `TauCeti.FiberFunctor.ofFGModuleCat`: fiber functors with values in finite-dimensional vector
  spaces, over `R = k`.
* `TauCeti.FiberFunctor.ofSubsingleton`: the fiber functor over the zero ring.

## References

* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87
  (1990), 1.9 and 2.10.
* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §§1 and 3.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v₁ u u₁

namespace TauCeti

/-- A **fiber functor** on a `k`-linear abelian braided (in practice symmetric) monoidal category
`C` over a commutative `k`-algebra `R`: a `k`-linear exact braided monoidal functor from `C` to
`R`-modules whose values are finite projective. Morphisms are monoidal natural transformations. -/
structure FiberFunctor (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (R : Type u) [CommRing R] [Algebra k R]
    extends BraidedFunctor C (ModuleCat.{u} R) where
  /-- The functor is `k`-linear. -/
  linear : toFunctor.Linear k := by infer_instance
  /-- The functor is left exact. -/
  preservesFiniteLimits : PreservesFiniteLimits toFunctor := by infer_instance
  /-- The functor is right exact. -/
  preservesFiniteColimits : PreservesFiniteColimits toFunctor := by infer_instance
  /-- The values are finitely generated modules. -/
  finite (X : C) : Module.Finite R (toFunctor.obj X) := by infer_instance
  /-- The values are projective modules. -/
  projective (X : C) : Module.Projective R (toFunctor.obj X) := by infer_instance

namespace FiberFunctor

attribute [instance] linear preservesFiniteLimits preservesFiniteColimits finite projective

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]

section Basic

variable [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {R : Type u}
  [CommRing R] [Algebra k R]

/-- A fiber functor is determined by its underlying braided monoidal functor. -/
@[ext]
theorem ext {ω ω' : FiberFunctor k C R} (h : ω.toBraidedFunctor = ω'.toBraidedFunctor) :
    ω = ω' := by
  cases ω
  cases ω'
  cases h
  rfl

/-- A fiber functor over `R` sends a scalar `c : k` to its image in `R`. -/
theorem map_smul (ω : FiberFunctor k C R) (c : k) {X Y : C} (f : X ⟶ Y) :
    ω.map (c • f) = algebraMap k R c • ω.map f :=
  -- `k` acts on the morphisms of `ModuleCat R` through `algebraMap k R`, by definition.
  ω.toFunctor.map_smul c f

/-- The morphisms of fiber functors are the monoidal natural transformations. -/
instance : Category (FiberFunctor k C R) :=
  inferInstanceAs (Category (InducedCategory _ toBraidedFunctor))

variable {ω ω' ω'' : FiberFunctor k C R}

/-- A morphism of fiber functors is determined by its underlying natural transformation. -/
@[ext]
theorem hom_ext {u v : ω ⟶ ω'} (h : u.hom.hom = v.hom.hom) : u = v :=
  InducedCategory.hom_ext (BraidedFunctor.hom_ext h)

/-- The identity morphism of a fiber functor is the identity of its underlying braided functor. -/
@[simp]
theorem id_hom (ω : FiberFunctor k C R) :
    InducedCategory.Hom.hom (𝟙 ω) = 𝟙 ω.toBraidedFunctor :=
  (rfl)

/-- Morphisms of fiber functors compose as morphisms of the underlying braided functors. -/
@[reassoc, simp]
theorem comp_hom (u : ω ⟶ ω') (v : ω' ⟶ ω'') : (u ≫ v).hom = u.hom ≫ v.hom :=
  (rfl)

/-- Construct a morphism of fiber functors from a monoidal natural transformation. -/
@[expose, simps! hom_hom]
def homMk (τ : ω.toFunctor ⟶ ω'.toFunctor) [NatTrans.IsMonoidal τ] : ω ⟶ ω' :=
  InducedCategory.homMk (BraidedFunctor.homMk τ)

/-- Construct an isomorphism of fiber functors from a monoidal natural isomorphism. -/
@[expose, simps! hom_hom_hom inv_hom_hom]
def isoMk (e : ω.toFunctor ≅ ω'.toFunctor) [NatTrans.IsMonoidal e.hom] : ω ≅ ω' where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

variable (k C R) in
/-- The functor sending a fiber functor to its underlying braided monoidal functor. -/
@[expose, simps! obj map]
def forgetToBraided : FiberFunctor k C R ⥤ BraidedFunctor C (ModuleCat.{u} R) :=
  inducedFunctor _

variable (k C R) in
/-- Fiber functors form a full subcategory of the braided monoidal functors. -/
def fullyFaithfulForgetToBraided : (forgetToBraided k C R).FullyFaithful :=
  fullyFaithfulInducedFunctor _

instance : (forgetToBraided k C R).Full := (fullyFaithfulForgetToBraided k C R).full

instance : (forgetToBraided k C R).Faithful := (fullyFaithfulForgetToBraided k C R).faithful

/-- Every morphism of fiber functors is an isomorphism if this holds for braided functors to
`R`-modules, in particular if `C` is left or right rigid. -/
instance [IsGroupoid (BraidedFunctor C (ModuleCat.{u} R))] : IsGroupoid (FiberFunctor k C R) :=
  isGroupoid_of_reflects_iso (forgetToBraided k C R)

/-! ### The zero ring -/

section Subsingleton

variable [Subsingleton R]

/-- Over the zero ring there is exactly one morphism between any two fiber functors. In particular
any two of them are uniquely isomorphic. -/
instance (ω ω' : FiberFunctor k C R) : Unique (ω ⟶ ω') where
  default := @homMk _ _ _ _ _ _ _ _ _ _ _ ω ω' 0
    ⟨by exact (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _,
      fun _ _ ↦ by exact (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _⟩
  uniq _ := hom_ext <| NatTrans.ext <| funext fun _ ↦ by
    exact (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _

variable (k C R) in
/-- The fiber functor over the zero ring, with constant value the unit module, which is zero. -/
noncomputable def ofSubsingleton : FiberFunctor k C R :=
  have h (F : C ⥤ ModuleCat.{u} R) : IsZero F :=
    (Functor.isZero_iff F).2 fun _ ↦ ModuleCat.isZero_of_subsingleton_ring _
  let F : C ⥤ ModuleCat.{u} R := (Functor.const C).obj (𝟙_ _)
  let _ : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := λ_ _
      μIso_hom_natural_left _ _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _
      μIso_hom_natural_right _ _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _
      associativity _ _ _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _
      left_unitality _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _
      right_unitality _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _ }
  { toFunctor := F
    braided := { braided _ _ := (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _ }
    linear := ⟨fun _ _ ↦ (ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _⟩
    preservesFiniteLimits := ⟨fun _ _ _ ↦ F.preservesLimitsOfShape_of_isZero (h F) _⟩
    preservesFiniteColimits := ⟨fun _ _ _ ↦ F.preservesColimitsOfShape_of_isZero (h F) _⟩
    finite _ := ModuleCat.finite_tensorUnit R
    projective _ := ModuleCat.projective_tensorUnit R }

-- Fiber functors over the zero ring are not faithful, unless the unit of `C` is a zero object.
example (ω : FiberFunctor k C R) (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ω.toFunctor.Faithful := fun _ ↦
  h (ω.toFunctor.map_injective ((ModuleCat.isZero_of_subsingleton_ring _).eq_of_tgt _ _))

end Subsingleton

end Basic

/-! ### Fiber functors on a rigid category -/

section Rigid

variable [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {R : Type u} [CommRing R] [Algebra k R]

variable (k) in
/-- An exact `k`-linear braided monoidal functor from a rigid category to `R`-modules is a fiber
functor: its values have duals, so they are finite projective. -/
def ofExact (F : C ⥤ ModuleCat.{u} R) [F.Braided] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : FiberFunctor k C R where
  toBraidedFunctor := .of F
  finite X :=
    let := F.mapHasRightDual X
    (ModuleCat.finite_projective_of_hasRightDual (F.obj X)).1
  projective X :=
    let := F.mapHasRightDual X
    (ModuleCat.finite_projective_of_hasRightDual (F.obj X)).2

/-- The underlying braided functor of `ofExact k F` is `F`. -/
@[simp]
theorem ofExact_toBraidedFunctor (F : C ⥤ ModuleCat.{u} R) [F.Braided] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (ofExact k F).toBraidedFunctor = .of F :=
  (rfl)

-- Every morphism of fiber functors on a rigid category is an isomorphism.
example : IsGroupoid (FiberFunctor k C R) := inferInstance

end Rigid

/-! ### Exactness and faithfulness -/

section Abelian

variable [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {R : Type u}
  [CommRing R] [Algebra k R] (ω : FiberFunctor k C R)

instance : ω.toFunctor.Additive := ω.toFunctor.additive_of_preserves_binary_products

variable [RightRigidCategory C] [Simple (𝟙_ C)] [Nontrivial R]

/-- **Fiber functors are faithful**: over a nonzero ring, a fiber functor on a rigid abelian
category with simple unit is faithful. -/
instance : ω.toFunctor.Faithful :=
  ω.toFunctor.faithful_of_monoidal (ModuleCat.not_isZero_tensorUnit R)

-- Being faithful on an abelian category, `ω` also reflects isomorphisms and zero objects.
example : ω.toFunctor.ReflectsIsomorphisms := inferInstance

example (X : C) : IsZero (ω.obj X) ↔ IsZero X := ω.toFunctor.isZero_obj_iff X

end Abelian

/-! ### Fiber functors over the base field -/

section Neutral

variable {k : Type u} [Field k] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- An exact `k`-linear braided monoidal functor to finite-dimensional vector spaces is a fiber
functor over `k`. -/
noncomputable def ofFGModuleCat (F : C ⥤ FGModuleCat.{u} k) [F.Braided] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : FiberFunctor k C k where
  toBraidedFunctor := .of (F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- The underlying braided functor of `ofFGModuleCat F` is `F`, read in `ModuleCat k`. -/
@[simp]
theorem ofFGModuleCat_toBraidedFunctor (F : C ⥤ FGModuleCat.{u} k) [F.Braided] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (ofFGModuleCat F).toBraidedFunctor =
      .of (F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
  (rfl)

end Neutral

end FiberFunctor

end TauCeti
