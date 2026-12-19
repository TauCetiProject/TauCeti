/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.Linear

public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic

/-!
# Monoidal reconstruction from a split simple family

The category underlying an F-symbol model is linearly equivalent to any category with the
corresponding split simple family. An object is realized as the biproduct of its basis vectors,
and a matrix entry acts by the corresponding scalar endomorphism. The entry formulas give the
linear functor's action on the summands used to build its tensor structure from fusion bases.

For the actual extracted datum `φ.fSymbols hS`, the chosen fusion vectors define the unit and
tensor comparison maps. `tensoratorIso` is invertible on arbitrary model objects, and the
proved naturality, associativity, and two unit laws give `extractedCoreMonoidal` and
`extractedMonoidal`. Associativity uses the existing extraction identity for the inverse
F-matrix; no compatibility with an unrelated F-symbol datum is assumed.

`extractedEquivalenceMonoidal` supplies the forward structure on the original linear
equivalence. Mathlib's `Equivalence.inverseMonoidal` then gives its original inverse and
unit/counit monoidal compatibilities. The native simple tensor bases consumed below are
constructed in the existing `FSymbols.Tensor` module.

We use Mathlib's `biproduct.map`, `biproduct.lift`, `biproduct.desc`, `biproduct.lift_desc`, and
`biproductBiproductIso`. These give the same block decomposition as
`CategoryTheory.HomOrthogonal.matrixDecompositionLinearEquiv`, while retaining the model's native
basis types in arbitrary universes.

The public coordinate equivalence is a `def`, characterized by its forward and inverse equations.
These identify the realization of native matrices, while its component criterion determines
equality by scalar entries.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.7.1, Definition E.17 and equation (257), for the graded model and multiplicity
  spaces. See §E.7.3, Definition E.25, for the tensor functor.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FSymbols

universe u v w z

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
variable {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
variable [HasFiniteBiproducts C] (S : ι → C)

namespace Reconstruction

/-- Realize a model object by one copy of `S a` for every basis vector of grade `a`.
This abbreviation retains the native basis carriers for the biproduct component API. -/
private abbrev rawObj (X : Model P) : C := ⨁ fun a ↦ ⨁ fun _ : X.basis a ↦ S a

/-- Realize a matrix morphism by its scalar entries on each grade. -/
private def map {X Y : Model P} (f : X ⟶ Y) : rawObj P S X ⟶ rawObj P S Y :=
  biproduct.map fun a ↦ biproduct.desc fun x ↦ biproduct.lift fun y ↦ f a x y • 𝟙 (S a)

@[simp]
private theorem map_id (X : Model P) : map P S (𝟙 X) = 𝟙 (rawObj P S X) := by
  ext b y a x : 4
  by_cases h : a = b
  · subst b
    by_cases hxy : x = y
    · subst y
      simp [rawObj, map, Category.assoc]
    · simp [rawObj, map, Category.assoc, hxy]
  · simp [rawObj, map, Category.assoc, h]

@[simp]
private theorem map_comp {X Y Z : Model P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map P S (f ≫ g) = map P S f ≫ map P S g := by
  ext b y a x : 4
  by_cases h : a = b
  · subst b
    simp [rawObj, map, Category.assoc, Matrix.mul_apply, biproduct.lift_desc_assoc,
      Linear.smul_comp, smul_smul, Finset.sum_smul, Preadditive.sum_comp]
  · simp [rawObj, map, Category.assoc, h]

/-- The realization functor from the F-symbol model to the category containing the family. -/
def functor : Model P ⥤ C where
  obj := rawObj P S
  map := map P S
  map_id := map_id P S
  map_comp := map_comp P S

/-- The inclusion of the copy of `S a` indexed by the basis vector `x`. -/
def incl (X : Model P) (a : ι) (x : X.basis a) : S a ⟶ (functor P S).obj X :=
  biproduct.ι (fun _ : X.basis a ↦ S a) x ≫
    biproduct.ι (fun a ↦ ⨁ fun _ : X.basis a ↦ S a) a

/-- The projection to the copy of `S a` indexed by the basis vector `x`. -/
def proj (X : Model P) (a : ι) (x : X.basis a) : (functor P S).obj X ⟶ S a :=
  biproduct.π (fun a ↦ ⨁ fun _ : X.basis a ↦ S a) a ≫
    biproduct.π (fun _ : X.basis a ↦ S a) x

/-- Maps between realized objects are determined by all their native matrix components. -/
@[ext]
theorem hom_ext {X Y : Model P}
    {f g : (functor P S).obj X ⟶ (functor P S).obj Y}
    (h : ∀ a b (x : X.basis a) (y : Y.basis b),
      incl P S X a x ≫ f ≫ proj P S Y b y =
        incl P S X a x ≫ g ≫ proj P S Y b y) : f = g := by
  -- Expose the nested biproducts in the types of the maps before applying extensionality.
  dsimp only [functor, rawObj] at f g
  apply biproduct.hom_ext (f := fun b ↦ ⨁ fun _ : Y.basis b ↦ S b)
  intro b
  apply biproduct.hom_ext (f := fun _ : Y.basis b ↦ S b)
  intro y
  apply biproduct.hom_ext' (f := fun a ↦ ⨁ fun _ : X.basis a ↦ S a)
  intro a
  apply biproduct.hom_ext' (f := fun _ : X.basis a ↦ S a)
  intro x
  -- Expose the biproduct carriers in composition instances so associativity matches.
  dsimp (config := { instances := true }) only [incl, proj, functor, rawObj] at h ⊢
  simpa only [Category.assoc] using h a b x y

private theorem hom_ext_of_entry {X Y : Model P}
    {f g : (functor P S).obj X ⟶ (functor P S).obj Y}
    (hoff : ∀ a b, a ≠ b → ∀ (x : X.basis a) (y : Y.basis b),
      incl P S X a x ≫ f ≫ proj P S Y b y =
        incl P S X a x ≫ g ≫ proj P S Y b y)
    (h : ∀ a (x : X.basis a) (y : Y.basis a),
      incl P S X a x ≫ f ≫ proj P S Y a y =
        incl P S X a x ≫ g ≫ proj P S Y a y) : f = g := by
  apply hom_ext P S
  intro a b x y
  by_cases hab : a = b
  · subst b
    exact h a x y
  · exact hoff a b hab x y

/-- The realized object is the iterated biproduct of the copies of `S a` in each grade. -/
theorem functor_obj (X : Model P) :
    (functor P S).obj X = ⨁ fun a ↦ ⨁ fun _ : X.basis a ↦ S a := (rfl)

/-- Realization sends each matrix entry to its scalar endomorphism. -/
@[reassoc (attr := simp)]
theorem functor_map_entry {X Y : Model P} (f : X ⟶ Y) (a : ι)
    (x : X.basis a) (y : Y.basis a) :
    incl P S X a x ≫ (functor P S).map f ≫ proj P S Y a y =
      f a x y • 𝟙 (S a) := by
  simp [incl, proj, functor, map, Category.assoc]

/-- Realization has zero components between distinct grades. -/
@[reassoc (attr := simp)]
theorem functor_map_entry_of_ne {X Y : Model P} (f : X ⟶ Y) {a b : ι}
    (h : a ≠ b) (x : X.basis a) (y : Y.basis b) :
    incl P S X a x ≫ (functor P S).map f ≫ proj P S Y b y = 0 := by
  simp [incl, proj, functor, map, Category.assoc, h]

/-- Inclusions and projections in a fixed grade are the coordinate Kronecker deltas. -/
@[reassoc (attr := simp)]
theorem incl_comp_proj (X : Model P) (a : ι) (x y : X.basis a) :
    incl P S X a x ≫ proj P S X a y =
      if x = y then 𝟙 (S a) else 0 := by
  have h := functor_map_entry P S (𝟙 X) a x y
  rw [(functor P S).map_id] at h
  simpa only [Category.id_comp, Model.id_apply, Matrix.one_apply,
    ite_smul, one_smul, zero_smul] using h

/-- Inclusions and projections from distinct grades have zero composite. -/
@[reassoc (attr := simp)]
theorem incl_comp_proj_of_ne (X : Model P) {a b : ι} (h : a ≠ b)
    (x : X.basis a) (y : X.basis b) :
    incl P S X a x ≫ proj P S X b y = 0 := by
  have h' := functor_map_entry_of_ne P S (𝟙 X) h x y
  rw [(functor P S).map_id] at h'
  simpa only [Category.id_comp] using h'

/-- The native basis inclusions and projections resolve the identity of a realized object. -/
@[simp]
theorem sum_proj_comp_incl (X : Model P) :
    ∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x =
      𝟙 ((functor P S).obj X) := by
  -- The additive structures in these sums depend on the realized object carriers.
  dsimp (config := { instances := true }) only [incl, proj, functor, rawObj]
  calc
    _ = ∑ a, biproduct.π (fun a ↦ ⨁ fun _ : X.basis a ↦ S a) a ≫
        (∑ x : X.basis a, biproduct.π (fun _ : X.basis a ↦ S a) x ≫
          biproduct.ι (fun _ : X.basis a ↦ S a) x) ≫
        biproduct.ι (fun a ↦ ⨁ fun _ : X.basis a ↦ S a) a := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = _ := by simp

/-- Realization acts on a basis inclusion by the corresponding row of its matrix. -/
@[reassoc]
theorem incl_comp_functor_map {X Y : Model P} (f : X ⟶ Y) (a : ι) (x : X.basis a) :
    incl P S X a x ≫ (functor P S).map f =
      ∑ y : Y.basis a, f a x y • incl P S Y a y := by
  -- The additive structures in these sums depend on the realized object carriers.
  dsimp (config := { instances := true }) only [incl, proj, functor, rawObj]
  simp [map, biproduct.lift_eq, Category.assoc, Preadditive.sum_comp,
    Linear.smul_comp]

/-- Realization acts on a basis projection by the corresponding column of its matrix. -/
@[reassoc]
theorem functor_map_comp_proj {X Y : Model P} (f : X ⟶ Y) (a : ι) (y : Y.basis a) :
    (functor P S).map f ≫ proj P S Y a y =
      ∑ x : X.basis a, f a x y • proj P S X a x := by
  -- The additive structures in these sums depend on the realized object carriers.
  dsimp (config := { instances := true }) only [incl, proj, functor, rawObj]
  simp [map, biproduct.desc_eq, Category.assoc, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul]

instance : (functor P S).Additive where
  map_add {X Y} f g := by
    apply hom_ext_of_entry P S
    · intro a b hab x y
      simp [Preadditive.comp_add, Preadditive.add_comp, hab]
    · intro a x y
      simp [Preadditive.comp_add, Preadditive.add_comp, add_smul]

instance : (functor P S).Linear R where
  map_smul f r := by
    apply hom_ext_of_entry P S
    · intro a b hab x y
      simp [Linear.comp_smul, Linear.smul_comp, hab]
    · intro a x y
      simp [Linear.comp_smul, Linear.smul_comp, smul_smul]

/-- The realization of the model's simple object in grade `a` is `S a`. -/
def simpleIso (a : ι) : (functor P S).obj (Model.simple P a) ≅ S a where
  hom := proj P S (Model.simple P a) a default
  inv := incl P S (Model.simple P a) a default
  hom_inv_id := by
    apply hom_ext P S
    intro b c x y
    obtain rfl := Model.eq_of_simple_basis x
    obtain rfl := Model.eq_of_simple_basis y
    simp [Category.assoc, Subsingleton.elim x default, Subsingleton.elim y default]
  inv_hom_id := by
    rw [incl_comp_proj]
    exact ite_eq_left rfl

@[simp]
theorem simpleIso_hom (a : ι) :
    (simpleIso P S a).hom = proj P S (Model.simple P a) a default := (rfl)

@[simp]
theorem simpleIso_inv (a : ι) :
    (simpleIso P S a).inv = incl P S (Model.simple P a) a default := (rfl)

variable (hEnd : ∀ a, Function.Bijective (algebraMap R (End (S a))))
variable (hOrth : HomOrthogonal S)

private def coordinates (X Y : Model P) :
    ((functor P S).obj X ⟶ (functor P S).obj Y) → (X ⟶ Y) :=
  fun g a x y ↦ homPairingOfBijective (hEnd a) _ (incl P S X a x) (g ≫ proj P S Y a y)

private theorem coordinates_map {X Y : Model P} (f : X ⟶ Y) :
    coordinates P S hEnd X Y ((functor P S).map f) = f := by
  ext a x y
  apply (homPairingOfBijective_eq_iff _ _ _).2
  exact functor_map_entry P S f a x y

include hOrth in
private theorem map_coordinates {X Y : Model P} (g : (functor P S).obj X ⟶ (functor P S).obj Y) :
    (functor P S).map (coordinates P S hEnd X Y g) = g := by
  apply hom_ext_of_entry P S
  · intro a b hab x y
    rw [functor_map_entry_of_ne P S _ hab]
    exact (hOrth.eq_zero hab _).symm
  · intro a x y
    rw [functor_map_entry]
    exact homPairingOfBijective_smul_id _ _

/-- Realization is fully faithful when the family has scalar endomorphisms and is orthogonal.
The chosen preimage retains the model's native basis carriers. -/
def fullyFaithful : (functor P S).FullyFaithful :=
  { preimage := fun {X Y} g ↦ coordinates P S hEnd X Y g
    map_preimage := fun {_ _} g ↦ map_coordinates P S hEnd hOrth g
    preimage_map := fun {_ _} f ↦ coordinates_map P S hEnd f }

/-- The native matrix coordinates of a morphism between realized objects, given by the inverse of
`Functor.homLinearEquiv` on the caller's chosen basis carriers. Use the characteristic lemmas
`functor_map_coordinatesLinearEquiv`, `coordinatesLinearEquiv_functor_map`,
`coordinatesLinearEquiv_symm_apply`, and `coordinatesLinearEquiv_eq_iff` as its public API. -/
def coordinatesLinearEquiv (X Y : Model P) :
    ((functor P S).obj X ⟶ (functor P S).obj Y) ≃ₗ[R] (X ⟶ Y) :=
  letI := (fullyFaithful P S hEnd hOrth).full
  letI := (fullyFaithful P S hEnd hOrth).faithful
  ((functor P S).homLinearEquiv R X Y).symm

/-- Evaluate a native matrix coordinate by pairing the corresponding inclusion and projection. -/
theorem coordinatesLinearEquiv_apply {X Y : Model P}
    (g : (functor P S).obj X ⟶ (functor P S).obj Y) (a : ι)
    (x : X.basis a) (y : Y.basis a) :
    coordinatesLinearEquiv P S hEnd hOrth X Y g a x y =
      homPairingOfBijective (hEnd a) _ (incl P S X a x) (g ≫ proj P S Y a y) := by
  let := (fullyFaithful P S hEnd hOrth).full
  symm
  apply (homPairingOfBijective_eq_iff _ _ _).2
  simpa only [coordinatesLinearEquiv, Functor.homLinearEquiv_symm_apply,
    Functor.map_preimage] using
    functor_map_entry P S ((functor P S).preimage g) a x y

/-- An entry of the coordinate matrix is characterized by the corresponding scalar component. -/
theorem coordinatesLinearEquiv_apply_smul_id {X Y : Model P}
    (g : (functor P S).obj X ⟶ (functor P S).obj Y) (a : ι)
    (x : X.basis a) (y : Y.basis a) :
    coordinatesLinearEquiv P S hEnd hOrth X Y g a x y • 𝟙 (S a) =
      incl P S X a x ≫ g ≫ proj P S Y a y := by
  rw [coordinatesLinearEquiv_apply]
  exact homPairingOfBijective_smul_id _ _

/-- Mapping the native coordinates recovers the original morphism. -/
@[simp]
theorem functor_map_coordinatesLinearEquiv {X Y : Model P}
    (g : (functor P S).obj X ⟶ (functor P S).obj Y) :
    (functor P S).map (coordinatesLinearEquiv P S hEnd hOrth X Y g) = g := by
  let := (fullyFaithful P S hEnd hOrth).full
  let := (fullyFaithful P S hEnd hOrth).faithful
  simpa only [coordinatesLinearEquiv, Functor.homLinearEquiv_apply] using
    ((functor P S).homLinearEquiv R X Y).apply_symm_apply g

/-- Coordinates of a realized model morphism recover that morphism. -/
@[simp]
theorem coordinatesLinearEquiv_functor_map {X Y : Model P} (f : X ⟶ Y) :
    coordinatesLinearEquiv P S hEnd hOrth X Y ((functor P S).map f) = f := by
  let := (fullyFaithful P S hEnd hOrth).full
  let := (fullyFaithful P S hEnd hOrth).faithful
  simpa only [coordinatesLinearEquiv, Functor.homLinearEquiv_apply] using
    ((functor P S).homLinearEquiv R X Y).symm_apply_apply f

/-- The inverse native coordinate equivalence realizes a matrix by the reconstruction functor. -/
@[simp]
theorem coordinatesLinearEquiv_symm_apply {X Y : Model P} (f : X ⟶ Y) :
    (coordinatesLinearEquiv P S hEnd hOrth X Y).symm f = (functor P S).map f := by
  apply (coordinatesLinearEquiv P S hEnd hOrth X Y).injective
  simp only [LinearEquiv.apply_symm_apply, coordinatesLinearEquiv_functor_map]

/-- Coordinates equal a model matrix exactly when all scalar components agree. -/
theorem coordinatesLinearEquiv_eq_iff {X Y : Model P}
    (g : (functor P S).obj X ⟶ (functor P S).obj Y) (f : X ⟶ Y) :
    coordinatesLinearEquiv P S hEnd hOrth X Y g = f ↔
      ∀ a (x : X.basis a) (y : Y.basis a),
        incl P S X a x ≫ g ≫ proj P S Y a y = f a x y • 𝟙 (S a) := by
  constructor
  · rintro rfl a x y
    exact (coordinatesLinearEquiv_apply_smul_id P S hEnd hOrth g a x y).symm
  · intro h
    ext a x y
    rw [coordinatesLinearEquiv_apply]
    apply (homPairingOfBijective_eq_iff _ _ _).2
    exact h a x y

variable (hS : IsSplitSimpleFamily R S)

include hS in
private theorem essSurj : (functor P S).EssSurj where
  mem_essImage Y := by
    classical
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct Y
    let X : Model P := ⟨fun a ↦ ULift.{u} {k : κ // f k = a}⟩
    let t : (Σ a, X.basis a) ≃ κ :=
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift).trans (Equiv.sigmaFiberEquiv f)
    refine ⟨X, ⟨?_ ≪≫ e.symm⟩⟩
    exact biproductBiproductIso X.basis (fun a _ ↦ S a) ≪≫
      biproduct.whiskerEquiv t (fun p ↦ eqToIso (congrArg S p.2.down.property))

/-- The `R`-linear equivalence realizing the F-symbol model in a category with a split simple
family. Its underlying functor sends each basis vector in grade `a` to a copy of `S a`. -/
def equivalence : Model P ≌ C := by
  letI := (fullyFaithful P S hS.bijective_algebraMap hS.homOrthogonal).full
  letI := (fullyFaithful P S hS.bijective_algebraMap hS.homOrthogonal).faithful
  letI := essSurj P S hS
  letI : (functor P S).IsEquivalence := {}
  exact (functor P S).asEquivalence

@[simp]
theorem equivalence_functor : (equivalence P S hS).functor = functor P S := (rfl)

instance : (equivalence P S hS).functor.Linear R := by
  rw [equivalence_functor]
  infer_instance

end Reconstruction

end TauCeti.FSymbols

/-!
# Canonical tensor and unit comparison on simple pairs

The simple-pair tensorator is the sum of chosen fusion vectors followed by native model
inclusions. Its comparison with the actual functor matrix action realizes every standard channel.
The unit comparison uses the actual model unit and simple-object identifications. These
comparisons do not assume a monoidal-functor instance or an independent basis compatibility.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)

/-- Chosen fusion vectors and native projections define the general reconstruction tensorator. -/
def tensorator (X Y : Model P) :
    (functor P S).obj X ⊗ (functor P S).obj Y ⟶ (functor P S).obj (Model.tensorObj X Y) :=
  ∑ a, ∑ x : X.basis a, ∑ b, ∑ y : Y.basis b, ∑ c, ∑ i : Fin (N.N a b c),
    (proj P S X a x ⊗ₘ proj P S Y b y) ≫ φ.basis a b c i ≫
      incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩

variable [MonoidalPreadditive C]

/-- Each native pair of realized summands is sent through the chosen fusion channels. -/
@[reassoc]
theorem tensorator_incl (X Y : Model P) (a b : ι) (x : X.basis a) (y : Y.basis b) :
    (incl P S X a x ⊗ₘ incl P S Y b y) ≫ tensorator P S φ X Y =
      ∑ c, ∑ i : Fin (N.N a b c), φ.basis a b c i ≫
        incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ := by
  classical
  simp only [tensorator, Preadditive.comp_sum, ← Category.assoc, tensorHom_comp_tensorHom]
  -- The realized carrier is the nested biproduct; expose its additive instances so the
  -- biproduct Kronecker formulas simplify the four independent projection indices together.
  dsimp (config := { instances := true }) only [incl, proj, functor, rawObj]
  simp only [Category.assoc, biproduct.ι_π, biproduct.ι_π_assoc, comp_dite, dite_comp,
    tensor_dite, dite_tensor, comp_zero, zero_comp,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    Finset.sum_dite_irrel, Finset.sum_dite_eq,
    Finset.mem_univ, ite_true, eqToHom_refl, Category.id_comp,
    Finset.sum_const_zero]
  simp only [tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The native matrix action of reconstruction sends each chosen channel to its fusion vector. -/
theorem tensorator_comp_simpleTensorBasis (a b c : ι) (i : Fin (N.N a b c)) :
    tensorator P S φ (Model.simple P a) (Model.simple P b) ≫
      (functor P S).map (Model.simpleTensorBasis a b c i) ≫ (simpleIso P S c).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S b).hom) ≫ φ.basis a b c i := by
  classical
  apply (cancel_epi ((simpleIso P S a).inv ⊗ₘ (simpleIso P S b).inv)).1
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    tensorHom_id, id_whiskerRight, Category.id_comp]
  rw [simpleIso_inv, simpleIso_inv, tensorator_incl]
  simp only [Preadditive.sum_comp, Category.assoc, simpleIso_hom]
  have hentry (j : Fin (N.N a b c)) :
      incl P S (Model.tensorObj (Model.simple P a) (Model.simple P b)) c
        (Model.simpleTensorIndexEquiv a b c j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default =
      (if j = i then 1 else 0 : R) • 𝟙 (S c) := by
    rw [functor_map_entry]
    have h := congrFun (Model.homSimpleEquiv_simpleTensorBasis (P := P) a b c i)
      (Model.simpleTensorIndexEquiv a b c j)
    rw [Model.homSimpleEquiv_apply] at h
    rw [h]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq, eq_comm]
  have hoff (d : ι) (hd : d ≠ c) (j : Fin (N.N a b d)) :
      incl P S (Model.tensorObj (Model.simple P a) (Model.simple P b)) d
        (Model.simpleTensorIndexEquiv a b d j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default = 0 :=
    functor_map_entry_of_ne P S _ hd _ _
  simp only [Model.simpleTensorIndexEquiv_apply (P := P)] at hentry hoff
  rw [Finset.sum_eq_single c]
  · simp only [hentry, ite_smul, one_smul, zero_smul, comp_ite,
      Category.comp_id, comp_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro d _ hd
    simp only [hoff d hd, comp_zero, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ c)).elim

/-- The chosen fusion-family unit identifies the realized model unit. -/
def unitComparisonIso : 𝟙_ C ≅ (functor P S).obj (𝟙_ (Model P)) :=
  φ.unitIso ≪≫ (simpleIso P S N.unit).symm

/-- The left normalized channel compares the actual model and family unitors. -/
theorem tensorator_simple_unitLeft (a : ι) :
    tensorator P S φ (Model.simple P N.unit) (Model.simple P a) ≫
       (functor P S).map (λ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S N.unit).hom ⊗ₘ (simpleIso P S a).hom) ≫
      (φ.unitIso.inv ▷ S a) ≫ (λ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitLeft (P := P) a, tensorator_comp_simpleTensorBasis,
    φ.basis_unitLeft]

/-- The right normalized channel compares the actual model and family unitors. -/
theorem tensorator_simple_unitRight (a : ι) :
    tensorator P S φ (Model.simple P a) (Model.simple P N.unit) ≫
       (functor P S).map (ρ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S N.unit).hom) ≫
      (S a ◁ φ.unitIso.inv) ≫ (ρ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitRight (P := P) a, tensorator_comp_simpleTensorBasis,
    φ.basis_unitRight]

end TauCeti.FSymbols.Reconstruction

/-!
# Invertibility of the canonical simple-pair tensorator

The realized native basis and the chosen category basis identify precomposition
by the actual simple-pair tensorator with a linear equivalence on morphisms to
each simple object. The split-family decomposition then constructs a two-sided
inverse. No monoidal-functor instance, field or nontriviality is assumed.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
  (hEnd : ∀ c, Function.Bijective (algebraMap R (End (S c))))
  (hOrth : HomOrthogonal S) (hS : IsSplitSimpleFamily R S)

omit [MonoidalCategory C] in
/-- The actual reconstruction functor realizes the standard simple tensor hom basis. -/
def realizedSimpleTensorBasis (a b c : ι) :
    Module.Basis (Fin (N.N a b c)) R
      ((functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) :=
  letI := (fullyFaithful P S hEnd hOrth).full
  letI := (fullyFaithful P S hEnd hOrth).faithful
  (Model.simpleTensorBasis a b c).map
    (((functor P S).homLinearEquiv R _ _).trans
      (Linear.homCongr R (Iso.refl _) (simpleIso P S c)))

omit [MonoidalCategory C] in
/-- Realization uses the actual functor map and simple-object identification. -/
theorem realizedSimpleTensorBasis_apply (a b c : ι) (i : Fin (N.N a b c)) :
    realizedSimpleTensorBasis P S hEnd hOrth a b c i =
      (functor P S).map (Model.simpleTensorBasis a b c i) ≫ (simpleIso P S c).hom := by
  simp only [realizedSimpleTensorBasis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    Functor.homLinearEquiv_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- Standard model and category fusion coordinates identify the two actual hom spaces. -/
def tensoratorSimpleHomEquiv (a b c : ι) :
    ((functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) ≃ₗ[R]
      ((functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b) ⟶ S c) :=
  (realizedSimpleTensorBasis P S hEnd hOrth a b c).repr.trans
    ((φ.basis a b c).map (Linear.homCongr R
      (tensorIso (simpleIso P S a) (simpleIso P S b)).symm (Iso.refl _))).repr.symm

variable [MonoidalPreadditive C]

/-- The coordinate identification is precomposition by the actual canonical tensorator. -/
theorem tensoratorSimpleHomEquiv_apply (a b c : ι)
    (g : (functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) :
    tensoratorSimpleHomEquiv P S φ hEnd hOrth a b c g = tensorator P S φ
        (Model.simple P a) (Model.simple P b) ≫
       g := by
  have h : (tensoratorSimpleHomEquiv P S φ hEnd hOrth a b c).toLinearMap =
      Linear.leftComp R (S c) (tensorator P S φ (Model.simple P a) (Model.simple P b)) := by
    apply (realizedSimpleTensorBasis P S hEnd hOrth a b c).ext
    intro i
    simp only [LinearEquiv.coe_toLinearMap, tensoratorSimpleHomEquiv,
      LinearEquiv.trans_apply, Module.Basis.repr_self,
      Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, Module.Basis.map_apply,
      Linear.homCongr_apply, Iso.symm_inv, tensorIso_hom, Iso.refl_hom, Category.comp_id, one_smul,
      Linear.leftComp_apply]
    rw [realizedSimpleTensorBasis_apply, tensorator_comp_simpleTensorBasis]
  exact congrArg (fun f ↦ f g) h

include hS
/-- A split simple family makes the actual simple-pair tensorator an isomorphism. -/
theorem isIso_tensorator_simple (a b : ι) : IsIso (tensorator P S φ
       (Model.simple P a) (Model.simple P b)) := by
  classical
  let U := (functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b)
  let V := (functor P S).obj (Model.simple P a ⊗ Model.simple P b)
  let m : U ⟶ V := tensorator P S φ (Model.simple P a) (Model.simple P b)
  have hf (c : ι) : Function.Bijective (fun x : V ⟶ S c ↦ m ≫ x) := by
    have hfun : (fun x : V ⟶ S c ↦ m ≫ x) =
        (tensoratorSimpleHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c) := by
      funext x
      exact (tensoratorSimpleHomEquiv_apply P S φ
        hS.bijective_algebraMap hS.homOrthogonal a b c x).symm
    rw [hfun]
    exact (tensoratorSimpleHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c).bijective
  obtain ⟨K, _, s, p, q, hpq⟩ := hS.exists_sum_comp_eq_id U
  choose t ht using fun k : K ↦ (hf (s k)).surjective (p k)
  let g : V ⟶ U := ∑ k : K, t k ≫ q k
  have hleft : m ≫ g = 𝟙 U := by
    simp only [g, Preadditive.comp_sum, ← Category.assoc, ht]
    exact hpq
  have hright : g ≫ m = 𝟙 V := by
    obtain ⟨L, _, s', p', q', hpq'⟩ := hS.exists_sum_comp_eq_id V
    have hc (k : L) : (g ≫ m) ≫ p' k = p' k := by
      apply (hf (s' k)).injective
      simp only [← Category.assoc, hleft, Category.id_comp]
    calc
      g ≫ m = (g ≫ m) ≫ 𝟙 V := (Category.comp_id _).symm
      _ = ∑ k : L, p' k ≫ q' k := by
        rw [← hpq']
        simp only [Preadditive.comp_sum, ← Category.assoc, hc]
      _ = 𝟙 V := hpq'
  exact ⟨g, hleft, hright⟩

/-- The canonical simple-pair comparison with its two-sided inverse. -/
@[expose, simps! hom]
def tensoratorSimpleIso (a b : ι) :
    (functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b) ≅
      (functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) := by
  letI := isIso_tensorator_simple P S φ hS a b
  exact asIso (tensorator P S φ (Model.simple P a) (Model.simple P b))

end TauCeti.FSymbols.Reconstruction

/-!
# Tensor comparison on arbitrary model objects

The general tensorator uses the actual realized-object projections and native
tensor inclusions. Its inclusion formula identifies each pair of model summands
with the corresponding chosen fusion vectors. This supplies the component API
for proving naturality and invertibility on arbitrary objects.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)

variable [MonoidalPreadditive C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- An additive functor preserves the joint detection by realized native summands. -/
private theorem mapped_incl_hom_ext (F : C ⥤ C) [F.Additive]
    {X : Model P} {Z : C} {f g : F.obj ((functor P S).obj X) ⟶ Z}
    (h : ∀ a (x : X.basis a), F.map (incl P S X a x) ≫ f =
      F.map (incl P S X a x) ≫ g) : f = g := by
  have hh : F.map (∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ≫ f =
      F.map (∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ≫ g := by
    simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc, h]
  simpa only [sum_proj_comp_incl, F.map_id, Category.id_comp] using hh

/-- Maps out of the realized tensor product are determined by native pairs of inclusions. -/
@[ext]
theorem tensor_hom_ext {X Y : Model P} {Z : C}
    {f g : (functor P S).obj X ⊗ (functor P S).obj Y ⟶ Z}
    (h : ∀ a b (x : X.basis a) (y : Y.basis b),
      (incl P S X a x ⊗ₘ incl P S Y b y) ≫ f =
        (incl P S X a x ⊗ₘ incl P S Y b y) ≫ g) : f = g := by
  apply mapped_incl_hom_ext P S (tensorLeft ((functor P S).obj X))
  intro b y
  apply mapped_incl_hom_ext P S (tensorRight (S b))
  intro a x
  -- Tensor-left/right maps are whiskerings; tensorHom_def expands their composition.
  simpa only [tensorLeft, tensorRight, curriedTensor, Functor.flip,
    tensorHom_def, Category.assoc] using
    h a b x y

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Realization acts on a native tensor inclusion by the product of the two matrix rows. -/
theorem incl_comp_functor_map_tensorHom {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b c : ι) (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) :
    incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ ≫ (functor P S).map (f ⊗ₘ g) =
      ∑ x' : X'.basis a, ∑ y' : Y'.basis b, (f a x x' * g b y y') •
        incl P S (Model.tensorObj X' Y') c ⟨a, b, x', y', i⟩ := by
  classical
  have h_basis_incl (x' : X'.basis a) (y' : Y'.basis b) :
      incl P S (X' ⊗ Y') c ⟨a, b, x', y', i⟩ =
        incl P S (Model.tensorObj X' Y') c ⟨a, b, x', y', i⟩ := by
    -- The tensor instance has exactly tensorObj's nested sigma basis labels.
    rfl
  rw [incl_comp_functor_map, Model.sum_tensorObj_basis]
  simp only [Model.tensorHom_entry_delta, dite_smul, zero_smul]
  simp only [Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq,
    Finset.mem_univ, ↓reduceIte, dite_smul, zero_smul, ite_smul, Finset.sum_ite_eq,
    h_basis_incl]

variable [MonoidalLinear R C]

/-- The canonical tensorator is natural for arbitrary graded matrices in both variables. -/
theorem tensorator_naturality {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((functor P S).map f ⊗ₘ (functor P S).map g) ≫ tensorator P S φ X' Y' =
      tensorator P S φ X Y ≫ (functor P S).map (f ⊗ₘ g) := by
  classical
  apply tensor_hom_ext P S
  intro a b x y
  rw [← Category.assoc, tensorHom_comp_tensorHom,
    incl_comp_functor_map, incl_comp_functor_map, tensorator_incl_assoc]
  simp only [sum_tensor, tensor_sum, smul_tensorHom, tensorHom_smul,
    Preadditive.sum_comp, Linear.smul_comp, tensorator_incl,
    Preadditive.comp_sum, Category.assoc, incl_comp_functor_map_tensorHom,
    Linear.comp_smul]
  simp_rw [Finset.smul_sum, smul_smul, mul_comm]
  conv_lhs =>
    arg 2
    ext x'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  conv_lhs =>
    arg 2
    ext x'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

end TauCeti.FSymbols.Reconstruction

/-!
# Invertibility of the tensor comparison on arbitrary model objects

Native tensor pairs of projections and inclusions resolve the identity without
using the pentagon or a full monoidal category structure on the model. Together
with the actual comparison's naturality and simple-pair inverses, this constructs
the inverse comparison for all model objects over an arbitrary commutative ring.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)

variable {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

omit [MonoidalLinear R C] in
/-- The actual inverse comparison uses native summands and the simple-pair inverses. -/
def tensoratorInv (X Y : Model P) :
    (functor P S).obj (Model.tensorObj X Y) ⟶ (functor P S).obj X ⊗ (functor P S).obj Y :=
  ∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
    (functor P S).map (Model.proj X p ⊗ₘ Model.proj Y q) ≫
      (tensoratorSimpleIso P S φ hS p.1 q.1).inv ≫
        ((functor P S).map (Model.incl X p) ⊗ₘ (functor P S).map (Model.incl Y q))

/-- The comparison followed by its native-summand inverse is the identity. -/
theorem tensorator_comp_tensoratorInv (X Y : Model P) :
    tensorator P S φ X Y ≫ tensoratorInv P S φ hS X Y =
      𝟙 ((functor P S).obj X ⊗ (functor P S).obj Y) := by
  classical
  dsimp only [tensoratorInv]
  simp only [Preadditive.comp_sum, ← Category.assoc]
  simp_rw [← tensorator_naturality P S φ]
  simp only [Category.assoc, ← tensoratorSimpleIso_hom P S φ hS,
    Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  simp_rw [← tensor_sum]
  simp only [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_sum,
    Model.sum_proj_comp_incl, CategoryTheory.Functor.map_id]
  rw [← sum_tensor]
  simp only [← CategoryTheory.Functor.map_sum, Model.sum_proj_comp_incl,
    CategoryTheory.Functor.map_id, tensorHom_id, id_whiskerRight]

/-- The native-summand inverse followed by the comparison is the identity. -/
theorem tensoratorInv_comp_tensorator (X Y : Model P) :
    tensoratorInv P S φ hS X Y ≫ tensorator P S φ X Y =
      𝟙 ((functor P S).obj (Model.tensorObj X Y)) := by
  classical
  dsimp only [tensoratorInv]
  simp only [Preadditive.sum_comp, Category.assoc]
  simp_rw [tensorator_naturality P S φ]
  simp only [← tensoratorSimpleIso_hom P S φ hS, Iso.inv_hom_id_assoc,
    ← Functor.map_comp]
  conv_rhs =>
    rw [← (functor P S).map_id (Model.tensorObj X Y),
      ← Model.sum_tensorHom_proj_comp_tensorHom_incl (P := P) X Y]
  simp only [Functor.map_sum]

/-- The canonical tensor comparison is an isomorphism with the native-summand inverse. -/
def tensoratorIso (X Y : Model P) :
    (functor P S).obj X ⊗ (functor P S).obj Y ≅ (functor P S).obj (Model.tensorObj X Y) where
  hom := tensorator P S φ X Y
  inv := tensoratorInv P S φ hS X Y
  hom_inv_id := tensorator_comp_tensoratorInv P S φ hS X Y
  inv_hom_id := tensoratorInv_comp_tensorator P S φ hS X Y

/-- The isomorphism's forward map is the canonical tensorator. -/
@[simp]
theorem tensoratorIso_hom (X Y : Model P) :
    (tensoratorIso P S φ hS X Y).hom = tensorator P S φ X Y := (rfl)

/-- The isomorphism's inverse is the native-summand comparison. -/
@[simp]
theorem tensoratorIso_inv (X Y : Model P) :
    (tensoratorIso P S φ hS X Y).inv = tensoratorInv P S φ hS X Y := (rfl)

end TauCeti.FSymbols.Reconstruction

/-!
# Associativity of the comparison for the actual extracted datum

The native model associator acts by its actual inverse F-symbol matrix. For the
extracted datum this matrix expresses the target category associator in the chosen
fusion bases; this yields the associativity law for the general tensorator.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] (S : ι → C)

/-- Realizing the native associator reads its actual inverse F-symbol matrix row. -/
theorem incl_comp_functor_map_associator (X Y Z : Model P) (a b c d : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) (t : N.Left a b c d) :
    incl P S (Model.tensorObj (Model.tensorObj X Y) Z) d
      ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩) ≫
        (functor P S).map (α_ X Y Z).hom =
      ∑ r : N.Right a b c d, P.Finv a b c d r t •
        incl P S (Model.tensorObj X (Model.tensorObj Y Z)) d
          ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  rw [incl_comp_functor_map]
  -- `erw` unfolds the tensor basis sigma type so rightEquiv's sum bijection matches.
  erw [← (Model.rightEquiv X Y Z d).symm.sum_comp, Fintype.sum_sigma]
  conv_lhs =>
    arg 2
    ext abc
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (a, b, c)]
  · rw [Fintype.sum_eq_single (x, y, z)]
    · apply Finset.sum_congr rfl; intro r _
      simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Matrix.transpose_apply]
      -- leftEquiv/rightEquiv reconstruct these fixed grades, vectors and channel indices.
      rfl
    · intro v hv
      simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hv, ite_false,
        zero_mul, zero_smul, Finset.sum_const_zero]
  · intro abc habc
    simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm habc),
      zero_smul, Finset.sum_const_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C] (φ : FusionBasis R S N)

/-- The two left-associated comparisons realize the actual left fusion family. -/
@[reassoc]
theorem tensorator_left_incl (X Y Z : Model P) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫
      (tensorator P S φ X Y ▷ (functor P S).obj Z) ≫
        tensorator P S φ (Model.tensorObj X Y) Z =
      ∑ d, ∑ t : N.Left a b c d, φ.left a b c d t ≫
        incl P S (Model.tensorObj (Model.tensorObj X Y) Z) d
          ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩) := by
  classical
  simp only [← Category.assoc, tensorHom_comp_whiskerRight, tensorator_incl,
    sum_tensor, Preadditive.sum_comp]
  simp only [← whiskerRight_comp_tensorHom, Category.assoc, tensorator_incl,
    Preadditive.comp_sum]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, FusionBasis.left_mk, Category.assoc]
  conv_lhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Model.leftEquiv_symm_apply (P := P)]

/-- The two right-associated comparisons realize the actual right fusion family. -/
@[reassoc]
theorem tensorator_right_incl (X Y Z : Model P) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    (incl P S X a x ⊗ₘ (incl P S Y b y ⊗ₘ incl P S Z c z)) ≫
      ((functor P S).obj X ◁ tensorator P S φ Y Z) ≫
        tensorator P S φ X (Model.tensorObj Y Z) =
      ∑ d, ∑ r : N.Right a b c d, φ.right a b c d r ≫
        incl P S (Model.tensorObj X (Model.tensorObj Y Z)) d
          ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  simp only [← Category.assoc, tensorHom_comp_whiskerLeft, tensorator_incl,
    tensor_sum, Preadditive.sum_comp]
  simp only [← whiskerLeft_comp_tensorHom, Category.assoc, tensorator_incl,
    Preadditive.comp_sum]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, FusionBasis.right_mk, Category.assoc]
  conv_lhs =>
    arg 2
    ext f
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Model.rightEquiv_symm_apply (P := P)]

/-- Threefold realized tensor maps are determined by their native inclusion triples. -/
@[ext]
theorem tensor_triple_hom_ext {X Y Z : Model P} {W : C}
    {f g : ((functor P S).obj X ⊗ (functor P S).obj Y) ⊗ (functor P S).obj Z ⟶ W}
    (h : ∀ a b c (x : X.basis a) (y : Y.basis b) (z : Z.basis c),
      ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫ f =
        ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫ g) : f = g := by
  apply mapped_incl_hom_ext P S
    (tensorLeft ((functor P S).obj X ⊗ (functor P S).obj Y))
  intro c z
  apply mapped_incl_hom_ext P S
    ((tensorLeft ((functor P S).obj X)).comp (tensorRight (S c)))
  intro b y
  apply mapped_incl_hom_ext P S ((tensorRight (S b)).comp (tensorRight (S c)))
  intro a x
  -- Tensor-left/right maps are whiskerings; tensorHom_def expands their composition.
  simpa only [Functor.comp_map, tensorLeft, tensorRight, curriedTensor, Functor.flip,
    tensorHom_def, comp_whiskerRight, Category.assoc] using h a b c x y z

variable [MonoidalLinear R C] (hS : IsSplitSimpleFamily R S)

/-- A left fusion sum followed by the realized associator is the target associator and right sum. -/
theorem sum_left_comp_incl_comp_functor_map_associator
    (X Y Z : Model (φ.fSymbols hS).toPreFSymbols) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    (∑ d, ∑ t : N.Left a b c d, φ.left a b c d t ≫
      incl (φ.fSymbols hS).toPreFSymbols S (Model.tensorObj (Model.tensorObj X Y) Z) d
        ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩)) ≫
          (functor (φ.fSymbols hS).toPreFSymbols S).map (α_ X Y Z).hom =
      (α_ (S a) (S b) (S c)).hom ≫
        ∑ d, ∑ r : N.Right a b c d, φ.right a b c d r ≫
          incl (φ.fSymbols hS).toPreFSymbols S (Model.tensorObj X (Model.tensorObj Y Z)) d
            ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  apply Finset.sum_congr rfl
  intro d _
  conv_lhs =>
    arg 2
    ext t
    rw [incl_comp_functor_map_associator (φ.fSymbols hS).toPreFSymbols
      S X Y Z a b c d x y z t]
    simp only [Preadditive.comp_sum, Linear.comp_smul]
  conv_rhs =>
    arg 2
    ext r
    rw [← Category.assoc, φ.associator_comp_right_eq_fSymbols hS]
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  exact Finset.sum_comm

/-- Reconstruction of the actual extracted datum has an associative tensor comparison. -/
theorem tensorator_associativity
    (X Y Z : Model (φ.fSymbols hS).toPreFSymbols) :
    (tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y ▷
      (functor (φ.fSymbols hS).toPreFSymbols S).obj Z) ≫
      tensorator (φ.fSymbols hS).toPreFSymbols S φ (Model.tensorObj X Y) Z ≫
      (functor (φ.fSymbols hS).toPreFSymbols S).map (α_ X Y Z).hom =
    (α_ ((functor (φ.fSymbols hS).toPreFSymbols S).obj X)
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj Y)
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj Z)).hom ≫
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj X ◁
        tensorator (φ.fSymbols hS).toPreFSymbols S φ Y Z) ≫
        tensorator (φ.fSymbols hS).toPreFSymbols S φ X (Model.tensorObj Y Z) := by
  apply tensor_triple_hom_ext _ S
  intro a b c x y z
  rw [tensorator_left_incl_assoc, associator_naturality_assoc, tensorator_right_incl]
  exact sum_left_comp_incl_comp_functor_map_associator S φ hS X Y Z a b c x y z

end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
/-- The unit comparison realizes the chosen simple-family unit isomorphism. -/
@[reassoc]
theorem unitComparison_comp_simpleIso :
    (unitComparisonIso P S φ).hom ≫ (simpleIso P S N.unit).hom = φ.unitIso.hom := by
  simp only [unitComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
variable [MonoidalPreadditive C]

/-- The actual left unit axiom on a simple model object. -/
@[reassoc (attr := simp)]
theorem tensorator_simple_left_unitality (a : ι) :
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj (Model.simple P a)) ≫
      tensorator P S φ (Model.simple P N.unit) (Model.simple P a) ≫
       (functor P S).map (λ_ (Model.simple P a)).hom =
        (λ_ ((functor P S).obj (Model.simple P a))).hom := by
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [tensorator_simple_unitLeft]
  simp only [tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, unitComparison_comp_simpleIso,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
  simpa only [id_whiskerRight, Category.id_comp] using
    (leftUnitor_naturality (simpleIso P S a).hom)
/-- The actual right unit axiom on a simple model object. -/
@[reassoc (attr := simp)]
theorem tensorator_simple_right_unitality (a : ι) :
    ((functor P S).obj (Model.simple P a) ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ (Model.simple P a) (Model.simple P N.unit) ≫
       (functor P S).map (ρ_ (Model.simple P a)).hom =
        (ρ_ ((functor P S).obj (Model.simple P a))).hom := by
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [tensorator_simple_unitRight]
  simp only [tensorHom_def, Category.assoc]
  -- The monoidal instance defines 𝟙_ (Model P) as Model.simple P N.unit
  -- (Model.tensorUnit_eq); the show makes this carrier conversion explicit.
  rw [← Category.assoc,
    (show ((functor P S).obj (Model.simple P a) ◁ (unitComparisonIso P S φ).hom) ≫
        ((simpleIso P S a).hom ▷ (functor P S).obj (Model.simple P N.unit)) =
      ((simpleIso P S a).hom ▷ 𝟙_ C) ≫ (S a ◁ (unitComparisonIso P S φ).hom) from
        whisker_exchange (simpleIso P S a).hom ((unitComparisonIso P S φ).hom)),
    Category.assoc, ← whiskerLeft_comp_assoc, unitComparison_comp_simpleIso,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id]
  simpa only [whiskerLeft_id, Category.id_comp] using
    (rightUnitor_naturality (simpleIso P S a).hom)
end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
omit [MonoidalCategory C] in
/-- Native simple summands jointly determine maps out of a realized object. -/
theorem functor_incl_hom_ext {X : Model P} {Z : C}
    {f g : (functor P S).obj X ⟶ Z}
    (h : ∀ p : Σ a, X.basis a,
      (functor P S).map (Model.incl X p) ≫ f =
        (functor P S).map (Model.incl X p) ≫ g) : f = g := by
  classical
  apply mapped_incl_hom_ext P S (𝟭 C)
  intro a x
  have hi : (simpleIso P S a).inv ≫ (functor P S).map (Model.incl X ⟨a, x⟩) =
      incl P S X a x := by
    rw [simpleIso_inv, incl_comp_functor_map]
    simp [Model.incl_apply]
  have hh := congrArg (fun k => (simpleIso P S a).inv ≫ k) (h ⟨a, x⟩)
  simpa only [← Category.assoc, hi, Functor.id_map] using hh


variable [MonoidalPreadditive C] [MonoidalLinear R C]
/-- The left-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_left_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    (𝟙_ C ◁ (functor P S).map f) ≫
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj Y) ≫
      tensorator P S φ (𝟙_ (Model P)) Y ≫ (functor P S).map (λ_ Y).hom =
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ (𝟙 (𝟙_ (Model P))) f
  have hu := congrArg ((functor P S).map) (Model.leftUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hn' : ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) ≫
      tensorator P S φ (𝟙_ (Model P)) Y =
      tensorator P S φ (𝟙_ (Model P)) X ≫
        (functor P S).map (𝟙 (𝟙_ (Model P)) ⊗ₘ f) := by
    simpa only [(functor P S).map_id, id_tensorHom] using hn
  have hex : (𝟙_ C ◁ (functor P S).map f) ≫
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj Y) =
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
        ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) :=
    whisker_exchange ((unitComparisonIso P S φ).hom) ((functor P S).map f)
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (λ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual left unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_left_unitality (X : Model P) :
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom =
        (λ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (λ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  -- The simple unit law uses Model.simple P N.unit, definitionally 𝟙_ (Model P)
  -- (Model.tensorUnit_eq); the show below only specifies this object conversion.
  rw [leftUnitor_inv_naturality_assoc,
    (tensorator_left_unit_naturality P S φ (Model.incl X p)).trans
      (by simpa only [Category.assoc] using
        (show ((unitComparisonIso P S φ).hom ▷ (functor P S).obj (Model.simple P p.1)) ≫
            tensorator P S φ (𝟙_ (Model P)) (Model.simple P p.1) ≫
              (functor P S).map (λ_ (Model.simple P p.1)).hom =
                (λ_ ((functor P S).obj (Model.simple P p.1))).hom from
          tensorator_simple_left_unitality P S φ p.1) =≫
            (functor P S).map (Model.incl X p))]
  simp
/-- The right-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_right_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ Y (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ Y).hom =
    ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ f (𝟙 (𝟙_ (Model P)))
  have hu := congrArg ((functor P S).map) (Model.rightUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hn' : ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) ≫
      tensorator P S φ Y (𝟙_ (Model P)) =
      tensorator P S φ X (𝟙_ (Model P)) ≫
        (functor P S).map (f ⊗ₘ 𝟙 (𝟙_ (Model P))) := by
    simpa only [(functor P S).map_id, tensorHom_id] using hn
  have hex : ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ (unitComparisonIso P S φ).hom) =
      ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
        ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) :=
    (whisker_exchange ((functor P S).map f) ((unitComparisonIso P S φ).hom)).symm
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (ρ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual right unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_right_unitality (X : Model P) :
    ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom =
        (ρ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (ρ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  -- The simple unit law uses Model.simple P N.unit, definitionally 𝟙_ (Model P)
  -- (Model.tensorUnit_eq); the show below only specifies this object conversion.
  rw [rightUnitor_inv_naturality_assoc,
    (tensorator_right_unit_naturality P S φ (Model.incl X p)).trans
      (by simpa only [Category.assoc] using
        (show ((functor P S).obj (Model.simple P p.1) ◁ (unitComparisonIso P S φ).hom) ≫
            tensorator P S φ (Model.simple P p.1) (𝟙_ (Model P)) ≫
              (functor P S).map (ρ_ (Model.simple P p.1)).hom =
                (ρ_ ((functor P S).obj (Model.simple P p.1))).hom from
          tensorator_simple_right_unitality P S φ p.1) =≫
            (functor P S).map (Model.incl X p))]
  simp
end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)
/-- The proved comparison data forms the actual native monoidal core. -/
def extractedCoreMonoidal : (functor (φ.fSymbols hS).toPreFSymbols S).CoreMonoidal where
  εIso := unitComparisonIso _ S φ
  μIso := tensoratorIso _ S φ hS
  μIso_hom_natural_left {X Y} f Z := by
    simp only [tensoratorIso_hom]
    have hn := tensorator_naturality (φ.fSymbols hS).toPreFSymbols S φ f (𝟙 Z)
    simpa only [(functor (φ.fSymbols hS).toPreFSymbols S).map_id, tensorHom_id] using hn
  μIso_hom_natural_right {X Y} Z f := by
    simp only [tensoratorIso_hom]
    have hn := tensorator_naturality (φ.fSymbols hS).toPreFSymbols S φ (𝟙 Z) f
    simpa only [(functor (φ.fSymbols hS).toPreFSymbols S).map_id, id_tensorHom] using hn
  associativity X Y Z := by
    simp only [tensoratorIso_hom]
    exact tensorator_associativity S φ hS X Y Z
  left_unitality X := by
    simp only [tensoratorIso_hom]
    exact (tensorator_left_unitality _ S φ X).symm
  right_unitality X := by
    simp only [tensoratorIso_hom]
    exact (tensorator_right_unitality _ S φ X).symm
/-- Realization of the actual extracted datum has a proved monoidal structure. -/
@[instance_reducible]
def extractedMonoidal : (functor (φ.fSymbols hS).toPreFSymbols S).Monoidal :=
  (extractedCoreMonoidal S φ hS).toMonoidal
/-- The native monoidal unit map is the proved reconstruction comparison. -/
@[simp]
theorem extractedMonoidal_ε :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.ε (functor (φ.fSymbols hS).toPreFSymbols S) =
      (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).hom := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toLaxMonoidal_ε]
  rfl
/-- The native monoidal tensor map is the proved general reconstruction tensorator. -/
@[simp]
theorem extractedMonoidal_μ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.μ (functor (φ.fSymbols hS).toPreFSymbols S) X Y =
      tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toLaxMonoidal_μ]
  exact tensoratorIso_hom _ S φ hS X Y
/-- The native oplax unit map is the inverse reconstruction unit comparison. -/
@[simp]
theorem extractedMonoidal_η :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.η (functor (φ.fSymbols hS).toPreFSymbols S) =
      (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).inv := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toOplaxMonoidal_η]
  rfl
/-- The native oplax tensor map is the inverse general reconstruction tensorator. -/
@[simp]
theorem extractedMonoidal_δ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.δ (functor (φ.fSymbols hS).toPreFSymbols S) X Y =
      tensoratorInv (φ.fSymbols hS).toPreFSymbols S φ hS X Y := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toOplaxMonoidal_δ]
  exact tensoratorIso_inv _ S φ hS X Y
end TauCeti.FSymbols.Reconstruction

namespace TauCeti.FSymbols.Reconstruction

open CategoryTheory CategoryTheory.Limits
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- The actual reconstruction equivalence has the proved forward monoidal structure. -/
@[instance_reducible]
instance extractedEquivalenceMonoidal :
    (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor.Monoidal :=
  letI := extractedMonoidal S φ hS
  CategoryTheory.Functor.Monoidal.transport
    (eqToIso (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS).symm)

/-- The reconstruction equivalence's unit map is the native unit comparison. -/
@[simp]
theorem extractedEquivalenceMonoidal_ε :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.ε
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor =
        (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).hom ≫
          eqToHom (congrArg (fun F => F.obj (𝟙_ (Model (φ.fSymbols hS).toPreFSymbols)))
            (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_ε, extractedMonoidal_ε]
  simp only [eqToIso.hom, eqToHom_app]

/-- The reconstruction equivalence's tensor map is the native general tensorator. -/
@[simp]
theorem extractedEquivalenceMonoidal_μ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.μ
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor X Y =
        (eqToHom (congrArg (fun F => F.obj X)
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ⊗ₘ
          eqToHom (congrArg (fun F => F.obj Y)
            (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS))) ≫
          tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y ≫
            eqToHom (congrArg (fun F => F.obj (X ⊗ Y))
              (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_μ, extractedMonoidal_μ]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_app]

/-- The equivalence's oplax unit map is the inverse comparison with its explicit object cast. -/
@[simp]
theorem extractedEquivalenceMonoidal_η :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.η
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor =
        eqToHom (congrArg (fun F => F.obj (𝟙_ (Model (φ.fSymbols hS).toPreFSymbols)))
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ≫
            (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).inv := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_η, extractedMonoidal_η]
  simp only [eqToIso.inv, eqToHom_app]

/-- The equivalence's oplax tensor map retains the inverse tensorator and all object casts. -/
@[simp]
theorem extractedEquivalenceMonoidal_δ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.δ
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor X Y =
        eqToHom (congrArg (fun F => F.obj (X ⊗ Y))
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ≫
            tensoratorInv (φ.fSymbols hS).toPreFSymbols S φ hS X Y ≫
              (eqToHom (congrArg (fun F => F.obj X)
                (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm ⊗ₘ
                eqToHom (congrArg (fun F => F.obj Y)
                  (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm) := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_δ, extractedMonoidal_δ]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_app]

end TauCeti.FSymbols.Reconstruction
