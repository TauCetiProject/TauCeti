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
`Functor.homLinearEquiv` on the caller's chosen basis carriers. Use `fullyFaithful` to supply
local `Full` and `Faithful` instances for the generic functor laws. -/
abbrev coordinatesLinearEquiv (X Y : Model P) :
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

/-- The actual chosen fusion vectors give the reconstruction tensorator on a simple pair. -/
def simpleTensorator (a b : ι) :
    (functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b) ⟶
      (functor P S).obj (Model.simple P a ⊗ Model.simple P b) :=
  ∑ c, ∑ i : Fin (N.N a b c),
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S b).hom) ≫ φ.basis a b c i ≫
      incl P S (Model.simple P a ⊗ Model.simple P b) c
        (Model.simpleTensorIndexEquiv a b c i)

/-- The native matrix action of reconstruction sends each chosen channel to its fusion vector. -/
theorem simpleTensorator_comp_basis (a b c : ι) (i : Fin (N.N a b c)) :
    simpleTensorator P S φ a b ≫
      (functor P S).map (Model.simpleTensorBasis a b c i) ≫ (simpleIso P S c).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S b).hom) ≫ φ.basis a b c i := by
  classical
  simp only [simpleTensorator, simpleIso_hom, Preadditive.sum_comp, Category.assoc]
  have hentry (j : Fin (N.N a b c)) :
      incl P S (Model.simple P a ⊗ Model.simple P b) c
        (Model.simpleTensorIndexEquiv a b c j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default =
      (if j = i then 1 else 0 : R) • 𝟙 (S c) := by
    rw [functor_map_entry]
    have h := congrFun (Model.simpleTensorBasis_coordinates (P := P) a b c i)
      (Model.simpleTensorIndexEquiv a b c j)
    rw [Model.homSimpleEquiv_apply] at h
    rw [h]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq, eq_comm]
  have hoff (d : ι) (hd : d ≠ c) (j : Fin (N.N a b d)) :
      incl P S (Model.simple P a ⊗ Model.simple P b) d
        (Model.simpleTensorIndexEquiv a b d j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default = 0 :=
    functor_map_entry_of_ne P S _ hd _ _
  rw [Finset.sum_eq_single c]
  · simp only [hentry, ite_smul, one_smul, zero_smul, comp_ite,
      Category.comp_id, comp_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro d _ hd
    simp only [hoff d hd, comp_zero, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ c)).elim

/-- The chosen unit map uses the actual model-unit and simple-object identifications. -/
def unitComparison : 𝟙_ C ⟶ (functor P S).obj (𝟙_ (Model P)) :=
  φ.unitIso.hom ≫ (simpleIso P S N.unit).inv ≫
    ((functor P S).mapIso (eqToIso (Model.tensorUnit_eq (P := P)))).inv

/-- The actual unit map agrees with the chosen fusion-family unit identification. -/
theorem unitComparison_comp_unitIso :
    unitComparison P S φ ≫
      ((functor P S).mapIso (eqToIso (Model.tensorUnit_eq (P := P)))).hom ≫
        (simpleIso P S N.unit).hom = φ.unitIso.hom := by
  simp only [unitComparison, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left normalized channel compares the actual model and family unitors. -/
theorem simpleTensorator_unitLeft (a : ι) :
    simpleTensorator P S φ N.unit a ≫ (functor P S).map (λ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S N.unit).hom ⊗ₘ (simpleIso P S a).hom) ≫
      (φ.unitIso.inv ▷ S a) ≫ (λ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitLeft (P := P) a, simpleTensorator_comp_basis,
    φ.basis_unitLeft]

/-- The right normalized channel compares the actual model and family unitors. -/
theorem simpleTensorator_unitRight (a : ι) :
    simpleTensorator P S φ a N.unit ≫ (functor P S).map (ρ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S N.unit).hom) ≫
      (S a ◁ φ.unitIso.inv) ≫ (ρ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitRight (P := P) a, simpleTensorator_comp_basis,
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
def simpleTensoratorHomEquiv (a b c : ι) :
    ((functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) ≃ₗ[R]
      ((functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b) ⟶ S c) :=
  (realizedSimpleTensorBasis P S hEnd hOrth a b c).repr.trans
    ((φ.basis a b c).map (Linear.homCongr R
      (tensorIso (simpleIso P S a) (simpleIso P S b)).symm (Iso.refl _))).repr.symm

/-- The coordinate identification is precomposition by the actual canonical tensorator. -/
theorem simpleTensoratorHomEquiv_apply (a b c : ι)
    (g : (functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) :
    simpleTensoratorHomEquiv P S φ hEnd hOrth a b c g = simpleTensorator P S φ a b ≫ g := by
  have h : (simpleTensoratorHomEquiv P S φ hEnd hOrth a b c).toLinearMap =
      Linear.leftComp R (S c) (simpleTensorator P S φ a b) := by
    apply (realizedSimpleTensorBasis P S hEnd hOrth a b c).ext
    intro i
    simp only [LinearEquiv.coe_toLinearMap, simpleTensoratorHomEquiv,
      LinearEquiv.trans_apply, Module.Basis.repr_self,
      Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, Module.Basis.map_apply,
      Linear.homCongr_apply, Iso.symm_inv, tensorIso_hom, Iso.refl_hom, Category.comp_id, one_smul,
      Linear.leftComp_apply]
    rw [realizedSimpleTensorBasis_apply, simpleTensorator_comp_basis]
  exact congrArg (fun f ↦ f g) h

include hS
/-- A split simple family makes the actual simple-pair tensorator an isomorphism. -/
theorem simpleTensorator_isIso (a b : ι) : IsIso (simpleTensorator P S φ a b) := by
  classical
  let U := (functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b)
  let V := (functor P S).obj (Model.simple P a ⊗ Model.simple P b)
  let m : U ⟶ V := simpleTensorator P S φ a b
  have hf (c : ι) : Function.Bijective (fun x : V ⟶ S c ↦ m ≫ x) := by
    have hfun : (fun x : V ⟶ S c ↦ m ≫ x) =
        (simpleTensoratorHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c) := by
      funext x
      exact (simpleTensoratorHomEquiv_apply P S φ
        hS.bijective_algebraMap hS.homOrthogonal a b c x).symm
    rw [hfun]
    exact (simpleTensoratorHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c).bijective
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
  rw [Finset.sum_eq_single a]
  · simp only [incl_comp_proj]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true]
      rw [Finset.sum_eq_single b]
      · simp only [incl_comp_proj]
        rw [Finset.sum_eq_single y]
        · simp only [ite_true, tensorHom_id, id_whiskerRight, Category.id_comp]
        · intro y' _ hy
          simp only [Ne.symm hy, ite_false, MonoidalPreadditive.tensor_zero, zero_comp,
            Finset.sum_const_zero]
        · intro h
          exact (h (Finset.mem_univ y)).elim
      · intro b' _ hb
        simp only [incl_comp_proj_of_ne P S Y (Ne.symm hb),
          MonoidalPreadditive.tensor_zero, zero_comp, Finset.sum_const_zero]
      · intro h
        exact (h (Finset.mem_univ b)).elim
    · intro x' _ hx
      simp only [Ne.symm hx, ite_false, MonoidalPreadditive.zero_tensor, zero_comp,
        Finset.sum_const_zero]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  · intro a' _ ha
    simp only [incl_comp_proj_of_ne P S X (Ne.symm ha),
      MonoidalPreadditive.zero_tensor, zero_comp, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- The general tensorator restricts to the canonical map on each simple pair. -/
theorem tensorator_simple (a b : ι) :
    tensorator P S φ (Model.simple P a) (Model.simple P b) = simpleTensorator P S φ a b := by
  apply (cancel_epi ((simpleIso P S a).inv ⊗ₘ (simpleIso P S b).inv)).1
  have h := tensorator_incl P S φ (Model.simple P a) (Model.simple P b)
    a b default default
  rw [← simpleIso_inv, ← simpleIso_inv] at h
  rw [h]
  simp only [simpleTensorator, Preadditive.comp_sum, ← Category.assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp, Model.simpleTensorIndexEquiv_apply (P := P)]
  rfl

/-- Maps out of the realized tensor product are determined by native pairs of inclusions. -/
@[ext]
theorem tensor_hom_ext {X Y : Model P} {Z : C}
    {f g : (functor P S).obj X ⊗ (functor P S).obj Y ⟶ Z}
    (h : ∀ a b (x : X.basis a) (y : Y.basis b),
      (incl P S X a x ⊗ₘ incl P S Y b y) ≫ f =
        (incl P S X a x ⊗ₘ incl P S Y b y) ≫ g) : f = g := by
  have ht : (∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y) =
        𝟙 ((functor P S).obj X ⊗ (functor P S).obj Y) := by
    rw [sum_proj_comp_incl, sum_proj_comp_incl, tensorHom_id, id_whiskerRight]
  have hh : ((∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y)) ≫ f =
    ((∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y)) ≫ g := by
    simp only [sum_tensor, tensor_sum,
      Preadditive.sum_comp, ← tensorHom_comp_tensorHom, Category.assoc, h]
  simpa only [ht, Category.id_comp] using hh

/-- The tensor matrix entry follows from the existing two whiskering contraction APIs. -/
private theorem tensorHom_entry_delta {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b a' b' c : ι) (x : X.basis a) (y : Y.basis b)
    (x' : X'.basis a') (y' : Y'.basis b')
    (i : Fin (N.N a b c)) (i' : Fin (N.N a' b' c)) :
    (f ⊗ₘ g) c ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a' ∧ b = b')
        (fun h => match h with
          | ⟨rfl, rfl⟩ => if i = i' then f a x x' * g b y y' else 0)
        (fun _ => 0) := by
  classical
  have hc := Model.tensorHom_comp_tensorHom f (𝟙 Y) (𝟙 X') g
  simp only [Category.comp_id, Category.id_comp, Model.tensorHom_id, Model.id_tensorHom] at hc
  rw [← hc, Model.comp_apply, Matrix.mul_apply,
    Model.sum_mul_whiskerLeft (P := P) X' g a' b' c x' y' i']
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      rw [Fintype.sum_eq_single y]
      · simp only [Model.whiskerRight_entry_delta, and_self, dite_true, true_and,
          ite_mul, zero_mul]
      · intro y₀ hy
        simp only [Model.whiskerRight_entry_delta, and_self, dite_true, Ne.symm hy,
          false_and, ite_false, zero_mul]
    · simp only [Model.whiskerRight_entry_delta, hb, and_false, dite_false, zero_mul,
        Finset.sum_const_zero]
  · simp only [Model.whiskerRight_entry_delta, ha, false_and, dite_false, zero_mul,
      Finset.sum_const_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Realization acts on a native tensor inclusion by the product of the two matrix rows. -/
theorem incl_comp_functor_map_tensorHom {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b c : ι) (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) :
    incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ ≫ (functor P S).map (f ⊗ₘ g) =
      ∑ x' : X'.basis a, ∑ y' : Y'.basis b, (f a x x' * g b y y') •
        incl P S (Model.tensorObj X' Y') c ⟨a, b, x', y', i⟩ := by
  classical
  rw [incl_comp_functor_map, Model.sum_tensorObj_basis]
  simp only [tensorHom_entry_delta]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · simp only [and_self, dite_true]
      apply Finset.sum_congr rfl; intro x' _
      apply Finset.sum_congr rfl; intro y' _
      rw [Fintype.sum_eq_single i]
      · simp only [ite_true]
        rfl
      · intro i' hi
        simp only [Ne.symm hi, ite_false, zero_smul]
    · intro b' hb
      simp only [Ne.symm hb, and_false, dite_false, zero_smul, Finset.sum_const_zero]
  · intro a' ha
    simp only [Ne.symm ha, false_and, dite_false, zero_smul, Finset.sum_const_zero]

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

/-- Native tensor pairs of model summands resolve the tensor identity, without the pentagon. -/
theorem tensorPair_sum_proj_comp_incl (X Y : Model P) :
    ∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
      (Model.proj X p ⊗ₘ Model.proj Y q) ≫ (Model.incl X p ⊗ₘ Model.incl Y q) =
        𝟙 (Model.tensorObj X Y) := by
  classical
  have h : (∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
      (Model.proj X p ⊗ₘ Model.proj Y q) ≫ (Model.incl X p ⊗ₘ Model.incl Y q)) =
    (∑ p : Σ a, X.basis a, Model.proj X p ≫ Model.incl X p) ⊗ₘ
      (∑ q : Σ b, Y.basis b, Model.proj Y q ≫ Model.incl Y q) := by
    funext c t t'
    rcases t with ⟨a, b, x, y, i⟩
    rcases t' with ⟨a', b', x', y', i'⟩
    simp only [Model.sum_apply, Matrix.sum_apply, Model.tensorHom_comp_tensorHom,
      tensorHom_entry_delta]
    by_cases ha : a = a'
    · subst a'
      by_cases hb : b = b'
      · subst b'
        simp only [and_self, dite_true]
        by_cases hi : i = i'
        · simp only [hi, ite_true, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        · simp only [hi, ite_false, Finset.sum_const_zero]
      · simp only [hb, and_false, dite_false, Finset.sum_const_zero]
    · simp only [ha, false_and, dite_false, Finset.sum_const_zero]
  rw [Model.sum_proj_comp_incl, Model.sum_proj_comp_incl, Model.id_tensorHom_id] at h
  exact h

variable {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The actual inverse comparison uses native summands and the simple-pair inverses. -/
def tensoratorInv (X Y : Model P) :
    (functor P S).obj (Model.tensorObj X Y) ⟶ (functor P S).obj X ⊗ (functor P S).obj Y :=
  let (a b : ι) := simpleTensorator_isIso P S φ hS a b
  ∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
    (functor P S).map (Model.proj X p ⊗ₘ Model.proj Y q) ≫
      inv (simpleTensorator P S φ p.1 q.1) ≫
        ((functor P S).map (Model.incl X p) ⊗ₘ (functor P S).map (Model.incl Y q))

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Realization sends the native model summand identity to its own identity. -/
theorem functor_sum_proj_comp_incl (X : Model P) :
    ∑ p : Σ a, X.basis a,
      (functor P S).map (Model.proj X p) ≫ (functor P S).map (Model.incl X p) =
        𝟙 ((functor P S).obj X) := by
  classical
  calc
    _ = (functor P S).map (∑ p : Σ a, X.basis a, Model.proj X p ≫ Model.incl X p) := by
      simp only [Functor.map_sum, Functor.map_comp]
    _ = _ := by rw [Model.sum_proj_comp_incl, (functor P S).map_id]

/-- The comparison followed by its native-summand inverse is the identity. -/
theorem tensorator_comp_inv (X Y : Model P) :
    tensorator P S φ X Y ≫ tensoratorInv P S φ hS X Y =
      𝟙 ((functor P S).obj X ⊗ (functor P S).obj Y) := by
  classical
  let (a b : ι) := simpleTensorator_isIso P S φ hS a b
  dsimp only [tensoratorInv]
  simp only [Preadditive.comp_sum, ← Category.assoc]
  simp_rw [← tensorator_naturality P S φ, tensorator_simple]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  simp_rw [← tensor_sum, functor_sum_proj_comp_incl]
  rw [← sum_tensor, functor_sum_proj_comp_incl,
    tensorHom_id, id_whiskerRight]

/-- The native-summand inverse followed by the comparison is the identity. -/
theorem tensorator_inv_comp (X Y : Model P) :
    tensoratorInv P S φ hS X Y ≫ tensorator P S φ X Y =
      𝟙 ((functor P S).obj (Model.tensorObj X Y)) := by
  classical
  let (a b : ι) := simpleTensorator_isIso P S φ hS a b
  dsimp only [tensoratorInv]
  simp only [Preadditive.sum_comp, Category.assoc]
  simp_rw [tensorator_naturality P S φ, tensorator_simple]
  simp only [IsIso.inv_hom_id_assoc, ← Functor.map_comp]
  conv_rhs =>
    rw [← (functor P S).map_id (Model.tensorObj X Y),
      ← tensorPair_sum_proj_comp_incl P X Y]
  simp only [Functor.map_sum]

include hS in
/-- The canonical tensorator is invertible for every model-object pair over a commutative ring. -/
theorem tensorator_isIso (X Y : Model P) : IsIso (tensorator P S φ X Y) :=
  ⟨tensoratorInv P S φ hS X Y, tensorator_comp_inv P S φ hS X Y,
    tensorator_inv_comp P S φ hS X Y⟩

/-- The canonical tensor comparison is an isomorphism with the native-summand inverse. -/
def tensoratorIso (X Y : Model P) :
    (functor P S).obj X ⊗ (functor P S).obj Y ≅ (functor P S).obj (Model.tensorObj X Y) where
  hom := tensorator P S φ X Y
  inv := tensoratorInv P S φ hS X Y
  hom_inv_id := tensorator_comp_inv P S φ hS X Y
  inv_hom_id := tensorator_inv_comp P S φ hS X Y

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
  have ht : ((∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y)) ⊗ₘ
      (∑ c, ∑ z : Z.basis c, proj P S Z c z ≫ incl P S Z c z) =
        𝟙 (((functor P S).obj X ⊗ (functor P S).obj Y) ⊗ (functor P S).obj Z) := by
    rw [sum_proj_comp_incl, sum_proj_comp_incl, sum_proj_comp_incl]
    simp only [tensorHom_id, id_whiskerRight]
  have hh : (((∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y)) ⊗ₘ
      (∑ c, ∑ z : Z.basis c, proj P S Z c z ≫ incl P S Z c z)) ≫ f =
    (((∑ a, ∑ x : X.basis a, proj P S X a x ≫ incl P S X a x) ⊗ₘ
      (∑ b, ∑ y : Y.basis b, proj P S Y b y ≫ incl P S Y b y)) ⊗ₘ
      (∑ c, ∑ z : Z.basis c, proj P S Z c z ≫ incl P S Z c z)) ≫ g := by
    simp only [sum_tensor, tensor_sum, Preadditive.sum_comp,
      ← tensorHom_comp_tensorHom, Category.assoc, h]
  simpa only [ht, Category.id_comp] using hh

variable [MonoidalLinear R C] (hS : IsSplitSimpleFamily R S)

/-- The actual extracted inverse matrix identifies the transported left-frame sum. -/
theorem extracted_leftFrame_comp_associator
    (X Y Z : Model (φ.fSymbols hS).toPreFSymbols) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    let P := (φ.fSymbols hS).toPreFSymbols
    (∑ d, ∑ t : N.Left a b c d, φ.left a b c d t ≫
      incl P S (Model.tensorObj (Model.tensorObj X Y) Z) d
        ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩)) ≫
          (functor P S).map (α_ X Y Z).hom =
      (α_ (S a) (S b) (S c)).hom ≫
        ∑ d, ∑ r : N.Right a b c d, φ.right a b c d r ≫
          incl P S (Model.tensorObj X (Model.tensorObj Y Z)) d
            ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  dsimp only
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  apply Finset.sum_congr rfl
  intro d _
  conv_lhs =>
    arg 2
    ext t
    erw [incl_comp_functor_map_associator _ S X Y Z a b c d x y z t]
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
    let P := (φ.fSymbols hS).toPreFSymbols
    (tensorator P S φ X Y ▷ (functor P S).obj Z) ≫
      tensorator P S φ (Model.tensorObj X Y) Z ≫ (functor P S).map (α_ X Y Z).hom =
    (α_ ((functor P S).obj X) ((functor P S).obj Y) ((functor P S).obj Z)).hom ≫
      ((functor P S).obj X ◁ tensorator P S φ Y Z) ≫
        tensorator P S φ X (Model.tensorObj Y Z) := by
  dsimp only
  apply tensor_triple_hom_ext _ S
  intro a b c x y z
  rw [tensorator_left_incl_assoc, associator_naturality_assoc, tensorator_right_incl]
  exact extracted_leftFrame_comp_associator S φ hS X Y Z a b c x y z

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
/-- The actual composite of the three unit identifications. -/
def unitComparisonIso : 𝟙_ C ≅ (functor P S).obj (𝟙_ (Model P)) :=
  φ.unitIso ≪≫ (simpleIso P S N.unit).symm ≪≫
    ((functor P S).mapIso (eqToIso (Model.tensorUnit_eq (P := P)))).symm
/-- The composite forward map is the existing unit comparison. -/
@[simp] theorem unitComparisonIso_hom :
    (unitComparisonIso P S φ).hom = unitComparison P S φ := by
  apply (cancel_mono
    (((functor P S).mapIso (eqToIso (Model.tensorUnit_eq (P := P)))).hom ≫
      (simpleIso P S N.unit).hom)).mp
  simpa only [unitComparisonIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
      (unitComparison_comp_unitIso P S φ).symm
/-- The actual unit comparison is invertible under the original assumptions. -/
instance unitComparison_isIso : IsIso (unitComparison P S φ) := by
  rw [← unitComparisonIso_hom]
  infer_instance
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
    unitComparison P S φ ≫ (simpleIso P S N.unit).hom = φ.unitIso.hom := by
  have h := unitComparison_comp_unitIso P S φ
  change unitComparison P S φ ≫ (functor P S).map (𝟙 (Model.simple P N.unit)) ≫
    (simpleIso P S N.unit).hom = φ.unitIso.hom at h
  calc
    unitComparison P S φ ≫ (simpleIso P S N.unit).hom =
        unitComparison P S φ ≫ 𝟙 _ ≫ (simpleIso P S N.unit).hom := by simp
    _ = unitComparison P S φ ≫ (functor P S).map (𝟙 (Model.simple P N.unit)) ≫
        (simpleIso P S N.unit).hom := by
      exact congrArg (fun k ↦ unitComparison P S φ ≫ k ≫ (simpleIso P S N.unit).hom)
        ((functor P S).map_id (Model.simple P N.unit)).symm
    _ = φ.unitIso.hom := h
/-- The actual left unit axiom on a simple model object. -/
@[reassoc (attr := simp)]
theorem simpleTensorator_left_unitality (a : ι) :
    (unitComparison P S φ ▷ (functor P S).obj (Model.simple P a)) ≫
      simpleTensorator P S φ N.unit a ≫ (functor P S).map (λ_ (Model.simple P a)).hom =
        (λ_ ((functor P S).obj (Model.simple P a))).hom := by
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [simpleTensorator_unitLeft]
  simp only [tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, unitComparison_comp_simpleIso,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
  simpa only [id_whiskerRight, Category.id_comp] using
    (leftUnitor_naturality (simpleIso P S a).hom)
/-- The actual right unit axiom on a simple model object. -/
@[reassoc (attr := simp)]
theorem simpleTensorator_right_unitality (a : ι) :
    ((functor P S).obj (Model.simple P a) ◁ unitComparison P S φ) ≫
      simpleTensorator P S φ a N.unit ≫ (functor P S).map (ρ_ (Model.simple P a)).hom =
        (ρ_ ((functor P S).obj (Model.simple P a))).hom := by
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [simpleTensorator_unitRight]
  simp only [tensorHom_def, Category.assoc]
  have hex :
      ((functor P S).obj (Model.simple P a) ◁ unitComparison P S φ) ≫
        ((simpleIso P S a).hom ▷ (functor P S).obj (Model.simple P N.unit)) =
      ((simpleIso P S a).hom ▷ 𝟙_ C) ≫ (S a ◁ unitComparison P S φ) := by
    exact whisker_exchange (simpleIso P S a).hom (unitComparison P S φ)
  rw [← Category.assoc, hex, Category.assoc, ← whiskerLeft_comp_assoc,
    unitComparison_comp_simpleIso, ← whiskerLeft_comp_assoc, Iso.hom_inv_id]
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
  calc
    f = (∑ p : Σ a, X.basis a, (functor P S).map (Model.proj X p) ≫
      (functor P S).map (Model.incl X p)) ≫ f := by rw [functor_sum_proj_comp_incl]; simp
    _ = (∑ p : Σ a, X.basis a, (functor P S).map (Model.proj X p) ≫
      (functor P S).map (Model.incl X p)) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = g := by rw [functor_sum_proj_comp_incl]; simp
variable [MonoidalPreadditive C] [MonoidalLinear R C]
/-- The left-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_left_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    (𝟙_ C ◁ (functor P S).map f) ≫
      (unitComparison P S φ ▷ (functor P S).obj Y) ≫
      tensorator P S φ (𝟙_ (Model P)) Y ≫ (functor P S).map (λ_ Y).hom =
    (unitComparison P S φ ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ (𝟙 (𝟙_ (Model P))) f
  have hu := congrArg ((functor P S).map) (Model.leftUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hm : (functor P S).map (𝟙 (𝟙_ (Model P))) =
      𝟙 ((functor P S).obj (𝟙_ (Model P))) := (functor P S).map_id _
  have hn' : ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) ≫
      tensorator P S φ (𝟙_ (Model P)) Y =
      tensorator P S φ (𝟙_ (Model P)) X ≫
        (functor P S).map (𝟙 (𝟙_ (Model P)) ⊗ₘ f) := by
    simpa only [hm, id_tensorHom] using hn
  have hex : (𝟙_ C ◁ (functor P S).map f) ≫
      (unitComparison P S φ ▷ (functor P S).obj Y) =
      (unitComparison P S φ ▷ (functor P S).obj X) ≫
        ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) :=
    whisker_exchange (unitComparison P S φ) ((functor P S).map f)
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (λ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual left unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_left_unitality (X : Model P) :
    (unitComparison P S φ ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom =
        (λ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (λ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  have hn := tensorator_left_unit_naturality P S φ (Model.incl X p)
  have ht : tensorator P S φ (𝟙_ (Model P)) (Model.simple P p.1) =
      simpleTensorator P S φ N.unit p.1 := tensorator_simple P S φ N.unit p.1
  have hs : (unitComparison P S φ ▷ (functor P S).obj (Model.simple P p.1)) ≫
      tensorator P S φ (𝟙_ (Model P)) (Model.simple P p.1) ≫
        (functor P S).map (λ_ (Model.simple P p.1)).hom =
          (λ_ ((functor P S).obj (Model.simple P p.1))).hom := by
    rw [ht]
    exact simpleTensorator_left_unitality P S φ p.1
  have hn' : (𝟙_ C ◁ (functor P S).map (Model.incl X p)) ≫
      (unitComparison P S φ ▷ (functor P S).obj X) ≫
        tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom =
      (λ_ ((functor P S).obj (Model.simple P p.1))).hom ≫
        (functor P S).map (Model.incl X p) := by
    calc
      _ = _ := hn
      _ = _ := by simpa only [Category.assoc] using
          (congrArg (fun k ↦ k ≫ (functor P S).map (Model.incl X p)) hs)
  rw [leftUnitor_inv_naturality_assoc, hn']
  simp
/-- The right-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_right_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ unitComparison P S φ) ≫
      tensorator P S φ Y (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ Y).hom =
    ((functor P S).obj X ◁ unitComparison P S φ) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ f (𝟙 (𝟙_ (Model P)))
  have hu := congrArg ((functor P S).map) (Model.rightUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hm : (functor P S).map (𝟙 (𝟙_ (Model P))) =
      𝟙 ((functor P S).obj (𝟙_ (Model P))) := (functor P S).map_id _
  have hn' : ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) ≫
      tensorator P S φ Y (𝟙_ (Model P)) =
      tensorator P S φ X (𝟙_ (Model P)) ≫
        (functor P S).map (f ⊗ₘ 𝟙 (𝟙_ (Model P))) := by
    simpa only [hm, tensorHom_id] using hn
  have hex : ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ unitComparison P S φ) =
      ((functor P S).obj X ◁ unitComparison P S φ) ≫
        ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) :=
    (whisker_exchange ((functor P S).map f) (unitComparison P S φ)).symm
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (ρ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual right unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_right_unitality (X : Model P) :
    ((functor P S).obj X ◁ unitComparison P S φ) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom =
        (ρ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (ρ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  have hn := tensorator_right_unit_naturality P S φ (Model.incl X p)
  have ht : tensorator P S φ (Model.simple P p.1) (𝟙_ (Model P)) =
      simpleTensorator P S φ p.1 N.unit := tensorator_simple P S φ p.1 N.unit
  have hs : ((functor P S).obj (Model.simple P p.1) ◁ unitComparison P S φ) ≫
      tensorator P S φ (Model.simple P p.1) (𝟙_ (Model P)) ≫
        (functor P S).map (ρ_ (Model.simple P p.1)).hom =
          (ρ_ ((functor P S).obj (Model.simple P p.1))).hom := by
    rw [ht]
    exact simpleTensorator_right_unitality P S φ p.1
  have hn' : ((functor P S).map (Model.incl X p) ▷ 𝟙_ C) ≫
      ((functor P S).obj X ◁ unitComparison P S φ) ≫
        tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom =
      (ρ_ ((functor P S).obj (Model.simple P p.1))).hom ≫
        (functor P S).map (Model.incl X p) := by
    calc
      _ = _ := hn
      _ = _ := by simpa only [Category.assoc] using
          (congrArg (fun k ↦ k ≫ (functor P S).map (Model.incl X p)) hs)
  rw [rightUnitor_inv_naturality_assoc, hn']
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
    have hm : (functor (φ.fSymbols hS).toPreFSymbols S).map (𝟙 Z) =
        𝟙 ((functor (φ.fSymbols hS).toPreFSymbols S).obj Z) :=
          (functor (φ.fSymbols hS).toPreFSymbols S).map_id Z
    simpa only [hm, tensorHom_id] using hn
  μIso_hom_natural_right {X Y} Z f := by
    simp only [tensoratorIso_hom]
    have hn := tensorator_naturality (φ.fSymbols hS).toPreFSymbols S φ (𝟙 Z) f
    have hm : (functor (φ.fSymbols hS).toPreFSymbols S).map (𝟙 Z) =
        𝟙 ((functor (φ.fSymbols hS).toPreFSymbols S).obj Z) :=
          (functor (φ.fSymbols hS).toPreFSymbols S).map_id Z
    simpa only [hm, id_tensorHom] using hn
  associativity X Y Z := by
    simp only [tensoratorIso_hom]
    exact tensorator_associativity S φ hS X Y Z
  left_unitality X := by
    simp only [unitComparisonIso_hom, tensoratorIso_hom]
    exact (tensorator_left_unitality _ S φ X).symm
  right_unitality X := by
    simp only [unitComparisonIso_hom, tensoratorIso_hom]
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
      unitComparison (φ.fSymbols hS).toPreFSymbols S φ := by
  change (unitComparisonIso _ S φ).hom = _
  exact unitComparisonIso_hom _ S φ
/-- The native monoidal tensor map is the proved general reconstruction tensorator. -/
@[simp]
theorem extractedMonoidal_μ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.μ (functor (φ.fSymbols hS).toPreFSymbols S) X Y =
      tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y := by
  change (tensoratorIso _ S φ hS X Y).hom = _
  exact tensoratorIso_hom _ S φ hS X Y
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
    (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor.Monoidal := by
  rw [equivalence_functor]
  exact extractedMonoidal S φ hS

end TauCeti.FSymbols.Reconstruction
