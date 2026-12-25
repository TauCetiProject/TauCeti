/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Epi
public import TauCeti.CategoryTheory.Monoidal.Mono
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Centralizers in braided monoidal categories

An object `X` of a braided monoidal category *centralizes* `A` if the double braiding
`(β_ X A).hom ≫ (β_ A X).hom` is the identity of `X ⊗ A`. We define the property
`TauCeti.braidedCentralizer A` of objects centralizing `A`. The relation it expresses is
symmetric. It contains the tensor unit and is closed under tensor products, retracts, duals,
finite products in the preadditive case, and subobjects and quotients when tensoring with `A`
preserves monomorphisms and epimorphisms (for instance in a rigid category).

The centralizer `P.braidedCentralizer` of a property of objects `P`, written `D'` for a
subcategory `D` in [EGNO], consists of the objects centralizing every object satisfying `P`. It
inherits all of the closure properties above, so its full subcategory is braided monoidal,
rigid when the ambient category is, and abelian when the ambient category is abelian, rigid and
monoidal preadditive (through Mathlib's instances on full subcategories).
Taking centralizers reverses inclusions and is symmetric: `P ≤ Q'` if and only if `Q ≤ P'`, so
`P ≤ P''` and `P''' = P'`, and the centralizer of a union is the intersection of the
centralizers. The centralizer of a property of a full monoidal subcategory, computed in that
subcategory, is cut out by the ambient centralizer.

## Main declarations

* `TauCeti.braidedCentralizer`: the objects centralizing a given object;
* `TauCeti.braidedCentralizer_iff_of_exactPairing`: an object centralizes `A` exactly when its
  dual does;
* `TauCeti.braidedCentralizer_of_sum_comp_eq_id`: centralizing passes to an object whose identity
  factors as a finite sum through centralizing objects;
* `CategoryTheory.ObjectProperty.braidedCentralizer`: the centralizer `P'` of a property `P`;
* `CategoryTheory.ObjectProperty.gc_braidedCentralizer`: taking centralizers is a Galois
  connection between `ObjectProperty C` and its opposite order;
* `CategoryTheory.ObjectProperty.le_braidedCentralizer_iff`,
  `CategoryTheory.ObjectProperty.le_braidedCentralizer_braidedCentralizer`,
  `CategoryTheory.ObjectProperty.braidedCentralizer_braidedCentralizer_braidedCentralizer`:
  symmetry of centralizing, `P ≤ P''` and `P''' = P'`;
* `CategoryTheory.ObjectProperty.braidedCentralizer_inverseImage_ι`: centralizers in a full
  monoidal subcategory.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20,
  Definition 8.20.1
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The objects whose double braiding with `A` is trivial. -/
def braidedCentralizer (A : C) : ObjectProperty C :=
  fun X ↦ (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A)

/-- An object centralizes `A` if and only if its double braiding with `A` is the identity. -/
theorem braidedCentralizer_iff {A X : C} :
    braidedCentralizer A X ↔ (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := Iff.rfl

/-- Centralizing is a symmetric relation. -/
theorem braidedCentralizer_comm {A X : C} : braidedCentralizer A X ↔ braidedCentralizer X A := by
  rw [braidedCentralizer_iff, braidedCentralizer_iff, Iso.hom_comp_eq_id, Iso.comp_hom_eq_id]

instance (A : C) : (braidedCentralizer A).IsMonoidal where
  prop_unit := by simp [braidedCentralizer_iff, braiding_tensorUnit_left, braiding_tensorUnit_right]
  prop_tensor X Y hX hY := by
    rw [braidedCentralizer_iff] at hX hY ⊢
    simp [braiding_tensor_left_hom, braiding_tensor_right_hom, ← comp_whiskerRight_assoc, hX,
      ← whiskerLeft_comp_assoc, hY]

/-- A retract of an object centralizing `A` centralizes `A`. In particular the centralizer is
closed under isomorphisms. -/
instance (A : C) : (braidedCentralizer A).IsStableUnderRetracts where
  of_retract {X Y} r h := by
    rw [braidedCentralizer_iff] at h ⊢
    rw [← whiskerRight_comp_braiding_comp_braiding_comp_whiskerRight A r.retract, h,
      Category.id_comp, ← comp_whiskerRight, r.retract, id_whiskerRight]

/-- If `X` centralizes `A`, then so does any right dual `X'` of `X`. -/
theorem braidedCentralizer_of_exactPairing {A X X' : C} [ExactPairing X X']
    (h : braidedCentralizer A X) : braidedCentralizer A X' := by
  rw [braidedCentralizer_iff, Iso.comp_hom_eq_id] at h ⊢
  -- The braidings `(β_ X' A).hom` and `(β_ A X').inv` both describe the braiding of `A` with `X'`
  -- through the evaluation `X' ⊗ X ⟶ 𝟙_ C`, by the hexagon identities, and these descriptions
  -- agree once `(β_ X A).hom = (β_ A X).inv`. So compare both after transposing `X'` to the
  -- evaluation against `X` and precomposing with the invertible `X' ◁ (β_ X A).hom`.
  apply (tensorRightHomEquiv (X' ⊗ A) X X' A).symm.injective
  rw [← cancel_epi ((α_ X' X A).hom ≫ X' ◁ (β_ X A).hom ≫ (α_ X' A X).inv),
    tensorRightHomEquiv_symm_apply, tensorRightHomEquiv_symm_apply]
  simp only [Category.assoc]
  conv_rhs => rw [h]
  -- by the hexagon identities, both sides braid `X' ⊗ X` past `A` and then evaluate
  rw [← braiding_tensor_left_hom_assoc, ← braiding_tensor_right_inv_assoc]
  -- by naturality, both sides evaluate and then braid `𝟙_ C` past `A`
  rw [← braiding_naturality_left_assoc, ← braiding_inv_naturality_left_assoc]
  simp [braiding_tensorUnit_left, braiding_inv_tensorUnit_right]

/-- The two members of an exact pairing centralize the same objects. -/
theorem braidedCentralizer_iff_of_exactPairing {A X X' : C} [ExactPairing X X'] :
    braidedCentralizer A X ↔ braidedCentralizer A X' :=
  ⟨braidedCentralizer_of_exactPairing,
    @braidedCentralizer_of_exactPairing C _ _ _ A X' X (exactPairing_swap X X')⟩

/-- A subobject of an object centralizing `A` centralizes `A`, provided tensoring with `A`
preserves monomorphisms, as it does when `A` has a left dual. -/
instance (A : C) [(tensorRight A).PreservesMonomorphisms] :
    (braidedCentralizer A).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    rw [braidedCentralizer_iff] at h ⊢
    rw [← cancel_mono (f ▷ A), Category.assoc, ← braiding_comp_braiding_naturality_left, h,
      Category.comp_id, Category.id_comp]

/-- A quotient of an object centralizing `A` centralizes `A`, provided tensoring with `A`
preserves epimorphisms, as it does when `A` has a right dual. -/
instance (A : C) [(tensorRight A).PreservesEpimorphisms] :
    (braidedCentralizer A).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    rw [braidedCentralizer_iff] at h ⊢
    rw [← cancel_epi (f ▷ A), braiding_comp_braiding_naturality_left, reassoc_of% h,
      Category.comp_id]

/-- A faithful braided functor preserves and reflects centralizing: `F.obj X` centralizes
`F.obj A` if and only if `X` centralizes `A`. -/
@[simp]
theorem _root_.CategoryTheory.Functor.braidedCentralizer_obj_iff {D : Type*} [Category* D]
    [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Faithful] {A X : C} :
    braidedCentralizer (F.obj A) (F.obj X) ↔ braidedCentralizer A X := by
  rw [braidedCentralizer_iff, braidedCentralizer_iff, ← F.map_injective.eq_iff, F.map_comp,
    F.map_id, F.map_braiding, F.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [reassoc_of% h, Functor.Monoidal.δ_μ]
  · simpa using congr(Functor.LaxMonoidal.μ F X A ≫ $h ≫ Functor.OplaxMonoidal.δ F X A)

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- If the identity of `X` is a finite sum `∑ j, p j ≫ i j` of morphisms factoring through
objects `Y j` centralizing `A`, then `X` centralizes `A`. -/
theorem braidedCentralizer_of_sum_comp_eq_id {A X : C} {ι : Type*} [Fintype ι] {Y : ι → C}
    (p : ∀ j, X ⟶ Y j) (i : ∀ j, Y j ⟶ X) (hpi : ∑ j, p j ≫ i j = 𝟙 X)
    (h : ∀ j, braidedCentralizer A (Y j)) : braidedCentralizer A X := by
  rw [braidedCentralizer_iff]
  calc (β_ X A).hom ≫ (β_ A X).hom
        = (∑ j, p j ≫ i j) ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom := by
        rw [hpi, id_whiskerRight, Category.id_comp]
    _ = (∑ j, p j ≫ i j) ▷ A := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [comp_whiskerRight, Category.assoc, braiding_comp_braiding_naturality_left,
          reassoc_of% (braidedCentralizer_iff.1 (h j))]
    _ = 𝟙 (X ⊗ A) := by rw [hpi, id_whiskerRight]

/-- In a preadditive category, a finite product of objects centralizing `A` centralizes `A`. -/
instance (A : C) : (braidedCentralizer A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    have := Fintype.ofFinite J
    -- a finite limit cone in a preadditive category is a biproduct bicone
    let hc := (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor _).symm p.isLimit
    exact braidedCentralizer_of_sum_comp_eq_id _ _
      (IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit hc))
      fun j ↦ p.prop_diag_obj ⟨j⟩⟩

end Preadditive

end TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The centralizer `P'` of a property of objects `P`: the objects centralizing every object
satisfying `P`. -/
def braidedCentralizer (P : ObjectProperty C) : ObjectProperty C :=
  ⨅ A : P.FullSubcategory, TauCeti.braidedCentralizer A.obj

variable {P Q : ObjectProperty C}

/-- An object lies in the centralizer of `P` if and only if its double braiding with every object
satisfying `P` is the identity. -/
theorem braidedCentralizer_iff {X : C} :
    P.braidedCentralizer X ↔ ∀ A, P A → (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := by
  simp only [braidedCentralizer, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h A hA ↦ h ⟨A, hA⟩, fun h A ↦ h A.obj A.property⟩

/-- The centralizer of `P` is contained in the centralizer of each object satisfying `P`. -/
theorem braidedCentralizer_le {A : C} (hA : P A) :
    P.braidedCentralizer ≤ TauCeti.braidedCentralizer A :=
  fun _ hX ↦ braidedCentralizer_iff.1 hX A hA

/-- The centralizer of a single object is the centralizer of the property satisfied exactly by
that object. -/
@[simp]
theorem braidedCentralizer_singleton (A : C) :
    (singleton A).braidedCentralizer = TauCeti.braidedCentralizer A := by
  ext X
  simp [braidedCentralizer_iff, TauCeti.braidedCentralizer_iff]

instance : P.braidedCentralizer.IsMonoidal where
  prop_unit := braidedCentralizer_iff.2 fun A _ ↦ TauCeti.braidedCentralizer_iff.1 <|
    (TauCeti.braidedCentralizer A).prop_unit
  prop_tensor _ _ hX hY := braidedCentralizer_iff.2 fun A hA ↦ TauCeti.braidedCentralizer_iff.1 <|
    (TauCeti.braidedCentralizer A).prop_tensor (braidedCentralizer_le hA _ hX)
      (braidedCentralizer_le hA _ hY)

instance : P.braidedCentralizer.IsStableUnderRetracts := by
  unfold braidedCentralizer; infer_instance

instance [∀ A : C, (tensorRight A).PreservesMonomorphisms] :
    P.braidedCentralizer.IsClosedUnderSubobjects where
  prop_of_mono f _ hY := braidedCentralizer_iff.2 fun A hA ↦
    (TauCeti.braidedCentralizer A).prop_of_mono f (braidedCentralizer_le hA _ hY)

instance [∀ A : C, (tensorRight A).PreservesEpimorphisms] :
    P.braidedCentralizer.IsClosedUnderQuotients where
  prop_of_epi f _ hX := braidedCentralizer_iff.2 fun A hA ↦
    (TauCeti.braidedCentralizer A).prop_of_epi f (braidedCentralizer_le hA _ hX)

instance [Preadditive C] [MonoidalPreadditive C] :
    P.braidedCentralizer.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by unfold braidedCentralizer; infer_instance

/-- **Symmetry of centralizing**: `P ≤ Q'` if and only if `Q ≤ P'`. -/
theorem le_braidedCentralizer_iff : P ≤ Q.braidedCentralizer ↔ Q ≤ P.braidedCentralizer :=
  ⟨fun h _ hX ↦ braidedCentralizer_iff.2 fun A hA ↦ TauCeti.braidedCentralizer_iff.1 <|
      TauCeti.braidedCentralizer_comm.1 (braidedCentralizer_le hX _ (h A hA)),
    fun h _ hX ↦ braidedCentralizer_iff.2 fun A hA ↦ TauCeti.braidedCentralizer_iff.1 <|
      TauCeti.braidedCentralizer_comm.1 (braidedCentralizer_le hX _ (h A hA))⟩

/-- Taking centralizers forms a Galois connection between `ObjectProperty C` and its opposite
order. -/
theorem gc_braidedCentralizer :
    GaloisConnection (OrderDual.toDual (α := ObjectProperty C) ∘ braidedCentralizer)
      (braidedCentralizer ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_braidedCentralizer_iff

/-- Centralizers reverse inclusions. -/
theorem braidedCentralizer_antitone : Antitone (braidedCentralizer (C := C)) :=
  gc_braidedCentralizer.monotone_l

/-- Every property lies in its double centralizer, `P ≤ P''`. -/
theorem le_braidedCentralizer_braidedCentralizer :
    P ≤ P.braidedCentralizer.braidedCentralizer :=
  gc_braidedCentralizer.le_u_l P

/-- The triple centralizer is the centralizer, `P''' = P'`. -/
@[simp]
theorem braidedCentralizer_braidedCentralizer_braidedCentralizer :
    P.braidedCentralizer.braidedCentralizer.braidedCentralizer = P.braidedCentralizer :=
  gc_braidedCentralizer.l_u_l_eq_l P

/-- The centralizer of a union is the intersection of the centralizers. -/
@[simp]
theorem braidedCentralizer_sup :
    (P ⊔ Q).braidedCentralizer = P.braidedCentralizer ⊓ Q.braidedCentralizer :=
  gc_braidedCentralizer.l_sup

/-- The centralizer of an indexed union is the intersection of the centralizers. -/
@[simp]
theorem braidedCentralizer_iSup {ι : Sort*} (P : ι → ObjectProperty C) :
    (⨆ i, P i).braidedCentralizer = ⨅ i, (P i).braidedCentralizer :=
  gc_braidedCentralizer.l_iSup

/-- Everything centralizes the empty property. -/
@[simp]
theorem braidedCentralizer_bot : (⊥ : ObjectProperty C).braidedCentralizer = ⊤ := by
  ext X
  simp [braidedCentralizer_iff]

/-- The centralizer only depends on `P` up to isomorphism of objects. -/
@[simp]
theorem braidedCentralizer_isoClosure : P.isoClosure.braidedCentralizer = P.braidedCentralizer :=
  le_antisymm (braidedCentralizer_antitone P.le_isoClosure) <| le_braidedCentralizer_iff.1 <|
    (isoClosure_le_iff _ _).2 (le_braidedCentralizer_iff.1 le_rfl)

/-- The centralizer of `P` contains the dual partner of each of its objects. -/
theorem braidedCentralizer.of_exactPairing {X X' : C} [ExactPairing X X']
    (hX : P.braidedCentralizer X) : P.braidedCentralizer X' :=
  braidedCentralizer_iff.2 fun _ hA ↦ TauCeti.braidedCentralizer_iff.1 <|
    TauCeti.braidedCentralizer_of_exactPairing (braidedCentralizer_le hA _ hX)

/-- The two members of an exact pairing lie in the same centralizers. -/
theorem braidedCentralizer_iff_of_exactPairing {X X' : C} [ExactPairing X X'] :
    P.braidedCentralizer X ↔ P.braidedCentralizer X' :=
  ⟨fun hX ↦ hX.of_exactPairing, fun hX' ↦ braidedCentralizer_iff.2 fun _ hA ↦
    TauCeti.braidedCentralizer_iff.1 <| TauCeti.braidedCentralizer_iff_of_exactPairing.2 <|
      braidedCentralizer_le hA _ hX'⟩

/-- The full subcategory of the centralizer of `P` in a rigid category is rigid, with the ambient
duals. -/
noncomputable instance [RigidCategory C] : RigidCategory P.braidedCentralizer.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, X.property.of_exactPairing⟩
      exact := exactPairingFullSubcategory _ _ }
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, (braidedCentralizer_iff_of_exactPairing (X' := X.obj)).2 X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- The right dual of an object of the centralizer of `P` is its ambient right dual. -/
@[simp]
theorem braidedCentralizer_rightDual_obj [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (Xᘁ).obj = X.objᘁ :=
  (rfl)

/-- The left dual of an object of the centralizer of `P` is its ambient left dual. -/
@[simp]
theorem braidedCentralizer_leftDual_obj [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (ᘁX).obj = ᘁX.obj :=
  (rfl)

/-- The evaluation of an object of the centralizer of `P` against its right dual is the ambient
evaluation. -/
theorem braidedCentralizer_rightDual_evaluation_hom [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_evaluation_hom X ⟨X.objᘁ, X.property.of_exactPairing⟩

/-- The coevaluation of an object of the centralizer of `P` with its right dual is the ambient
coevaluation. -/
theorem braidedCentralizer_rightDual_coevaluation_hom [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (η_ X Xᘁ).hom = η_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_coevaluation_hom X ⟨X.objᘁ, X.property.of_exactPairing⟩

/-- The evaluation of the left dual of an object of the centralizer of `P` against that object is
the ambient evaluation. -/
theorem braidedCentralizer_leftDual_evaluation_hom [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (ε_ (ᘁX) X).hom = ε_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_evaluation_hom ⟨ᘁX.obj, (ᘁX).property⟩ X

/-- The coevaluation of the left dual of an object of the centralizer of `P` with that object is
the ambient coevaluation. -/
theorem braidedCentralizer_leftDual_coevaluation_hom [RigidCategory C]
    (X : P.braidedCentralizer.FullSubcategory) : (η_ (ᘁX) X).hom = η_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_coevaluation_hom ⟨ᘁX.obj, (ᘁX).property⟩ X

/-- The centralizer of a property of objects of a full monoidal subcategory `Q`, computed in that
subcategory with its inherited braiding, consists of the objects of `Q` centralizing every
object of `Q` with that property. -/
theorem braidedCentralizer_inverseImage_ι [Q.IsMonoidal] (P : ObjectProperty C) :
    (P.inverseImage Q.ι).braidedCentralizer =
      (P ⊓ Q).braidedCentralizer.inverseImage Q.ι := by
  ext X
  simp only [braidedCentralizer_iff, prop_inverseImage_iff, prop_inf_iff,
    ← TauCeti.braidedCentralizer_iff]
  exact ⟨fun h A ⟨hA, hQ⟩ ↦ Q.ι.braidedCentralizer_obj_iff.2 (h ⟨A, hQ⟩ hA),
    fun h A hA ↦ Q.ι.braidedCentralizer_obj_iff.1 (h A.obj ⟨hA, A.property⟩)⟩

end CategoryTheory.ObjectProperty
