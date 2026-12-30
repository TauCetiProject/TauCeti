/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.CategoryTheory.ObjectProperty.LimitsOfShape
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Localization.OfQuotient

/-!
# The homotopy category of bounded cochain complexes

This file constructs the full pretriangulated subcategory of the homotopy category whose objects
are represented by cochain complexes vanishing outside a finite interval. It also constructs the
quotient functor from bounded cochain complexes and proves that this functor is full and
essentially surjective.

The boundedness predicate records both bounds at once. This matters for closure under cones: the
mapping cone of a morphism between bounded complexes is bounded
(`CochainComplex.bounded_mappingCone`), which needs only `[HasHomotopyCofiber f]`. Explicit bounds
on the cone are given by `CochainComplex.isStrictlyLE_mappingCone` (also only
`[HasHomotopyCofiber f]`) and, under `[HasBinaryBiproducts C]`, Mathlib's
`CochainComplex.isStrictlyGE_mappingCone`. Consequently the full subcategory is stable under
shifts and, up to isomorphism, under distinguished triangles (the representative of an object is
remembered strictly, so the property itself is not closed under isomorphism). Complexes
concentrated in one degree, or in two adjacent degrees, are bounded
(`CochainComplex.bounded_single`, `CochainComplex.bounded_double`).

Boundedness is stable under retracts and binary products and, in an abelian category, under
extensions. In particular, finite support passes to a retract componentwise.
A complex with nonzero terms in all degrees at or below some fixed degree is unbounded
(`CochainComplex.not_bounded_of_forall_le_not_isZero`).

The construction follows the organization of Mathlib's bounded-below category
`HomotopyCategory.Plus`, replacing its one-sided support condition by two-sided boundedness.

## Main definitions

* `CochainComplex.bounded`: the property of being strictly bounded above and below.
* `CochainComplex.Bounded`: the full subcategory of bounded cochain complexes.
* `TauCeti.HomotopyCategory.bounded`: the corresponding property in the homotopy category.
* `TauCeti.HomotopyCategory.Bounded`: the homotopy category of bounded cochain complexes.
* `TauCeti.HomotopyCategory.Bounded.quotient`: the quotient functor from bounded complexes. It is
  a localization functor with respect to the homotopy equivalences, so functors and their shift
  compatibilities descend along it.
* `TauCeti.HomotopyCategory.Bounded.toPlus`: the inclusion `Kᵇ(C) ⥤ K⁺(C)`.
* `TauCeti.HomotopyCategory.Bounded.mk`: the class in `Kᵇ(C)` of a bounded cochain complex.
* `TauCeti.HomotopyCategory.Bounded.rep`: the underlying cochain complex of an object of the
  bounded homotopy category, strictly bounded below and above
  (`TauCeti.HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE`).
* `TauCeti.HomotopyCategory.Bounded.quotientCompιIso`: the bounded quotient followed by the
  inclusion agrees with the ordinary homotopy quotient.
* `TauCeti.HomotopyCategory.Bounded.singleFunctors`: the single functors
  `C ⥤ HomotopyCategory.Bounded C` with their shift compatibilities, with `singleFunctor` the
  functor in degree `n` and `singleFunctorCompιIso` its comparison with
  `HomotopyCategory.singleFunctor`.

The homotopy category of bounded complexes over an essentially small category is essentially
small, which needs only `[Preadditive C]` (through `HomotopyCategory.essentiallySmall` and
`CategoryTheory.ObjectProperty.essentiallySmall_of_ambient`). With `[HasZeroObject C]` and
`[HasBinaryBiproducts C]` it is also a triangulated subcategory of the homotopy category, so it
has a triangulated Grothendieck group.

## References

* Mathlib's `Mathlib/Algebra/Homology/HomotopyCategory/Plus.lean`, whose construction of the
  bounded-below homotopy category supplies the formal pattern used here.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Exercise 9.15.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
  HomologicalComplex

universe v u

variable (C : Type u) [Category.{v} C]

namespace CochainComplex

/-- A cochain complex is bounded when it is strictly bounded both below and above: the meet of
Mathlib's `CochainComplex.plus` and `CochainComplex.minus`. -/
def bounded [HasZeroMorphisms C] : ObjectProperty (CochainComplex C ℤ) :=
  CochainComplex.plus C ⊓ CochainComplex.minus C

/-- A cochain complex is bounded iff it is strictly bounded below by some `a` and strictly bounded
above by some `b`. -/
lemma bounded_iff [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    CochainComplex.bounded C K ↔ ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b :=
  exists_and_exists_comm

/-- A cochain complex is bounded exactly when it vanishes outside a finite set of degrees. -/
lemma bounded_iff_exists_finset_isZero_X [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    CochainComplex.bounded C K ↔ ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.X n) := by
  rw [CochainComplex.bounded_iff]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨Finset.Icc a b, fun n hn ↦ K.isZero_X_of_notMem_Icc a b hn⟩
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := s.bddBelow
    obtain ⟨b, hb⟩ := s.bddAbove
    exact ⟨a, b, (K.isStrictlyGE_iff a).2 fun i hi ↦ hs i fun h ↦ absurd (ha h) (not_le.2 hi),
      (K.isStrictlyLE_iff b).2 fun i hi ↦ hs i fun h ↦ absurd (hb h) (not_le.2 hi)⟩

variable {C} in
/-- A bounded complex has only finitely many nonzero homology objects. -/
lemma exists_finset_isZero_homology_of_bounded [HasZeroMorphisms C] {K : CochainComplex C ℤ}
    [∀ n, K.HasHomology n] (hK : CochainComplex.bounded C K) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n) := by
  obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X C K).mp hK
  exact ⟨s, fun n hn ↦ (K.sc n).isZero_homology_of_isZero_X₂ (hs n hn)⟩

variable {C} in
/-- A complex with nonzero terms in every degree at or below a given degree is unbounded. -/
lemma not_bounded_of_forall_le_not_isZero [HasZeroMorphisms C] {K : CochainComplex C ℤ}
    {n : ℤ} (hK : ∀ i ≤ n, ¬ IsZero (K.X i)) : ¬ bounded C K := by
  intro h
  obtain ⟨a, _, _, _⟩ := (bounded_iff C K).mp h
  let i := min (a - 1) n
  exact hK i (min_le_right _ _)
    (K.isZero_of_isStrictlyGE a i ((min_le_left _ _).trans_lt (by omega)))

variable {C} in
/-- A complex concentrated in one degree is bounded. -/
lemma bounded_single [HasZeroMorphisms C] [HasZeroObject C] (n : ℤ) (A : C) :
    bounded C ((HomologicalComplex.single C (.up ℤ) n).obj A) :=
  (CochainComplex.bounded_iff C _).2 ⟨n, n, inferInstance, inferInstance⟩

variable {C} in
/-- A complex concentrated in two adjacent degrees is bounded. -/
lemma bounded_double [HasZeroMorphisms C] [HasZeroObject C] {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i j : ℤ}
    (h : (ComplexShape.up ℤ).Rel i j) : bounded C (HomologicalComplex.double f h) := by
  have hij : i + 1 = j := by rwa [ComplexShape.up_Rel] at h
  exact (CochainComplex.bounded_iff C _).2 ⟨i, j,
    (isStrictlyGE_iff _ _).2 fun _ hk ↦ HomologicalComplex.isZero_double_X _ _ _ (by lia) (by lia),
    (isStrictlyLE_iff _ _).2 fun _ hk ↦ HomologicalComplex.isZero_double_X _ _ _ (by lia) (by lia)⟩

instance [HasZeroMorphisms C] : (CochainComplex.bounded C).IsClosedUnderIsomorphisms :=
  inferInstanceAs (CochainComplex.plus C ⊓ CochainComplex.minus C).IsClosedUnderIsomorphisms

instance [HasZeroMorphisms C] : (CochainComplex.bounded C).IsStableUnderRetracts where
  of_retract {E F} r hF := by
    obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X C F).mp hF
    exact (bounded_iff_exists_finset_isZero_X C E).mpr ⟨s, fun i hi ↦
      ObjectProperty.prop_of_retract IsZero (r.map (eval C (.up ℤ) i)) (hs i hi)⟩

instance [HasZeroMorphisms C] [HasZeroObject C] : (CochainComplex.bounded C).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _,
    (bounded_iff C _).2 ⟨0, 0, inferInstance, inferInstance⟩⟩

/-- Bounded complexes are closed under binary products. -/
instance [HasZeroMorphisms C] [HasBinaryProducts C] :
    (CochainComplex.bounded C).IsClosedUnderBinaryProducts :=
  inferInstanceAs (CochainComplex.plus C ⊓ CochainComplex.minus C).IsClosedUnderBinaryProducts

/-- Bounded complexes in an abelian category are closed under extensions. -/
instance {A : Type u} [Category.{v} A] [Abelian A] : (bounded A).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨s₁, hs₁⟩ := (bounded_iff_exists_finset_isZero_X A _).mp h₁
    obtain ⟨s₃, hs₃⟩ := (bounded_iff_exists_finset_isZero_X A _).mp h₃
    refine (bounded_iff_exists_finset_isZero_X A _).mpr ⟨s₁ ∪ s₃, fun n hn ↦ ?_⟩
    rw [Finset.notMem_union] at hn
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).exact
      |>.isZero_of_both_isZero (hs₁ n hn.1) (hs₃ n hn.2)

instance [Preadditive C] : (CochainComplex.bounded C).IsStableUnderShift ℤ :=
  inferInstanceAs ((CochainComplex.plus C ⊓ CochainComplex.minus C).IsStableUnderShift ℤ)

/-- The full subcategory of bounded cochain complexes. -/
abbrev Bounded [HasZeroMorphisms C] :=
  (CochainComplex.bounded C).FullSubcategory

section

variable {C} [Preadditive C]

/-- The cylinder of a bounded cochain complex is bounded. -/
lemma bounded_cylinder {K : CochainComplex C ℤ} [∀ i, HasBinaryBiproduct (K.X i) (K.X i)]
    [K.HasCylinder] (hK : CochainComplex.bounded C K) :
    CochainComplex.bounded C K.cylinder := by
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff C K).1 hK
  refine (CochainComplex.bounded_iff C _).2 ⟨a - 1, b, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    refine homotopyCofiber.isZero_X (biprod.lift (𝟙 K) (-𝟙 K)) _ ?_ (fun j hj ↦ ?_)
    · refine IsZero.of_iso ?_ ((HomologicalComplex.eval C (.up ℤ) i).mapBiprod _ _)
      simpa using K.isZero_of_isStrictlyGE a i
    · simp only [ComplexShape.up_Rel] at hj
      exact K.isZero_of_isStrictlyGE a _ (by lia)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    refine homotopyCofiber.isZero_X (biprod.lift (𝟙 K) (-𝟙 K)) _ ?_ (fun j hj ↦ ?_)
    · refine IsZero.of_iso ?_ ((HomologicalComplex.eval C (.up ℤ) i).mapBiprod _ _)
      simpa using K.isZero_of_isStrictlyLE b i
    · simp only [ComplexShape.up_Rel] at hj
      exact K.isZero_of_isStrictlyLE b _ (by lia)

/-- The mapping cone of a morphism `K ⟶ L` is strictly bounded above by `n` when `K` is strictly
bounded above by `n + 1` and `L` by `n`. This is the upper-bound counterpart of Mathlib's
`CochainComplex.isStrictlyGE_mappingCone`. -/
lemma isStrictlyLE_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f]
    (n₁ n₂ n : ℤ) [K.IsStrictlyLE n₁] [L.IsStrictlyLE n₂] (hn₁ : n₁ ≤ n + 1 := by lia)
    (hn₂ : n₂ ≤ n := by lia) :
    (CochainComplex.mappingCone f).IsStrictlyLE n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE n₁ (i + 1) (by lia), L.isZero_of_isStrictlyLE n₂ i (by lia)⟩

/-- The mapping cone of a morphism between bounded cochain complexes is bounded. This needs only
`[HasHomotopyCofiber f]`. For explicit bounds see `isStrictlyLE_mappingCone` and, under
`[HasBinaryBiproducts C]`, Mathlib's `CochainComplex.isStrictlyGE_mappingCone`. -/
lemma bounded_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f]
    (hK : CochainComplex.bounded C K) (hL : CochainComplex.bounded C L) :
    CochainComplex.bounded C (CochainComplex.mappingCone f) := by
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (CochainComplex.bounded_iff C K).1 hK
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := (CochainComplex.bounded_iff C L).1 hL
  refine (CochainComplex.bounded_iff C _).2 ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, ?_,
    isStrictlyLE_mappingCone f b₁ b₂ _⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyGE a₁ (i + 1) (by lia), L.isZero_of_isStrictlyGE a₂ i (by lia)⟩

instance [HasBinaryBiproducts C] : (CochainComplex.bounded C).IsStableUnderMappingCone where
  prop_mappingCone f := bounded_mappingCone f

end

namespace Bounded

variable [HasZeroMorphisms C]

/-- The inclusion of bounded cochain complexes into all cochain complexes. -/
abbrev ι : CochainComplex.Bounded C ⥤ CochainComplex C ℤ :=
  (CochainComplex.bounded C).ι

/-- The inclusion of bounded cochain complexes is fully faithful. -/
abbrev fullyFaithfulι : (ι C).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

end Bounded

end CochainComplex

namespace TauCeti

namespace HomotopyCategory

variable [Preadditive C]

/-- The property of objects of the homotopy category which are represented by bounded cochain
complexes. As for Mathlib's `HomotopyCategory.plus`, the representative is remembered strictly;
the induced full subcategory is nevertheless closed under the pretriangulated operations. -/
def bounded : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (CochainComplex.bounded C).strictMap (HomotopyCategory.quotient C (.up ℤ))

variable {C}

/-- The ordinary homotopy quotient of a cochain complex is bounded exactly when the complex
itself is bounded. -/
@[simp]
lemma bounded_quotient_obj_iff (K : CochainComplex C ℤ) :
    HomotopyCategory.bounded C ((HomotopyCategory.quotient C (.up ℤ)).obj K) ↔
      CochainComplex.bounded C K := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  simp only [HomotopyCategory.bounded, ObjectProperty.strictMap_iff]
  rintro ⟨L, hL, h⟩
  obtain rfl : L = K := congr_arg Quotient.as h
  exact hL

variable (C)

instance [HasZeroObject C] : (HomotopyCategory.bounded C).ContainsZero where
  exists_zero :=
    ⟨(HomotopyCategory.quotient C (.up ℤ)).obj 0,
      Functor.map_isZero _ (isZero_zero _), by
        rw [HomotopyCategory.bounded_quotient_obj_iff]
        exact (CochainComplex.bounded C).prop_of_isZero (isZero_zero _)⟩

instance : (HomotopyCategory.bounded C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    ⟨by
      rintro K hK
      obtain ⟨K : CochainComplex C ℤ, rfl⟩ := K.quotient_obj_surjective
      rw [HomotopyCategory.bounded_quotient_obj_iff] at hK
      rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj,
        HomotopyCategory.bounded_quotient_obj_iff]
      exact (CochainComplex.bounded C).le_shift n K hK⟩

instance [HasZeroObject C] [HasBinaryBiproducts C] :
    (HomotopyCategory.bounded C).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    have h₁' : CochainComplex.bounded C T.obj₁.as := by
      rwa [← HomotopyCategory.bounded_quotient_obj_iff]
    have h₂' : CochainComplex.bounded C T.obj₂.as := by
      rwa [← HomotopyCategory.bounded_quotient_obj_iff]
    have quotient_obj_of_as (K : HomotopyCategory C (.up ℤ)) :
        (HomotopyCategory.quotient C (.up ℤ)).obj K.as = K := rfl
    let e₁ : (HomotopyCategory.quotient C (.up ℤ)).obj T.obj₁.as ≅ T.obj₁ :=
      eqToIso (quotient_obj_of_as T.obj₁)
    let e₂ : (HomotopyCategory.quotient C (.up ℤ)).obj T.obj₂.as ≅ T.obj₂ :=
      eqToIso (quotient_obj_of_as T.obj₂)
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient C (.up ℤ)).map_surjective
        (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
    refine ⟨(HomotopyCategory.quotient C (.up ℤ)).obj (CochainComplex.mappingCone f), ?_,
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        e₁.symm e₂.symm ?_)⟩⟩
    · rw [HomotopyCategory.bounded_quotient_obj_iff]
      exact CochainComplex.bounded_mappingCone f h₁' h₂'
    -- Unfold the compatibility condition from `isoTriangleOfIso₁₂`; the explicit transports
    -- `e₁` and `e₂` avoid the nonstandard definitional-equality options used by Mathlib's proof.
    · change T.mor₁ ≫ e₂.inv =
        e₁.inv ≫ (HomotopyCategory.quotient C (.up ℤ)).map f
      rw [hf]
      simp

instance [HasZeroObject C] [HasBinaryBiproducts C] :
    (HomotopyCategory.bounded C).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- Every object of the homotopy category represented by a bounded complex is represented by a
bounded below complex. -/
lemma bounded_le_plus : HomotopyCategory.bounded C ≤ _root_.HomotopyCategory.plus C :=
  ObjectProperty.strictMap_monotone inf_le_left _

/-- The homotopy category of bounded cochain complexes. -/
abbrev Bounded := (HomotopyCategory.bounded C).FullSubcategory

namespace Bounded

/-- The inclusion of the bounded homotopy category into the homotopy category of all cochain
complexes. -/
abbrev ι : HomotopyCategory.Bounded C ⥤ HomotopyCategory C (.up ℤ) :=
  (HomotopyCategory.bounded C).ι

/-- The inclusion of the bounded homotopy category is fully faithful. -/
abbrev fullyFaithfulι : (ι C).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

/-- The inclusion `Kᵇ(C) ⥤ K⁺(C)` of bounded complexes into bounded below complexes. -/
abbrev toPlus : HomotopyCategory.Bounded C ⥤ _root_.HomotopyCategory.Plus C :=
  ObjectProperty.ιOfLE (bounded_le_plus C)

variable {C} in
/-- The bounded cochain complex underlying an object of the bounded homotopy category. -/
def rep (K : HomotopyCategory.Bounded C) : CochainComplex C ℤ :=
  K.obj.as

variable {C} in
/-- An object of the bounded homotopy category is the homotopy class of its underlying complex. -/
@[simp]
lemma quotient_obj_rep (K : HomotopyCategory.Bounded C) :
    (HomotopyCategory.quotient C (.up ℤ)).obj (rep K) = K.obj :=
  (rfl)

variable {C} in
/-- The underlying complex of an object of the bounded homotopy category is bounded. -/
lemma bounded_rep (K : HomotopyCategory.Bounded C) : CochainComplex.bounded C (rep K) := by
  rw [← HomotopyCategory.bounded_quotient_obj_iff, quotient_obj_rep]
  exact K.property

variable {C} in
/-- The class in `Kᵇ(C)` of a bounded cochain complex. -/
abbrev mk (K : CochainComplex C ℤ) (hK : CochainComplex.bounded C K) :
    HomotopyCategory.Bounded C :=
  ⟨_, (HomotopyCategory.bounded_quotient_obj_iff K).2 hK⟩

variable {C} in
/-- The underlying complex of an object of the bounded homotopy category is strictly bounded
below and above. -/
lemma exists_isStrictlyGE_isStrictlyLE (K : HomotopyCategory.Bounded C) :
    ∃ a b : ℤ, CochainComplex.IsStrictlyGE K.obj.as a ∧ CochainComplex.IsStrictlyLE K.obj.as b :=
  (CochainComplex.bounded_iff C _).1 (bounded_rep K)

variable {C} in
/-- The underlying complexes of two objects of the bounded homotopy category are strictly bounded
above by a common integer. -/
lemma exists_isStrictlyLE_isStrictlyLE (K L : HomotopyCategory.Bounded C) :
    ∃ n : ℤ, CochainComplex.IsStrictlyLE K.obj.as n ∧ CochainComplex.IsStrictlyLE L.obj.as n := by
  obtain ⟨_, b, _, _⟩ := exists_isStrictlyGE_isStrictlyLE K
  obtain ⟨_, b', _, _⟩ := exists_isStrictlyGE_isStrictlyLE L
  exact ⟨max b b', CochainComplex.isStrictlyLE_of_le K.obj.as b _ (le_max_left _ _),
    CochainComplex.isStrictlyLE_of_le L.obj.as b' _ (le_max_right _ _)⟩

/-- The quotient functor from bounded cochain complexes to their bounded homotopy category. -/
@[implicit_reducible]
def quotient : CochainComplex.Bounded C ⥤ HomotopyCategory.Bounded C :=
  ObjectProperty.lift _
    (CochainComplex.Bounded.ι C ⋙ HomotopyCategory.quotient C (.up ℤ)) (by
      rintro ⟨K, hK⟩
      dsimp
      rw [HomotopyCategory.bounded_quotient_obj_iff]
      exact hK)

/-- Inclusion sends a bounded quotient object to the ordinary homotopy quotient. -/
@[simp]
lemma quotient_obj_obj (X : CochainComplex.Bounded C) :
    ((quotient C).obj X).obj = (HomotopyCategory.quotient C (.up ℤ)).obj X.obj :=
  (rfl)

/-- The bounded quotient acts on maps by the ordinary homotopy quotient, after transporting
along the object comparison equalities. -/
@[simp]
lemma quotient_map_hom {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    ((quotient C).map f).hom =
      eqToHom (quotient_obj_obj C X) ≫
        (HomotopyCategory.quotient C (.up ℤ)).map f.hom ≫
        eqToHom (quotient_obj_obj C Y).symm := by
  simp [quotient]

variable {C} in
/-- The underlying complex of the class of a bounded complex has the same homotopy class as that
complex. -/
lemma quotient_obj_rep_quotient_obj (K : CochainComplex.Bounded C) :
    (HomotopyCategory.quotient C (.up ℤ)).obj (rep ((quotient C).obj K)) =
      (HomotopyCategory.quotient C (.up ℤ)).obj K.obj :=
  (quotient_obj_rep _).trans (quotient_obj_obj C K)

/-- The bounded quotient followed by the inclusion agrees with the ordinary homotopy quotient. -/
def quotientCompιIso :
    quotient C ⋙ ι C ≅
      CochainComplex.Bounded.ι C ⋙ HomotopyCategory.quotient C (.up ℤ) :=
  ObjectProperty.liftCompιIso ..

/-- The comparison isomorphism has the canonical component at each bounded complex. -/
@[simp]
lemma quotientCompιIso_hom_app (X : CochainComplex.Bounded C) :
    (quotientCompιIso C).hom.app X = eqToHom (quotient_obj_obj C X) :=
  (rfl)

/-- The inverse comparison has the reverse canonical component at each bounded complex. -/
@[simp]
lemma quotientCompιIso_inv_app (X : CochainComplex.Bounded C) :
    (quotientCompιIso C).inv.app X = eqToHom (quotient_obj_obj C X).symm := by
  rfl

noncomputable instance : (quotient C).CommShift ℤ :=
  Functor.CommShift.ofComp (quotientCompιIso C) ℤ

instance : NatTrans.CommShift (quotientCompιIso C).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

variable {C}

/-- Every bounded homotopy object is represented by a bounded cochain complex. -/
lemma quotient_obj_surjective : Function.Surjective (quotient C).obj := by
  rintro ⟨K, hK⟩
  obtain ⟨L, hL⟩ := HomotopyCategory.quotient_obj_surjective K
  refine ⟨⟨L, ?_⟩, ?_⟩
  · rw [← HomotopyCategory.bounded_quotient_obj_iff, hL]
    exact hK
  · subst hL
    rfl

instance : (quotient C).EssSurj where
  mem_essImage K := by
    obtain ⟨L, rfl⟩ := quotient_obj_surjective K
    exact ⟨L, ⟨Iso.refl _⟩⟩

instance : (quotient C).Full := by
  dsimp [quotient]
  infer_instance

variable (C) in
/-- The quotient functor from bounded cochain complexes is a localization functor with respect to
the homotopy equivalences. This is the bounded analogue of Mathlib's corresponding instance for
`HomotopyCategory.Plus.quotient`. -/
instance [HasBinaryBiproducts C] :
    (quotient C).IsLocalization
      ((homotopyEquivalences C (.up ℤ)).inverseImage (CochainComplex.Bounded.ι C)) :=
  Functor.isLocalization_of_essSurj_of_full_of_exists_cylinders _ _
    (fun _ _ f hf ↦ by
      simpa [← isIso_iff_of_reflects_iso _ (ι C),
        ← HomotopyCategory.inverseImage_quotient_isomorphisms] using hf) (by
    rintro K L f₀ f₁ hf
    obtain ⟨f₀, rfl⟩ := ObjectProperty.homMk_surjective f₀
    obtain ⟨f₁, rfl⟩ := ObjectProperty.homMk_surjective f₁
    replace hf := HomotopyCategory.homotopyOfEq f₀ f₁ (by
      simpa [quotient_map_hom, cancel_epi, cancel_mono] using congrArg InducedCategory.Hom.hom hf)
    exact ⟨K.obj.precylinder.toFullSubcategory (CochainComplex.bounded_cylinder K.property),
      HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv.symm
        { h := cylinder.desc _ _ hf
          h₀ := cylinder.ι₀_desc _ _ hf
          h₁ := cylinder.ι₁_desc _ _ hf },
      ⟨cylinder.homotopyEquiv _ (fun n ↦ ⟨n - 1, by simp⟩), rfl⟩⟩)

section

variable (C) [HasZeroObject C]

private noncomputable def singleFunctorLift (n : ℤ) : C ⥤ HomotopyCategory.Bounded C :=
  (HomotopyCategory.bounded C).lift (HomotopyCategory.singleFunctor C n)
    (fun X ↦ by
      rw [← HomotopyCategory.quotient_obj_singleFunctors_obj,
        HomotopyCategory.bounded_quotient_obj_iff]
      exact CochainComplex.bounded_single n X)

private noncomputable def singleFunctorLiftCompιIso (n : ℤ) :
    singleFunctorLift C n ⋙ ι C ≅ HomotopyCategory.singleFunctor C n :=
  Iso.refl _

/-- The collection of all single functors `C ⥤ HomotopyCategory.Bounded C` for `n : ℤ`,
along with their compatibilities with shifts. -/
noncomputable def singleFunctors : SingleFunctors C (HomotopyCategory.Bounded C) ℤ :=
  SingleFunctors.lift (HomotopyCategory.singleFunctors C) (ι C)
    (singleFunctorLift C) (singleFunctorLiftCompιIso C)

/-- The single functor `C ⥤ HomotopyCategory.Bounded C`. -/
noncomputable abbrev singleFunctor (n : ℤ) : C ⥤ HomotopyCategory.Bounded C :=
  (singleFunctors C).functor n

/-- The bounded single functor is induced by
`HomotopyCategory.singleFunctor C n : C ⥤ HomotopyCategory C (.up ℤ)`. -/
noncomputable def singleFunctorCompιIso (n : ℤ) :
    singleFunctor C n ⋙ ι C ≅ HomotopyCategory.singleFunctor C n :=
  (SingleFunctors.evaluation C (HomotopyCategory C (.up ℤ)) n).mapIso
    (SingleFunctors.liftPostcompIso (HomotopyCategory.singleFunctors C) (ι C)
      (singleFunctorLift C) (singleFunctorLiftCompιIso C))

instance (n : ℤ) : (singleFunctor C n).Additive := by
  dsimp [singleFunctor, singleFunctors]
  infer_instance

end

end Bounded

end HomotopyCategory

end TauCeti
