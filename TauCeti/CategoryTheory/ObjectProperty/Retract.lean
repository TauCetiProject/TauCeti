/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Properties of objects stable under retracts

An ambient retract between objects satisfying a property lifts to its full subcategory.

If idempotents split in a category `C` and an object property `P` is stable under retracts, then
idempotents split in the full subcategory of `P`: an idempotent of a `P`-object splits in `C`
through a retract of that object, which again satisfies `P`. This is how a full subcategory of an
abelian category, such as the finitely generated projective modules, inherits the splitting of
idempotents that makes indecomposability equivalent to the absence of nontrivial idempotent
endomorphisms.

The zero objects form a property stable under retracts; since stability under retracts passes to
inverse images along functors (an instance in Mathlib), the objects that a functor sends to zero
form a property stable under retracts too. A property closed under subobjects or under quotients is
stable under retracts; conversely, when every monomorphism splits, a property stable under retracts
is closed under subobjects, and when every epimorphism splits, it is closed under quotients.

Conversely, the essential image of a fully faithful functor out of an idempotent-complete category
is stable under retracts: a retract of `F.obj Z` is cut out by an idempotent of `F.obj Z`, which
comes from an idempotent of `Z`, and its splitting in the source is sent to the retract. So such a
functor is an equivalence if every object of the target is a retract of an object of the essential
image.

For an arbitrary functor `P`, the retract closure of the essential image of `P` consists of the
retracts of the objects `P.obj X`.

## Main results

* `CategoryTheory.ObjectProperty.isIdempotentComplete_fullSubcategory`: the full subcategory of a
  property stable under retracts in an idempotent-complete category is idempotent complete.
* `CategoryTheory.ObjectProperty.isClosedUnderSubobjects_of_isStableUnderRetracts`: when
  monomorphisms split, stability under retracts gives closure under subobjects.
* `CategoryTheory.ObjectProperty.isClosedUnderQuotients_of_isStableUnderRetracts`: when
  epimorphisms split, stability under retracts gives closure under quotients.
* `CategoryTheory.Functor.essImage_isStableUnderRetracts`: the essential image of a fully faithful
  functor out of an idempotent-complete category is stable under retracts.
* `CategoryTheory.Functor.FullyFaithful.isEquivalence_of_retractClosure_eq_top`: a fully faithful
  functor out of an idempotent-complete category is an equivalence if the retract closure of its
  essential image contains every object.
* `CategoryTheory.Functor.prop_retractClosure_essImage_iff`: an object is in the retract closure of
  the essential image of `P` exactly when it is a retract of an object `P.obj X`.
* `CategoryTheory.Functor.retractClosure_essImage_eq_top`: for an essentially surjective functor,
  the retract closure of the essential image contains every object.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- Lift a retract of the underlying object of a full subcategory when the retract satisfies the
defining property. -/
def liftRetract {C : Type*} [Category* C] (P : ObjectProperty C) {X : P.FullSubcategory} {Y : C}
    (r : Retract Y X.obj) (hY : P Y) : Retract (⟨Y, hY⟩ : P.FullSubcategory) X where
  i := homMk r.i
  r := homMk r.r
  retract := hom_ext _ r.retract

section

variable {C : Type*} [Category* C] (P : ObjectProperty C) {X : P.FullSubcategory} {Y : C}
  (r : Retract Y X.obj) (hY : P Y)

/-- The inclusion of the lifted retract has underlying morphism `r.i`. -/
@[simp] theorem liftRetract_i_hom : (P.liftRetract r hY).i.hom = r.i := (rfl)

/-- The retraction of the lifted retract has underlying morphism `r.r`. -/
@[simp] theorem liftRetract_r_hom : (P.liftRetract r hY).r.hom = r.r := (rfl)

end

/-- **A full subcategory stable under retracts of an idempotent-complete category is idempotent
complete**: an idempotent splits in the ambient category through a retract of its object, which
lies in the subcategory again. -/
instance isIdempotentComplete_fullSubcategory {C : Type*} [Category* C] [IsIdempotentComplete C]
    (P : ObjectProperty C) [P.IsStableUnderRetracts] : IsIdempotentComplete P.FullSubcategory where
  idempotents_split X p hp := by
    obtain ⟨Y, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (by rw [← FullSubcategory.comp_hom, hp])
    let r : Retract Y X.obj := ⟨i, e, h₁⟩
    let s := P.liftRetract r (P.prop_of_retract r X.property)
    exact ⟨_, s.i, s.r, s.retract, hom_ext _ h₂⟩

/-- A retract of a zero object is a zero object. -/
instance {C : Type*} [Category* C] : IsStableUnderRetracts (Limits.IsZero (C := C)) where
  of_retract h hY :=
    let := hY.hasZeroMorphisms
    hY.of_mono h.i

/-- A property closed under subobjects is stable under retracts, since the inclusion of a retract
is a monomorphism. -/
instance (priority := 100) isStableUnderRetracts_of_isClosedUnderSubobjects {C : Type*}
    [Category* C] (P : ObjectProperty C) [P.IsClosedUnderSubobjects] : P.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_mono h.i hY

/-- In a category in which every monomorphism splits, a property of objects stable under retracts
is closed under subobjects, since a split monomorphism exhibits its source as a retract. -/
theorem isClosedUnderSubobjects_of_isStableUnderRetracts {C : Type*} [Category* C]
    [SplitMonoCategory C] (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    P.IsClosedUnderSubobjects where
  prop_of_mono f _ hX :=
    have := isSplitMono_of_mono f
    P.prop_of_retract ⟨f, retraction f, IsSplitMono.id f⟩ hX

/-- A property closed under quotients is stable under retracts, since the retraction of a retract
is an epimorphism. -/
instance (priority := 100) isStableUnderRetracts_of_isClosedUnderQuotients {C : Type*}
    [Category* C] (P : ObjectProperty C) [P.IsClosedUnderQuotients] : P.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_epi h.r hY

/-- In a category in which every epimorphism splits, a property of objects stable under retracts
is closed under quotients, since a split epimorphism exhibits its target as a retract. -/
theorem isClosedUnderQuotients_of_isStableUnderRetracts {C : Type*} [Category* C]
    [SplitEpiCategory C] (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    P.IsClosedUnderQuotients where
  prop_of_epi f _ hX :=
    have := isSplitEpi_of_epi f
    P.prop_of_retract ⟨section_ f, f, IsSplitEpi.id f⟩ hX

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

/-- **The essential image of a fully faithful functor out of an idempotent-complete category is
stable under retracts.** -/
instance essImage_isStableUnderRetracts {C D : Type*} [Category* C] [Category* D]
    [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful] :
    F.essImage.IsStableUnderRetracts where
  of_retract {X Y} h := by
    rintro ⟨Z, ⟨e⟩⟩
    let h' := h.trans e.symm.retract
    obtain ⟨p, hp⟩ := F.map_surjective (h'.r ≫ h'.i)
    have hpp : p ≫ p = p := F.map_injective (by simp [hp])
    obtain ⟨W, i, q, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split Z p hpp
    have hri : h'.r ≫ h'.i = F.map (q ≫ i) := by rw [h₂, hp]
    refine ⟨W, ⟨⟨F.map i ≫ h'.r, h'.i ≫ F.map q, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, reassoc_of% hri, ← F.map_comp, ← F.map_comp]
      simp [h₁]
    · rw [Category.assoc, ← F.map_comp_assoc, ← hri]
      simp

/-- A fully faithful functor from an idempotent complete category is an equivalence if every object
of the target is a retract of an object of the essential image. -/
theorem FullyFaithful.isEquivalence_of_retractClosure_eq_top {C D : Type*} [Category* C]
    [Category* D] [IsIdempotentComplete C] {F : C ⥤ D} (hF : F.FullyFaithful)
    (h : F.essImage.retractClosure = ⊤) : F.IsEquivalence :=
  have := hF.full
  have := hF.faithful
  { essSurj := F.essSurj_iff_essImage_eq_top.2 (F.essImage.retractClosure_eq_self.symm.trans h) }

/-- An object is in the retract closure of the essential image of a functor `P` exactly when it is a
retract of an object `P.obj X`. -/
theorem prop_retractClosure_essImage_iff {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {Y : D} :
    P.essImage.retractClosure Y ↔ ∃ X, Nonempty (Retract Y (P.obj X)) := by
  refine ⟨?_, fun ⟨X, ⟨r⟩⟩ ↦ ObjectProperty.prop_retractClosure (P.obj_mem_essImage X) r⟩
  rintro ⟨_, ⟨X, ⟨i⟩⟩, ⟨r⟩⟩
  exact ⟨X, ⟨r.trans i.symm.retract⟩⟩

/-- If `F` is essentially surjective, every object is in the retract closure of its essential
image. -/
theorem retractClosure_essImage_eq_top {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.EssSurj] : F.essImage.retractClosure = ⊤ := by
  rw [F.essSurj_iff_essImage_eq_top.1 inferInstance, ObjectProperty.retractClosure_top]

end CategoryTheory.Functor
