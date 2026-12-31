/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Negligible
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Linear.Nilpotent
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# The semisimplification of a pivotal category

Let `C` be a Krull–Schmidt `k`-linear pivotal category over a field `k`, in which every endomorphism
of an indecomposable object is a scalar plus a nilpotent endomorphism and the left trace vanishes on
nilpotent endomorphisms. This file proves that the quotient of `C` by its left negligible morphisms
is semisimple, with one simple class for each isomorphism class of indecomposable objects of nonzero
left dimension.

Let `X` be indecomposable. If `leftDim X = 0`, then every morphism out of `X` is left negligible, so
`X` becomes zero in the quotient. If `leftDim X ≠ 0`, then a morphism out of `X` is left negligible
exactly when it is not a split monomorphism. So the only endomorphisms of `X` in the quotient are
the scalars, and there are no nonzero morphisms from `X` to an indecomposable object that is not
isomorphic to it. Hence the indecomposable objects of nonzero dimension form a split simple family
of the quotient, which is therefore abelian and semisimple.

The quotient can have infinitely many simple classes. For example, if no nonzero morphism of `C` is
negligible, then the quotient is `C`.

The theorems are stated for an ideal `I` whose members are the left negligible morphisms. If left
and right negligibility agree, `I` can be the tensor ideal `TauCeti.negligibleIdeal`; the quotient
is then the *semisimplification* of `C`, and it is again a pivotal category. The last results are
stated for this ideal.

## Main results

The first results are about an object `X` whose endomorphisms are scalars plus nilpotents, in a
category in which the left trace vanishes on nilpotent endomorphisms.

* `TauCeti.isLeftNegligible_iff_not_isSplitMono`: if `leftDim X ≠ 0`, a morphism out of `X` is left
  negligible exactly when it is not a split monomorphism.
* `TauCeti.isLeftNegligible_iff_not_isIso`: if `leftDim X ≠ 0` and `C` is idempotent complete, a
  morphism from `X` to an indecomposable object is left negligible exactly when it is not an
  isomorphism.
* `TauCeti.isZero_quotientFunctor_obj_iff_leftDim_eq_zero` and
  `TauCeti.simple_quotientFunctor_obj_iff_leftDim_ne_zero`: the image of `X` in the quotient is zero
  if `leftDim X = 0`, and simple otherwise.
* `TauCeti.isSplitSimpleFamily_quotientFunctor_obj`: if `C` is Krull–Schmidt and every
  indecomposable object is of this kind, the indecomposable objects of nonzero dimension, one from
  each isomorphism class, form a split simple family of the quotient. By
  `TauCeti.IsSplitSimpleFamily.abelian`,
  `TauCeti.IsSplitSimpleFamily.isFiniteSemisimpleCategory` and
  `TauCeti.IsSplitSimpleFamily.simpleClassesEquiv`, the quotient is abelian, and so idempotent
  complete, it is semisimple, and its simple classes are the classes of these objects.
* `TauCeti.abelianSemisimplification`, `TauCeti.isFiniteSemisimpleCategory_semisimplification` and
  `TauCeti.simpleClassesSemisimplificationEquiv`: these consequences for the quotient by the tensor
  ideal `TauCeti.negligibleIdeal`.

## References

* J. W. Barrett and B. W. Westbury, *Spherical categories*, Adv. Math. 143 (1999), 357–375,
  [arXiv:hep-th/9310164](https://arxiv.org/abs/hep-th/9310164), §2.
* P. Etingof and V. Ostrik, *On semisimplification of tensor categories*,
  [arXiv:1801.04409](https://arxiv.org/abs/1801.04409), §§2.2–2.3.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TauCeti

variable {k : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]

section Negligible

variable {X Y : C}

section Semiring

variable [Semiring k] [Linear k C] [MonoidalLinear k C]
  (hnil : ∀ (Z : C) (f : Z ⟶ Z), IsNilpotent (End.of f) → leftTrace f = 0)
  (hres : ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
include hnil hres

/-- Every morphism out of an object of left dimension zero is left negligible, if the endomorphisms
of the object are scalars plus nilpotents and the left trace vanishes on nilpotent
endomorphisms. -/
theorem isLeftNegligible_of_leftDim_eq_zero (hX : leftDim X = 0) (f : X ⟶ Y) :
    IsLeftNegligible f := isLeftNegligible_iff.mpr fun g ↦ by
  obtain ⟨c, hc⟩ := hres (f ≫ g)
  rw [leftTrace_eq_smul_leftDim_of_isNilpotent_sub_smul hnil hc, hX, smul_zero]

end Semiring

variable [Field k] [Linear k C] [MonoidalLinear k C]
  (hnil : ∀ (Z : C) (f : Z ⟶ Z), IsNilpotent (End.of f) → leftTrace f = 0)
  (hres : ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
include hnil hres

/-- **Negligible morphisms out of an object of nonzero dimension.** If the endomorphisms of `X` are
scalars plus nilpotents, the left trace vanishes on nilpotent endomorphisms and `leftDim X ≠ 0`,
then a morphism out of `X` is left negligible exactly when it is not a split monomorphism. -/
theorem isLeftNegligible_iff_not_isSplitMono (hX : leftDim X ≠ 0) (f : X ⟶ Y) :
    IsLeftNegligible f ↔ ¬ IsSplitMono f := by
  refine ⟨fun hf _ ↦ hX ?_, fun hf ↦ isLeftNegligible_iff.mpr fun g ↦ ?_⟩
  · simpa using isLeftNegligible_iff.mp hf (retraction f)
  · obtain ⟨c, hc⟩ := hres (f ≫ g)
    rw [leftTrace_eq_smul_leftDim_of_isNilpotent_sub_smul hnil hc]
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul]
    · have := Linear.isIso_of_isNilpotent_sub_smul hc (IsUnit.mk0 c hc0)
      exact absurd (IsSplitMono.mk'
        ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩) hf

/-- **Negligible morphisms to an indecomposable object.** Let `C` be idempotent complete, let the
left trace vanish on nilpotent endomorphisms, and let the endomorphisms of `X` be scalars plus
nilpotents. If `leftDim X ≠ 0`, then a morphism from `X` to an indecomposable object is left
negligible exactly when it is not an isomorphism. -/
theorem isLeftNegligible_iff_not_isIso [HasBinaryBiproducts C] [IsIdempotentComplete C]
    (hX : leftDim X ≠ 0) (hY : Indecomposable Y) (f : X ⟶ Y) :
    IsLeftNegligible f ↔ ¬ IsIso f := by
  rw [isLeftNegligible_iff_not_isSplitMono hnil hres hX, not_iff_not]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  exact isIso_of_isIso_comp
    (fun h ↦ hX (leftDim_eq_zero_of_isZero ((IsZero.iff_id_eq_zero X).mpr h)))
    (fun _ ↦ idempotent_eq_zero_or_id_of_indecomposable hY) f (retraction f)
    (by rw [IsSplitMono.id]; infer_instance)

end Negligible

section Semisimplification

variable {I : MorphismIdeal C} (hI : ∀ {X Y : C} (f : X ⟶ Y), f ∈ I.hom X Y ↔ IsLeftNegligible f)
  (hnil : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → leftTrace f = 0)
include hI hnil

/-- If the endomorphisms of `X` are scalars plus nilpotents and the left trace vanishes on nilpotent
endomorphisms, then `X` becomes zero in the quotient by the left negligible morphisms exactly when
its left dimension is zero. -/
theorem isZero_quotientFunctor_obj_iff_leftDim_eq_zero [Semiring k] [Linear k C]
    [MonoidalLinear k C] {X : C}
    (hres : ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X))) :
    IsZero (I.quotientFunctor.obj X) ↔ leftDim X = 0 := by
  rw [I.isZero_quotientFunctor_obj_iff, hI]
  exact ⟨fun h ↦ by simpa using h.leftTrace_eq_zero,
    fun h ↦ isLeftNegligible_of_leftDim_eq_zero hnil hres h _⟩

variable [Field k] [Linear k C] [MonoidalLinear k C]

/-- **Simple objects of the quotient.** If the endomorphisms of `X` are scalars plus nilpotents and
the left trace vanishes on nilpotent endomorphisms, then the image of `X` in the quotient by the
left negligible morphisms is simple exactly when its left dimension is not zero. -/
theorem simple_quotientFunctor_obj_iff_leftDim_ne_zero {X : C}
    (hres : ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X))) :
    Simple (I.quotientFunctor.obj X) ↔ leftDim X ≠ 0 := by
  have hzero := isZero_quotientFunctor_obj_iff_leftDim_eq_zero hI hnil hres
  refine ⟨fun h h0 ↦ Simple.not_isZero _ (hzero.mpr h0), fun hX ↦ ⟨fun {Z} g _ ↦ ⟨?_, fun hg ↦ ?_⟩⟩⟩
  · rintro _ rfl
    exact hX (hzero.mp (IsZero.of_epi_eq_zero (0 : Z ⟶ I.quotientFunctor.obj X) rfl))
  · -- A nonzero `g` lifts to a morphism `Z ⟶ X` with a map back whose trace is not zero. The
    -- composite endomorphism of `X` is then invertible, so `g` is a split epimorphism.
    obtain ⟨g, rfl⟩ := I.quotientFunctor.map_surjective (X := Z.as) g
    rw [Ne, I.quotientFunctor_map_eq_zero_iff, hI, isLeftNegligible_iff, not_forall] at hg
    obtain ⟨h, hh⟩ := hg
    obtain ⟨c, hc⟩ := hres (h ≫ g)
    rw [leftTrace_comm, leftTrace_eq_smul_leftDim_of_isNilpotent_sub_smul hnil hc] at hh
    have := Linear.isIso_of_isNilpotent_sub_smul hc (IsUnit.mk0 c (left_ne_zero_of_smul hh))
    have : IsSplitEpi (I.quotientFunctor.map g) := IsSplitEpi.mk'
      ⟨I.quotientFunctor.map (inv (h ≫ g) ≫ h), by
        rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]⟩
    exact isIso_of_mono_of_isSplitEpi _

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [IsKrullSchmidt C] (hres : ∀ X : C, Indecomposable X → ∀ e : X ⟶ X,
  ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
include hres

/-- An indecomposable object of nonzero dimension has scalar endomorphisms in the quotient. -/
private theorem bijective_algebraMap_quotient {X : C} (hX : Indecomposable X)
    (hX0 : leftDim X ≠ 0) :
    Function.Bijective (algebraMap k (End (I.quotientFunctor.obj X))) := by
  have : Nontrivial (End (I.quotientFunctor.obj X)) := nontrivial_end_of_not_isZero <|
    (isZero_quotientFunctor_obj_iff_leftDim_eq_zero hI hnil (hres X hX)).not.mpr hX0
  refine ⟨(algebraMap k _).injective, fun e ↦ ?_⟩
  obtain ⟨f, hf⟩ := I.quotientFunctor.map_surjective e.asHom
  obtain ⟨c, hc⟩ := hres X hX f
  refine ⟨c, End.ext ?_⟩
  rw [End.algebraMap_asHom, ← hf, ← I.quotientFunctor.map_id, ← I.quotientFunctor.map_smul,
    eq_comm, I.quotientFunctor_map_eq_iff, hI,
    isLeftNegligible_iff_not_isIso hnil (hres X hX) hX0 hX]
  intro h
  have := nontrivial_end_of_leftDim_ne_zero hX0
  exact hc.not_isUnit ((isUnit_iff_isIso (End.of (f - c • 𝟙 X))).mpr h)

/-- **The semisimplification of a pivotal category.** Let `C` be a Krull–Schmidt pivotal category
over a field `k` in which every endomorphism of an indecomposable object is a scalar plus a
nilpotent endomorphism and the left trace vanishes on nilpotent endomorphisms. Then the
indecomposable objects of nonzero left dimension, one from each isomorphism class, form a split
simple family of the quotient of `C` by the left negligible morphisms
(Barrett–Westbury; Etingof–Ostrik, §2.3). -/
theorem isSplitSimpleFamily_quotientFunctor_obj :
    IsSplitSimpleFamily k fun i : Skeleton (ObjectProperty.FullSubcategory
      fun X : C ↦ Indecomposable X ∧ leftDim X ≠ 0) ↦
        I.quotientFunctor.obj ((fromSkeleton _).obj i).obj where
  bijective_algebraMap i :=
    bijective_algebraMap_quotient hI hnil hres ((fromSkeleton _).obj i).property.1
      ((fromSkeleton _).obj i).property.2
  homOrthogonal i j hij := by
    set X := (fromSkeleton _).obj i
    set Y := (fromSkeleton _).obj j
    suffices h : ∀ f : I.quotientFunctor.obj X.obj ⟶ I.quotientFunctor.obj Y.obj, f = 0 from
      ⟨fun f g ↦ (h f).trans (h g).symm⟩
    intro f
    obtain ⟨f, rfl⟩ := I.quotientFunctor.map_surjective f
    rw [I.quotientFunctor_map_eq_zero_iff, hI,
      isLeftNegligible_iff_not_isIso hnil (hres _ X.property.1) X.property.2 Y.property.1]
    intro _
    exact hij (skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso
      ((ObjectProperty.ι _).preimageIso (asIso f))⟩)
  exists_iso_biproduct X := by
    classical
    obtain ⟨n, P, hP, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X.as
    have hP' (i : Fin n) : Indecomposable (P i) :=
      (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hP i)
    let p (i : Fin n) : Prop := leftDim (P i) ≠ 0
    let Z (i : Subtype p) : ObjectProperty.FullSubcategory
        fun X : C ↦ Indecomposable X ∧ leftDim X ≠ 0 := ⟨P i, hP' i, i.property⟩
    refine ⟨Subtype p, inferInstance, fun i ↦ toSkeleton (Z i), ⟨?_⟩⟩
    refine I.quotientFunctor.mapIso e ≪≫ I.quotientFunctor.mapBiproduct P ≪≫
      (biproductSubtypeIsoOfIsZero (fun i ↦ I.quotientFunctor.obj (P i)) p fun i hi ↦ ?_).symm ≪≫
      biproduct.mapIso fun i ↦ I.quotientFunctor.mapIso
        ((ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso (Z i)).symm)
    exact (isZero_quotientFunctor_obj_iff_leftDim_eq_zero hI hnil (hres _ (hP' i))).mpr
      (not_not.mp hi)

end Semisimplification

section NegligibleIdeal

variable [Field k] [Linear k C] [MonoidalLinear k C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [IsKrullSchmidt C] (h : leftNegligibleIdeal C = rightNegligibleIdeal C)
  (hnil : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → leftTrace f = 0)
  (hres : ∀ X : C, Indecomposable X → ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
include hnil hres

/-- The case of `isSplitSimpleFamily_quotientFunctor_obj` for the tensor ideal of negligible
morphisms: the indecomposable objects of nonzero left dimension, one from each isomorphism class,
form a split simple family of the semisimplification. -/
theorem isSplitSimpleFamily_toMonoidalQuotient_obj :
    IsSplitSimpleFamily k fun i : Skeleton (ObjectProperty.FullSubcategory
      fun X : C ↦ Indecomposable X ∧ leftDim X ≠ 0) ↦
        (toMonoidalQuotient (negligibleIdeal h)).obj ((fromSkeleton _).obj i).obj :=
  isSplitSimpleFamily_quotientFunctor_obj (fun _ ↦ mem_negligibleIdeal_hom h) hnil hres

/-- The semisimplification of `C`, its quotient by the tensor ideal of negligible morphisms, is
abelian, with the addition of morphisms descended from `C`. The body is exposed so that this
agreement holds by unfolding, as for `TauCeti.IsSplitSimpleFamily.abelian`. -/
@[expose, instance_reducible]
noncomputable def abelianSemisimplification : Abelian (MonoidalQuotient (negligibleIdeal h)) :=
  (isSplitSimpleFamily_toMonoidalQuotient_obj h hnil hres).abelian

/-- **The semisimplification is semisimple.** Let `C` be a Krull–Schmidt pivotal category over a
field `k` in which left and right negligibility agree, every endomorphism of an indecomposable
object is a scalar plus a nilpotent endomorphism, and the left trace vanishes on nilpotent
endomorphisms. Then the quotient of `C` by the tensor ideal of negligible morphisms is idempotent
complete, and every object is a finite biproduct of simple objects
(Barrett–Westbury; Etingof–Ostrik, §2.3). -/
theorem isFiniteSemisimpleCategory_semisimplification :
    letI := abelianSemisimplification h hnil hres
    IsIdempotentComplete (MonoidalQuotient (negligibleIdeal h)) ∧
      IsFiniteSemisimpleCategory (MonoidalQuotient (negligibleIdeal h)) :=
  letI := abelianSemisimplification h hnil hres
  ⟨inferInstance,
    (isSplitSimpleFamily_toMonoidalQuotient_obj h hnil hres).isFiniteSemisimpleCategory⟩

/-- **The simple classes of the semisimplification** are the isomorphism classes of indecomposable
objects of `C` of nonzero left dimension. -/
noncomputable def simpleClassesSemisimplificationEquiv :
    Skeleton (ObjectProperty.FullSubcategory fun X : C ↦ Indecomposable X ∧ leftDim X ≠ 0) ≃
      SimpleClasses (MonoidalQuotient (negligibleIdeal h)) :=
  (isSplitSimpleFamily_toMonoidalQuotient_obj h hnil hres).simpleClassesEquiv

/-- The simple class of an indecomposable object `X` of nonzero left dimension is represented by the
image of `X` in the semisimplification. -/
theorem nonempty_iso_simpleClassesSemisimplificationEquiv
    (i : Skeleton (ObjectProperty.FullSubcategory
      fun X : C ↦ Indecomposable X ∧ leftDim X ≠ 0)) :
    Nonempty ((toMonoidalQuotient (negligibleIdeal h)).obj ((fromSkeleton _).obj i).obj ≅
      (simpleClassesSemisimplificationEquiv h hnil hres i).repr) :=
  (isSplitSimpleFamily_toMonoidalQuotient_obj h hnil hres).nonempty_iso_simpleClassesEquiv i

end NegligibleIdeal

end TauCeti
