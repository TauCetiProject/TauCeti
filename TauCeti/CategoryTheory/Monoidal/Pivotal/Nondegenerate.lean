/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.HomExt
import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing
import TauCeti.CategoryTheory.Semisimple.Object

/-!
# Nondegeneracy of categorical traces

Let `C` be a pivotal category. The trace pairings on morphism spaces are nondegenerate if a morphism
`f : X ⟶ Y` is determined by the traces of the composites `f ≫ k` with all `k : Y ⟶ X`. This is the
cancellation principle needed to deduce identities of morphisms from identities of categorical
traces. By duality, the trace pairings of `X` and `Y` are nondegenerate as soon as the morphisms
`𝟙_ C ⟶ Z` are determined by their composites with the morphisms `Z ⟶ 𝟙_ C`, for `Z = Y ⊗ Xᘁ` in
the case of the right trace and `Z = Xᘁ ⊗ Y` in the case of the left trace. This needs no linear or
additive structure. The condition holds for all `Z` in particular if:

* `C` is a finite semisimple abelian category;
* `C` is linear over a commutative semiring and has a split simple family
  (`TauCeti.IsSplitSimpleFamily`). Here `C` need not be abelian.

In neither case is a braiding, a simple unit, finiteness of the set of simple classes, or a
characteristic assumption needed.

If `C` is finite semisimple, linear over a commutative semiring `R`, the left and right dimensions
of a nonzero object `X` with scalar endomorphisms over `R` (the structure map
`algebraMap R (End X)` is surjective) are nonzero. Indeed, the coevaluation of `X` is nonzero, so
it splits on some simple summand of the unit, and Frobenius reciprocity makes every retraction
there a scalar multiple of the pivotal evaluation. Over an algebraically closed field, a simple
object with finite-dimensional endomorphisms has scalar endomorphisms by Schur's lemma
(`TauCeti.bijective_algebraMap_end_of_simple`).

## Main results

* `TauCeti.hom_ext_of_rightTrace` and `TauCeti.hom_ext_of_leftTrace`: nondegeneracy, from the
  condition on the tensor unit.
* `Quiver.Hom.forall_rightTrace_comp_eq_zero_iff` and
  `Quiver.Hom.forall_leftTrace_comp_eq_zero_iff`: the finite semisimple case.
* `TauCeti.IsSplitSimpleFamily.hom_ext_of_rightTrace` and
  `TauCeti.IsSplitSimpleFamily.hom_ext_of_leftTrace`: the case of a split simple family.
* `TauCeti.rightDim_ne_zero_of_surjective` and `TauCeti.leftDim_ne_zero_of_surjective`: dimensions
  are nonzero.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.7, 8.10
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TauCeti

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- **Nondegeneracy of the right trace.** Suppose that the morphisms `𝟙_ C ⟶ Y ⊗ Xᘁ` are determined
by their composites with the morphisms `Y ⊗ Xᘁ ⟶ 𝟙_ C`. Then a morphism `f : X ⟶ Y` is determined
by the right traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_rightTrace {X Y : C}
    (hunit : ∀ ⦃a b : 𝟙_ C ⟶ Y ⊗ Xᘁ⦄, (∀ m : Y ⊗ Xᘁ ⟶ 𝟙_ C, a ≫ m = b ≫ m) → a = b)
    {f g : X ⟶ Y} (h : ∀ k : Y ⟶ X, rightTrace (f ≫ k) = rightTrace (g ≫ k)) : f = g := by
  let := pivotalExactPairing X
  refine ExactPairing.leftHom_ext (X := X) (Y := Xᘁ) (hunit fun m ↦ ?_)
  -- By duality `m` is the evaluation after some `k : Y ⟶ X`.
  obtain ⟨k, rfl⟩ := TauCeti.ExactPairing.exists_eq_whiskerRight_comp_evaluation (X := X) m
  simpa only [rightTrace_def, comp_whiskerRight, Category.assoc] using h k

/-- **Nondegeneracy of the left trace.** Suppose that the morphisms `𝟙_ C ⟶ Xᘁ ⊗ Y` are determined
by their composites with the morphisms `Xᘁ ⊗ Y ⟶ 𝟙_ C`. Then a morphism `f : X ⟶ Y` is determined
by the left traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_leftTrace {X Y : C}
    (hunit : ∀ ⦃a b : 𝟙_ C ⟶ Xᘁ ⊗ Y⦄, (∀ m : Xᘁ ⊗ Y ⟶ 𝟙_ C, a ≫ m = b ≫ m) → a = b)
    {f g : X ⟶ Y} (h : ∀ k : Y ⟶ X, leftTrace (f ≫ k) = leftTrace (g ≫ k)) : f = g := by
  let := pivotalExactPairing X
  refine ExactPairing.rightDualHom_ext (X := Xᘁ) (Y := X) (hunit fun m ↦ ?_)
  -- By duality `m` is the evaluation after some `k : Y ⟶ X`.
  obtain ⟨k, rfl⟩ := TauCeti.ExactPairing.exists_eq_whiskerLeft_comp_evaluation (Y := X) m
  simpa only [leftTrace_def, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h k

end General

section Dimension

variable {R : Type*} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Abelian C] [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
  [IsFiniteSemisimpleCategory C]

/-- In a finite semisimple pivotal category, the right dimension of a nonzero object with scalar
endomorphisms is nonzero. -/
theorem rightDim_ne_zero_of_surjective {X : C} (hX : ¬IsZero X)
    (hR : Function.Surjective (algebraMap R (End X))) : rightDim X ≠ 0 := by
  let := pivotalExactPairing X
  have := comp_evaluation_ne_zero_of_surjective_right (X := Xᘁ) hR
    (coevaluation_ne_zero (Y := Xᘁ) hX)
  rwa [← rightTrace_id, rightTrace_def, id_whiskerRight, Category.id_comp]

/-- In a finite semisimple pivotal category, the left dimension of a nonzero object with scalar
endomorphisms is nonzero. -/
theorem leftDim_ne_zero_of_surjective {X : C} (hX : ¬IsZero X)
    (hR : Function.Surjective (algebraMap R (End X))) : leftDim X ≠ 0 := by
  -- The dual of `X` is nonzero, since the coevaluation `𝟙_ C ⟶ X ⊗ Xᘁ` is.
  have hX' : ¬IsZero Xᘁ := fun h ↦ coevaluation_ne_zero (Y := Xᘁ) hX <| by
    simpa using η_ X Xᘁ ≫= congrArg (X ◁ ·) (h.eq_of_src (𝟙 _) 0)
  let := pivotalExactPairing X
  have := comp_evaluation_ne_zero_of_surjective_left (Y := Xᘁ) hR
    (coevaluation_ne_zero (Y := X) hX')
  rwa [← leftTrace_id, leftTrace_def, whiskerLeft_id, Category.id_comp]

end Dimension

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- In a finite semisimple category, the right trace pairing detects zero morphisms. -/
@[simp]
theorem _root_.Quiver.Hom.forall_rightTrace_comp_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0) ↔ f = 0 :=
  ⟨fun h ↦ hom_ext_of_rightTrace (fun _ _ ↦
    (IsFiniteSemisimpleCategory.isSemisimpleObject _).hom_ext_of_forall_comp_eq
      (IsFiniteSemisimpleCategory.isSemisimpleObject _)) fun k ↦ by simp [h k],
    fun h ↦ by simp [h]⟩

/-- In a finite semisimple category, the left trace pairing detects zero morphisms. -/
@[simp]
theorem _root_.Quiver.Hom.forall_leftTrace_comp_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) ↔ f = 0 :=
  ⟨fun h ↦ hom_ext_of_leftTrace (fun _ _ ↦
    (IsFiniteSemisimpleCategory.isSemisimpleObject _).hom_ext_of_forall_comp_eq
      (IsFiniteSemisimpleCategory.isSemisimpleObject _)) fun k ↦ by simp [h k],
    fun h ↦ by simp [h]⟩

/-- In a finite semisimple category, every nonzero morphism has a partner with which its composite
has nonzero right trace. -/
theorem _root_.Ne.exists_rightTrace_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, rightTrace (f ≫ g) ≠ 0 :=
  not_forall.mp <| mt f.forall_rightTrace_comp_eq_zero_iff.mp hf

/-- In a finite semisimple category, every nonzero morphism has a partner with which its composite
has nonzero left trace. -/
theorem _root_.Ne.exists_leftTrace_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, leftTrace (f ≫ g) ≠ 0 :=
  not_forall.mp <| mt f.forall_leftTrace_comp_eq_zero_iff.mp hf

end Semisimple

namespace IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
  [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

include hS

/-- In a pivotal category with a split simple family, a morphism `f : X ⟶ Y` is determined by the
right traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_rightTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, rightTrace (f ≫ k) = rightTrace (g ≫ k)) : f = g :=
  TauCeti.hom_ext_of_rightTrace (fun _ _ ↦ hS.hom_ext_of_forall_comp_eq) h

/-- In a pivotal category with a split simple family, a morphism `f : X ⟶ Y` is determined by the
left traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_leftTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, leftTrace (f ≫ k) = leftTrace (g ≫ k)) : f = g :=
  TauCeti.hom_ext_of_leftTrace (fun _ _ ↦ hS.hom_ext_of_forall_comp_eq) h

end IsSplitSimpleFamily

end TauCeti
