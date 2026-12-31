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

/-!
# Nondegeneracy of categorical traces

Let `C` be a pivotal category. The trace pairings on morphism spaces are nondegenerate if a morphism
`f : X ⟶ Y` is determined by the traces of the composites `f ≫ k` with all `k : Y ⟶ X`. This is the
cancellation principle needed to deduce identities of morphisms from identities of categorical
traces. By duality, both trace pairings are nondegenerate as soon as the morphisms `𝟙_ C ⟶ Z` are
determined by their composites with the morphisms `Z ⟶ 𝟙_ C`, for every object `Z`. This needs no
linear or additive structure. The condition holds in particular if:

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
* `TauCeti.forall_rightTrace_comp_eq_zero_iff` and `TauCeti.forall_leftTrace_comp_eq_zero_iff`: the
  finite semisimple case.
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
  (hunit : ∀ ⦃Z : C⦄ ⦃a b : 𝟙_ C ⟶ Z⦄, (∀ m : Z ⟶ 𝟙_ C, a ≫ m = b ≫ m) → a = b)

include hunit

/-- **Nondegeneracy of the right trace.** Suppose that the morphisms out of the tensor unit are
determined by their composites with the morphisms into it. Then a morphism `f : X ⟶ Y` is determined
by the right traces of the composites `f ≫ k` with all `k : Y ⟶ X`. For `X = 𝟙_ C` this is the
hypothesis again, by `TauCeti.rightTrace_unit`. -/
theorem hom_ext_of_rightTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, rightTrace (f ≫ k) = rightTrace (g ≫ k)) : f = g := by
  let := pivotalExactPairing X
  have hcoev : η_ X Xᘁ ≫ f ▷ Xᘁ = η_ X Xᘁ ≫ g ▷ Xᘁ := by
    refine hunit fun m ↦ ?_
    -- By duality `m : Y ⊗ Xᘁ ⟶ 𝟙_ C` is the evaluation after some `k : Y ⟶ X`.
    obtain ⟨k, rfl⟩ : ∃ k : Y ⟶ X, k ▷ Xᘁ ≫ ε_ Xᘁ X = m := by
      obtain ⟨n, rfl⟩ := (tensorRightHomEquiv Y Xᘁ X (𝟙_ C)).symm.surjective m
      refine ⟨n ≫ (λ_ X).hom, ?_⟩
      simp [tensorRightHomEquiv, ← unitors_equal]
    simpa only [rightTrace_def, comp_whiskerRight, Category.assoc] using h k
  simpa using congrArg (tensorRightHomEquiv (𝟙_ C) X Xᘁ Y).symm hcoev

/-- **Nondegeneracy of the left trace.** Suppose that the morphisms out of the tensor unit are
determined by their composites with the morphisms into it. Then a morphism `f : X ⟶ Y` is determined
by the left traces of the composites `f ≫ k` with all `k : Y ⟶ X`. For `X = 𝟙_ C` this is the
hypothesis again, by `TauCeti.leftTrace_unit`. -/
theorem hom_ext_of_leftTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, leftTrace (f ≫ k) = leftTrace (g ≫ k)) : f = g := by
  let := pivotalExactPairing X
  have hcoev : η_ Xᘁ X ≫ Xᘁ ◁ f = η_ Xᘁ X ≫ Xᘁ ◁ g := by
    refine hunit fun m ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k : Y ⟶ X, Xᘁ ◁ k ≫ ε_ X Xᘁ = m := by
      obtain ⟨n, rfl⟩ := (tensorLeftHomEquiv Y X Xᘁ (𝟙_ C)).symm.surjective m
      refine ⟨n ≫ (ρ_ X).hom, ?_⟩
      simp [tensorLeftHomEquiv, unitors_equal]
    simpa only [leftTrace_def, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h k
  simpa using congrArg (tensorLeftHomEquiv (𝟙_ C) Xᘁ X Y).symm hcoev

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

/-- In a finite semisimple category, a morphism `X ⟶ Z` is determined by its composites with the
morphisms `Z ⟶ X`. -/
theorem hom_ext_of_forall_comp_eq {X Z : C} {a b : X ⟶ Z}
    (h : ∀ m : Z ⟶ X, a ≫ m = b ≫ m) : a = b := by
  rw [← sub_eq_zero]
  by_contra hab
  -- Some nonzero `p : S ⟶ X` from a simple object makes `p ≫ (a - b)` admit a retraction.
  obtain ⟨S, _, p, hp, _⟩ := exists_simple_isSplitMono_comp_of_ne_zero
    (IsFiniteSemisimpleCategory.isSemisimpleObject _)
    (IsFiniteSemisimpleCategory.isSemisimpleObject _) hab
  refine hp ?_
  calc
    p = (p ≫ (a - b)) ≫ retraction (p ≫ (a - b)) ≫ p := by
      rw [← Category.assoc, IsSplitMono.id, Category.id_comp]
    _ = p ≫ (a - b) ≫ retraction (p ≫ (a - b)) ≫ p := Category.assoc _ _ _
    _ = 0 := by rw [Preadditive.sub_comp, h, sub_self, comp_zero]

variable [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- In a finite semisimple category, the right trace pairing detects zero morphisms. -/
theorem forall_rightTrace_comp_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0) ↔ f = 0 :=
  ⟨fun h ↦ hom_ext_of_rightTrace (fun _ _ _ ↦ hom_ext_of_forall_comp_eq) fun k ↦ by simp [h k],
    fun h ↦ by simp [h]⟩

/-- In a finite semisimple category, the left trace pairing detects zero morphisms. -/
theorem forall_leftTrace_comp_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) ↔ f = 0 :=
  ⟨fun h ↦ hom_ext_of_leftTrace (fun _ _ _ ↦ hom_ext_of_forall_comp_eq) fun k ↦ by simp [h k],
    fun h ↦ by simp [h]⟩

/-- In a finite semisimple category, every nonzero morphism has a partner with which its composite
has nonzero right trace. -/
theorem exists_rightTrace_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, rightTrace (f ≫ g) ≠ 0 :=
  not_forall.mp <| mt (forall_rightTrace_comp_eq_zero_iff f).mp hf

/-- In a finite semisimple category, every nonzero morphism has a partner with which its composite
has nonzero left trace. -/
theorem exists_leftTrace_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, leftTrace (f ≫ g) ≠ 0 :=
  not_forall.mp <| mt (forall_leftTrace_comp_eq_zero_iff f).mp hf

end Semisimple

namespace IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS

/-- In a category with a split simple family, a morphism `X ⟶ Z` is determined by its composites
with the morphisms `Z ⟶ X`. -/
theorem hom_ext_of_forall_comp_eq {X Z : C} {a b : X ⟶ Z}
    (h : ∀ m : Z ⟶ X, a ≫ m = b ≫ m) : a = b := by
  -- Compare `a` and `b` on each summand `S (i k)` of `X`, with inclusion `q` and projection `p`.
  obtain ⟨κ, _, i, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  rw [← cancel_epi e.inv]
  refine biproduct.hom_ext' _ _ fun k ↦ ?_
  obtain ⟨_, _, _, -, v, -⟩ := hS.exists_dual_bases (i k) Z
  refine hS.hom_ext_of_basis v fun l ↦ ?_
  let q : S (i k) ⟶ X := biproduct.ι (fun k ↦ S (i k)) k ≫ e.inv
  let p : X ⟶ S (i k) := e.hom ≫ biproduct.π (fun k ↦ S (i k)) k
  have hqp : q ≫ p = 𝟙 _ := by simp [q, p]
  have hv : v l = (v l ≫ q) ≫ p := by rw [Category.assoc, hqp, Category.comp_id]
  rw [hv]
  simp only [Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun t ↦ biproduct.ι (fun k ↦ S (i k)) k ≫ e.inv ≫ t ≫ p) (h (v l ≫ q))

variable [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- In a pivotal category with a split simple family, a morphism `f : X ⟶ Y` is determined by the
right traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_rightTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, rightTrace (f ≫ k) = rightTrace (g ≫ k)) : f = g :=
  TauCeti.hom_ext_of_rightTrace (fun _ _ _ ↦ hS.hom_ext_of_forall_comp_eq) h

/-- In a pivotal category with a split simple family, a morphism `f : X ⟶ Y` is determined by the
left traces of the composites `f ≫ k` with all `k : Y ⟶ X`. -/
theorem hom_ext_of_leftTrace {X Y : C} {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, leftTrace (f ≫ k) = leftTrace (g ≫ k)) : f = g :=
  TauCeti.hom_ext_of_leftTrace (fun _ _ _ ↦ hS.hom_ext_of_forall_comp_eq) h

end IsSplitSimpleFamily

end TauCeti
