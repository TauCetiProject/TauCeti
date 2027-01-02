/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure

/-!
# Restricting finite flags by Hom vanishing

Suppose a flag has factors in two classes `P` and `Q`. If maps to objects of `Q` extend
across inflations with cokernel in `P`, left orthogonality to `Q` lets us remove the
`Q` factors. Indeed, any final quotient in `Q` must be zero, and after removing a final
quotient in `P` the preceding stage is still left orthogonal to `Q`.

This applies to the upper sets of a homological system, with the extension property
coming from the vanishing of first extensions from the upper set to its complement.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X Y : C}

/-- If every morphism from an allowed factor to `Y` vanishes, so does every morphism
from an object admitting a flag by those factors to `Y`. -/
lemma hasFiniteFlag.hom_eq_zero (hX : E.hasFiniteFlag P X)
    (h : ∀ ⦃Z : C⦄, P Z → ∀ f : Z ⟶ Y, f = 0) (f : X ⟶ Y) : f = 0 := by
  refine hX.induction_on (motive := fun Z ↦ ∀ g : Z ⟶ Y, g = 0)
    (fun hZ g ↦ hZ.eq_of_src g 0) ?_ f
  intro S hS ih h₃ g
  have pair := E.isKernelCokernelPair S hS
  have hf := ih (S.f ≫ g)
  rw [← pair.g_desc g hf, h h₃ (pair.desc g hf), comp_zero]

/-- To prove vanishing of maps into `Y`, it suffices to test the presenters `P j`
of the nonzero factors `W j`. -/
lemma hasFiniteFlag.hom_eq_zero_of_quotients {I : Type*} {P W : I → C} {s : Set I}
    (hX : E.hasFiniteFlag (ObjectProperty.ofObjOn W s) X)
    (hq : ∀ j ∈ s, ¬ IsZero (W j) → ∃ q : P j ⟶ W j, Epi q)
    (h : ∀ j ∈ s, ¬ IsZero (W j) → ∀ f : P j ⟶ Y, f = 0) (f : X ⟶ Y) : f = 0 := by
  refine hX.hom_eq_zero ?_ f
  intro Z hZ g
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hZ
  by_cases hz : IsZero (W j)
  · exact (hz.of_iso e).eq_of_src g 0
  obtain ⟨q, hq⟩ := hq j hj hz
  exact (comp_eq_zero_iff_of_epi (q ≫ e.inv)).mp (h j hj hz _)

/-- If every morphism from `X` to an allowed factor vanishes, so does every morphism from `X` to an
object admitting a flag by those factors. -/
lemma hasFiniteFlag.hom_eq_zero_of_tgt (hY : E.hasFiniteFlag P Y)
    (h : ∀ ⦃Z : C⦄, P Z → ∀ f : X ⟶ Z, f = 0) (f : X ⟶ Y) : f = 0 := by
  refine hY.induction_on (motive := fun Z ↦ ∀ g : X ⟶ Z, g = 0)
    (fun hZ g ↦ hZ.eq_of_tgt g 0) ?_ f
  intro S hS ih h₃ g
  have pair := E.isKernelCokernelPair S hS
  have hg := h h₃ (g ≫ S.g)
  rw [← pair.lift_f g hg, ih (pair.lift g hg), zero_comp]

/-- To prove vanishing of maps from `X`, it suffices to test objects `P j` into which the
nonzero factors `W j` embed. -/
lemma hasFiniteFlag.hom_eq_zero_of_subobjects {I : Type*} {P W : I → C} {s : Set I}
    (hY : E.hasFiniteFlag (ObjectProperty.ofObjOn W s) Y)
    (hi : ∀ j ∈ s, ¬ IsZero (W j) → ∃ i : W j ⟶ P j, Mono i)
    (h : ∀ j ∈ s, ¬ IsZero (W j) → ∀ g : X ⟶ P j, g = 0) (f : X ⟶ Y) : f = 0 := by
  refine hY.hom_eq_zero_of_tgt ?_ f
  intro Z hZ g
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hZ
  by_cases hz : IsZero (W j)
  · exact (hz.of_iso e).eq_of_tgt g 0
  obtain ⟨i, hi⟩ := hi j hj hz
  exact (comp_eq_zero_iff_of_mono (e.hom ≫ i)).mp (h j hj hz _)

/-- A nonzero morphism to an object with a finite flag yields a nonzero morphism to some allowed
factor. -/
lemma hasFiniteFlag.exists_hom_ne_zero_of_tgt (hY : E.hasFiniteFlag P Y) {f : X ⟶ Y}
    (hf : f ≠ 0) : ∃ Z, P Z ∧ ∃ g : X ⟶ Z, g ≠ 0 := by
  by_contra! h
  exact hf (hY.hom_eq_zero_of_tgt h f)

/-- If all maps from `P` factors to `Q` factors vanish, every map from a
`P`-filtered object to a `Q`-filtered object vanishes. -/
lemma hasFiniteFlag.hom_eq_zero_of_factors (hX : E.hasFiniteFlag P X)
    (hY : E.hasFiniteFlag Q Y) (ho : ∀ ⦃A B : C⦄, P A → Q B → ∀ f : A ⟶ B, f = 0)
    (f : X ⟶ Y) : f = 0 := by
  exact hX.hom_eq_zero (fun _ hA g ↦ hY.hom_eq_zero_of_tgt (fun _ hB ↦ ho hA hB) g) f

/-- Restrict a flag to `P` if its object is left orthogonal to the other factors `Q`
and maps to `Q` extend across each inflation with quotient in `P`. -/
lemma hasFiniteFlag.of_leftOrthogonal (hX : E.hasFiniteFlag (P ⊔ Q) X)
    (horth : Q.leftOrthogonal X)
    (hext : ∀ ⦃S : ShortComplex C⦄, E.Conflation S → P S.X₃ →
      ∀ ⦃Y : C⦄, Q Y → ∀ f : S.X₁ ⟶ Y, ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f) :
    E.hasFiniteFlag P X := by
  refine hX.induction_on (motive := fun Z ↦ Q.leftOrthogonal Z → E.hasFiniteFlag P Z)
    (fun hZ _ ↦ (E.hasFiniteFlag P).prop_of_isZero hZ) ?_ horth
  intro S hS ih h₃ h₂
  rcases h₃ with hP | hQ
  · refine (E.isExtensionClosed_hasFiniteFlag P).prop_X₂ hS (ih ?_) (E.le_hasFiniteFlag P _ hP)
    intro Y f hY
    obtain ⟨g, rfl⟩ := hext hS hP hY f
    rw [h₂ g hY, comp_zero]
  · have : IsIso S.f :=
      KernelFork.IsLimit.isIso_ι _ (E.isKernelCokernelPair S hS).fIsKernel (h₂ S.g hQ)
    exact (E.hasFiniteFlag P).prop_of_iso (asIso S.f)
      (ih (Q.leftOrthogonal.prop_of_iso (asIso S.f).symm h₂))

end TauCeti.ExactStructure
