/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Approximations by an additive closure

For a map whose approximating object lies in `add M`, right approximation can be tested using
only maps from `M`; the analogous test for left approximations uses maps to `M`. In a linear
category, a finite
spanning family of `Hom(M, N)` therefore gives a right approximation of `N`: take the map from
a finite biproduct of copies of `M` whose components are the generators. Generators of
`Hom(N, M)` give left approximations dually.

Consequently, finite generation of the corresponding Hom modules makes `add M` contravariantly
or covariantly finite. This works over a commutative semiring, without a basis or a freeness
assumption on the Hom modules.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 1.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {M X N : C}

/-- Right approximation by `add M` can be tested using only maps from its generator `M`. -/
theorem isRightApproximation_additiveClosure_iff (f : X ⟶ N) :
    (additiveClosure M).IsRightApproximation f ↔
      additiveClosure M X ∧ ∀ g : M ⟶ N, ∃ h : M ⟶ X, h ≫ f = g := by
  refine ⟨fun hf ↦ ⟨hf.prop, hf.factors (additiveClosure_self M)⟩, ?_⟩
  rintro ⟨hX, hf⟩
  refine ObjectProperty.IsRightApproximation.mk hX fun Y hY g ↦ ?_
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hY
  choose h hh using fun j : Fin n ↦ hf (b j ≫ g)
  refine ⟨∑ j, a j ≫ h j, ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, hh]
  simpa only [Preadditive.sum_comp, Category.assoc, Category.id_comp] using
    congrArg (fun k : Y ⟶ Y ↦ k ≫ g) hab

/-- Left approximation by `add M` can be tested using only maps to its generator `M`. -/
theorem isLeftApproximation_additiveClosure_iff (f : N ⟶ X) :
    (additiveClosure M).IsLeftApproximation f ↔
      additiveClosure M X ∧ ∀ g : N ⟶ M, ∃ h : X ⟶ M, f ≫ h = g := by
  refine ⟨fun hf ↦ ⟨hf.prop, hf.factors (additiveClosure_self M)⟩, ?_⟩
  rintro ⟨hX, hf⟩
  refine ObjectProperty.IsLeftApproximation.mk hX fun Y hY g ↦ ?_
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hY
  choose h hh using fun j : Fin n ↦ hf (g ≫ a j)
  refine ⟨∑ j, h j ≫ b j, ?_⟩
  simp only [Preadditive.comp_sum, ← Category.assoc, hh]
  simpa only [Preadditive.comp_sum, ← Category.assoc, Category.comp_id] using
    congrArg (fun k : Y ⟶ Y ↦ g ≫ k) hab

section Linear

variable (R : Type*) [CommSemiring R] [Linear R C]

/-- The evaluation map of a finite spanning family in `Hom(M, N)` is a right
`add M`-approximation of `N`. -/
theorem isRightApproximation_biproduct_desc_of_span_eq_top {ι : Type*} [Finite ι]
    (g : ι → (M ⟶ N)) (hg : Submodule.span R (Set.range g) = ⊤) :
    (additiveClosure M).IsRightApproximation (biproduct.desc g) := by
  classical
  let := Fintype.ofFinite ι
  refine (isRightApproximation_additiveClosure_iff _).2 ⟨?_, fun f ↦ ?_⟩
  · exact (additiveClosure M).prop_of_isLimit (biproduct.isLimit _) fun _ ↦
      additiveClosure_self M
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (hg ▸ Submodule.mem_top : f ∈ Submodule.span R (Set.range g))
    exact ⟨∑ j, c j • biproduct.ι (fun _ : ι ↦ M) j, by
      simpa only [Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc] using hc⟩

/-- The coevaluation map of a finite spanning family in `Hom(N, M)` is a left
`add M`-approximation of `N`. -/
theorem isLeftApproximation_biproduct_lift_of_span_eq_top {ι : Type*} [Finite ι]
    (g : ι → (N ⟶ M)) (hg : Submodule.span R (Set.range g) = ⊤) :
    (additiveClosure M).IsLeftApproximation (biproduct.lift g) := by
  classical
  let := Fintype.ofFinite ι
  refine (isLeftApproximation_additiveClosure_iff _).2 ⟨?_, fun f ↦ ?_⟩
  · exact (additiveClosure M).prop_of_isLimit (biproduct.isLimit _) fun _ ↦
      additiveClosure_self M
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (hg ▸ Submodule.mem_top : f ∈ Submodule.span R (Set.range g))
    exact ⟨∑ j, c j • biproduct.π (fun _ : ι ↦ M) j, by
      simpa only [Preadditive.comp_sum, Linear.comp_smul, biproduct.lift_π] using hc⟩

/-- A finitely generated `Hom(M, N)` supplies a right approximation of `N` by a finite
biproduct of copies of `M`. -/
theorem exists_isRightApproximation_additiveClosure (M N : C) [Module.Finite R (M ⟶ N)] :
    ∃ (n : ℕ) (f : (⨁ fun _ : Fin n ↦ M) ⟶ N),
      (additiveClosure M).IsRightApproximation f := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M ⟶ N)
  exact ⟨n, biproduct.desc g, isRightApproximation_biproduct_desc_of_span_eq_top R g hg⟩

/-- A finitely generated `Hom(N, M)` supplies a left approximation of `N` by a finite
biproduct of copies of `M`. -/
theorem exists_isLeftApproximation_additiveClosure (M N : C) [Module.Finite R (N ⟶ M)] :
    ∃ (n : ℕ) (f : N ⟶ (⨁ fun _ : Fin n ↦ M)),
      (additiveClosure M).IsLeftApproximation f := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := N ⟶ M)
  exact ⟨n, biproduct.lift g, isLeftApproximation_biproduct_lift_of_span_eq_top R g hg⟩

/-- Finite generation of all Hom modules out of `M` makes `add M` contravariantly finite. -/
theorem isContravariantlyFinite_additiveClosure (M : C) [∀ N : C, Module.Finite R (M ⟶ N)] :
    (additiveClosure M).IsContravariantlyFinite := by
  rw [ObjectProperty.isContravariantlyFinite_iff]
  intro N
  obtain ⟨n, f, hf⟩ := exists_isRightApproximation_additiveClosure R M N
  exact ⟨_, f, hf⟩

/-- Finite generation of all Hom modules into `M` makes `add M` covariantly finite. -/
theorem isCovariantlyFinite_additiveClosure (M : C) [∀ N : C, Module.Finite R (N ⟶ M)] :
    (additiveClosure M).IsCovariantlyFinite := by
  rw [ObjectProperty.isCovariantlyFinite_iff]
  intro N
  obtain ⟨n, f, hf⟩ := exists_isLeftApproximation_additiveClosure R M N
  exact ⟨_, f, hf⟩

end Linear

end TauCeti
