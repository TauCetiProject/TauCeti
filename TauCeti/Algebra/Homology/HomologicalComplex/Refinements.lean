/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Refinements

/-!
# Lifting pairs along a quasi-isomorphism, up to refinements

Let `φ : K ⟶ L` be a morphism of homological complexes in an abelian category, and let
`i ⟶ j ⟶ k ⟶ l` be consecutive degrees. The map `H_j(φ)` is an epimorphism and `H_k(φ)` is a
monomorphism exactly when every pair `(x, y)`, consisting of a cycle `x` of `K` in degree `k` and
an element `y` of `L` in degree `j` with `φ x = d y`, can be written `x = d x'`,
`y = φ x' + d y'`, up to refinements
(`HomologicalComplex.epi_and_mono_homologyMap_iff_up_to_refinements`). Such pairs are, up to sign,
the cycles of the mapping cone of `φ`, and the condition says that they are boundaries.

This combines Mathlib's separate criteria
`HomologicalComplex.epi_homologyMap_iff_up_to_refinements` and
`HomologicalComplex.mono_homologyMap_iff_up_to_refinements` in the form needed to lift along a
quasi-isomorphism one degree at a time.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c} (φ : K ⟶ L)

/-- In consecutive degrees `i ⟶ j ⟶ k ⟶ l`, a morphism `φ : K ⟶ L` induces an epimorphism on
`H_j` and a monomorphism on `H_k` exactly when, up to refinements, every pair of a cycle `x` of
`K` in degree `k` and a `y` in `L` of degree `j` with `φ x = d y` is of the form `x = d x'`,
`y = φ x' + d y'`. -/
theorem epi_and_mono_homologyMap_iff_up_to_refinements (i j k l : ι) (hi : c.prev j = i)
    (hj : c.next j = k) (hk : c.prev k = j) (hl : c.next k = l) :
    Epi (homologyMap φ j) ∧ Mono (homologyMap φ k) ↔
      ∀ ⦃A : C⦄ (x : A ⟶ K.X k) (_ : x ≫ K.d k l = 0) (y : A ⟶ L.X j)
        (_ : x ≫ φ.f k = y ≫ L.d j k),
        ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (x' : A' ⟶ K.X j) (y' : A' ⟶ L.X i),
          π ≫ x = x' ≫ K.d j k ∧ π ≫ y = x' ≫ φ.f j + y' ≫ L.d i j := by
  rw [epi_homologyMap_iff_up_to_refinements φ i j k hi hj,
    mono_homologyMap_iff_up_to_refinements φ j k l hk hl]
  refine ⟨fun ⟨he, hm⟩ A x hx y hxy ↦ ?_, fun h ↦ ⟨fun A y hy ↦ ?_, fun A x hx y hxy ↦ ?_⟩⟩
  · -- Lift `x` to `x₁`; then `y - φ x₁` is a cycle, homologous to the image of a cycle `x₂`.
    obtain ⟨A₁, π₁, _, x₁, hx₁⟩ := hm x hx y hxy
    obtain ⟨A₂, π₂, _, x₂, hx₂, y', hy'⟩ := he (π₁ ≫ y - x₁ ≫ φ.f j) (by
      simp [Preadditive.sub_comp, ← hxy, ← reassoc_of% hx₁])
    refine ⟨A₂, π₂ ≫ π₁, inferInstance, π₂ ≫ x₁ + x₂, y', ?_, ?_⟩
    · simp [Preadditive.add_comp, hx₂, hx₁]
    · rw [Preadditive.comp_sub, sub_eq_iff_eq_add] at hy'
      rw [Category.assoc, hy', Preadditive.add_comp, Category.assoc]
      abel
  · obtain ⟨A', π, _, x', y', hx', hy'⟩ := h 0 (by simp) y (by simp [hy])
    exact ⟨A', π, inferInstance, x', by simpa using hx'.symm, y', hy'⟩
  · obtain ⟨A', π, _, x', _, hx', _⟩ := h x hx y hxy
    exact ⟨A', π, inferInstance, x', hx'⟩

end HomologicalComplex
