/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Simple

/-!
# Subquotients of an extension of two simple objects

Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence in an abelian category with `X₁` and `X₃`
simple. By the Jordan–Hölder theorem the simple subquotients of `X₂` are `X₁` and `X₃`. This file
shows that every nonzero subquotient of `X₂`, simple or not, has a nonzero map to `X₁` or to `X₃`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_ne_zero_of_mono_of_epi`: a nonzero quotient of a
  subobject of `X₂` has a nonzero map to `X₁` or to `X₃`.
-/

public section

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- **Subquotients of an extension of two simple objects.** Let `0 → X₁ → X₂ → X₃ → 0` be exact with
`X₁` and `X₃` simple. Every nonzero quotient `Q` of a subobject `M` of `X₂` has a nonzero map to
`X₁` or to `X₃`. -/
theorem CategoryTheory.ShortComplex.ShortExact.exists_ne_zero_of_mono_of_epi
    {S : ShortComplex C} (hS : S.ShortExact) [Simple S.X₁] [Simple S.X₃] {M Q : C} (j : M ⟶ S.X₂)
    [Mono j] (e : M ⟶ Q) [Epi e] (hQ : ¬ IsZero Q) :
    (∃ f : Q ⟶ S.X₁, f ≠ 0) ∨ ∃ f : Q ⟶ S.X₃, f ≠ 0 := by
  have := hS.mono_f
  -- The part `M'` of `M` in `X₁`, and its map to `Q`.
  let u := kernel.ι (j ≫ S.g)
  let ε := u ≫ e
  by_cases hε : cokernel.π ε = 0
  · -- `M' → Q` is an epimorphism, so `M'` is not zero. Hence `M' → X₁` and `M' → Q` are
    -- isomorphisms.
    left
    have : Epi ε := Abelian.epi_of_cokernel_π_eq_zero ε hε
    let l := hS.exact.lift (u ≫ j) (by rw [Category.assoc, kernel.condition])
    have hl : l ≫ S.f = u ≫ j := hS.exact.lift_f _ _
    have : Mono (l ≫ S.f) := hl ▸ inferInstance
    have : Mono l := mono_of_mono l S.f
    have hl0 : l ≠ 0 := fun h ↦ hQ <| IsZero.of_epi_eq_zero ε <| by
      have hu : u = 0 := zero_of_comp_mono j (by rw [← hl, h, zero_comp])
      rw [show ε = u ≫ e from rfl, hu, zero_comp]
    have := isIso_of_mono_of_ne_zero hl0
    have := isIso_of_epi_of_ne_zero fun h : inv l ≫ ε = 0 ↦ hQ (IsZero.of_epi_eq_zero _ h)
    exact ⟨inv (inv l ≫ ε), fun h ↦ hQ <| (IsZero.iff_id_eq_zero Q).2 <| by
      rw [← IsIso.inv_hom_id (inv l ≫ ε), h, zero_comp]⟩
  · -- The cokernel of `M' → Q` is a nonzero quotient of the image of `M` in `X₃`.
    right
    have hg : j ≫ S.g ≠ 0 := fun h ↦ hε <| by
      have : IsIso u := kernel.ι_of_zero h
      exact zero_of_epi_comp (u ≫ e) (cokernel.condition ε)
    have := epi_of_ne_zero_to_simple hg
    let h := Abelian.epiDesc (j ≫ S.g) (e ≫ cokernel.π ε)
      (by rw [← Category.assoc]; exact cokernel.condition ε)
    have hh : (j ≫ S.g) ≫ h = e ≫ cokernel.π ε := Abelian.comp_epiDesc ..
    have : Epi ((j ≫ S.g) ≫ h) := hh ▸ inferInstance
    have := epi_of_epi (j ≫ S.g) h
    have := isIso_of_epi_of_ne_zero fun h0 : h = 0 ↦
      hε (zero_of_epi_comp e (by rw [← hh, h0, comp_zero]))
    exact ⟨cokernel.π ε ≫ inv h, fun h0 ↦ hε (by simpa using h0 =≫ h)⟩
