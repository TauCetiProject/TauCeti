/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Maps with projective image

A nonzero linear map from an indecomposable module is injective
if its image is projective. This criterion rules out nonzero radical endomorphisms of
`Ae` in the construction of heredity ideals.
-/

public section

namespace TauCeti

variable {A : Type*} [Ring A]

/-- A nonzero linear map from an indecomposable module is injective
if its image is projective. No finite generation hypothesis is required. -/
theorem IsIndecomposableModule.injective_of_projective_range {P : Type*} [AddCommGroup P]
    [Module A P] (hP : IsIndecomposableModule A P)
    {N : Type*} [AddCommGroup N] [Module A N] {f : P →ₗ[A] N} (hf : f ≠ 0)
    [Module.Projective A (LinearMap.range f)] :
    Function.Injective f := by
  have : Nontrivial (LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hf)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hb : Function.Bijective s := hP.bijective_of_bijective_comp (g := f.rangeRestrict)
    (by rw [hs]; exact Function.bijective_id)
  rw [← LinearMap.injective_rangeRestrict_iff]
  exact Function.Injective.of_comp_right (g := s)
    (by rw [← LinearMap.coe_comp, hs]; exact Function.injective_id) hb.2

end TauCeti
