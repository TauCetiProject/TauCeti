/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifting sections by a cohomology dimension comparison

In a short exact sequence of sheaves of modules over a field, global sections of the quotient
lift if the map on first cohomology from the first sheaf to the middle sheaf is surjective
and the two cohomology groups have the same finite dimension. The map is then injective,
so the connecting map vanishes. Vanishing of the quotient's first cohomology is sufficient
for the first cohomology map to be surjective.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {S : ShortComplex X.Modules}

/-- Global sections of `M₃` lift to `M₂` in a short exact sequence if the first cohomology groups
of `M₁` and `M₂` have the same finite dimension over the base field and the induced map on
first cohomology is surjective. -/
theorem sections_surjective_of_finrank_cohomology_one_eq
    (hS : S.ShortExact) [FiniteDimensional k (Cohomology S.X₁ 1)]
    (hdim : Module.finrank k (Cohomology S.X₁ 1) = Module.finrank k (Cohomology S.X₂ 1))
    (hsurj : Function.Surjective (cohomologyMapBaseLinear k X S.f 1)) :
    Function.Surjective (S.g.app ⊤) := by
  have := FiniteDimensional.of_surjective (cohomologyMapBaseLinear k X S.f 1) hsurj
  have hinj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  have hδ : cohomologyδBaseLinear k X hS 0 1 rfl = 0 := by
    ext x
    apply hinj
    simpa only [LinearMap.zero_apply, map_zero, coe_cohomologyMapBaseLinear,
      cohomologyδBaseLinear_apply] using
      (exact_cohomologyδ_cohomologyMap hS 0 1 rfl _).mpr ⟨x, rfl⟩
  have hg : Function.Surjective (cohomologyMap S.g 0) := by
    rw [← coe_cohomologyMapBaseLinear k X]
    exact (LinearMap.surjective_iff_eq_zero_of_exact
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS 0)).mpr hδ
  intro y
  obtain ⟨x, hx⟩ := hg ((cohomologyZeroEquiv S.X₃).symm y)
  exact ⟨cohomologyZeroEquiv S.X₂ x, by
    rw [← cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]⟩

end AlgebraicGeometry.Scheme.Modules
