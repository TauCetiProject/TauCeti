/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.FreeAlgebra

import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# The constant term of a graded free algebra

When the free generators are homogeneous, the constant term vanishes on the nonzero
graded pieces. This makes the constant term an augmentation for braided tensor products. If moreover
no nonempty word in the generators has degree zero, then the component of degree zero of an element
is its constant term.
-/

public section

namespace FreeAlgebra

variable {R I G : Type*} [CommSemiring R] [AddMonoid G] [DecidableEq G]

/-- The constant term vanishes on each nonzero graded piece of the free algebra. -/
theorem algebraMapInv_eq_zero_of_mem (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) {n : G} {x : FreeAlgebra R I}
    (hn : n ≠ 0) (hx : x ∈ 𝒯 n) : algebraMapInv x = 0 := by
  rw [TauCeti.GradedAlgebra.grade_eq_wordSpan 𝒯 (ι R) deg (adjoin_range_ι R I) hι] at hx
  exact algebraMapInv.eq_zero_of_mem_wordSpan (e := ι R) (by simp) hn hx

/-- If the free generators are homogeneous and no nonempty word in them has degree zero, then the
component of degree zero of an element of the free algebra is its constant term. -/
theorem decompose_zero_eq_algebraMap {𝒯 : G → Submodule R (FreeAlgebra R I)} [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i))
    (hdeg : ∀ l : List I, (l.map deg).sum = 0 → l = []) (x : FreeAlgebra R I) :
    (DirectSum.decompose 𝒯 x 0 : FreeAlgebra R I) = algebraMap R _ (algebraMapInv x) := by
  suffices h : GradedAlgebra.proj 𝒯 0 =
      Algebra.linearMap R _ ∘ₗ (algebraMapInv : FreeAlgebra R I →ₐ[R] R).toLinearMap by
    simpa [GradedAlgebra.proj_apply] using DFunLike.congr_fun h x
  refine (basisFreeMonoid R I).ext fun w ↦ ?_
  have hw : (w.toList.map (ι R)).prod ∈ 𝒯 (w.toList.map deg).sum :=
    SetLike.list_prod_map_mem_graded _ _ _ fun i _ ↦ hι i
  simp only [TauCeti.basisFreeMonoid_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    GradedAlgebra.proj_apply]
  by_cases h : (w.toList.map deg).sum = 0
  · rw [hdeg _ h, List.map_nil, List.prod_nil,
      DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded 𝒯), map_one,
      Algebra.linearMap_apply, map_one]
  · rw [DirectSum.decompose_of_mem_ne _ hw h, algebraMapInv_eq_zero_of_mem 𝒯 hι h hw, map_zero]

end FreeAlgebra
