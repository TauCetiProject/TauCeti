/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Factoring the identity of a line

Over a division ring, a nonzero linear map sends some line isomorphically onto its
image. Splitting the inclusion of that image factors the identity of the regular
module through the given map, even in infinite dimension.
-/

public section

namespace LinearMap

/-- The identity on a line factors through every nonzero linear map of vector spaces. -/
theorem exists_comp_eq_id_of_ne_zero {D Y Z : Type*} [DivisionRing D]
    [AddCommMonoid Y] [Module D Y] [AddCommMonoid Z] [Module D Z]
    (g : Y →ₗ[D] Z) (hg : g ≠ 0) :
    ∃ (i : D →ₗ[D] Y) (p : Z →ₗ[D] D), p ∘ₗ g ∘ₗ i = id := by
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := DFunLike.ne_iff.mp hg
  refine ⟨toSpanSingleton D Y y, ?_⟩
  rw [comp_toSpanSingleton]
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup D
  exact exists_leftInverse_of_injective _ (ker_toSpanSingleton D hy)

end LinearMap
