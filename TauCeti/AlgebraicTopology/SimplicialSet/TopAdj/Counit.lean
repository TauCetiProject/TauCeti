/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The counit of the realization adjunction on simplices

The counit `|Sing T| ⟶ T` of the adjunction between geometric realization and singular simplicial
sets sends the point of a singular simplex `σ : Δⁿ → T` with barycentric coordinates `w` to `σ w`
(`TopCat.sSetTopAdj_counit_app_toTopObjMk`).
-/

public section

open CategoryTheory Simplicial SSet Convexity

universe u

namespace TopCat

/-- The counit `|Sing T| ⟶ T` evaluates singular simplices: it sends the point of `σ` with
barycentric coordinates `w` to `σ w`. -/
theorem sSetTopAdj_counit_app_toTopObjMk (T : TopCat.{u}) {n : ℕ} (σ : (toSSet.obj T) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    sSetTopAdj.counit.app T (toTopObjMk σ w) = T.toSSetObjEquiv _ σ w := by
  rw [apply_toTopObjMk, Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  rfl

end TopCat
