/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-!
# The analytic genus of a complex torus

Let `L` be a lattice in `ℂ` and `X = ℂ / L` the complex torus. The holomorphic `1`-forms on `X`
are the multiples of `dz`, so `h⁰(K) = 1`
(`TauCeti.RiemannSurface.finrank_holomorphicOneForms_torus`), and on a compact connected Riemann
surface `h⁰(K) = g_an` (`TauCeti.RiemannSurface.finrank_holomorphicOneForms_eq_analyticGenus`).
So the analytic genus `g_an = dim H¹(X, 𝒪)` of `X` is `1`.

This is a separate file so that `Differential/Torus/Basic.lean` does not depend on Serre duality.

## Main results

* `TauCeti.RiemannSurface.analyticGenus_torus`: `g_an(ℂ / L) = 1`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §17.
-/

public section

namespace TauCeti.RiemannSurface

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **`g_an = 1` on a complex torus**: the analytic genus `dim H¹(𝒪)` of `ℂ / L` is `h⁰(K) = 1`. -/
@[simp]
theorem analyticGenus_torus : analyticGenus (AddAction.orbitRel.Quotient L ℂ) = 1 := by
  rw [← finrank_holomorphicOneForms_eq_analyticGenus, finrank_holomorphicOneForms_torus]

end TauCeti.RiemannSurface
