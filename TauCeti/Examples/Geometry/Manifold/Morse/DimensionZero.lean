/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Morse.Perfect

/-!
# Examples: the Morse polynomial of the empty manifold and of finitely many points

For a Morse function on a compact manifold with critical counts `cⱼ` and Betti numbers `bⱼ` over a
division ring, the strong Morse inequalities say `∑ cⱼ tʲ = ∑ bⱼ tʲ + (1 + t) Q(t)` for a
polynomial `Q` with natural coefficients (`TauCeti.morse_inequalities`), and `Q` is determined by
the counts and the Betti numbers (`TauCeti.forall_criticalCount_eq_bettiNumber_add_coeff_iff`).
This file computes both sides in the two degenerate cases.

* **The empty manifold.** Every function on an empty manifold, of any dimension, has no critical
  points, and the empty space has no homology, so the Morse polynomial, the Betti polynomial and
  `Q` all vanish (`TauCeti.isPerfectMorse_of_isEmpty`).
* **Finitely many isolated points.** On a manifold with `r` points modelled on a zero-dimensional
  space every function is a Morse function whose critical points are all the points, each of
  index `0`, while `H₀` has dimension `r` and the higher homology vanishes. So the Morse polynomial
  and the Betti polynomial are both the constant `r`, and `Q = 0`
  (`TauCeti.isPerfectMorse_iff_finite_of_subsingleton`). The discrete space `Fin r`, with the
  charts of `ChartedSpace.ofDiscreteTopology` on the zero-dimensional model `Fin 0 → ℝ`, is such
  a manifold.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

open Polynomial
open scoped Manifold

universe u

namespace TauCeti.Examples.MorsePolynomialDimensionZero

open TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}
  {k : Type u} [DivisionRing k]

/-! ### The empty manifold -/

section Empty

variable [IsEmpty M]

-- On the empty manifold the Morse polynomial is `0`.
example (j : ℕ) : criticalCount I f j = ((0 : ℕ[X]).coeff j : ℕ∞) := by
  simp [criticalCount_def, Set.eq_empty_of_isEmpty]

-- The Betti polynomial of the empty manifold is `0`.
example (j : ℕ) : bettiNumber k M j = (0 : ℕ[X]).coeff j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [bettiNumber_zero_of_totallyDisconnectedSpace]
  · simp [bettiNumber_eq_zero_of_totallyDisconnectedSpace k M hj]

-- So every function on the empty manifold is perfect: its polynomial `Q` is `0`.
example {Q : ℕ[X]} :
    (∀ j : ℕ, criticalCount I f j = ((bettiNumber k M j + ((1 + X) * Q).coeff j : ℕ) : ℕ∞)) ↔
      Q = 0 :=
  forall_criticalCount_eq_bettiNumber_add_coeff_iff fun j ↦ by
    simp [(isPerfectMorse_of_isEmpty (I := I) (k := k) (f := f)).criticalCount_eq j,
      bettiNumber_def]

end Empty

/-! ### Finitely many isolated points -/

section Points

variable [Subsingleton E] [Finite M]

-- On a manifold with `r` points modelled on a zero-dimensional space, every function has the
-- Morse polynomial `r`: each point is a critical point of index `0`.
example (j : ℕ) : criticalCount I f j = ((C (Nat.card M) : ℕ[X]).coeff j : ℕ∞) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [criticalCount_zero_of_subsingleton, ENat.card_eq_coe_natCard]
  · simp [criticalCount_eq_zero_of_subsingleton hj, hj]

-- Its Betti polynomial is `r` too: `H₀` has one generator for each point and the higher homology
-- vanishes.
example (j : ℕ) : bettiNumber k M j = (C (Nat.card M) : ℕ[X]).coeff j := by
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  rcases eq_or_ne j 0 with rfl | hj
  · simp [bettiNumber_zero_of_totallyDisconnectedSpace]
  · simp [bettiNumber_eq_zero_of_totallyDisconnectedSpace k M hj, hj]

-- So every function on finitely many isolated points is perfect: its polynomial `Q` is `0`.
example {Q : ℕ[X]} :
    (∀ j : ℕ, criticalCount I f j = ((bettiNumber k M j + ((1 + X) * Q).coeff j : ℕ) : ℕ∞)) ↔
      Q = 0 :=
  forall_criticalCount_eq_bettiNumber_add_coeff_iff fun j ↦ by
    simp [((isPerfectMorse_iff_finite_of_subsingleton (I := I) (k := k) (f := f)).2
      ‹_›).criticalCount_eq j, bettiNumber_def]

end Points

/-! ### The discrete space `Fin r` -/

section Fin

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {r : ℕ} {g : Fin r → ℝ}

-- With the charts of a discrete space over the zero-dimensional model `Fin 0 → ℝ`, every function
-- on `Fin r` is a Morse function with `r` critical points of index `0` and none of positive index.
example : IsMorse 𝓘(ℝ, Fin 0 → ℝ) g ∧ criticalCount 𝓘(ℝ, Fin 0 → ℝ) g 0 = r ∧
    ∀ j ≠ 0, criticalCount 𝓘(ℝ, Fin 0 → ℝ) g j = 0 :=
  ⟨isMorse_of_subsingleton, by simp [criticalCount_zero_of_subsingleton],
    fun _ ↦ criticalCount_eq_zero_of_subsingleton⟩

-- Over every division ring, `Fin r` has Betti number `r` in degree `0`.
example (k : Type) [DivisionRing k] : bettiNumber k (Fin r) 0 = r := by
  simp [bettiNumber_zero_of_totallyDisconnectedSpace]

-- So every function on `Fin r` is a perfect Morse function over every division ring.
example (k : Type) [DivisionRing k] : IsPerfectMorse 𝓘(ℝ, Fin 0 → ℝ) k g :=
  isPerfectMorse_iff_finite_of_subsingleton.2 inferInstance

end Fin

end TauCeti.Examples.MorsePolynomialDimensionZero
