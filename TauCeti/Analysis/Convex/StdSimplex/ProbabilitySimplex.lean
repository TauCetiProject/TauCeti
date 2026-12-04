/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Analysis.Convex.StdSimplex.Faces
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# The probability simplex

The probability simplex `TauCeti.simplex ι` is the set of weight vectors of
`Convexity.StdSimplex ℝ ι` in `ι → ℝ`, the nonnegative vectors of sum `1`. Its points are the
probability distributions, or mixed strategies, over `ι`.

## Main results

* `TauCeti.mem_simplex_iff`: the simplex consists of the nonnegative vectors of sum `1`.
* `TauCeti.convex_simplex`, `TauCeti.isCompact_simplex`: the simplex is convex, and compact over
  a finite type.
* `TauCeti.single_mem_simplex` and `TauCeti.const_inv_card_mem_simplex`: the pure strategies
  and the uniform strategy lie in the simplex.
-/

public section

open Finset Convexity

namespace TauCeti

variable {ι : Type*}

variable (ι) in
/-- The probability simplex in `ι → ℝ`, the weight vectors of `Convexity.StdSimplex ℝ ι`. Its
points are the mixed strategies over the actions `ι`. -/
def simplex : Set (ι → ℝ) :=
  Set.range fun p : StdSimplex ℝ ι ↦ ⇑p.weights

variable (ι) in
/-- The probability simplex is the set of weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem simplex_def : simplex ι = Set.range fun p : StdSimplex ℝ ι ↦ ⇑p.weights := (rfl)

/-- A vector is a mixed strategy exactly when its coordinates are nonnegative and sum to `1`. -/
@[simp]
theorem mem_simplex_iff [Fintype ι] {p : ι → ℝ} :
    p ∈ simplex ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  StdSimplex.mem_range_toFun_comp_weights_iff

/-- The uniform vector is a mixed strategy on a finite nonempty action type. -/
theorem const_inv_card_mem_simplex [Fintype ι] [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ simplex ι := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mem_simplex_iff.mpr ⟨fun _ ↦ by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]⟩

variable (ι) in
/-- The probability simplex is convex. -/
theorem convex_simplex : Convex ℝ (simplex ι) :=
  StdSimplex.convex_range_toFun_comp_weights ℝ ι

variable (ι) in
/-- The probability simplex over finitely many actions is compact. -/
theorem isCompact_simplex [Finite ι] : IsCompact (simplex ι) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The pure strategy playing `i` is a mixed strategy. -/
theorem single_mem_simplex [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ simplex ι :=
  StdSimplex.pi_single_mem_range_toFun_comp_weights i

variable (ι) in
/-- There is a mixed strategy as soon as there is an action. -/
theorem simplex_nonempty [Nonempty ι] : (simplex ι).Nonempty :=
  Set.range_nonempty _

end TauCeti
