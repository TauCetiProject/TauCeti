/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the minimum point of a positive definite quadratic map on a convex set

Over a linearly ordered field `𝕜`, a positive definite quadratic map `Q : W → 𝕜` has at most one
minimum point on a convex set (`QuadraticMap.PosDef.subsingleton_isMinOn`). No norm or topology is
involved: at the midpoint `m` of two minimum points `a` and `b`, the parallelogram identity gives
`Q m = (Q a + Q b) / 2 - Q (a - b) / 4`.

For a torus moment map `μ` and the norm square `ν ↦ ⟨ν, K ν⟩` on `𝔤*`, this makes the closest
point to the origin of a convex hull of fixed-point values unique.
-/

public section

open Set

namespace QuadraticMap.PosDef

/-- Only closure under midpoints is needed for uniqueness of a quadratic minimum.
In particular, the feasible set need not contain entire segments. -/
theorem subsingleton_isMinOn_of_midpoints {𝕜 W : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup W] [Module 𝕜 W] {Q : QuadraticMap 𝕜 W 𝕜}
    (hQ : Q.PosDef) {C : Set W} (hC : ∀ a ∈ C, ∀ b ∈ C, (1 / 2 : 𝕜) • (a + b) ∈ C) :
    {a ∈ C | IsMinOn Q C a}.Subsingleton := by
  rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
  have hma : Q a ≤ Q ((1 / 2 : 𝕜) • (a + b)) := hamin (hC a ha b hb)
  have hba : Q b ≤ Q a := hbmin ha
  rw [QuadraticMap.map_smul, smul_eq_mul, QuadraticMap.map_add Q] at hma
  by_contra hne
  have hpos := hQ (a - b) (sub_ne_zero.2 hne)
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
    QuadraticMap.polar_neg_right] at hpos
  nlinarith

/-- **A positive definite quadratic map has at most one minimum point on a convex set.** For a
positive definite quadratic map `Q : W → 𝕜` over a linearly ordered field and a convex set
`C ⊆ W`, `Q` has at most one minimum point on `C`: at the midpoint `m` of two minimum points `a`
and `b`, `Q m = (Q a + Q b) / 2 - Q (a - b) / 4`. -/
theorem subsingleton_isMinOn {𝕜 W : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup W] [Module 𝕜 W] {Q : QuadraticMap 𝕜 W 𝕜} (hQ : Q.PosDef) {C : Set W}
    (hC : Convex 𝕜 C) : {a ∈ C | IsMinOn Q C a}.Subsingleton := by
  refine hQ.subsingleton_isMinOn_of_midpoints fun a ha b hb ↦ ?_
  simpa [smul_add] using
    hC ha hb (by norm_num : (0 : 𝕜) ≤ 1 / 2) (by norm_num : (0 : 𝕜) ≤ 1 / 2) (by norm_num)

end QuadraticMap.PosDef
