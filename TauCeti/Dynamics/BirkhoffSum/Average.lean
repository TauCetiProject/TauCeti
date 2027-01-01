/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Dynamics.BirkhoffSum.Basic

/-!
# Identities, a limit and convex sets for Birkhoff averages

Complements `Mathlib.Dynamics.BirkhoffSum.Average` with function-level and pointwise expressions
for `birkhoffAverage`, its value at periodic points, a reindexed form of its pointwise limit, the
fact that Birkhoff averages of positive length of points of a convex set stay in that set, and the
action of an affine self-map of a convex set on Birkhoff averages of positive length, requiring no
normed structure or measure theory. By definition `birkhoffAverage R T f n x` carries the factor
`(n : R)⁻¹`, so it is `0` when `n` vanishes in `R`.
An affine self-map of a convex set `K` is a map `T : K → K` with
`T (a • x + b • y) = a • T x + b • T y` in `E` for `x, y ∈ K` and `a, b ≥ 0` with `a + b = 1`,
as in `TauCeti.Analysis.Convex.AffineOn`.

## Main results

* `TauCeti.birkhoffAverage_eq_smul_sum_comp_iterate` — expresses `birkhoffAverage R T f n` as
  `(n : R)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k]`.
* `TauCeti.birkhoffAverage_apply_eq_sum_smul` — expresses `birkhoffAverage R T f n x` as
  `∑ k ∈ Finset.range n, (n : R)⁻¹ • f (T^[k] x)`.
* `TauCeti.tendsto_inv_add_smul_birkhoffSum` — if the Birkhoff averages over `ℝ` at `x` converge, so
  do the Birkhoff sums `birkhoffSum T f M x` divided by `M + N` instead of `M`.
* `Function.IsPeriodicPt.birkhoffAverage_mul` — at a point of period `m`, the Birkhoff averages
  of length `m * n` with `(n : R) ≠ 0` are all the average over one period.
* `Convex.birkhoffAverage_mem` — if `g (f^[k] x)` lies in a convex set `C` for every `k < n` and
  `n ≠ 0`, then `birkhoffAverage 𝕜 f g n x ∈ C`.
* `TauCeti.apply_birkhoffAverage_of_affine` — an affine self-map `T` of a convex set sends the
  Birkhoff average of length `n ≠ 0` of the orbit of `x` to that of the orbit of `T x`.
-/

public section

open Filter Topology

namespace TauCeti

/-- Function-level formula for a Birkhoff average as a scaled sum of composed iterates. -/
theorem birkhoffAverage_eq_smul_sum_comp_iterate {R Ω M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (T : Ω → Ω) (f : Ω → M) (n : ℕ) :
    birkhoffAverage R T f n = (n : R)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k] := by
  ext x
  simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]

/-- Pointwise formula for a Birkhoff average as a sum of the orbit values with the equal weights
`(n : R)⁻¹`. -/
theorem birkhoffAverage_apply_eq_sum_smul {R Ω M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (T : Ω → Ω) (f : Ω → M) (n : ℕ) (x : Ω) :
    birkhoffAverage R T f n x = ∑ k ∈ Finset.range n, (n : R)⁻¹ • f (T^[k] x) := by
  rw [birkhoffAverage, birkhoffSum, Finset.smul_sum]

/-- If the Birkhoff averages of `f` over `ℝ` at `x` converge to `c`, so do the Birkhoff sums
`birkhoffSum T f M x` divided by `M + N` for a fixed `N`. -/
theorem tendsto_inv_add_smul_birkhoffSum {Ω M : Type*} [AddCommMonoid M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousSMul ℝ M] {T : Ω → Ω} {f : Ω → M} {x : Ω} {c : M} (N : ℕ)
    (hf : Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((n + N : ℕ) : ℝ)⁻¹ • birkhoffSum T f n x) atTop (𝓝 c) := by
  have h := (tendsto_natCast_div_add_atTop (N : ℝ)).smul hf
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffSum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [birkhoffAverage, smul_smul, Nat.cast_add]
  congr 1
  field_simp

/-- At a point of period `m`, the Birkhoff average of length `m * n`, for `(n : R) ≠ 0`, is the
Birkhoff average over one period. If `(n : R) = 0`, the average of length `m * n` is `0`, because
its factor `((m * n : ℕ) : R)⁻¹` is. -/
theorem _root_.Function.IsPeriodicPt.birkhoffAverage_mul {R α M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] {f : α → α} {m : ℕ} {x : α} (hx : Function.IsPeriodicPt f m x)
    (g : α → M) {n : ℕ} (hn : (n : R) ≠ 0) :
    birkhoffAverage R f g (m * n) x = birkhoffAverage R f g m x := by
  rw [birkhoffAverage, ← birkhoffSum_iterate_birkhoffSum, hx.birkhoffSum_eq, Nat.mul_comm m n]
  simp [birkhoffAverage, ← Nat.cast_smul_eq_nsmul R, mul_smul, hn]

end TauCeti

/-- A Birkhoff average of points of a convex set lies in that set: if `g (f^[k] x) ∈ C` for every
`k < n` and `n ≠ 0`, then `birkhoffAverage 𝕜 f g n x ∈ C`. -/
theorem Convex.birkhoffAverage_mem {𝕜 E α : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {C : Set E} (hC : Convex 𝕜 C)
    {f : α → α} {g : α → E} {n : ℕ} (hn : n ≠ 0) {x : α} (h : ∀ k < n, g (f^[k] x) ∈ C) :
    birkhoffAverage 𝕜 f g n x ∈ C := by
  rw [TauCeti.birkhoffAverage_apply_eq_sum_smul]
  exact hC.sum_mem (fun _ _ ↦ by positivity) (by simp [Nat.cast_ne_zero.2 hn])
    fun k hk ↦ h k (Finset.mem_range.1 hk)

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : Set E} {hKc : Convex 𝕜 K}

/-- An affine self-map `T` of a convex set `K`, one satisfying the two-point identity `haff`,
sends the Birkhoff average of the orbit of `x` to the Birkhoff average of the orbit of `T x`: if
`y = birkhoffAverage 𝕜 T (↑) n x` with `n ≠ 0`, then `T y = birkhoffAverage 𝕜 T (↑) n (T x)`. -/
theorem apply_birkhoffAverage_of_affine {T : K → K}
    (haff : ∀ (x y : K) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T x : E) + b • (T y : E))
    {n : ℕ} (hn : n ≠ 0) {x y : K} (hy : (y : E) = birkhoffAverage 𝕜 T Subtype.val n x) :
    (T y : E) = birkhoffAverage 𝕜 T Subtype.val n (T x) := by
  rw [← birkhoffAverage_comp_apply, birkhoffAverage_apply_eq_sum_smul]
  simp only [Function.comp_apply]
  exact apply_eq_sum_smul_of_affine haff _ (fun _ _ ↦ by positivity)
    (by simp [Nat.cast_ne_zero.2 hn]) (hy.trans (birkhoffAverage_apply_eq_sum_smul ..))

end TauCeti
