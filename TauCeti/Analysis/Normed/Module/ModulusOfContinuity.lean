/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# The modulus of continuity

The modulus of continuity of a map `f` between pseudometric spaces is
`ω(f, δ) = sup {dist (f x) (f y) | dist x y ≤ δ}`, a real number for a continuous map on a compact
space. It measures uniform continuity quantitatively, and is the scale in which the rates of
polynomial approximation (Jackson's theorem, the rate of the Bernstein polynomials) are stated.
For a continuous map on a compact convex subset of a real normed space it grows at most
linearly: `ω(f, l δ) ≤ (1 + l) ω(f, δ)` for `l ≥ 0`.

The file also bounds the oscillation of a bounded function in terms of a pair `δ`, `η` as in
the definition of uniform continuity. Let `g` be a function from a pseudometric space to a
normed group, bounded in norm by `M`, which moves by less than `η` over distances less than `δ`
(the shape of `Metric.uniformContinuous_iff`). Then
`‖g a - g b‖ ≤ η + 2 M min(1, dist a b / δ)` for all `a` and `b`. The second term is a
continuous function of `dist a b` vanishing at `0`, which makes this the standard pointwise
input of approximate-identity arguments: integrating it against a kernel concentrating at the
origin leaves only `η`.

The weighted variant bounds `‖c • g a - g b‖` for a real scalar `|c| ≤ H`, adding the cost
`M |c - 1|` of the weight differing from one.

## Main declarations

* `TauCeti.modulusOfContinuity`: the modulus of continuity `ω(f, δ)`.
* `TauCeti.dist_le_modulusOfContinuity`, `TauCeti.modulusOfContinuity_le_iff`: its defining
  property for a continuous map on a compact space.
* `TauCeti.modulusOfContinuity_natCast_mul_le`, `TauCeti.modulusOfContinuity_mul_le`: the bounds
  `ω(f, m δ) ≤ m ω(f, δ)` and `ω(f, l δ) ≤ (1 + l) ω(f, δ)` on a compact convex domain.
* `Convex.dist_le_one_add_sq_mul_modulusOfContinuity`: the quadratic bound
  `dist (f x) (f y) ≤ (1 + (d / δ)²) ω(f, δ)` for `δ > 0` and `dist x y ≤ d` on a compact
  convex domain.
* `TauCeti.tendsto_modulusOfContinuity`: `ω(f, δ) → 0` as `δ → 0` on a compact space.
* `TauCeti.norm_sub_le_add_mul_min_dist_div`: the oscillation bound from a uniform-continuity
  pair `δ`, `η`.
* `TauCeti.norm_smul_sub_le_add_mul_min_dist_div`: its weighted variant.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), §2.1.3 and Theorem 2.1.2.
-/

public section

open Filter Topology

namespace TauCeti

variable {X E : Type*} [PseudoMetricSpace X]

/-- A function bounded in norm by `M` which moves by less than `η` over distances less than `δ`
satisfies `‖g a - g b‖ ≤ η + 2 M min(1, dist a b / δ)` for all `a` and `b`. -/
theorem norm_sub_le_add_mul_min_dist_div [SeminormedAddCommGroup E] {g : X → E} {M : ℝ}
    (hgM : ∀ x, ‖g x‖ ≤ M) {δ η : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ ⦃a b : X⦄, dist a b < δ → dist (g a) (g b) < η) (a b : X) :
    ‖g a - g b‖ ≤ η + 2 * M * min 1 (dist a b / δ) := by
  by_cases hab : dist a b < δ
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hgM a)
    have : 0 ≤ min 1 (dist a b / δ) := le_min zero_le_one (by positivity)
    have := hgδ hab
    rw [dist_eq_norm] at this
    nlinarith
  · rw [min_eq_left ((one_le_div hδ).2 (not_lt.1 hab))]
    -- `η` is positive, as `g` moves by less than `η` from `b` to itself.
    have hη : 0 < η := by simpa using hgδ (a := b) (b := b) (by simpa using hδ)
    linarith [norm_sub_le (g a) (g b), hgM a, hgM b]

/-- The weighted form of `norm_sub_le_add_mul_min_dist_div`: for a real scalar `c` with
`|c| ≤ H`, `‖c • g a - g b‖ ≤ H η + (2 H M min(1, dist a b / δ) + M |c - 1|)`. -/
theorem norm_smul_sub_le_add_mul_min_dist_div [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {M : ℝ} (hgM : ∀ x, ‖g x‖ ≤ M) {δ η : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ ⦃a b : X⦄, dist a b < δ → dist (g a) (g b) < η) {c H : ℝ} (hcH : |c| ≤ H)
    (a b : X) :
    ‖c • g a - g b‖ ≤ H * η + (2 * H * M * min 1 (dist a b / δ) + M * |c - 1|) := by
  have hH : 0 ≤ H := (abs_nonneg _).trans hcH
  have hsplit : c • g a - g b = c • (g a - g b) + (c - 1) • g b := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |c| * ‖g a - g b‖ ≤ H * (η + 2 * M * min 1 (dist a b / δ)) :=
    mul_le_mul hcH (norm_sub_le_add_mul_min_dist_div hgM hδ hgδ a b) (norm_nonneg _) hH
  have h2 : |c - 1| * ‖g b‖ ≤ M * |c - 1| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hgM b) (abs_nonneg _)
  nlinarith

/-! ### The modulus of continuity -/

section Modulus

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The modulus of continuity `ω(f, δ)` of a map between pseudometric spaces: the supremum of
`dist (f x) (f y)` over the pairs of points with `dist x y ≤ δ`. For a continuous map on a compact
space this set of reals is bounded (`TauCeti.dist_le_modulusOfContinuity`); for `δ < 0` it is
empty and `ω(f, δ) = 0`. If the set is unbounded (for instance for a map on a noncompact space
that is not uniformly continuous), `sSup` takes the junk value `0`, so the API is meaningful for
continuous maps on compact spaces. -/
noncomputable def modulusOfContinuity (f : X → Y) (δ : ℝ) : ℝ :=
  sSup {d | ∃ x y, dist x y ≤ δ ∧ d = dist (f x) (f y)}

theorem modulusOfContinuity_def (f : X → Y) (δ : ℝ) :
    modulusOfContinuity f δ = sSup {d | ∃ x y, dist x y ≤ δ ∧ d = dist (f x) (f y)} :=
  (rfl)

theorem modulusOfContinuity_nonneg (f : X → Y) (δ : ℝ) : 0 ≤ modulusOfContinuity f δ :=
  Real.sSup_nonneg (by rintro _ ⟨x, y, -, rfl⟩; exact dist_nonneg)

/-- A nonnegative bound on `dist (f x) (f y)` for all pairs with `dist x y ≤ δ` bounds
`ω(f, δ)`. -/
theorem modulusOfContinuity_le {f : X → Y} {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, dist x y ≤ δ → dist (f x) (f y) ≤ C) : modulusOfContinuity f δ ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, y, hxy, rfl⟩; exact h x y hxy) hC

theorem modulusOfContinuity_of_neg (f : X → Y) {δ : ℝ} (hδ : δ < 0) :
    modulusOfContinuity f δ = 0 :=
  (modulusOfContinuity_le le_rfl fun _ _ hxy ↦
    absurd (hδ.trans_le dist_nonneg) hxy.not_gt).antisymm (modulusOfContinuity_nonneg f δ)

/-- A continuous map sends points at distance `0` to points at distance `0`, so `ω(f, 0) = 0`. -/
@[simp]
theorem modulusOfContinuity_zero (f : C(X, Y)) : modulusOfContinuity f 0 = 0 :=
  (modulusOfContinuity_le le_rfl fun _ _ hxy ↦
    (Metric.inseparable_iff.1 ((Metric.inseparable_iff.2 (hxy.antisymm dist_nonneg)).map
      f.continuous)).le).antisymm (modulusOfContinuity_nonneg f 0)

/-- For a continuous map on a compact space, `dist (f x) (f y) ≤ ω(f, δ)` whenever
`dist x y ≤ δ`. -/
theorem dist_le_modulusOfContinuity [CompactSpace X] (f : C(X, Y)) {x y : X} {δ : ℝ}
    (h : dist x y ≤ δ) : dist (f x) (f y) ≤ modulusOfContinuity f δ := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (isCompact_range f.continuous).isBounded
  exact le_csSup ⟨C, by rintro _ ⟨x, y, -, rfl⟩; exact hC ⟨x, rfl⟩ ⟨y, rfl⟩⟩ ⟨x, y, h, rfl⟩

/-- For a continuous map on a compact space and `0 ≤ C`, `ω(f, δ) ≤ C` if and only if
`dist (f x) (f y) ≤ C` whenever `dist x y ≤ δ`. -/
theorem modulusOfContinuity_le_iff [CompactSpace X] (f : C(X, Y)) {δ C : ℝ} (hC : 0 ≤ C) :
    modulusOfContinuity f δ ≤ C ↔ ∀ x y, dist x y ≤ δ → dist (f x) (f y) ≤ C :=
  ⟨fun h _ _ hxy ↦ (dist_le_modulusOfContinuity f hxy).trans h, modulusOfContinuity_le hC⟩

theorem modulusOfContinuity_mono [CompactSpace X] (f : C(X, Y)) :
    Monotone (modulusOfContinuity f) := fun _ _ h ↦
  modulusOfContinuity_le (modulusOfContinuity_nonneg _ _) fun _ _ hxy ↦
    dist_le_modulusOfContinuity f (hxy.trans h)

/-- A continuous map on a compact space is uniformly continuous: `ω(f, δ) → 0` as `δ → 0`. -/
theorem tendsto_modulusOfContinuity [CompactSpace X] (f : C(X, Y)) :
    Tendsto (modulusOfContinuity f) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds_nhds.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  rw [abs_of_nonneg (modulusOfContinuity_nonneg _ _)]
  exact (modulusOfContinuity_le (half_pos hε).le fun x y hxy ↦
    (h (hxy.trans_lt ((le_abs_self δ).trans_lt hδ))).le).trans_lt (half_lt_self hε)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- On a compact convex domain, `ω(f, m δ) ≤ m ω(f, δ)` for every natural number `m`: a segment of
length at most `m δ` splits into `m` segments of length at most `δ`. -/
theorem modulusOfContinuity_natCast_mul_le (hs : Convex ℝ s) [CompactSpace s] (f : C(s, Y))
    (m : ℕ) (δ : ℝ) : modulusOfContinuity f (m * δ) ≤ m * modulusOfContinuity f δ := by
  refine modulusOfContinuity_le (by have := modulusOfContinuity_nonneg f δ; positivity)
    fun x y hxy ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, zero_mul] at hxy ⊢
    exact (dist_le_modulusOfContinuity f hxy).trans_eq (modulusOfContinuity_zero f)
  -- The points `p k = lineMap x y (min (k / m) 1)` run from `x` to `y` in steps of
  -- length `dist x y / m`.
  have ht (k : ℕ) : min ((k : ℝ) / m) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  let p (k : ℕ) : s := ⟨AffineMap.lineMap (x : E) y (min ((k : ℝ) / m) 1),
    hs.lineMap_mem x.property y.property (ht k)⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : p 0 = x := by ext; simp [p]
  have hpm : p m = y := by ext; simp [p, hm'.ne']
  have hstep (k : ℕ) (hk : k < m) : dist (p k) (p (k + 1)) ≤ δ := by
    have hk0 : (k : ℝ) / m ≤ 1 := (div_le_one hm').2 (by exact_mod_cast hk.le)
    have hk1 : ((k + 1 : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm').2 (by exact_mod_cast hk)
    -- Consecutive parameters are `1 / m` apart, and `dist x y ≤ m δ`.
    have hd : dist ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) = 1 / m := by
      simp [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm']
    have hxy' : dist (x : E) y ≤ m * δ := by rwa [Subtype.dist_eq] at hxy
    calc dist (p k) (p (k + 1))
        = dist ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) * dist (x : E) y := by
          rw [Subtype.dist_eq, dist_lineMap_lineMap, min_eq_left hk0, min_eq_left hk1]
      _ = dist (x : E) y / m := by rw [hd, one_div_mul_eq_div]
      _ ≤ δ := (div_le_iff₀ hm').2 (by linarith)
  calc dist (f x) (f y) = dist (f (p 0)) (f (p m)) := by rw [hp0, hpm]
    _ ≤ ∑ k ∈ Finset.range m, dist (f (p k)) (f (p (k + 1))) :=
      dist_le_range_sum_dist (fun k ↦ f (p k)) m
    _ ≤ ∑ _k ∈ Finset.range m, modulusOfContinuity f δ :=
      Finset.sum_le_sum fun k hk ↦
        dist_le_modulusOfContinuity f (hstep k (Finset.mem_range.1 hk))
    _ = m * modulusOfContinuity f δ := by simp

/-- On a compact convex domain, `ω(f, l δ) ≤ (1 + l) ω(f, δ)` for every `l ≥ 0`. -/
theorem modulusOfContinuity_mul_le (hs : Convex ℝ s) [CompactSpace s] (f : C(s, Y)) {l : ℝ}
    (hl : 0 ≤ l) (δ : ℝ) : modulusOfContinuity f (l * δ) ≤ (1 + l) * modulusOfContinuity f δ := by
  have hω := modulusOfContinuity_nonneg f δ
  rcases le_or_gt δ 0 with hδ | hδ
  · grw [modulusOfContinuity_mono f (mul_nonpos_of_nonneg_of_nonpos hl hδ),
      modulusOfContinuity_zero]
    positivity
  -- Compare with the natural number `m = ⌊l⌋₊ + 1`, which satisfies `l ≤ m ≤ 1 + l`.
  have hlm : l ≤ ((⌊l⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one l).le
  have hm1 : ((⌊l⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + l := by push_cast; linarith [Nat.floor_le hl]
  calc modulusOfContinuity f (l * δ)
      ≤ modulusOfContinuity f ((⌊l⌋₊ + 1 : ℕ) * δ) :=
        modulusOfContinuity_mono f (mul_le_mul_of_nonneg_right hlm hδ.le)
    _ ≤ ((⌊l⌋₊ + 1 : ℕ) : ℝ) * modulusOfContinuity f δ :=
        modulusOfContinuity_natCast_mul_le hs f _ δ
    _ ≤ (1 + l) * modulusOfContinuity f δ := mul_le_mul_of_nonneg_right hm1 hω

/-- On a compact convex domain, `dist (f x) (f y) ≤ (1 + (d / δ)²) ω(f, δ)` for every `δ > 0` and
every bound `d` of `dist x y`. -/
theorem _root_.Convex.dist_le_one_add_sq_mul_modulusOfContinuity
    (hs : Convex ℝ s) [CompactSpace s] (f : C(s, Y))
    {δ d : ℝ} (hδ : 0 < δ) {x y : s} (h : dist x y ≤ d) :
    dist (f x) (f y) ≤ (1 + (d / δ) ^ 2) * modulusOfContinuity f δ := by
  have hω := modulusOfContinuity_nonneg f δ
  rcases le_total d δ with hd | hd
  · exact (dist_le_modulusOfContinuity f (h.trans hd)).trans
      (le_mul_of_one_le_left hω (le_add_of_nonneg_right (sq_nonneg _)))
  · -- Use `ω(f, l δ) ≤ (1 + l) ω(f, δ)` with `l = d / δ ≥ 1`.
    have hl := le_self_pow₀ ((one_le_div hδ).2 hd) two_ne_zero
    rw [← div_mul_cancel₀ d hδ.ne'] at h
    have hd0 : 0 ≤ d := hδ.le.trans hd
    exact ((dist_le_modulusOfContinuity f h).trans
      (modulusOfContinuity_mul_le hs f (by positivity) δ)).trans (by gcongr)

end Modulus

end TauCeti
