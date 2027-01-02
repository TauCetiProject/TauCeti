/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.Convex.Sequence.Basic
import Mathlib.Tactic.Linarith

/-!
# Piecewise-affine interpolation of height sequences

A real sequence `f : ℕ → ℝ` has a canonical piecewise-affine interpolation
`linearInterpolate f : ℝ → ℝ`, affine on every interval `[n, n + 1]` and equal to `f n`
at each natural number `n`. For a height sequence `h : ℕ → WithTop ℝ`, the real
points whose floor and ceiling have finite height form `interpolationDomain h`, and the
interpolation of its real heights is considered only there. When the finite domain is
order connected, this is the real interval that it spans.

The main theorem identifies discrete convexity with real convexity of this
interpolation on that domain. This lets results about `ConvexOn` be imported for
convex height sequences, while the discrete predicate `IsConvexSeq` remains the one
used for coefficient arguments. In the convex case, the domain is the spanned real
interval, not just the set of integer points. The interpolation is only one convex extension: for
`h n = n ^ 2`, both it and `x ↦ x ^ 2` are convex functions on `[0, ∞)` extending the
same heights, and `isConvexSeq_of_convexOn` accepts any such extension.

## Main results

* `linearInterpolate_natCast`: the interpolation recovers the sequence at integers.
* `Monotone.linearInterpolate`, `StrictMono.linearInterpolate`: a (strictly) increasing sequence
  has a (strictly) increasing interpolation.
* `Continuous.linearInterpolate`: the interpolation depends continuously on a sequence depending
  continuously on a parameter, and on the argument.
* `lipschitzWith_linearInterpolate_iff`: the interpolation is `K`-Lipschitz exactly when
  consecutive terms of the sequence differ by at most `K`.
* `linearInterpolate_comp_sub`: delaying the sequence by `d` steps, with its first term
  repeated, delays the interpolation by `d`.
* `convex_interpolationDomain_iff`: the real domain is an interval exactly when the
  finite domain of the heights is order connected.
* `isConvexSeq_iff_convexOn_linearInterpolate`: a height sequence is convex exactly
  when its interpolation is convex on `interpolationDomain h`, with the specialisations
  `isConvexSeq_iff_convexOn_Icc` for finite domains (including singletons and the empty
  domain) and `isConvexSeq_iff_convexOn_Ici` for half-lines.
* `isConvexSeq_of_convexOn`: heights sampled from any convex function on a convex set
  of reals form a convex height sequence.
* `le_iff_linearInterpolate_le` and `eq_iff_linearInterpolate_eq`: interpolation
  identifies the pointwise order and equality of height sequences.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-! ### Interpolation of real sequences -/

/-- The piecewise-affine interpolation of a real sequence: on each interval `[n, n + 1]`
it is the affine function through `(n, f n)` and `(n + 1, f (n + 1))`. At negative
arguments it continues the first edge affinely, so only its values on `[0, ∞)` are
determined by the graph of `f`. -/
noncomputable def linearInterpolate (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋₊ + (x - ⌊x⌋₊) * (f (⌊x⌋₊ + 1) - f ⌊x⌋₊)

/-- The interpolation at `x` is computed on the unit interval starting at `⌊x⌋₊`. -/
theorem linearInterpolate_def (f : ℕ → ℝ) (x : ℝ) :
    linearInterpolate f x = f ⌊x⌋₊ + (x - ⌊x⌋₊) * (f (⌊x⌋₊ + 1) - f ⌊x⌋₊) := (rfl)

/-- The interpolation recovers the sequence at natural numbers. -/
@[simp]
theorem linearInterpolate_natCast (f : ℕ → ℝ) (n : ℕ) : linearInterpolate f n = f n := by
  simp [linearInterpolate_def]

/-- On the closed unit interval `[n, n + 1]` the interpolation is the affine function
through the two endpoint values, including at the right endpoint. -/
theorem linearInterpolate_of_mem_Icc (f : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    linearInterpolate f x = f n + (x - n) * (f (n + 1) - f n) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · rw [linearInterpolate_def,
      (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hx.1)).2 ⟨hx.1, hlt⟩]
  · rw [← Nat.cast_succ, linearInterpolate_natCast]
    push_cast
    ring

/-- The interpolation of an affine sequence is the same affine function on all of `ℝ`. -/
@[simp]
theorem linearInterpolate_affine (c m x : ℝ) :
    linearInterpolate (fun n => c + m * n) x = c + m * x := by
  simp only [linearInterpolate_def, Nat.cast_add, Nat.cast_one]
  ring

/-- At a nonnegative argument, the interpolation is monotone in the two values of the
sequence at the floor and the ceiling of the argument; no other values are used. -/
theorem linearInterpolate_le_linearInterpolate {f g : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hfloor : f ⌊x⌋₊ ≤ g ⌊x⌋₊) (hceil : f ⌈x⌉₊ ≤ g ⌈x⌉₊) :
    linearInterpolate f x ≤ linearInterpolate g x := by
  rcases (Nat.floor_le_ceil x).lt_or_eq with hlt | heq
  · have hc : ⌈x⌉₊ = ⌊x⌋₊ + 1 := le_antisymm (Nat.ceil_le_floor_add_one x) hlt
    rw [hc] at hceil
    have ht₀ : 0 ≤ x - ⌊x⌋₊ := sub_nonneg.2 (Nat.floor_le hx)
    have ht₁ : 0 ≤ 1 - (x - ⌊x⌋₊) := by linarith [Nat.lt_floor_add_one x]
    simp only [linearInterpolate_def]
    nlinarith [mul_le_mul_of_nonneg_left hfloor ht₁, mul_le_mul_of_nonneg_left hceil ht₀]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n :=
      ⟨⌊x⌋₊, le_antisymm (heq ▸ Nat.le_ceil x) (Nat.floor_le hx)⟩
    simpa using hfloor

/-- The interpolation is monotone in the sequence at nonnegative arguments. -/
theorem linearInterpolate_mono {f g : ℕ → ℝ} (hfg : f ≤ g) {x : ℝ} (hx : 0 ≤ x) :
    linearInterpolate f x ≤ linearInterpolate g x :=
  linearInterpolate_le_linearInterpolate hx (hfg _) (hfg _)

/-- If the values at the floor and ceiling of a nonnegative argument are both within
`r` of `c`, so is the interpolated value. -/
theorem abs_linearInterpolate_sub_le {f : ℕ → ℝ} {x c r : ℝ} (hx : 0 ≤ x)
    (hfloor : |f ⌊x⌋₊ - c| ≤ r) (hceil : |f ⌈x⌉₊ - c| ≤ r) :
    |linearInterpolate f x - c| ≤ r := by
  have hconst (a : ℝ) : linearInterpolate (fun _ ↦ a) x = a := by
    simpa using linearInterpolate_affine a 0 x
  simp only [abs_le, le_sub_iff_add_le, sub_le_iff_le_add] at hfloor hceil ⊢
  rw [← hconst (-r + c), ← hconst (r + c)]
  exact ⟨linearInterpolate_le_linearInterpolate hx hfloor.1 hceil.1,
    linearInterpolate_le_linearInterpolate hx hfloor.2 hceil.2⟩

/-- The interpolation of a sequence is `K`-Lipschitz on `ℝ` exactly when consecutive terms of
the sequence differ by at most `K`. -/
theorem lipschitzWith_linearInterpolate_iff {f : ℕ → ℝ} {K : ℝ≥0} :
    LipschitzWith K (linearInterpolate f) ↔ ∀ k, |f (k + 1) - f k| ≤ K := by
  refine ⟨fun h k ↦ ?_, fun h ↦ .of_dist_le_mul fun x y ↦ ?_⟩
  · have := h.dist_le_mul ((k + 1 : ℕ) : ℝ) k
    rwa [linearInterpolate_natCast, linearInterpolate_natCast, Real.dist_eq, Real.dist_eq,
      Nat.cast_succ, add_sub_cancel_left, abs_one, mul_one] at this
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
  -- On one edge of the graph the slope is at most `K`.
  have hedge {n : ℕ} {u v : ℝ} (huv : u ≤ v)
      (hu : linearInterpolate f u = f n + (u - n) * (f (n + 1) - f n))
      (hv : linearInterpolate f v = f n + (v - n) * (f (n + 1) - f n)) :
      |linearInterpolate f u - linearInterpolate f v| ≤ K * (v - u) := by
    rw [hu, hv, abs_sub_comm, add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right,
      abs_mul, abs_of_nonneg (sub_nonneg.2 huv), mul_comm]
    exact mul_le_mul_of_nonneg_right (h n) (sub_nonneg.2 huv)
  rcases (Nat.floor_mono hxy).eq_or_lt with hfl | hfl
  · exact hedge hxy (linearInterpolate_def f x) (hfl ▸ linearInterpolate_def f y)
  -- Go from `x` to the next integer, then to the last integer up to `y`, then to `y`.
  have h₁ := hedge (Nat.lt_floor_add_one x).le (linearInterpolate_def f x)
    (linearInterpolate_of_mem_Icc f (right_mem_Icc.2 (by simp)))
  rw [← Nat.cast_succ, linearInterpolate_natCast] at h₁
  push_cast at h₁
  have h₂ : |f (⌊x⌋₊ + 1) - f ⌊y⌋₊| ≤ K * (⌊y⌋₊ - (⌊x⌋₊ + 1)) := by
    have := dist_le_Ico_sum_of_dist_le (f := f) hfl (d := fun _ ↦ K) fun {k} _ _ ↦ by
      rw [dist_comm]
      exact h k
    simpa [Real.dist_eq, Nat.cast_sub hfl, mul_comm] using this
  have h₃ := hedge (Nat.floor_le (Nat.pos_of_floor_pos (Nat.zero_lt_of_lt hfl)).le)
    (linearInterpolate_of_mem_Icc f (left_mem_Icc.2 (by simp))) (linearInterpolate_def f y)
  rw [linearInterpolate_natCast] at h₃
  linarith [abs_sub_le (linearInterpolate f x) (f (⌊x⌋₊ + 1)) (linearInterpolate f y),
    abs_sub_le (f (⌊x⌋₊ + 1)) (f ⌊y⌋₊) (linearInterpolate f y)]

/-- **Delayed sequences.** Delay a sequence by `d` steps, repeating its first term: the terms are
`f 0` up to the index `d`, and then `f 1, f 2, …`. At a time `x ≥ 0` the interpolation of the
delayed sequence is the interpolation of `f` at the time `x - d`, or at the time `0` if `x ≤ d`. -/
theorem linearInterpolate_comp_sub (f : ℕ → ℝ) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    linearInterpolate (fun k ↦ f (k - d)) x = linearInterpolate f (max (x - d) 0) := by
  simp only [linearInterpolate_def]
  rcases le_or_gt (d : ℝ) x with hd | hd
  · have h : d ≤ ⌊x⌋₊ := Nat.le_floor hd
    simp [max_eq_left (sub_nonneg.2 hd), Nat.floor_sub_natCast, Nat.cast_sub h, Nat.sub_add_comm h]
  · have h : ⌊x⌋₊ < d := (Nat.floor_lt hx).2 hd
    simp [max_eq_right (sub_nonpos.2 hd.le), Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h.le]

/-! ### The real domain of a height sequence -/

/-- The interpolation domain of a height sequence: the nonnegative reals whose floor and
ceiling both carry finite heights. When the finite domain is order connected, this is the
real interval that it spans; in particular, integer domains `[l, u]` and `[l, ∞)` give the
corresponding real intervals. -/
def interpolationDomain (h : ℕ → WithTop ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ h ⌊x⌋₊ ≠ ⊤ ∧ h ⌈x⌉₊ ≠ ⊤}

variable {h g : ℕ → WithTop ℝ}

/-- A real point lies in the interpolation domain when it is nonnegative and the heights
at its floor and ceiling are finite. -/
theorem mem_interpolationDomain {x : ℝ} :
    x ∈ interpolationDomain h ↔ 0 ≤ x ∧ h ⌊x⌋₊ ≠ ⊤ ∧ h ⌈x⌉₊ ≠ ⊤ := Iff.rfl

/-- A natural number lies in the interpolation domain exactly when its height is finite. -/
@[simp]
theorem natCast_mem_interpolationDomain {n : ℕ} :
    (n : ℝ) ∈ interpolationDomain h ↔ h n ≠ ⊤ := by
  simp [mem_interpolationDomain]

/-- The empty polygon has empty interpolation domain. -/
@[simp]
theorem interpolationDomain_top : interpolationDomain (⊤ : ℕ → WithTop ℝ) = ∅ := by
  ext x
  simp [mem_interpolationDomain]

/-- If the finite domain is the integer interval `[l, u]`, the interpolation domain is the
real interval `[l, u]`. This includes the singleton `l = u` and the empty case `u < l`. -/
theorem interpolationDomain_eq_Icc {l u : ℕ} (hdom : ∀ n, h n ≠ ⊤ ↔ l ≤ n ∧ n ≤ u) :
    interpolationDomain h = Icc (l : ℝ) u := by
  ext x
  simp only [mem_interpolationDomain, hdom, mem_Icc]
  constructor
  · rintro ⟨hx, ⟨hl, -⟩, -, hu⟩
    exact ⟨(Nat.cast_le.2 hl).trans (Nat.floor_le hx), (Nat.le_ceil x).trans (Nat.cast_le.2 hu)⟩
  · rintro ⟨hl, hu⟩
    exact ⟨(Nat.cast_nonneg l).trans hl,
      ⟨Nat.le_floor hl, (Nat.floor_le_ceil x).trans (Nat.ceil_le.2 hu)⟩,
      (Nat.le_floor hl).trans (Nat.floor_le_ceil x), Nat.ceil_le.2 hu⟩

/-- If the finite domain is the integer half-line `[l, ∞)`, the interpolation domain is
the real half-line `[l, ∞)`. -/
theorem interpolationDomain_eq_Ici {l : ℕ} (hdom : ∀ n, h n ≠ ⊤ ↔ l ≤ n) :
    interpolationDomain h = Ici (l : ℝ) := by
  ext x
  simp only [mem_interpolationDomain, hdom, mem_Ici]
  constructor
  · rintro ⟨hx, hl, -⟩
    exact (Nat.cast_le.2 hl).trans (Nat.floor_le hx)
  · intro hl
    exact ⟨(Nat.cast_nonneg l).trans hl, Nat.le_floor hl,
      (Nat.le_floor hl).trans (Nat.floor_le_ceil x)⟩

/-- The interpolation domain is a real interval exactly when the finite domain of the
heights is order connected. -/
theorem convex_interpolationDomain_iff :
    Convex ℝ (interpolationDomain h) ↔ OrdConnected {n | h n ≠ ⊤} := by
  rw [convex_iff_ordConnected]
  constructor
  · refine fun hD => ⟨fun i hi j hj k hk => ?_⟩
    exact natCast_mem_interpolationDomain.1 (hD.out (natCast_mem_interpolationDomain.2 hi)
      (natCast_mem_interpolationDomain.2 hj) ⟨Nat.cast_le.2 hk.1, Nat.cast_le.2 hk.2⟩)
  · refine fun hD => ⟨fun x hx y hy z hz => ?_⟩
    obtain ⟨hx0, hxf, -⟩ := mem_interpolationDomain.1 hx
    obtain ⟨-, -, hyc⟩ := mem_interpolationDomain.1 hy
    have hfl : ⌊x⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono hz.1
    have hce : ⌈z⌉₊ ≤ ⌈y⌉₊ := Nat.ceil_mono hz.2
    exact mem_interpolationDomain.2 ⟨hx0.trans hz.1,
      hD.out hxf hyc ⟨hfl, (Nat.floor_le_ceil z).trans hce⟩,
      hD.out hxf hyc ⟨hfl.trans (Nat.floor_le_ceil z), hce⟩⟩

/-! ### Order and equality through interpolation -/

/-- Heights are ordered pointwise exactly when the larger sequence has the smaller
interpolation domain and, on that domain, the larger interpolation. No convexity is
needed, and infinite heights are compared through the domain inclusion. -/
theorem le_iff_linearInterpolate_le :
    h ≤ g ↔ interpolationDomain g ⊆ interpolationDomain h ∧
      ∀ x ∈ interpolationDomain g,
        linearInterpolate (fun n => (h n).untop₀) x ≤
          linearInterpolate (fun n => (g n).untop₀) x := by
  constructor
  · intro hhg
    have hsub : interpolationDomain g ⊆ interpolationDomain h := fun x hx => by
      obtain ⟨hx0, hfl, hce⟩ := mem_interpolationDomain.1 hx
      exact mem_interpolationDomain.2
        ⟨hx0, ne_top_of_le_ne_top hfl (hhg _), ne_top_of_le_ne_top hce (hhg _)⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨hx0, hfl, hce⟩ := mem_interpolationDomain.1 hx
    exact linearInterpolate_le_linearInterpolate hx0
      (WithTop.untop₀_le_untop₀ hfl (hhg _)) (WithTop.untop₀_le_untop₀ hce (hhg _))
  · rintro ⟨hsub, hle⟩ n
    by_cases hn : g n = ⊤
    · simp [hn]
    have hn' : h n ≠ ⊤ :=
      natCast_mem_interpolationDomain.1 (hsub (natCast_mem_interpolationDomain.2 hn))
    have := hle n (natCast_mem_interpolationDomain.2 hn)
    rw [linearInterpolate_natCast, linearInterpolate_natCast] at this
    exact WithTop.le_of_untop₀_le_untop₀ hn' this

/-- Height sequences are equal exactly when they have the same interpolation domain and
their interpolations agree there. -/
theorem eq_iff_linearInterpolate_eq :
    h = g ↔ interpolationDomain h = interpolationDomain g ∧
      EqOn (linearInterpolate fun n => (h n).untop₀)
        (linearInterpolate fun n => (g n).untop₀) (interpolationDomain h) := by
  refine ⟨fun hhg => hhg ▸ ⟨rfl, fun _ _ => rfl⟩, fun ⟨hD, hEq⟩ => le_antisymm ?_ ?_⟩
  · exact le_iff_linearInterpolate_le.2 ⟨hD.symm.subset, fun x hx => (hEq (hD ▸ hx)).le⟩
  · exact le_iff_linearInterpolate_le.2 ⟨hD.subset, fun x hx => (hEq hx).ge⟩

/-! ### Convexity through interpolation -/

/-- At every real point of the domain, a convex height sequence has an affine minorant
on the integers whose value there is the interpolated height. Between two consecutive
finite heights it is the line through that edge. -/
theorem IsConvexSeq.exists_affine_minorant_eq_linearInterpolate (hh : IsConvexSeq h)
    {x : ℝ} (hx : x ∈ interpolationDomain h) :
    ∃ c m : ℝ, (∀ n : ℕ, ((c + m * n : ℝ) : WithTop ℝ) ≤ h n) ∧
      c + m * x = linearInterpolate (fun n => (h n).untop₀) x := by
  obtain ⟨hx0, hfl, hce⟩ := mem_interpolationDomain.1 hx
  by_cases hedge : h (⌊x⌋₊ + 1) = ⊤
  · -- The ceiling is finite but the next height is not, so `x` is an integer.
    have hc : ⌈x⌉₊ = ⌊x⌋₊ := le_antisymm
      (Nat.lt_succ_iff.1 ((Nat.ceil_le_floor_add_one x).lt_of_ne fun hc => hce (hc ▸ hedge)))
      (Nat.floor_le_ceil x)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n :=
      ⟨⌊x⌋₊, le_antisymm (hc ▸ Nat.le_ceil x) (Nat.floor_le hx0)⟩
    rw [Nat.floor_natCast] at hfl
    obtain ⟨c, m, hline, heq⟩ := hh.exists_affine_minorant_eq hfl
    exact ⟨c, m, hline, by rw [linearInterpolate_natCast, heq]⟩
  · refine ⟨(h ⌊x⌋₊).untop₀ - unitSlope h ⌊x⌋₊ * ⌊x⌋₊, unitSlope h ⌊x⌋₊, fun n => ?_, ?_⟩
    · convert hh.supportingLine_le hfl hedge n using 2
      ring
    · rw [linearInterpolate_def, unitSlope_def]
      ring

/-- The interpolation of a convex height sequence is convex on its real domain. -/
theorem IsConvexSeq.convexOn_linearInterpolate (hh : IsConvexSeq h) :
    ConvexOn ℝ (interpolationDomain h) (linearInterpolate fun n => (h n).untop₀) := by
  have hD := convex_interpolationDomain_iff.2 hh.ordConnected
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨c, m, hline, heq⟩ :=
    hh.exists_affine_minorant_eq_linearInterpolate (hD hx hy ha hb hab)
  -- The affine minorant stays below the interpolation on the whole real domain.
  have hbelow : ∀ z ∈ interpolationDomain h,
      c + m * z ≤ linearInterpolate (fun n => (h n).untop₀) z := fun z hz => by
    have := (le_iff_linearInterpolate_le.1 hline).2 z hz
    simpa only [WithTop.untop₀_coe, linearInterpolate_affine] using this
  have hx' := mul_le_mul_of_nonneg_left (hbelow x hx) ha
  have hy' := mul_le_mul_of_nonneg_left (hbelow y hy) hb
  rw [← heq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith

/-- Heights sampled at the integer points of a convex set of reals from a convex function
form a convex height sequence. The finite domain must be exactly the set of natural
numbers in that set. -/
theorem isConvexSeq_of_convexOn {s : Set ℝ} {F : ℝ → ℝ} (hF : ConvexOn ℝ s F)
    (hs : ∀ n : ℕ, h n ≠ ⊤ ↔ (n : ℝ) ∈ s) (hFh : ∀ n, h n ≠ ⊤ → F n = (h n).untop₀) :
    IsConvexSeq h := by
  have hsc := convex_iff_ordConnected.1 hF.1
  have hD : OrdConnected {n | h n ≠ ⊤} := ⟨fun i hi j hj k hk =>
    (hs k).2 (hsc.out ((hs i).1 hi) ((hs j).1 hj) ⟨Nat.cast_le.2 hk.1, Nat.cast_le.2 hk.2⟩)⟩
  refine isConvexSeq_iff_two_mul_le.2 ⟨hD, fun n hn hn₂ => ?_⟩
  have hn₁ : h (n + 1) ≠ ⊤ := hD.out hn hn₂ ⟨by omega, by omega⟩
  have hmid := hF.2 ((hs n).1 hn) ((hs _).1 hn₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (n : ℝ) + (1 / 2 : ℝ) • ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [e, smul_eq_mul, smul_eq_mul, hFh n hn, hFh _ hn₁, hFh _ hn₂] at hmid
  linarith

/-- **Convexity through interpolation.** A height sequence is convex exactly when the
piecewise-affine interpolation of its real heights is convex on `interpolationDomain h`.
For a convex height sequence this domain is the real interval spanned by its finite domain.
The empty and singleton domains are included. -/
theorem isConvexSeq_iff_convexOn_linearInterpolate :
    IsConvexSeq h ↔
      ConvexOn ℝ (interpolationDomain h) (linearInterpolate fun n => (h n).untop₀) :=
  ⟨IsConvexSeq.convexOn_linearInterpolate, fun hF => isConvexSeq_of_convexOn hF
    (fun _ => natCast_mem_interpolationDomain.symm) fun n _ => linearInterpolate_natCast _ n⟩

/-- A height sequence is convex exactly when some function on `interpolationDomain h` is
convex there and takes its heights at the integer points. For a convex height sequence,
this domain is the real interval spanned by its finite domain. Such an extension is not
unique; the interpolation is one choice. -/
theorem isConvexSeq_iff_exists_convexOn :
    IsConvexSeq h ↔ ∃ F : ℝ → ℝ, ConvexOn ℝ (interpolationDomain h) F ∧
      ∀ n, h n ≠ ⊤ → F n = (h n).untop₀ :=
  ⟨fun hh => ⟨_, hh.convexOn_linearInterpolate, fun n _ => linearInterpolate_natCast _ n⟩,
    fun ⟨_, hF, hFh⟩ => isConvexSeq_of_convexOn hF
      (fun _ => natCast_mem_interpolationDomain.symm) hFh⟩

/-- Convexity for heights with finite domain the integer interval `[l, u]`, through
convexity of the interpolation on the real interval `[l, u]`. This includes the
singleton `l = u` and the empty domain `u < l`. -/
theorem isConvexSeq_iff_convexOn_Icc {l u : ℕ} (hdom : ∀ n, h n ≠ ⊤ ↔ l ≤ n ∧ n ≤ u) :
    IsConvexSeq h ↔ ConvexOn ℝ (Icc (l : ℝ) u) (linearInterpolate fun n => (h n).untop₀) := by
  rw [isConvexSeq_iff_convexOn_linearInterpolate, interpolationDomain_eq_Icc hdom]

/-- Convexity for heights with finite domain the integer half-line `[l, ∞)`, through
convexity of the interpolation on the real half-line `[l, ∞)`. -/
theorem isConvexSeq_iff_convexOn_Ici {l : ℕ} (hdom : ∀ n, h n ≠ ⊤ ↔ l ≤ n) :
    IsConvexSeq h ↔ ConvexOn ℝ (Ici (l : ℝ)) (linearInterpolate fun n => (h n).untop₀) := by
  rw [isConvexSeq_iff_convexOn_linearInterpolate, interpolationDomain_eq_Ici hdom]

/-- Across two different unit intervals, the interpolation of a monotone sequence increases by at
least what it gains on the rest of the first interval. -/
private theorem mul_sub_le_linearInterpolate_sub {f : ℕ → ℝ} (hf : Monotone f) {x y : ℝ}
    (h : ⌊x⌋₊ < ⌊y⌋₊) : (⌊x⌋₊ + 1 - x) * (f (⌊x⌋₊ + 1) - f ⌊x⌋₊) ≤
      linearInterpolate f y - linearInterpolate f x := by
  rw [linearInterpolate_def, linearInterpolate_def]
  have hy : 0 ≤ y := (Nat.pos_of_floor_pos (Nat.zero_lt_of_lt h)).le
  have h₂ : 0 ≤ y - ⌊y⌋₊ := sub_nonneg.2 (Nat.floor_le hy)
  have h₃ : f (⌊x⌋₊ + 1) ≤ f ⌊y⌋₊ := hf h
  have h₄ := mul_nonneg h₂ (sub_nonneg.2 (hf ⌊y⌋₊.le_succ))
  linear_combination h₃ + h₄

end TauCeti

/-- The interpolation of a monotone sequence is monotone. -/
theorem Monotone.linearInterpolate {f : ℕ → ℝ} (hf : Monotone f) :
    Monotone (TauCeti.linearInterpolate f) := by
  intro x y hxy
  have hd : 0 ≤ f (⌊x⌋₊ + 1) - f ⌊x⌋₊ := sub_nonneg.2 (hf ⌊x⌋₊.le_succ)
  rcases (Nat.floor_mono hxy).eq_or_lt with h | h
  · rw [TauCeti.linearInterpolate_def, TauCeti.linearInterpolate_def, ← h]
    gcongr
  have h₁ : 0 ≤ ⌊x⌋₊ + 1 - x := by linarith [Nat.lt_floor_add_one x]
  linarith [TauCeti.mul_sub_le_linearInterpolate_sub hf h, mul_nonneg h₁ hd]

/-- The interpolation of a strictly increasing sequence is strictly increasing. -/
theorem StrictMono.linearInterpolate {f : ℕ → ℝ} (hf : StrictMono f) :
    StrictMono (TauCeti.linearInterpolate f) := by
  intro x y hxy
  have hd : 0 < f (⌊x⌋₊ + 1) - f ⌊x⌋₊ := sub_pos.2 (hf ⌊x⌋₊.lt_succ_self)
  rcases (Nat.floor_mono hxy.le).eq_or_lt with h | h
  · rw [TauCeti.linearInterpolate_def, TauCeti.linearInterpolate_def, ← h]
    gcongr
  have h₁ : 0 < ⌊x⌋₊ + 1 - x := by linarith [Nat.lt_floor_add_one x]
  linarith [TauCeti.mul_sub_le_linearInterpolate_sub hf.monotone h, mul_pos h₁ hd]

/-- The interpolation depends continuously on the argument and on a parameter of the sequence. -/
theorem Continuous.linearInterpolate {P : Type*} [TopologicalSpace P] {x : P → ℝ}
    (hx : Continuous x) {f : P → ℕ → ℝ} (hf : ∀ n, Continuous fun p => f p n) :
    Continuous fun p => TauCeti.linearInterpolate (f p) (x p) := by
  -- cover by `x ≤ 1` and the intervals `[n, n + 1]` with `1 ≤ n`, where the formula is affine
  let C : ℕ → Set ℝ := fun n => if n = 0 then Set.Iic 1 else Set.Icc (n : ℝ) (n + 1)
  have hC : LocallyFinite C := fun t => by
    refine ⟨Set.Iio (t + 1), Iio_mem_nhds (lt_add_one t),
      (Set.finite_Iic ⌈t + 1⌉₊).subset ?_⟩
    rintro n ⟨y, hy, hyt⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Nat.zero_le _
    simp only [C, hn, ite_false] at hy
    exact Nat.cast_le.mp ((hy.1.trans hyt.le).trans (Nat.le_ceil _))
  have hclosed (n : ℕ) : IsClosed (C n) := by
    simp only [C]
    split_ifs
    exacts [isClosed_Iic, isClosed_Icc]
  have heq (p : P) (n : ℕ) (h : x p ∈ C n) :
      TauCeti.linearInterpolate (f p) (x p) = f p n + (x p - n) * (f p (n + 1) - f p n) := by
    rcases eq_or_ne n 0 with rfl | hn
    swap
    · simp only [C, hn, ite_false] at h
      exact TauCeti.linearInterpolate_of_mem_Icc _ h
    simp only [C, ite_true] at h
    rcases le_total 0 (x p) with h0 | h0
    · exact TauCeti.linearInterpolate_of_mem_Icc _ ⟨by simpa using h0, by simpa using h⟩
    rw [TauCeti.linearInterpolate_def, Nat.floor_of_nonpos h0]
  refine (hC.preimage_continuous hx).continuous
    (Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨⌊x p⌋₊, ?_⟩)
    (fun n => (hclosed n).preimage hx) fun n => ?_
  · rw [Set.mem_preimage]
    rcases eq_or_ne ⌊x p⌋₊ 0 with h | h
    · simp only [C, h, ite_true]
      exact (Nat.floor_eq_zero.mp h).le
    simp only [C, h, ite_false]
    exact ⟨Nat.floor_le (Nat.pos_of_floor_pos (Nat.pos_of_ne_zero h)).le,
      (Nat.lt_floor_add_one _).le⟩
  have h : Continuous fun p => f p n + (x p - n) * (f p (n + 1) - f p n) :=
    (hf n).add ((hx.sub continuous_const).mul ((hf (n + 1)).sub (hf n)))
  exact h.continuousOn.congr fun p hp => heq p n hp
