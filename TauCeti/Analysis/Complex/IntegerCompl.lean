/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.Basic

/-!
# The complement of the integers in `ℂ`

The set `Complex.integerComplement` of complex numbers that are not integers is dense in `ℂ`
(`Complex.dense_integerComplement`), since the integers form a countable set. Two continuous
functions on `ℂ` with values in a Hausdorff space that agree off the integers therefore agree
everywhere (`Complex.eq_of_forall_ne_intCast`). If a function is continuous at an integer `n`
and agrees with `g` off the integers, then `g` tends to its value at `n` along the punctured
neighbourhoods of `n` (`Complex.tendsto_of_forall_ne_intCast`).
The complement contains every nonzero real number of absolute value below one, and each of its
points differs from every integer (`Complex.integerComplement.ne_intCast`); conversely, a point
that differs from every integer lies in it (`Complex.mem_integerComplement_of_forall_ne_intCast`),
in particular every point off the real axis (`Complex.mem_integerComplement_of_im_ne_zero`).
For `-1 < c < 0`, the integers in the closed strip from `c` to `c + n` are exactly
`0, …, n - 1`, all strictly inside the strip.

A leftward horizontal ray avoiding all nonpositive integers has nonzero imaginary part
(`Complex.im_ne_zero_of_forall_add_mul_ofReal_ne_neg_natCast`).
-/

public section

open Filter Topology

namespace Complex

/-- The complement of the integers is dense in `ℂ`. -/
theorem dense_integerComplement : Dense integerComplement :=
  (Set.countable_range ((↑) : ℤ → ℂ)).dense_compl ℂ

/-- A point of the complement of the integers differs from every integer. -/
theorem integerComplement.ne_intCast {x : ℂ} (hx : x ∈ integerComplement) (n : ℤ) : x ≠ n :=
  fun h => hx ⟨n, h.symm⟩

/-- A point that differs from every integer lies in the complement of the integers. -/
theorem mem_integerComplement_of_forall_ne_intCast {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    x ∈ integerComplement :=
  fun ⟨n, hn⟩ => hx n hn.symm

/-- A point off the real axis lies in the complement of the integers. -/
theorem mem_integerComplement_of_im_ne_zero {x : ℂ} (hx : x.im ≠ 0) : x ∈ integerComplement :=
  mem_integerComplement_of_forall_ne_intCast fun n h => hx (by rw [h, intCast_im])

/-- Two continuous functions from `ℂ` to a Hausdorff space that agree off the integers agree
everywhere. -/
theorem eq_of_forall_ne_intCast {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℂ → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ b : ℂ, (∀ n : ℤ, b ≠ n) → f b = g b) : f = g :=
  hf.ext_on dense_integerComplement hg fun c hc => h c fun n hn => hc ⟨n, hn.symm⟩

/-- If `H` is continuous at an integer `n` and agrees with `g` off the integers, then `g` tends to
`H n` along the punctured neighbourhoods of `n`. -/
theorem tendsto_of_forall_ne_intCast {X : Type*} [TopologicalSpace X] {g H : ℂ → X}
    (hH : ∀ ν : ℂ, (∀ m : ℤ, ν ≠ m) → H ν = g ν) {n : ℤ} (hc : ContinuousAt H n) :
    Tendsto g (𝓝[≠] (n : ℂ)) (𝓝 (H n)) := by
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  exact hH ν (TauCeti.ne_intCast_of_mem_ball hν hne)

/-- A nonzero real number of absolute value below one is in the complex integer complement. -/
theorem ofReal_mem_integerComplement_of_abs_lt_one {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) : (t : ℂ) ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have he : (k : ℝ) = t := by exact_mod_cast hk
  have hReal : |(k : ℝ)| < 1 := he ▸ ht
  have hklt : |k| < 1 := by exact_mod_cast hReal
  rw [abs_lt] at hklt
  have hk0 : k = 0 := by omega
  exact ht0 (by simpa [hk0] using he.symm)

/-- For `-1 < c < 0`, the points `0, …, n - 1` lie on the real axis strictly between
`c` and `c + n`. -/
theorem im_eq_zero_and_re_mem_Ioo_of_mem_image_range {c : ℝ} (hc : -1 < c) (hc0 : c < 0)
    {n : ℕ} {p : ℂ}
    (hp : p ∈ (Finset.range n).image (fun k : ℕ ↦ (k : ℂ))) :
    p.im = 0 ∧ p.re ∈ Set.Ioo c (c + n) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  have hkn : (k : ℝ) + 1 ≤ n := mod_cast Finset.mem_range.1 hk
  simp only [natCast_im, natCast_re, true_and]
  constructor <;> linarith [k.cast_nonneg (α := ℝ)]

/-- For `-1 < c < 0`, a point in the closed strip from `c` to `c + n` outside
`0, …, n - 1` differs from every integer. -/
theorem ne_intCast_of_notMem_image_range {c : ℝ} (hc : -1 < c) (hc0 : c < 0)
    {n : ℕ} {s : ℂ} (h1 : c ≤ s.re) (h2 : s.re ≤ c + n)
    (hs : s ∉ (Finset.range n).image (fun k : ℕ ↦ (k : ℂ))) (k : ℤ) : s ≠ k := by
  rintro rfl
  rw [intCast_re] at h1 h2
  have hk0 : -1 < k := by exact_mod_cast hc.trans_le h1
  have hkn : k < n := by
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  lift k to ℕ using by omega
  exact hs (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by exact_mod_cast hkn), by simp⟩)

/-- A leftward horizontal ray avoiding the nonpositive integers lies off the real axis. -/
theorem im_ne_zero_of_forall_add_mul_ofReal_ne_neg_natCast {a : ℂ} {b c : ℝ} (hb : b < 0)
    (h : ∀ t ∈ Set.Ici c, ∀ n : ℕ, a + b * (t : ℂ) ≠ -n) : a.im ≠ 0 := by
  intro ha
  obtain ⟨n, hn⟩ := exists_nat_gt (-(a.re + b * c))
  have hc : c ≤ (-(n : ℝ) - a.re) / b := (le_div_iff_of_neg hb).mpr (by linarith)
  apply h _ hc n
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, neg_re, natCast_re, zero_mul, sub_zero]
    rw [mul_div_cancel₀ _ hb.ne]
    ring
  · simp [ha]

end Complex
