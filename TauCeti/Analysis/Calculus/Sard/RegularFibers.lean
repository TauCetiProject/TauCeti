/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.DiscreteSubset

/-!
# Simultaneous regular levels for countably many arcs

The one-dimensional case of Sard's theorem gives levels that are regular for
every member of a countable family of functions differentiable at the points of their given domains.
A null set of forbidden levels can be excluded at the same time, allowing
boundary levels to avoid edge endpoints.

This is a prerequisite for the boundary subdivision in Lee, *Introduction to
Riemannian Manifolds*, second edition, Problem 9-5, p. 281.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`exists_simultaneous_regular_value_avoiding_finite`, `finite_regular_fiber_Icc`, and
`exists_simultaneous_finite_regular_fibers`.
-/

public section


open Set MeasureTheory Filter
open scoped Topology

namespace TauCeti

/-- Every nonempty open interval contains a simultaneous regular value for a
countable family of real functions differentiable at the points of their given domains, avoiding any
prescribed null set of levels. -/
theorem exists_simultaneous_regular_value_avoiding_null
    {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ) (U : ι → Set ℝ)
    (hf : ∀ i, ∀ x ∈ U i, DifferentiableAt ℝ (f i) x)
    {s : Set ℝ} (hs : volume s = 0) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧
      ∀ i x, x ∈ U i → f i x = c → deriv (f i) x ≠ 0 := by
  classical
  let C (i : ι) : Set ℝ := (f i) '' {x ∈ U i | deriv (f i) x = 0}
  have hC (i : ι) : volume (C i) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) volume
    · intro x hx
      have hd := (hf i x hx.1).hasDerivAt
      rw [hx.2] at hd
      simpa using hd.hasFDerivAt.hasFDerivWithinAt
    · intro x _
      simp
  have hnull : volume ((⋃ i, C i) ∪ s) = 0 :=
    measure_union_null (measure_iUnion_null hC) hs
  have hnot : ¬ Ioo a b ⊆ (⋃ i, C i) ∪ s := by
    intro hsub
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
      (measure_mono_null hsub hnull)
  obtain ⟨c, hc, hbad⟩ := Set.not_subset.mp hnot
  refine ⟨c, hc, fun hcs => hbad (Or.inr hcs), ?_⟩
  intro i x hx hfx hzero
  exact hbad (Or.inl (mem_iUnion.mpr ⟨i, x, ⟨hx, hzero⟩, hfx⟩))

/-- A regular level of a function on a compact interval has finite fiber when
the level avoids both endpoint values. -/
theorem finite_regular_fiber_Icc {f : ℝ → ℝ} {a b y : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hleft : f a ≠ y) (hright : f b ≠ y)
    (hregular : ∀ t ∈ Ioo a b, f t = y → deriv f t ≠ 0) :
    {t | t ∈ Icc a b ∧ f t = y}.Finite := by
  let S : Set ℝ := {t | t ∈ Icc a b ∧ f t = y}
  have hclosed : IsClosed S := isClosed_Icc.isClosed_eq hf continuousOn_const
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (fun _ ht => ht.1)
  apply hcompact.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro t ht
  have ht' : t ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne ht.1.1 (fun h => hleft (h ▸ ht.2))
    · exact lt_of_le_of_ne ht.1.2 (fun h => hright (h ▸ ht.2))
  have hdt := differentiableAt_of_deriv_ne_zero (hregular t ht' ht.2)
  apply inf_principal_eq_bot.mpr
  filter_upwards [hdt.hasDerivAt.eventually_ne (c := y) (hregular t ht' ht.2)] with s hs
  exact fun hsS => hs hsS.2

/-- Countably many functions continuous on compact intervals and differentiable
on their interiors admit simultaneous regular levels with finite fibers in
every nonempty open interval of values. -/
theorem exists_simultaneous_finite_regular_fibers
    {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ) (l r : ι → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (l i) (r i)))
    (hd : ∀ i, DifferentiableOn ℝ (f i) (Ioo (l i) (r i)))
    {s : Set ℝ} (hs : volume s = 0) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧ ∀ i,
      f i (l i) ≠ c ∧ f i (r i) ≠ c ∧
      {t | t ∈ Icc (l i) (r i) ∧ f i t = c}.Finite ∧
      ∀ t ∈ Ioo (l i) (r i), f i t = c → deriv (f i) t ≠ 0 := by
  classical
  let forbidden := s ∪ (range (fun i => f i (l i)) ∪ range (fun i => f i (r i)))
  have hforbidden : volume forbidden = 0 :=
    measure_union_null hs (measure_union_null ((countable_range _).measure_zero volume)
      ((countable_range _).measure_zero volume))
  obtain ⟨c, hc, havoid, hregular⟩ := exists_simultaneous_regular_value_avoiding_null
    f (fun i => Ioo (l i) (r i))
    (fun i x hx => (hd i x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)) hforbidden hab
  have hleft (i : ι) : f i (l i) ≠ c := by
    intro h
    apply havoid
    have hmem : f i (l i) ∈ forbidden := Or.inr (Or.inl (mem_range_self i))
    exact h ▸ hmem
  have hright (i : ι) : f i (r i) ≠ c := by
    intro h
    apply havoid
    have hmem : f i (r i) ∈ forbidden := Or.inr (Or.inr (mem_range_self i))
    exact h ▸ hmem
  refine ⟨c, hc, fun hcs => havoid (Or.inl hcs), fun i =>
    ⟨hleft i, hright i, ?_, hregular i⟩⟩
  exact finite_regular_fiber_Icc (hf i) (hleft i) (hright i) (hregular i)

end TauCeti
