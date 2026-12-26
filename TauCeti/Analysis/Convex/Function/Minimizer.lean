/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Semicontinuity.Basic

import TauCeti.Analysis.Convex.Function.LowerBound
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Order.Filter.Extr
import TauCeti.Topology.MetricSpace.Pseudo.Cauchy
import TauCeti.Topology.Order.IsLUB
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Minimizers of uniformly and strongly convex functions

A lower semicontinuous strongly convex function with positive modulus attains its
minimum uniquely on a nonempty complete set. When the set is a sublevel set
`{y | f y ≤ a}`, this minimizer is the unique global minimizer. A sublevel set on which `f` is
strongly convex with positive modulus and lower semicontinuous is bounded
(`StrongConvexOn.isBounded_sublevel`), in any real normed space.

At a minimizer `z` on `s`, a uniformly convex function whose modulus is positive at every
positive radius grows away from `z` (`UniformConvexOn.div_four_le_max_sub`), so every sequence in
`s` along which `f` tends to `f z` converges to `z` (`UniformConvexOn.tendsto_of_tendsto_comp`);
this applies to a `μ`-strongly convex function with `μ > 0`. This is the last step of global
convergence proofs for descent methods on a strongly convex sublevel set, such as Nocedal and
Wright's Theorem 6.5 for BFGS.

The Cauchy and attainment arguments also apply to bounded-below uniformly convex
functions whose modulus is positive at every positive radius.
They use the same midpoint estimate as the resolvent proof
`TauCeti.PenalizedConvexAt.moreauYosidaResolvent_nonempty`. See Ambrosio, Gigli and
Savaré, *Gradient Flows in Metric Spaces and in the Space of Probability Measures*,
2nd ed., Section 2.4, Lemma 4.1.1 and Theorem 4.1.2, and J. Nocedal and S. J. Wright,
*Numerical Optimization*, 2nd ed., Springer, 2006, proof of Theorem 6.5.
-/

public section

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {μ : ℝ} {x y : E}

/-- A sequence in the domain whose objective values tend to a lower bound on that
domain is Cauchy if the uniform modulus is positive at every positive radius. -/
theorem UniformConvexOn.cauchySeq_of_tendsto_comp {φ : ℝ → ℝ} (hf : UniformConvexOn s φ f)
    (hφ : ∀ r > 0, 0 < φ r)
    {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {a : ℝ} (hlower : ∀ z ∈ s, a ≤ f z) {u : ι → E} (hu : ∀ i, u i ∈ s)
    (hlim : Tendsto (f ∘ u) atTop (𝓝 a)) : CauchySeq u := by
  refine TauCeti.cauchySeq_of_le_max_sub (fun ε hε ↦ ?_) hlim
  refine ⟨φ ε / 4, by positivity [hφ ε hε], fun i j hd ↦ ?_⟩
  have hnorm : 0 < ‖u i - u j‖ := by
    rw [← dist_eq_norm]
    exact hε.trans_le hd
  exact hf.div_four_le_max_sub hlower (hu i) (hu j) (hφ _ hnorm).le hε hd

/-- A bounded-below uniformly convex function attains its minimum uniquely on a nonempty
complete domain if it is lower semicontinuous there and its modulus is positive at every
positive radius. -/
theorem UniformConvexOn.existsUnique_isMinOn_of_bddBelow {φ : ℝ → ℝ} (hf : UniformConvexOn s φ f)
    (hφ : ∀ r > 0, 0 < φ r)
    (hs : IsComplete s) (hne : s.Nonempty) (hlsc : LowerSemicontinuousOn f s)
    (hbdd : BddBelow (f '' s)) : ∃! x, x ∈ s ∧ IsMinOn f s x := by
  obtain ⟨u, hu, -, hulim⟩ := TauCeti.exists_seq_forall_mem_and_tendsto_sInf hne hbdd
  have hlower : ∀ z ∈ s, sInf (f '' s) ≤ f z := fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
  have hcauchy := hf.cauchySeq_of_tendsto_comp hφ hlower hu hulim
  obtain ⟨x, hx, hux⟩ := cauchySeq_tendsto_of_isComplete hs hu hcauchy
  have hmin : IsMinOn f s x :=
    hlsc.seqLowerSemicontinuousOn.isMinOn_of_tendsto hx hu hux
      (fun v hv c hc ↦ hulim.eventually (gt_mem_nhds ((hlower v hv).trans_lt hc)))
  -- Mathlib's strictness lemma asks for positivity at every nonzero real argument.
  have hf' : UniformConvexOn s (fun r ↦ φ |r|) f :=
    ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ by
      simpa only [abs_norm] using hf.2 hx hy ha hb hab⟩
  have hstrict := hf'.strictConvexOn (fun r hr ↦ hφ |r| (abs_pos.mpr hr))
  exact ⟨x, ⟨hx, hmin⟩, fun y hy ↦ hstrict.eq_of_isMinOn hy.2 hmin hy.1 hx⟩

/-- A lower semicontinuous strongly convex function with positive modulus on a nonempty
complete set has a unique constrained minimizer. -/
theorem StrongConvexOn.existsUnique_isMinOn (hf : StrongConvexOn s μ f) (hμ : 0 < μ)
    (hs : IsComplete s) (hne : s.Nonempty) (hlsc : LowerSemicontinuousOn f s) :
    ∃! x, x ∈ s ∧ IsMinOn f s x := by
  have hbdd : BddBelow (f '' s) := by
    obtain ⟨z, hz⟩ := hne
    have hlow : ∀ᶠ y in 𝓝[s] z, f z - 1 ≤ f y :=
      ((lowerSemicontinuousWithinAt_iff.mp (hlsc z hz)) (f z - 1) (by linarith)).mono
        fun _ hy ↦ hy.le
    exact hf.bddBelow_image_of_eventually_le hμ hz hlow
  have hmod : ∀ r > (0 : ℝ), 0 < μ / 2 * r ^ 2 := by
    intro r hr
    positivity
  exact UniformConvexOn.existsUnique_isMinOn_of_bddBelow hf hmod hs hne hlsc hbdd

/-- **Minimizing sequences converge.** If `f` is uniformly convex on `s` with a modulus positive
at every positive radius, `z` minimizes `f` on `s`, and `u` eventually lies in `s` with
`f ∘ u → f z`, then `u → z`. -/
theorem UniformConvexOn.tendsto_of_tendsto_comp {φ : ℝ → ℝ} {z : E} {ι : Type*} {l : Filter ι}
    {u : ι → E} (hf : UniformConvexOn s φ f) (hφ : ∀ r > 0, 0 < φ r) (hz : z ∈ s)
    (hmin : IsMinOn f s z) (hu : ∀ᶠ i in l, u i ∈ s) (h : Tendsto (f ∘ u) l (𝓝 (f z))) :
    Tendsto u l (𝓝 z) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hδ : f z < f z + φ ε / 4 := lt_add_of_pos_right _ (by positivity [hφ ε hε])
  filter_upwards [hu, h.eventually (gt_mem_nhds hδ)] with i hi hlt
  -- A point at distance at least `ε` from `z` has objective gap at least `φ ε / 4`.
  refine lt_of_not_ge fun hd ↦ ?_
  have hnorm : 0 < ‖u i - z‖ := by
    rw [← dist_eq_norm]
    exact hε.trans_le hd
  have hgap := hf.div_four_le_max_sub (isMinOn_iff.1 hmin) hi hz (hφ _ hnorm).le hε hd
  rw [max_eq_left (isMinOn_iff.1 hmin _ hi)] at hgap
  rw [Function.comp_apply] at hlt
  linarith

/-- **Minimizing sequences converge.** If `f` is `μ`-strongly convex on `s` with `μ > 0`, `z`
minimizes `f` on `s`, and `u` eventually lies in `s` with `f ∘ u → f z`, then `u → z`. -/
theorem StrongConvexOn.tendsto_of_tendsto_comp {z : E} {ι : Type*} {l : Filter ι} {u : ι → E}
    (hf : StrongConvexOn s μ f) (hμ : 0 < μ) (hz : z ∈ s) (hmin : IsMinOn f s z)
    (hu : ∀ᶠ i in l, u i ∈ s) (h : Tendsto (f ∘ u) l (𝓝 (f z))) : Tendsto u l (𝓝 z) :=
  UniformConvexOn.tendsto_of_tendsto_comp hf (fun r hr ↦ by positivity) hz hmin hu h

/-- **A strongly convex sublevel set contains the global minimizer.** In a complete space, if a
lower semicontinuous `f` is `μ`-strongly convex with `μ > 0` on a nonempty sublevel set
`{y | f y ≤ a}`, then `f` has a unique global minimizer. -/
theorem StrongConvexOn.existsUnique_isMinOn_univ [CompleteSpace E] {a : ℝ}
    (hf : StrongConvexOn {y | f y ≤ a} μ f) (hμ : 0 < μ) (hlsc : LowerSemicontinuous f)
    (hne : ∃ y, f y ≤ a) : ∃! x, IsMinOn f univ x := by
  obtain ⟨x, ⟨hx, hmin⟩, huniq⟩ := hf.existsUnique_isMinOn hμ
    (hlsc.isClosed_preimage a).isComplete hne (hlsc.lowerSemicontinuousOn _)
  -- Off the sublevel set `f` exceeds `a ≥ f x`, so the constrained minimizer is global.
  have hglob : IsMinOn f univ x :=
    (TauCeti.isMinOn_sublevel_iff (S := univ) hx.out).1 fun _ hy ↦ hmin hy.2
  exact ⟨x, hglob, fun x' hx' ↦
    huniq x' ⟨(hx' (mem_univ x)).trans hx, hx'.of_subset (subset_univ _)⟩⟩

/-- **A strongly convex sublevel set is bounded.** If `f` is `μ`-strongly convex with `μ > 0` on
the sublevel set `{y | f y ≤ a}` and lower semicontinuous on it, then this set is bounded. -/
theorem StrongConvexOn.isBounded_sublevel {a : ℝ} (hf : StrongConvexOn {y | f y ≤ a} μ f)
    (hμ : 0 < μ) (hlsc : LowerSemicontinuousOn f {y | f y ≤ a}) :
    Bornology.IsBounded {y | f y ≤ a} := by
  rcases eq_empty_or_nonempty {y | f y ≤ a} with h | ⟨x, hx⟩
  · rw [h]
    exact Bornology.isBounded_empty
  -- Near `x`, `f > f x - 1` on the sublevel set.
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlsc x hx (f x - 1) (by linarith))
  refine (Metric.isBounded_closedBall (x := x)
    (r := δ + 16 / (μ * δ) + √(8 * (a - f x) / μ))).subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_comm]
  by_contra! hlt
  set r := dist x y
  have hs : 0 ≤ √(8 * (a - f x) / μ) := Real.sqrt_nonneg _
  have h16 : 0 < 16 / (μ * δ) := by positivity
  have hr : 0 < r := by linarith
  -- The point `z` at distance `δ / 2` from `x` towards `y` lies in the sublevel set near `x`.
  set t := δ / (2 * r) with ht_def
  have htr : t * r = δ / 2 := by
    rw [ht_def]
    field_simp
  have ht : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have ht0 : 0 ≤ t := by positivity
  have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
  have hz : f x - 1 < f (AffineMap.lineMap x y t) := hball ⟨by
    rw [Metric.mem_ball, dist_lineMap_left, Real.norm_of_nonneg ht0, htr]; linarith,
    hf.1.lineMap_mem hx hy hmem⟩
  have hseg := hf.map_lineMap_le hx hy hmem
  rw [← dist_eq_norm] at hseg
  -- Comparing the two bounds on `f z` gives `δ μ r² / 8 < δ (a - f x) / 2 + r`.
  have hkey : t * (μ / 4 * r ^ 2) < t * (a - f x) + 1 := by
    nlinarith [show f y ≤ a from hy,
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht)) (mul_nonneg hμ.le (sq_nonneg r))]
  have hkey' : δ / 2 * (μ / 4 * r ^ 2) < δ / 2 * (a - f x) + r := by
    rw [← htr]
    nlinarith [mul_lt_mul_of_pos_right hkey hr]
  -- Since `16 < μ δ r`, this forces `μ r² < 8 (a - f x)`, against `√(8 (a - f x) / μ) < r`.
  have hδr : 16 < r * (μ * δ) := (div_lt_iff₀ (by positivity)).1 (by linarith)
  have hr2 : δ * (μ * r ^ 2) < δ * (8 * (a - f x)) := by
    nlinarith [mul_lt_mul_of_pos_right hδr hr]
  have hsq := (Real.sqrt_lt' hr).1 (by linarith : √(8 * (a - f x) / μ) < r)
  rw [div_lt_iff₀ hμ] at hsq
  nlinarith [lt_of_mul_lt_mul_left hr2 hδ.le]
