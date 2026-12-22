/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Graph
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Minkowski
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Inextendible causal curves in Minkowski space

Along a future-directed causal or timelike curve `s ↦ (t(s), x(s))` in Minkowski space `ℝ × E`, the
displacement in space is at most the displacement in time, `‖x(d) - x(c)‖ ≤ t(d) - t(c)` for
`c ≤ d`. If the time coordinate is bounded above, the curve is therefore Cauchy towards its upper
end and has a future endpoint, since `ℝ × E` is complete. So such a curve is future inextendible iff
its time coordinate is unbounded above, and past inextendible iff it is unbounded below. In
particular every inextendible causal curve meets every slice `{t = c}`.

An affine line `s ↦ p + s • v` with `v` future-directed timelike or causal is inextendible on `ℝ`,
and none of its restrictions to a bounded open interval is.

## Main results

In the namespace `TauCeti.Manifold`:

* `norm_snd_sub_le_of_isFutureCausalCurve` and `norm_snd_sub_le_of_isFutureTimelikeCurve`: the
  comparison of displacements.
* `isFutureInextendible_minkowski_iff_of_isFutureCausalCurveOn` and its variants for past
  inextendibility and timelike curves: the criterion by the time coordinate.
* `exists_fst_eq_of_isInextendibleCausalCurve`: inextendible causal curves meet every time slice.
* `isInextendibleTimelikeCurve_minkowski_add_smul_iff` and
  `isInextendibleCausalCurve_minkowski_add_smul_iff`: affine lines.
* `LipschitzWith.isInextendibleCausalCurve_graph`: entire graphs of `1`-Lipschitz functions.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold NNReal Pointwise

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

/-! ### A completeness criterion -/

section Complete

variable {F : Type*} [NormedAddCommGroup F] {γ : ℝ → ℝ × F} {s : Set ℝ}

/-- The displacement of a curve in `ℝ × F` between two parameters is that of its first coordinate
if the latter dominates that of the second coordinate. -/
private theorem dist_eq_of_norm_snd_sub_le {p q : ℝ × F} (h : ‖q.2 - p.2‖ ≤ q.1 - p.1) :
    dist q p = q.1 - p.1 := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, abs_of_nonneg ((norm_nonneg _).trans h),
    max_eq_left h]

/-- A curve in `ℝ × F`, `F` complete, whose spatial displacements are bounded by the displacements
in time is future inextendible iff the time coordinate is unbounded above. -/
private theorem isFutureInextendible_iff_not_bddAbove [CompleteSpace F]
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (hasFutureEndpoint_empty γ (γ 0)).not_isFutureInextendible
  have := hs.to_subtype
  have hmono : Monotone fun x : s ↦ (γ x).1 := fun c d hcd ↦
    sub_nonneg.1 ((norm_nonneg _).trans (h c c.property d d.property hcd))
  rw [isFutureInextendible_iff, not_iff_not]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, ?_⟩, fun hb ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmono.ge_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp (hasFutureEndpoint_iff.1 hp)) ⟨x, hx⟩
  · have hc : CauchySeq fun x : s ↦ (γ x).1 :=
      (tendsto_atTop_ciSup hmono (by rwa [image_eq_range] at hb)).cauchySeq
    simp only [hasFutureEndpoint_iff]
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_of_norm_snd_sub_le (h N N.property n n.property hn)]
    exact (le_abs_self _).trans_lt (hN n hn)

/-- A curve in `ℝ × F`, `F` complete, whose spatial displacements are bounded by the displacements
in time is past inextendible iff the time coordinate is unbounded below. -/
private theorem isPastInextendible_iff_not_bddBelow [CompleteSpace F]
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) := by
  let f : ℝ × F ≃ₜ ℝ × F := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl F)
  have himage : (fun x ↦ (f (γ (-x))).1) '' (-s) = -((fun x ↦ (γ x).1) '' s) := by
    ext y
    simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨-x, hx, by simp [← hy, f]⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨-x, by simpa, by simp [hy, f]⟩⟩
  rw [← isFutureInextendible_comp_neg_iff, ← f.isClosedEmbedding.isFutureInextendible_comp_iff,
    ← bddAbove_neg, ← himage]
  refine isFutureInextendible_iff_not_bddAbove fun c hc d hd hcd ↦ ?_
  have := h _ hd _ hc (neg_le_neg hcd)
  rw [norm_sub_rev] at this
  simpa [f, sub_eq_add_neg, add_comm] using this

/-- The comparison of displacements on an arbitrary interval, from that on closed intervals. -/
private theorem forall_norm_snd_sub_le {P : ℝ → ℝ → Prop} (h : ∀ c ∈ s, ∀ d ∈ s, c < d → P c d)
    (hP : ∀ {c d}, P c d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1) :
    ∀ c ∈ s, ∀ d ∈ s, c ≤ d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1 := by
  intro c hc d hd hcd
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  · exact hP (h c hc d hd hcd)

/-- A curve on an interval whose time coordinate is continuous on closed subintervals and unbounded
above and below meets every time slice. -/
private theorem exists_fst_eq (hs : s.OrdConnected)
    (hγ : ∀ x ∈ s, ∀ y ∈ s, x < y → ContinuousOn γ (Icc x y))
    (ha : ¬BddAbove ((fun x ↦ (γ x).1) '' s)) (hb : ¬BddBelow ((fun x ↦ (γ x).1) '' s)) (c : ℝ) :
    ∃ x ∈ s, (γ x).1 = c := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := not_bddAbove_iff.1 ha c
  obtain ⟨_, ⟨x, hx, rfl⟩, hxc⟩ := not_bddBelow_iff.1 hb c
  have hne : x ≠ y := by
    rintro rfl
    exact (hcy.trans hxc).false
  have hcont : ContinuousOn (fun x ↦ (γ x).1) (uIcc x y) := by
    rcases hne.lt_or_gt with h | h
    · rw [uIcc_of_le h.le]
      exact continuous_fst.comp_continuousOn (hγ x hx y hy h)
    · rw [uIcc_of_ge h.le]
      exact continuous_fst.comp_continuousOn (hγ y hy x hx h)
  obtain ⟨z, hz, hzc⟩ := intermediate_value_uIcc hcont (Icc_subset_uIcc ⟨hxc.le, hcy.le⟩)
  exact ⟨z, hs.uIcc_subset hx hy hz, hzc⟩

end Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {γ : ℝ → ℝ × E} {a b c : ℝ} {s : Set ℝ}

/-! ### Displacements along causal curves -/

/-- If almost every velocity `(t', x')` of a locally Lipschitz curve satisfies `‖x'‖ ≤ t'`, the
displacement in space is at most the displacement in time. -/
private theorem norm_snd_sub_le_of_ae (hab : a ≤ b)
    (hγ : IsLocallyLipschitzCurveOn 𝓘(ℝ, ℝ × E) γ (Icc a b))
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), ‖(deriv γ t).2‖ ≤ (deriv γ t).1) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 := by
  have hlip := isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hK
  have h₁ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).1) a b :=
    (LipschitzWith.prod_fst.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have h₂ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).2) a b :=
    (LipschitzWith.prod_snd.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  refine (h₂.norm_sub_le_integral_norm_deriv hab).trans ?_
  rw [← h₁.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hab
    h₂.intervalIntegrable_deriv_of_finiteDimensional.norm h₁.intervalIntegrable_deriv ?_
  filter_upwards [h, hlip.ae_hasDerivAt_Icc] with t ht ⟨_, hd⟩
  have hd₁ : HasDerivAt (fun t ↦ (γ t).1) (deriv γ t).1 t := by
    simpa using hd.hasFDerivAt.fst.hasDerivAt
  have hd₂ : HasDerivAt (fun t ↦ (γ t).2) (deriv γ t).2 t := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  rwa [hd₁.deriv, hd₂.deriv]

/-- **Causal curves in Minkowski space are at most as fast as light**: the displacement in space is
at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurve
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 := by
  obtain ⟨hab, hlip, hv⟩ := isFutureCausalCurve_iff.1 h
  refine norm_snd_sub_le_of_ae hab.le hlip (hv.mono fun t ht ↦ ?_)
  rw [curveVelocity_eq_deriv] at ht
  exact ((isFutureCausal_minkowskiTimeOrientation_iff (E := E) _).1 ht).1

/-- Along a future-directed timelike curve in Minkowski space, the displacement in space is at most
the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureTimelikeCurve
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 := by
  have hlip := h.isPiecewiseContMDiffOn.isLocallyLipschitzCurveOn
  refine norm_snd_sub_le_of_ae h.lt.le hlip ?_
  filter_upwards [(isLocallyLipschitzCurveOn_modelSpace_iff.1 hlip).ae_hasDerivAt_Icc]
    with t ⟨ht, hd⟩
  have hv := h.isFutureTimelike_curveVelocity (Ioo_subset_Icc_self ht)
    hd.differentiableAt.mdifferentiableAt
  rw [curveVelocity_eq_deriv] at hv
  exact ((isFutureTimelike_minkowskiTimeOrientation_iff (E := E) _).1 hv).le

/-! ### Inextendibility -/

/-- **A future-directed causal curve in Minkowski space is future inextendible iff its time
coordinate is unbounded above.** -/
theorem isFutureInextendible_minkowski_iff_of_isFutureCausalCurveOn
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) :=
  isFutureInextendible_iff_not_bddAbove <| forall_norm_snd_sub_le (isFutureCausalCurveOn_iff.1 h)
    norm_snd_sub_le_of_isFutureCausalCurve

/-- **A future-directed causal curve in Minkowski space is past inextendible iff its time
coordinate is unbounded below.** -/
theorem isPastInextendible_minkowski_iff_of_isFutureCausalCurveOn
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) :=
  isPastInextendible_iff_not_bddBelow <| forall_norm_snd_sub_le (isFutureCausalCurveOn_iff.1 h)
    norm_snd_sub_le_of_isFutureCausalCurve

/-- **A future-directed timelike curve in Minkowski space is future inextendible iff its time
coordinate is unbounded above.** -/
theorem isFutureInextendible_minkowski_iff_of_isFutureTimelikeCurveOn
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurveOn γ s) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) :=
  isFutureInextendible_iff_not_bddAbove <| forall_norm_snd_sub_le (isFutureTimelikeCurveOn_iff.1 h)
    norm_snd_sub_le_of_isFutureTimelikeCurve

/-- **A future-directed timelike curve in Minkowski space is past inextendible iff its time
coordinate is unbounded below.** -/
theorem isPastInextendible_minkowski_iff_of_isFutureTimelikeCurveOn
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurveOn γ s) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) :=
  isPastInextendible_iff_not_bddBelow <| forall_norm_snd_sub_le (isFutureTimelikeCurveOn_iff.1 h)
    norm_snd_sub_le_of_isFutureTimelikeCurve

/-- **Inextendible causal curves in Minkowski space meet every time slice** `{t = c}`. -/
theorem exists_fst_eq_of_isInextendibleCausalCurve
    (h : (minkowskiTimeOrientation E k).IsInextendibleCausalCurve γ s) (c : ℝ) :
    ∃ x ∈ s, (γ x).1 = c :=
  exists_fst_eq h.ordConnected (fun x hx y hy hxy ↦ (isLocallyLipschitzCurveOn_modelSpace_iff.1
      (isFutureCausalCurveOn_iff.1 h.isFutureCausalCurveOn x hx y hy
        hxy).isLocallyLipschitzCurveOn).continuousOn)
    ((isFutureInextendible_minkowski_iff_of_isFutureCausalCurveOn h.isFutureCausalCurveOn).1
      h.isFutureInextendible)
    ((isPastInextendible_minkowski_iff_of_isFutureCausalCurveOn h.isFutureCausalCurveOn).1
      h.isPastInextendible) c

/-- **Inextendible timelike curves in Minkowski space meet every time slice** `{t = c}`. -/
theorem exists_fst_eq_of_isInextendibleTimelikeCurve
    (h : (minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve γ s) (c : ℝ) :
    ∃ x ∈ s, (γ x).1 = c :=
  exists_fst_eq h.ordConnected (fun x hx y hy hxy ↦
      (isFutureTimelikeCurveOn_iff.1 h.isFutureTimelikeCurveOn x hx y hy
        hxy).isPiecewiseContMDiffOn.continuousOn)
    ((isFutureInextendible_minkowski_iff_of_isFutureTimelikeCurveOn h.isFutureTimelikeCurveOn).1
      h.isFutureInextendible)
    ((isPastInextendible_minkowski_iff_of_isFutureTimelikeCurveOn h.isFutureTimelikeCurveOn).1
      h.isPastInextendible) c

/-! ### Affine lines and graphs -/

omit [FiniteDimensional ℝ E] in
/-- The time coordinate of an affine line that is not parallel to the time slices takes all
values. -/
private theorem image_fst_add_smul {p v : ℝ × E} (hv : v.1 ≠ 0) :
    (fun s : ℝ ↦ (p + s • v).1) '' univ = univ := by
  refine image_univ_of_surjective fun y ↦ ⟨(y - p.1) / v.1, ?_⟩
  simp [hv]

/-- The affine line `s ↦ p + s • v`, `s ∈ ℝ`, is an inextendible timelike curve in Minkowski space
iff `v = (t, x)` satisfies `‖x‖ < t`. -/
theorem isInextendibleTimelikeCurve_minkowski_add_smul_iff (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve (fun s ↦ p + s • v) univ ↔
      ‖v.2‖ < v.1 := by
  refine ⟨fun h ↦ (isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff one_pos p v).1 <|
    isFutureTimelikeCurveOn_iff.1 h.isFutureTimelikeCurveOn 0 trivial 1 trivial one_pos,
    fun hv ↦ ?_⟩
  have himage := image_fst_add_smul (p := p) ((norm_nonneg _).trans_lt hv).ne'
  have h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurveOn (fun s ↦ p + s • v) univ :=
    isFutureTimelikeCurveOn_iff.2 fun c _ d _ hcd ↦
      (isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff hcd p v).2 hv
  exact ⟨ordConnected_univ, h,
    (isFutureInextendible_minkowski_iff_of_isFutureTimelikeCurveOn h).2 (by rw [himage]; simp),
    (isPastInextendible_minkowski_iff_of_isFutureTimelikeCurveOn h).2 (by rw [himage]; simp)⟩

/-- The affine line `s ↦ p + s • v`, `s ∈ ℝ`, is an inextendible causal curve in Minkowski space
iff `v = (t, x)` is nonzero and satisfies `‖x‖ ≤ t`. -/
theorem isInextendibleCausalCurve_minkowski_add_smul_iff (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsInextendibleCausalCurve (fun s ↦ p + s • v) univ ↔
      ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ (isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff one_pos p v).1 <|
    isFutureCausalCurveOn_iff.1 h.isFutureCausalCurveOn 0 trivial 1 trivial one_pos,
    fun hv ↦ ?_⟩
  have hv₁ : v.1 ≠ 0 := fun h ↦ hv.2 (Prod.ext h (norm_le_zero_iff.1 (hv.1.trans_eq h)))
  have himage := image_fst_add_smul (p := p) hv₁
  have h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn (fun s ↦ p + s • v) univ :=
    isFutureCausalCurveOn_iff.2 fun c _ d _ hcd ↦
      (isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff hcd p v).2 hv
  exact ⟨ordConnected_univ, h,
    (isFutureInextendible_minkowski_iff_of_isFutureCausalCurveOn h).2 (by rw [himage]; simp),
    (isPastInextendible_minkowski_iff_of_isFutureCausalCurveOn h).2 (by rw [himage]; simp)⟩

/-- **Entire graphs.** The graph `s ↦ (s, f s)`, `s ∈ ℝ`, of a function that is Lipschitz with
constant at most `1` is an inextendible causal curve in Minkowski space. -/
theorem _root_.LipschitzWith.isInextendibleCausalCurve_graph {f : ℝ → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : K ≤ 1) :
    (minkowskiTimeOrientation E k).IsInextendibleCausalCurve (fun s ↦ (s, f s)) univ := by
  have h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn (fun s ↦ (s, f s)) univ :=
    isFutureCausalCurveOn_iff.2 fun c _ d _ hcd ↦
      hf.lipschitzOnWith.isFutureCausalCurve_graph hcd hK
  exact ⟨ordConnected_univ, h,
    (isFutureInextendible_minkowski_iff_of_isFutureCausalCurveOn h).2 (by simp),
    (isPastInextendible_minkowski_iff_of_isFutureCausalCurveOn h).2 (by simp)⟩

/-! ### Checks -/

/-- A curve continuous on `ℝ`, for example an affine line, is not inextendible on any bounded open
interval, at either end: its values at `a` and `b` are endpoints. -/
example (p v : ℝ × E) (hab : a < b) :
    ¬IsFutureInextendible (fun s : ℝ ↦ p + s • v) (Ioo a b) ∧
      ¬IsPastInextendible (fun s : ℝ ↦ p + s • v) (Ioo a b) := by
  have h : Continuous fun s : ℝ ↦ p + s • v := by fun_prop
  exact ⟨(hasFutureEndpoint_of_continuousWithinAt (isLUB_Ioo hab)
      h.continuousWithinAt).not_isFutureInextendible,
    (hasPastEndpoint_of_continuousWithinAt (isGLB_Ioo hab)
      h.continuousWithinAt).not_isPastInextendible⟩

/-- The empty interval `(a, a)` is not the parameter interval of an inextendible curve. -/
example : ¬(minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve γ (Ioo a a) := fun h ↦ by
  simpa using h.nonempty

/-- The null line `s ↦ (s, s)` in `ℝ^{1+1}` is an inextendible causal curve and is not timelike. -/
example : (minkowskiTimeOrientation ℝ k).IsInextendibleCausalCurve (fun s ↦ (s, s)) univ ∧
    ¬(minkowskiTimeOrientation ℝ k).IsInextendibleTimelikeCurve (fun s ↦ (s, s)) univ := by
  have h : (fun s : ℝ ↦ (s, s)) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, isInextendibleCausalCurve_minkowski_add_smul_iff,
    isInextendibleTimelikeCurve_minkowski_add_smul_iff]
  simp

end TauCeti.Manifold
