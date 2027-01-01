/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContDiff.DifferentialEquation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Order.Interval.Basic

/-!
# Primitives of integrable functions on the line

Facts about the primitive `t ↦ ∫ s in t₀..t, f s` of a vector-valued function `f`, which are
used to identify weak derivatives on an interval with ordinary primitives.

* `TauCeti.intervalIntegral.exists_continuous_primitive_Icc`: a continuous Banach-valued
  integrand on a closed interval has a globally continuous primitive with the prescribed
  derivative there and the expected increments between points of the interval.
* `ContinuousOn.exists_hasDerivAt_of_isOpen`: a continuous Banach-valued function on an open subset
  of `ℝ`, which need not be an interval, has a primitive there.
* `MeasureTheory.LocallyIntegrableOn.continuousOn_primitive_of_ordConnected`: for an atomless
  measure, local integrability on an interval gives continuity of the primitive there, even
  at included endpoints and for a base point outside the interval. Consequently the image
  of an interval under a real primitive is an interval
  (`MeasureTheory.LocallyIntegrableOn.ordConnected_image_primitive`).
* `TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo`: if `f` is
  integrable on the open interval `(a, b)`, its primitive based at a point of `[a, b]` is
  continuous on the closed interval `[a, b]`.
* `TauCeti.intervalIntegral.tendsto_integral_right_nhds_zero`: for a measure without mass at `a`,
  the integral of any function over `a..b` tends to `0` as `b → a`. No integrability is needed: if
  `f` is not integrable over any interval on one side of `a`, then the integrals over these
  intervals are `0` by convention.
* `TauCeti.intervalIntegral.continuousOn_setIntegral_Ioo_add`: for a measure without atoms and
  `g` integrable on `(s, t)`, the window integral `a ↦ ∫ u in Ioo a (a + α), g u ∂μ` is
  continuous on `[s, t - α]`.
* `TauCeti.intervalIntegral.setIntegral_Ioo_add_adjacent_intervals`: for a measure without atoms,
  a set integral over `(a, c)` splits at any `b ∈ [a, c]` into the integrals over `(a, b)` and
  `(b, c)`.
* `TauCeti.intervalIntegral.tendsto_integral_excise`: excising a symmetric interval around an
  interior point `c ∈ uIoo a b` from an interval-integrable function recovers the full interval
  integral as `ε → 0`.
* `TauCeti.intervalIntegral.continuousOn_integral_prod`: the interval integral
  `(s, t) ↦ ∫ x in s..t, f x ∂μ` is jointly continuous in both endpoints on
  `uIcc a b ×ˢ uIcc a b` whenever `f` is interval integrable on `a..b` and `μ` has no atoms.
* `TauCeti.intervalIntegral.tendsto_sum_integral_Ico_add_sub`: for `a ≤ n` and `f` interval
  integrable on `a..n`, summing `∫ x in (j + δ₁ i)..(j + 1 - δ₂ i), f x ∂μ` over `j ∈ [a, n)`
  converges to `∫ x in a..n, f x ∂μ` as `δ₁, δ₂ → 0` from the right.
* `TauCeti.intervalIntegral.lipschitzWith_primitive`: the primitive of a locally integrable
  function bounded almost everywhere by `K` is `K`-Lipschitz.
* `TauCeti.intervalIntegral.integrableOn_primitive_of_integrableOn_Ioo` and
  `TauCeti.intervalIntegral.integral_norm_primitive_le`: such a primitive is integrable on
  `(a, b)`, with `L¹(a, b)` norm at most `(b - a) ‖f‖₁`.
* `MeasureTheory.IntegrableOn.continuousOn_intervalIntegral_left`: if `f` is integrable on
  `[a, b]`, the primitive `s ↦ ∫ r in s..b, f r` with variable lower limit is continuous on
  `[a, b]`; this is the `Icc` form of Mathlib's
  `intervalIntegral.continuousOn_primitive_interval_left`.
* `ContDiffOn.contDiffOn_primitive`: a `C^n` integrand on an interval has a `C^(n+1)` primitive
  there for any choice of base point.
* `ContinuousOn.eqOn_zero_or_hasDerivWithinAt_primitive`: for a continuous weight on an
  interval and an arbitrary base point, the primitive either vanishes throughout the interval
  or has the expected within derivative.
* `Continuous.contDiff_one_primitive`: the primitive of a continuous function is `C¹`.
* `TauCeti.intervalIntegral.memLp_primitive`: on a bounded interval `(a, b)`, the primitive based
  at a point of `[a, b]` of a function integrable on `(a, b)` lies in every `Lᵖ(a, b)`, for any
  measure finite on compact sets.
* `TauCeti.intervalIntegral.eLpNorm_primitive_le` and
  `TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm`: on a bounded interval `(a, b)`,
  the primitive based at a point of `[a, b]` is bounded by the `L¹(a, b)` norm of `f`, so its
  `Lᵖ(a, b)` norm is at most `(b - a) ^ (1 / p) ‖f‖₁`, and hence at most `(b - a) ‖f‖_p`.
* `TauCeti.intervalIntegral.tendsto_primitive_of_ae_tendsto`: along a countably generated
  filter, a.e. convergence gives pointwise convergence of primitives under eventual a.e.
  strong measurability and a common a.e. bound.
* `TauCeti.intervalIntegral.tendsto_eLpNorm_primitive_comp`: under the same hypotheses with
  limit `0`, for `p < ∞` and `f ∈ Lᵖ`, the primitives based at zero composed with `f`,
  `x ↦ ∫₀^{f x} gₙ`, tend to `0` in `Lᵖ`.
* `TauCeti.intervalIntegral.continuous_of_forall_eq_add_integral`,
  `TauCeti.intervalIntegral.norm_le_of_forall_eq_add_integral` and
  `TauCeti.intervalIntegral.isCompact_closure_range_of_forall_eq_add_integral`: a family of
  primitives `c + ∫_{t₀}^· d v` in `C([a, b], E)` is continuous in `v` when `d v` is continuous in
  `v` in `L¹(a, b)`, is bounded by `‖c‖ + ∫ B` when `‖d v‖ ≤ B`, and then has relatively compact
  range (Arzelà–Ascoli).
* `ContDiff.contDiff_add_one_integral`: the primitive of a `C^k` function on `ℝ` is `C^(k+1)`.
* `Continuous.exists_hasDerivAt_of_integral_eq_zero` and
  `ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero`: a mean-zero function with support
  inside an open interval has a primitive supported inside the same interval.
* `ContDiff.exists_contDiff_deriv_eq_sub_integral_mul`: subtracting the integral times an
  integral-one test gives a primitive supported inside the common open interval.
* `TauCeti.intervalIntegral.integral_eq_of_ae_eq_Icc`: a.e. equal velocities on a closed interval
  give equal integrals from its left endpoint.
* `TauCeti.intervalIntegral.continuousOn_of_forall_eq_add_integral`: a path given by a constant
  plus the integral primitive of an interval-integrable velocity is continuous on the interval.
* `TauCeti.intervalIntegral.affine_primitive_mapsTo_of_convex`: on a positive-length
  interval, two points in a convex set are joined by an affine integral path in that set with
  constant square-integrable velocity.
* `TauCeti.intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral`: on a closed interval
  an integral path based at the left endpoint has its integrable Banach-valued velocity as
  its derivative almost everywhere.
* `ContinuousOn.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral`: a continuous
  Banach-valued velocity gives a C¹ integral path when the base point lies in the interval.
  Its derivative within the interval equals the velocity everywhere.
* `TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le`: integration by parts
  between a `C¹` scalar function `φ : ℝ → 𝕜` (`[RCLike 𝕜]`) and the primitive of an integrable `f`,
  which need not be differentiable anywhere:
  `∫ t in a..b, φ' t • ∫ s in a..t, f s = φ b • ∫ s in a..b, f s - ∫ t in a..b, φ t • f t`.
  It is proved by exchanging the order of integration (Fubini's theorem), so no differentiation of
  the primitive is needed.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace TauCeti

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- For a locally integrable weight on an interval, a primitive with arbitrary base point
either vanishes throughout the interval or differs by a constant from a primitive based
inside the interval. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.eqOn_zero_or_eqOn_add_primitive
    {μ : Measure ℝ} {s : Set ℝ} (hf : LocallyIntegrableOn f s μ) (hs : s.OrdConnected) (a : ℝ) :
    EqOn (fun t ↦ ∫ r in a..t, f r ∂μ) 0 s ∨
      ∃ b ∈ s, EqOn (fun t ↦ ∫ r in a..t, f r ∂μ)
        (fun t ↦ (∫ r in a..b, f r ∂μ) + ∫ r in b..t, f r ∂μ) s := by
  by_cases h : ∃ b ∈ s, IntervalIntegrable f μ a b
  case neg =>
    exact Or.inl fun t ht ↦ _root_.intervalIntegral.integral_undef fun hi ↦ h ⟨t, ht, hi⟩
  obtain ⟨b, hb, hab⟩ := h
  refine Or.inr ⟨b, hb, fun t ht ↦ ?_⟩
  exact (_root_.intervalIntegral.integral_add_adjacent_intervals hab
    (hf.intervalIntegrable (hs.uIcc_subset hb ht))).symm

/-- For an atomless measure, the primitive of a locally integrable weight on an interval
is continuous there, for any base point. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.continuousOn_primitive_of_ordConnected
    {μ : Measure ℝ} [NullSingletonClass μ] {s : Set ℝ} (hf : LocallyIntegrableOn f s μ)
    (hs : s.OrdConnected) (a : ℝ) : ContinuousOn (fun t ↦ ∫ r in a..t, f r ∂μ) s := by
  rcases hf.eqOn_zero_or_eqOn_add_primitive hs a with hz | ⟨b, hb, heq⟩
  · exact (continuousOn_const (c := (0 : E))).congr hz
  refine (continuousOn_const.add ?_).congr heq
  intro x hx
  obtain ⟨c, d, hsub, hb', hx', hnhds⟩ := hs.exists_Icc_mem_nhdsWithin hb hx
  have hcd := hx'.1.trans hx'.2
  have hc := _root_.intervalIntegral.continuousOn_primitive_interval' (a := b)
    (hf.intervalIntegrable (x := c) (y := d) (by rwa [uIcc_of_le hcd])) (by rwa [uIcc_of_le hcd])
  rw [uIcc_of_le hcd] at hc
  exact (hc x hx').mono_of_mem_nhdsWithin hnhds

/-- For an atomless measure, the primitive of a locally integrable real weight on an
interval has an interval as its image, for any base point. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.ordConnected_image_primitive
    {μ : Measure ℝ} [NullSingletonClass μ] {s : Set ℝ} {w : ℝ → ℝ}
    (hw : LocallyIntegrableOn w s μ) (hs : s.OrdConnected) (a : ℝ) :
    ((fun b ↦ ∫ r in a..b, w r ∂μ) '' s).OrdConnected :=
  (hs.isPreconnected.image _ (hw.continuousOn_primitive_of_ordConnected hs a)).ordConnected

/-- The primitive `t ↦ ∫ s in t₀..t, f s ∂μ` of a function integrable on the open interval
`Ioo a b`, based at a point `t₀` of `Icc a b`, is continuous on the closed interval `Icc a b`. -/
theorem continuousOn_primitive_interval_of_integrableOn_Ioo {μ : Measure ℝ}
    [NullSingletonClass μ] {t₀ : ℝ} (hf : IntegrableOn f (Ioo a b) μ) (ht₀ : t₀ ∈ Icc a b) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, f s ∂μ) (Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  simpa [uIcc_of_le hab] using _root_.intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf) (uIcc_of_le hab ▸ ht₀)

/-- For every function `f`, integrable or not, the integral of `f` over `a..b` tends to `0` as `b`
tends to `a`, provided the measure has no mass at `a`. -/
theorem tendsto_integral_right_nhds_zero {μ : Measure ℝ} (f : ℝ → E) (ha : μ {a} = 0) :
    Tendsto (fun b ↦ ∫ x in a..b, f x ∂μ) (𝓝 a) (𝓝 0) := by
  have key {s : Set ℝ} {b₁ b₂ : ℝ} (hs : 𝓝[s] a ≤ 𝓝[Icc b₁ b₂] a)
      (h : IntervalIntegrable f μ (min a b₁) (max a b₂)) :
      Tendsto (fun b ↦ ∫ x in a..b, f x ∂μ) (𝓝[s] a) (𝓝 0) := by
    simpa using (_root_.intervalIntegral.continuousWithinAt_primitive ha h).tendsto.mono_left hs
  rw [← nhdsLE_sup_nhdsGE a, tendsto_sup]
  constructor
  · by_cases h : ∃ b < a, IntervalIntegrable f μ a b
    · obtain ⟨b, hb, h⟩ := h
      exact key (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hb))
        (by simpa [min_eq_right hb.le] using h.symm)
    · push Not at h
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun b hb ↦ ?_)
      rcases (mem_Iic.1 hb).eq_or_lt with rfl | hb
      · simp
      · exact (_root_.intervalIntegral.integral_undef (h b hb)).symm
  · by_cases h : ∃ b > a, IntervalIntegrable f μ a b
    · obtain ⟨b, hb, h⟩ := h
      exact key (nhdsWithin_le_of_mem (Icc_mem_nhdsGE hb))
        (by simpa [max_eq_right (le_of_lt hb)] using h)
    · push Not at h
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun b hb ↦ ?_)
      rcases (mem_Ici.1 hb).eq_or_lt with rfl | hb
      · simp
      · exact (_root_.intervalIntegral.integral_undef (h b hb)).symm

/-- The integral of a function integrable on `(s, t)` over the window `(a, a + α)` is continuous
in the starting point `a ∈ [s, t - α]`, for a measure without atoms. -/
theorem continuousOn_setIntegral_Ioo_add {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → E}
    {s t : ℝ} (hg : IntegrableOn g (Ioo s t) μ) (α : ℝ) :
    ContinuousOn (fun a ↦ ∫ u in Ioo a (a + α), g u ∂μ) (Icc s (t - α)) := by
  -- For a negative length every window is empty.
  rcases lt_or_ge α 0 with hα | hα
  · have h0 : (fun a ↦ ∫ u in Ioo a (a + α), g u ∂μ) = fun _ ↦ 0 := funext fun a ↦ by
      rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
    rw [h0]
    exact continuousOn_const
  rcases (Icc s (t - α)).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact continuousOn_empty _
  have hst : s ≤ t := by linarith [ha₀.1, ha₀.2]
  -- The window integral is a difference of values of the continuous primitive on `[s, t]`.
  have hgI : IntegrableOn g (Icc s t) μ := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hG : ContinuousOn (fun x ↦ ∫ u in s..x, g u ∂μ) (Icc s t) :=
    continuousOn_primitive_interval_of_integrableOn_Ioo hg (left_mem_Icc.2 hst)
  have hii {x y : ℝ} (hx : x ∈ Icc s t) (hy : y ∈ Icc s t) : IntervalIntegrable g μ x y :=
    (hgI.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  refine ((hG.comp (continuous_id.add continuous_const).continuousOn
    fun a (ha : a ∈ Icc s (t - α)) ↦
      ⟨(by linarith [ha.1] : s ≤ a + α), (by linarith [ha.2] : a + α ≤ t)⟩).sub
      (hG.mono fun a (ha : a ∈ Icc s (t - α)) ↦ ⟨ha.1, by linarith [ha.2]⟩)).congr
        fun a ha ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
  rw [_root_.intervalIntegral.integral_interval_sub_left
    (hii (left_mem_Icc.2 hst) ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (hii (left_mem_Icc.2 hst) ⟨ha.1, by linarith [ha.2]⟩),
    _root_.intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- Splitting a set integral over `(a, c)` at a point `b ∈ [a, c]`, for a measure without atoms:
the analogue of `intervalIntegral.integral_add_adjacent_intervals` for open intervals. -/
theorem setIntegral_Ioo_add_adjacent_intervals {μ : Measure ℝ} [NullSingletonClass μ] {c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : IntegrableOn f (Ioo a c) μ) :
    (∫ x in Ioo a b, f x ∂μ) + ∫ x in Ioo b c, f x ∂μ = ∫ x in Ioo a c, f x ∂μ := by
  have hint {x y : ℝ} (hxy : x ≤ y) : ∫ u in Ioo x y, f u ∂μ = ∫ u in x..y, f u ∂μ := by
    rw [_root_.intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
  rw [hint hab, hint hbc, hint (hab.trans hbc)]
  exact _root_.intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hf.mono_set (Ioo_subset_Ioo_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).2 (hf.mono_set (Ioo_subset_Ioo_left hab)))

/-- Symmetric excision around an interior point `c ∈ uIoo a b` of an interval-integrable function
recovers the full interval integral as `ε → 0`. -/
theorem tendsto_integral_excise {μ : Measure ℝ} [NullSingletonClass μ]
    {c : ℝ} (hc : c ∈ uIoo a b) (hf : IntervalIntegrable f μ a b) :
    Tendsto (fun ε : ℝ ↦ (∫ t in a..(c - ε), f t ∂μ) + ∫ t in (c + ε)..b, f t ∂μ)
      (𝓝 0) (𝓝 (∫ t in a..b, f t ∂μ)) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ ∫ t in a..y, f t ∂μ) (uIcc a b) :=
    _root_.intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hprim : ContinuousAt (fun y : ℝ ↦ ∫ t in a..y, f t ∂μ) c :=
    hcont.continuousAt (Icc_mem_nhds hc.1 hc.2)
  have ha1 : Tendsto (fun ε : ℝ ↦ ∫ t in a..(c - ε), f t ∂μ) (𝓝 0)
      (𝓝 (∫ t in a..c, f t ∂μ)) :=
    hprim.tendsto.comp (by simpa using (continuous_sub_left c).tendsto 0)
  have ha2 : Tendsto (fun ε : ℝ ↦ ∫ t in a..(c + ε), f t ∂μ) (𝓝 0)
      (𝓝 (∫ t in a..c, f t ∂μ)) :=
    hprim.tendsto.comp (by simpa using (continuous_const_add c).tendsto 0)
  have hlim : Tendsto
      (fun ε : ℝ ↦ (∫ t in a..(c - ε), f t ∂μ) +
        ((∫ t in a..b, f t ∂μ) - ∫ t in a..(c + ε), f t ∂μ))
      (𝓝 0) (𝓝 (∫ t in a..b, f t ∂μ)) := by
    simpa [add_sub_cancel] using ha1.add (tendsto_const_nhds.sub ha2)
  refine hlim.congr' ?_
  have hmem : ∀ᶠ ε : ℝ in 𝓝 0, c + ε ∈ uIcc a b :=
    (by simpa using (continuous_const_add c).tendsto 0 : Tendsto (c + ·) (𝓝 0) (𝓝 c)).eventually
      (Icc_mem_nhds hc.1 hc.2)
  filter_upwards [hmem] with ε hε
  have hsplit := _root_.intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hε))
    (hf.mono_set (uIcc_subset_uIcc hε right_mem_uIcc))
  rw [← hsplit, add_sub_cancel_left]

/-- The interval integral `(s, t) ↦ ∫ x in s..t, f x ∂μ` is jointly continuous in both endpoints on
`uIcc a b ×ˢ uIcc a b` whenever `f` is interval integrable on `a..b` and `μ` has no atoms. -/
theorem continuousOn_integral_prod {μ : Measure ℝ} [NullSingletonClass μ]
    (hf : IntervalIntegrable f μ a b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x ∂μ) (uIcc a b ×ˢ uIcc a b) := by
  have hprim : ContinuousOn (fun t ↦ ∫ x in a..t, f x ∂μ) (uIcc a b) :=
    _root_.intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ (∫ x in a..p.2, f x ∂μ) - ∫ x in a..p.1, f x ∂μ)
      (uIcc a b ×ˢ uIcc a b) :=
    (hprim.comp (continuous_snd.continuousOn (s := uIcc a b ×ˢ uIcc a b)) fun _ hp ↦ hp.2).sub
      (hprim.comp (continuous_fst.continuousOn (s := uIcc a b ×ˢ uIcc a b)) fun _ hp ↦ hp.1)
  refine hsub.congr fun p ⟨hp1, hp2⟩ ↦ ?_
  exact (_root_.intervalIntegral.integral_interval_sub_left
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hp2))
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hp1))).symm

/-- For integers `a ≤ n`, a function `f` interval integrable on `a..n`, and nonnegative
endpoint perturbations `δ₁, δ₂ → 0`, the sum of integrals `∫ x in (j + δ₁ i)..(j + 1 - δ₂ i), f x`
over `j ∈ Finset.Ico a n` converges to `∫ x in a..n, f x`. -/
theorem tendsto_sum_integral_Ico_add_sub {μ : Measure ℝ} [NullSingletonClass μ]
    {a n : ℤ} (han : a ≤ n) (hf : IntervalIntegrable f μ a n) {ι : Type*} {l : Filter ι}
    {δ₁ δ₂ : ι → ℝ} (hδ₁0 : ∀ᶠ i in l, 0 ≤ δ₁ i) (hδ₂0 : ∀ᶠ i in l, 0 ≤ δ₂ i)
    (hδ₁ : Tendsto δ₁ l (𝓝 0)) (hδ₂ : Tendsto δ₂ l (𝓝 0)) :
    Tendsto
      (fun i => ∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + δ₁ i)..((j : ℝ) + 1 - δ₂ i), f x ∂μ)
      l (𝓝 (∫ x in (a : ℝ)..n, f x ∂μ)) := by
  have hint_unit : ∀ j ∈ Finset.Ico a n, IntervalIntegrable f μ (j : ℝ) ((j : ℝ) + 1) := by
    intro j hj
    obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
    have hsub : uIcc (j : ℝ) ((j : ℝ) + 1) ⊆ uIcc (a : ℝ) (n : ℝ) := by
      rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1), uIcc_of_le (by exact_mod_cast han)]
      exact Icc_subset_Icc (by exact_mod_cast hja) (by exact_mod_cast hjn)
    exact hf.mono_set hsub
  have hsplit : ∫ x in (a : ℝ)..n, f x ∂μ =
      ∑ j ∈ Finset.Ico a n, ∫ x in (j : ℝ)..((j : ℝ) + 1), f x ∂μ := by
    simpa [Int.cast_add, Int.cast_one] using
      (sum_integral_adjacent_intervals_Ico_int (μ := μ) han (fun j : ℤ => (j : ℝ))
        fun j hj => by simpa [Int.cast_add, Int.cast_one] using hint_unit j hj).symm
  rw [hsplit]
  refine tendsto_finsetSum _ fun j hj => ?_
  refine (continuousOn_integral_prod (hint_unit j hj) ((j : ℝ), (j : ℝ) + 1)
    ⟨left_mem_uIcc, right_mem_uIcc⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun i => ((j : ℝ) + δ₁ i, (j : ℝ) + 1 - δ₂ i)) ?_ ?_)
  · simpa using (tendsto_const_nhds (x := (j : ℝ)).add hδ₁).prodMk_nhds
      (tendsto_const_nhds (x := (j : ℝ) + 1).sub hδ₂)
  · filter_upwards [hδ₁0, hδ₂0, hδ₁.eventually (Iio_mem_nhds zero_lt_one),
      hδ₂.eventually (Iio_mem_nhds zero_lt_one)] with i hi10 hi20 hi11 hi21
    rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The primitive `t ↦ ∫ s in t₀..t, f s ∂μ` of a function integrable on `(a, b)`, based at a point
`t₀` of `[a, b]`, lies in every `Lᵖ((a, b), ν)` for any measure `ν` that is finite on compact sets:
it is continuous on the compact interval `[a, b]`. -/
theorem memLp_primitive {μ ν : Measure ℝ} [NullSingletonClass μ] [IsFiniteMeasureOnCompacts ν]
    {p : ENNReal} {t₀ : ℝ} (hf : IntegrableOn f (Ioo a b) μ) (ht₀ : t₀ ∈ Icc a b) :
    MemLp (fun t ↦ ∫ s in t₀..t, f s ∂μ) p (ν.restrict (Ioo a b)) :=
  (continuousOn_primitive_interval_of_integrableOn_Ioo hf ht₀).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p

/-- The primitive `t ↦ ∫ s in t₀..t, f s` of a locally integrable function bounded almost
everywhere by `K` is `K`-Lipschitz. -/
theorem lipschitzWith_primitive {K : NNReal} (hf : LocallyIntegrable f) (hK : ∀ᵐ x, ‖f x‖ ≤ K)
    (t₀ : ℝ) : LipschitzWith K fun t ↦ ∫ s in t₀..t, f s :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [dist_eq_norm, _root_.intervalIntegral.integral_interval_sub_left
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable, Real.dist_eq]
    exact _root_.intervalIntegral.norm_integral_le_of_norm_le_const_ae (hK.mono fun _ hx _ ↦ hx)

/-- The primitive `t ↦ ∫ s in t₀..t, f s ∂μ` of a function integrable on the open interval
`Ioo a b`, based at a point `t₀` of `Icc a b`, is integrable on `Ioo a b` for any measure that is
finite on compact sets. -/
theorem integrableOn_primitive_of_integrableOn_Ioo {μ ν : Measure ℝ} [NullSingletonClass μ]
    [IsFiniteMeasureOnCompacts ν] {t₀ : ℝ} (hf : IntegrableOn f (Ioo a b) μ)
    (ht₀ : t₀ ∈ Icc a b) : IntegrableOn (fun t ↦ ∫ s in t₀..t, f s ∂μ) (Ioo a b) ν :=
  (continuousOn_primitive_interval_of_integrableOn_Ioo hf ht₀).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- The `L¹(a, b)` norm of the primitive `t ↦ ∫ s in t₀..t, f s` of a function integrable on
`(a, b)`, based at a point `t₀` of `[a, b]`, is at most `b - a` times the `L¹(a, b)` norm of `f`. -/
theorem integral_norm_primitive_le {t₀ : ℝ} (hf : IntegrableOn f (Ioo a b)) (ht₀ : t₀ ∈ Icc a b) :
    ∫ t in Ioo a b, ‖∫ s in t₀..t, f s‖ ≤ (b - a) * ∫ s in Ioo a b, ‖f s‖ := by
  calc ∫ t in Ioo a b, ‖∫ s in t₀..t, f s‖ ≤ ∫ _ in Ioo a b, ∫ s in Ioo a b, ‖f s‖ :=
        setIntegral_mono_on (integrableOn_primitive_of_integrableOn_Ioo hf ht₀).norm
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun _ ht ↦
            norm_integral_le_setIntegral_norm hf ht₀ (Ioo_subset_Icc_self ht)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioo_of_le (ht₀.1.trans ht₀.2), smul_eq_mul]

/-- The `Lᵖ(a, b)` norm of the primitive `t ↦ ∫ s in t₀..t, f s` of a function integrable on
`(a, b)`, based at a point `t₀` of `[a, b]`, is at most `(b - a) ^ (1 / p)` times the `L¹(a, b)`
norm of `f`: the primitive is bounded by `∫ s in (a, b), ‖f s‖` at every point. -/
theorem eLpNorm_primitive_le {p : ENNReal} {t₀ : ℝ} (hf : IntegrableOn f (Ioo a b))
    (ht₀ : t₀ ∈ Icc a b) :
    eLpNorm (fun t ↦ ∫ s in t₀..t, f s) p (volume.restrict (Ioo a b)) ≤
      volume (Ioo a b) ^ p.toReal⁻¹ * eLpNorm f 1 (volume.restrict (Ioo a b)) := by
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖∫ s in t₀..t, f s‖ ≤ ∫ s in Ioo a b, ‖f s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_integral_le_setIntegral_norm hf ht₀ (Ioo_subset_Icc_self ht)
  have hm : AEStronglyMeasurable (fun t ↦ ∫ s in t₀..t, f s) (volume.restrict (Ioo a b)) :=
    ((continuousOn_primitive_interval_of_integrableOn_Ioo hf ht₀).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  calc eLpNorm (fun t ↦ ∫ s in t₀..t, f s) p (volume.restrict (Ioo a b))
      ≤ volume.restrict (Ioo a b) univ ^ p.toReal⁻¹ *
          ENNReal.ofReal (∫ s in Ioo a b, ‖f s‖) := eLpNorm_le_of_ae_bound hm hbound
    _ = volume (Ioo a b) ^ p.toReal⁻¹ * eLpNorm f 1 (volume.restrict (Ioo a b)) := by
      rw [Measure.restrict_apply_univ, ofReal_integral_norm_eq_lintegral_eNorm hf,
        eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- The `Lᵖ(a, b)` norm of the primitive `t ↦ ∫ s in t₀..t, f s`, based at a point `t₀` of
`[a, b]`, is at most `b - a` times the `Lᵖ(a, b)` norm of `f`, for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_primitive_le_mul_eLpNorm {p : ENNReal} (hp : 1 ≤ p) {t₀ : ℝ}
    (hf : IntegrableOn f (Ioo a b)) (ht₀ : t₀ ∈ Icc a b) :
    eLpNorm (fun t ↦ ∫ s in t₀..t, f s) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm f p (volume.restrict (Ioo a b)) := by
  rcases (ht₀.1.trans ht₀.2).eq_or_lt with rfl | hab
  · simp
  have hne : volume (Ioo a b) ≠ 0 := by simp [hab]
  -- Hölder's inequality on the bounded interval turns the `L¹` bound into an `Lᵖ` bound.
  calc eLpNorm (fun t ↦ ∫ s in t₀..t, f s) p (volume.restrict (Ioo a b))
      ≤ volume (Ioo a b) ^ p.toReal⁻¹ * eLpNorm f 1 (volume.restrict (Ioo a b)) :=
        eLpNorm_primitive_le hf ht₀
    _ ≤ volume (Ioo a b) ^ p.toReal⁻¹ * (eLpNorm f p (volume.restrict (Ioo a b)) *
          volume (Ioo a b) ^ (1 / (1 : ENNReal).toReal - 1 / p.toReal)) := by
        gcongr
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable
    _ = ENNReal.ofReal (b - a) * eLpNorm f p (volume.restrict (Ioo a b)) := by
        -- The two powers of the interval length combine to its first power.
        have hpow : volume (Ioo a b) ^ p.toReal⁻¹ *
            volume (Ioo a b) ^ (1 / (1 : ENNReal).toReal - 1 / p.toReal) =
              ENNReal.ofReal (b - a) := by
          rw [← ENNReal.rpow_add _ _ hne measure_Ioo_lt_top.ne]
          simp
        rw [← hpow]
        ring

/-! ### Convergence of primitives -/

/-- **Pointwise convergence of primitives.** Let `l` be a countably generated filter.
Suppose that eventually along `l`, `gₙ` is a.e. strongly measurable and bounded almost
everywhere by a common constant `C`.
If `gₙ → g₀` Lebesgue-almost everywhere along `l`, then
`∫ₐᵗ gₙ → ∫ₐᵗ g₀` for all `a` and `t`. -/
theorem tendsto_primitive_of_ae_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ → E} {g₀ : ℝ → E}
    (hg : ∀ᶠ n in l, AEStronglyMeasurable (g n)) {C : ℝ} (hC : ∀ᶠ n in l, ∀ᵐ x, ‖g n x‖ ≤ C)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ g n x) l (𝓝 (g₀ x))) (a t : ℝ) :
    Tendsto (fun n ↦ ∫ s in a..t, g n s) l (𝓝 (∫ s in a..t, g₀ s)) :=
  _root_.intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (hg.mono fun _ hn ↦ hn.restrict) (hC.mono fun _ hn ↦ hn.mono fun _ hx _ ↦ hx)
    intervalIntegrable_const (hlim.mono fun _ hx _ ↦ hx)

/-- **Primitives composed with an `Lᵖ` function.** Let `l` be a countably generated filter.
For `p < ∞` and `f ∈ Lᵖ`, suppose that eventually along `l`, `gₙ` is a.e. strongly measurable and
bounded almost everywhere by a common constant `C`. If `gₙ → 0` Lebesgue-almost everywhere
along `l`, then the compositions `x ↦ ∫₀^{f x} gₙ` tend to `0` in `Lᵖ`. -/
theorem tendsto_eLpNorm_primitive_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ENNReal} (hp : p ≠ ⊤) {f : Ω → ℝ} (hf : MemLp f p P)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {g : ι → ℝ → E}
    (hg : ∀ᶠ n in l, AEStronglyMeasurable (g n)) {C : ℝ} (hC : ∀ᶠ n in l, ∀ᵐ x, ‖g n x‖ ≤ C)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ g n x) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ ∫ s in 0..f x, g n s) p P) l (𝓝 0) := by
  have hψ : ∀ᶠ n in l, Continuous fun t ↦ ∫ s in 0..t, g n s :=
    (hg.and hC).mono fun _ hn ↦
      _root_.intervalIntegral.continuous_primitive
        (fun _ _ ↦ intervalIntegrable_const.mono_fun' hn.1.restrict (ae_restrict_of_ae hn.2)) 0
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) hp
    (hψ.mono fun _ hn ↦ hn.comp_aestronglyMeasurable hf.aestronglyMeasurable) hf
    (C := C.toNNReal)
    (hC.mono fun n hn ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ by
      simpa using tendsto_primitive_of_ae_tendsto (g₀ := 0) hg hC hlim 0 (f x))
  · simpa using h
  · -- `‖∫₀^{f x} gₙ‖ ≤ C |f x|`
    obtain ⟨y, hy⟩ := hn.exists
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hy
    have h := _root_.intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := f x)
      (hn.mono fun _ hx _ ↦ hx)
    rw [Pi.zero_apply, sub_zero, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hC0, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using h)

/-! ### Families of primitives -/

section Family

variable {X : Type*} {μ : Measure ℝ} [NullSingletonClass μ] {t₀ : ℝ} {c : E}

/-- A family of primitives `T v = c + ∫_{t₀}^· d v ∂μ` on `[a, b]`, based at a point `t₀` of
`[a, b]`, is continuous in `v` if the integrands `d v` depend continuously on `v` in `L¹(a, b)`. -/
theorem continuous_of_forall_eq_add_integral [TopologicalSpace X] {d : X → ℝ → E}
    {T : X → C(Icc a b, E)} (ht₀ : t₀ ∈ Icc a b) (hdi : ∀ v, IntegrableOn (d v) (Ioo a b) μ)
    (hdc : ∀ v₀, Continuous fun v ↦ ∫ t in Ioo a b, ‖d v t - d v₀ t‖ ∂μ)
    (hT : ∀ v (t : Icc a b), T v t = c + ∫ s in t₀..t, d v s ∂μ) : Continuous T := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun v ↦ ?_) (by simpa using (hdc v₀).tendsto v₀)
  refine (ContinuousMap.dist_le (integral_nonneg fun _ ↦ norm_nonneg _)).2 fun t ↦ ?_
  rw [hT, hT, dist_eq_norm, add_sub_add_left_eq_sub, ← _root_.intervalIntegral.integral_sub
    ((hdi v).intervalIntegrable_of_mem_Icc ht₀ t.property)
    ((hdi v₀).intervalIntegrable_of_mem_Icc ht₀ t.property)]
  exact norm_integral_le_setIntegral_norm ((hdi v).sub (hdi v₀)) ht₀ t.property

/-- A primitive `g = c + ∫_{t₀}^· d ∂μ` on `[a, b]`, based at a point `t₀` of `[a, b]`, with
`‖d‖ ≤ B` almost everywhere on `(a, b)`, is bounded by `‖c‖ + ∫ B`. -/
theorem norm_le_of_forall_eq_add_integral {d : ℝ → E} {B : ℝ → ℝ} {g : C(Icc a b, E)}
    (ht₀ : t₀ ∈ Icc a b) (hdi : IntegrableOn d (Ioo a b) μ) (hBi : IntegrableOn B (Ioo a b) μ)
    (hdB : ∀ᵐ t ∂μ.restrict (Ioo a b), ‖d t‖ ≤ B t)
    (hg : ∀ t : Icc a b, g t = c + ∫ s in t₀..t, d s ∂μ) :
    ‖g‖ ≤ ‖c‖ + ∫ t in Ioo a b, B t ∂μ := by
  have hB := integral_mono_ae hdi.norm hBi hdB
  refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _)
    ((integral_nonneg fun _ ↦ norm_nonneg _).trans hB))).2 fun t ↦ ?_
  rw [hg]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_integral_le_setIntegral_norm hdi ht₀ t.property).trans hB))

/-- **Arzelà–Ascoli for primitives.** A family of primitives `T v = c + ∫_{t₀}^· d v ∂μ` on
`[a, b]`, based at a point `t₀` of `[a, b]`, whose integrands are dominated almost everywhere on
`(a, b)` by a fixed integrable function `B` has relatively compact range. -/
theorem isCompact_closure_range_of_forall_eq_add_integral [ProperSpace E] {d : X → ℝ → E}
    {B : ℝ → ℝ} {T : X → C(Icc a b, E)} (ht₀ : t₀ ∈ Icc a b)
    (hdi : ∀ v, IntegrableOn (d v) (Ioo a b) μ) (hBi : IntegrableOn B (Ioo a b) μ)
    (hdB : ∀ v, ∀ᵐ t ∂μ.restrict (Ioo a b), ‖d v t‖ ≤ B t)
    (hT : ∀ v (t : Icc a b), T v t = c + ∫ s in t₀..t, d v s ∂μ) :
    IsCompact (closure (range T)) := by
  -- The increments of `T v` are bounded by those of the primitive of `B`.
  have hTinc : ∀ v (y z : Icc a b), dist (T v y) (T v z) ≤ |∫ s in y..z, B s ∂μ| :=
    fun v y z ↦ by
      rw [hT, hT, dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_rev,
        _root_.intervalIntegral.integral_interval_sub_left
          ((hdi v).intervalIntegrable_of_mem_Icc ht₀ z.property)
          ((hdi v).intervalIntegrable_of_mem_Icc ht₀ y.property)]
      exact norm_integral_le_abs_of_ae_norm_le hBi (hdB v) y.property z.property
  set R := ‖c‖ + ∫ t in Ioo a b, B t ∂μ
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous (fun y ↦ ?_)
    fun _ ↦ ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun v ↦ ?_⟩
  · refine Metric.equicontinuousAt_of_continuity_modulus
      (fun z : Icc a b ↦ |∫ s in y..z, B s ∂μ|) ?_ _
      (Eventually.of_forall fun z v ↦ hTinc v y z)
    have hBc : Continuous fun z : Icc a b ↦ ∫ s in y..z, B s ∂μ :=
      (continuousOn_primitive_interval_of_integrableOn_Ioo hBi y.property).comp_continuous
        continuous_subtypeVal Subtype.prop
    simpa using hBc.abs.tendsto y
  · exact mem_closedBall_zero_iff.2 (((T v).norm_coe_le_norm _).trans
      (norm_le_of_forall_eq_add_integral ht₀ (hdi v) hBi (hdB v) (hT v)))

end Family

section Regularity

variable {s : Set ℝ}

/-- On an interval a continuous weight is the within derivative of its primitive,
unless the primitive vanishes identically. This allows arbitrary base points, even
across a nonintegrable singularity, and incomplete codomains. -/
theorem _root_.ContinuousOn.eqOn_zero_or_hasDerivWithinAt_primitive (hf : ContinuousOn f s)
    (hs : s.OrdConnected) (a : ℝ) :
    EqOn (fun t ↦ ∫ r in a..t, f r) 0 s ∨
      ∀ t ∈ s, HasDerivWithinAt (fun x ↦ ∫ r in a..x, f r) (f t) s t := by
  by_cases hE : CompleteSpace E
  case neg =>
    exact Or.inl fun _ _ ↦ _root_.intervalIntegral.integral_of_not_completeSpace hE _ _ _ _
  rcases (hf.locallyIntegrableOn (μ := volume) hs.measurableSet).eqOn_zero_or_eqOn_add_primitive
      hs a with hz | ⟨b, hb, heq⟩
  · exact Or.inl hz
  exact Or.inr fun t ht ↦ ((hf.hasDerivWithinAt_integral hb ht).const_add
    (∫ r in a..b, f r)).congr_of_mem heq ht

/-- A `C^n` integrand on an interval has a `C^(n+1)` primitive there, including at any
endpoints. The base point may lie outside the interval. If the integral from it is undefined
at every point of the interval, then the primitive is identically zero there. -/
theorem _root_.ContDiffOn.contDiffOn_primitive {n : ℕ∞} (hf : ContDiffOn ℝ n f s)
    (hs : s.OrdConnected) (a : ℝ) :
    ContDiffOn ℝ (n + 1) (fun t ↦ ∫ r in a..t, f r) s := by
  rcases hf.continuousOn.eqOn_zero_or_hasDerivWithinAt_primitive hs a with hz | hd
  · exact (contDiffOn_const (c := (0 : E))).congr hz
  apply contDiffOn_succ_of_hasFDerivWithinAt_comp
    (V := fun p : ℝ × E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f p.1)) (S := s ×ˢ univ)
  · exact contDiffOn_const.smulRight (hf.comp contDiffOn_fst fun _ hp ↦ hp.1)
  · exact fun _ ht ↦ ⟨ht, mem_univ _⟩
  intro t ht
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  exact (hd t ht).hasFDerivWithinAt

variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

/-- For a locally finite atomless measure, a continuous weight on an interval has a
continuous primitive there, for any base point. -/
theorem _root_.ContinuousOn.continuousOn_primitive_of_ordConnected [NullSingletonClass μ]
    (hf : ContinuousOn f s) (hs : s.OrdConnected) (a : ℝ) :
    ContinuousOn (fun t ↦ ∫ r in a..t, f r ∂μ) s :=
  (hf.locallyIntegrableOn hs.measurableSet).continuousOn_primitive_of_ordConnected hs a

end Regularity

/-- The primitive `x ↦ ∫ t in a..x, f t` of a `C^k` function on `ℝ` is `C^(k+1)`. -/
theorem _root_.ContDiff.contDiff_add_one_integral {k : ℕ∞} (hf : ContDiff ℝ k f) (a : ℝ) :
    ContDiff ℝ (k + 1) (fun x ↦ ∫ t in a..x, f t) :=
  contDiffOn_univ.mp (hf.contDiffOn.contDiffOn_primitive ordConnected_univ a)

variable [CompleteSpace E]

/-- **Primitives on an open set.** A Banach-valued function that is continuous on an open set `s` of
real numbers, which need not be an interval, has a primitive on `s`. -/
theorem _root_.ContinuousOn.exists_hasDerivAt_of_isOpen {s : Set ℝ} (hf : ContinuousOn f s)
    (hs : IsOpen s) : ∃ F : ℝ → E, ∀ x ∈ s, HasDerivAt F (f x) x := by
  -- The base point of the integral depends only on the component of `x` in `s`.
  let b (C : Set ℝ) : ℝ := Classical.epsilon (· ∈ C)
  refine ⟨fun x ↦ ∫ t in b (connectedComponentIn s x)..x, f t, fun x hx ↦ ?_⟩
  have hxC := mem_connectedComponentIn hx
  have hC := hs.connectedComponentIn.mem_nhds hxC
  have hb : b (connectedComponentIn s x) ∈ connectedComponentIn s x :=
    Classical.epsilon_spec (p := (· ∈ connectedComponentIn s x)) ⟨x, hxC⟩
  have : (connectedComponentIn s x).OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  refine (((hf.mono (connectedComponentIn_subset s x)).hasDerivWithinAt_integral hb hxC).hasDerivAt
    hC).congr_of_eventuallyEq ?_
  filter_upwards [hC] with y hy
  rw [connectedComponentIn_eq hy]

/-- A continuous Banach-valued integrand on a closed interval has a globally continuous
primitive with the prescribed derivative throughout that interval, including its endpoints.
The primitive increments are the oriented integrals between points of the interval. For `b < a`
the interval is empty and the statement is vacuous. -/
theorem exists_continuous_primitive_Icc (hf : ContinuousOn f (Icc a b)) :
    ∃ F : ℝ → E, Continuous F ∧ (∀ x ∈ Icc a b, HasDerivAt F (f x) x) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x = ∫ z in x..y, f z := by
  -- Holding endpoint values constant gives a continuous integrand on the whole line.
  obtain ⟨g, hg, hgf⟩ := hf.exists_continuous_eqOn_Icc
  let F : ℝ → E := fun t ↦ ∫ x in a..t, g x
  refine ⟨F, (_root_.intervalIntegral.differentiable_integral_of_continuous hg).continuous,
    ?_, ?_⟩
  · intro x hx
    rw [← hgf hx]
    exact _root_.intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  · intro x hx y hy
    calc
      F y - F x = ∫ z in x..y, g z :=
        _root_.intervalIntegral.integral_interval_sub_left
          (hg.intervalIntegrable a y) (hg.intervalIntegrable a x)
      _ = _ := _root_.intervalIntegral.integral_congr (hgf.mono (uIcc_subset_Icc hx hy))

omit [CompleteSpace E] in
/-- **Integration by parts against a primitive.** For `a ≤ b`, `f` integrable on `[a, b]` and a
`C¹` scalar function `φ : ℝ → 𝕜` (`[RCLike 𝕜]`),
`∫ t in a..b, φ' t • ∫ s in a..t, f s = φ b • ∫ s in a..b, f s - ∫ t in a..b, φ t • f t`. -/
theorem integral_deriv_smul_primitive_eq_sub_of_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] {φ : ℝ → 𝕜} (hab : a ≤ b)
    (hφ : ContDiff ℝ 1 φ) (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, deriv φ t • ∫ s in a..t, f s =
      φ b • (∫ s in a..b, f s) - ∫ t in a..b, φ t • f t := by
  by_cases hE : CompleteSpace E
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  -- Both sides are iterated integrals of `G t s = φ' t • 1_{s < t} f s` over `[a, b]²`, in the
  -- two possible orders.
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  set G : ℝ → ℝ → E := fun t s ↦ deriv φ t • (Iio t).indicator f s with hG_def
  have hGi : IntegrableOn (Function.uncurry G) (Ι a b ×ˢ Ι a b) := by
    rw [uIoc_of_le hab]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hφd.continuousOn
    have hfi : Integrable f (volume.restrict (Ioc a b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((integrable_const C).mul_prod hfi.norm) ?_ ?_
    · have heq : Function.uncurry G = fun p : ℝ × ℝ ↦
          deriv φ p.1 • {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.2) p := by
        ext ⟨t, s⟩
        simp [G, indicator]
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        hfi.aestronglyMeasurable.comp_snd
      rw [heq]
      exact (hφd.comp continuous_fst).aestronglyMeasurable.smul
        (hm.indicator (measurableSet_lt measurable_snd measurable_fst))
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      simp only [Function.uncurry, G, norm_smul]
      have hCp := hC p.1 (Ioc_subset_Icc_self hp.1)
      exact mul_le_mul hCp (norm_indicator_le_norm_self _ _) (norm_nonneg _)
        ((norm_nonneg _).trans hCp)
  -- Integrating in `s` first gives `φ' t • ∫ s in a..t, f s`.
  have hleft : EqOn (fun t ↦ ∫ s in a..b, G t s) (fun t ↦ deriv φ t • ∫ s in a..t, f s)
      (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hset : Ioc a b ∩ Iio t = Ioo a t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [ht.2]⟩, h.2⟩⟩
    simp only [hG_def, _root_.intervalIntegral.integral_smul]
    rw [_root_.intervalIntegral.integral_of_le hab, _root_.intervalIntegral.integral_of_le ht.1,
      setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]
  -- Integrating in `t` first gives `(φ b - φ s) • f s`.
  have hright : EqOn (fun s ↦ ∫ t in a..b, G t s) (fun s ↦ φ b • f s - φ s • f s)
      (uIcc a b) := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hGs : ∀ t, G t s = (Ioi s).indicator (deriv φ) t • f s := by
      intro t
      by_cases hst : s < t <;> simp [G, indicator, hst]
    calc ∫ t in a..b, G t s = (∫ t in a..b, (Ioi s).indicator (deriv φ) t) • f s := by
          simp only [hGs, _root_.intervalIntegral.integral_smul_const]
      -- The indicator cuts `[a, b]` down to `[s, b]`.
      _ = (∫ t in s..b, deriv φ t) • f s := by
          rw [_root_.intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioi,
            Ioc_inter_Ioi, sup_eq_right.2 hs.1, ← _root_.intervalIntegral.integral_of_le hs.2]
      _ = φ b • f s - φ s • f s := by
          rw [_root_.intervalIntegral.integral_deriv_eq_sub
            (fun x _ ↦ (hφ.differentiable one_ne_zero) x) (hφd.intervalIntegrable _ _), sub_smul]
  rw [← _root_.intervalIntegral.integral_congr hleft,
    intervalIntegral_intervalIntegral_swap hGi,
    _root_.intervalIntegral.integral_congr hright,
    _root_.intervalIntegral.integral_sub ?_ ?_, _root_.intervalIntegral.integral_smul]
  · exact hf.smul (φ b)
  · exact hf.continuousOn_smul hφ.continuous.continuousOn

omit [CompleteSpace E] in
/-- Almost everywhere equal functions on a closed interval have equal integrals from its
left endpoint to any point of the interval. -/
theorem integral_eq_of_ae_eq_Icc {a b s : ℝ} {f g : ℝ → E}
    (hfg : f =ᵐ[volume.restrict (Icc a b)] g) (hs : s ∈ Icc a b) :
    (∫ r in a..s, f r) = ∫ r in a..s, g r := by
  apply _root_.intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hs.1]
  exact ae_mono (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl) hfg

omit [CompleteSpace E] in
/-- A function equal on an interval to a constant plus the primitive of an integrable
function is continuous there. -/
theorem continuousOn_of_forall_eq_add_integral (hab : a ≤ b) (u : ℝ → E)
    (hw : IntervalIntegrable f volume a b)
    (hprimitive : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, f s) :
    ContinuousOn u (Icc a b) := by
  have hc := (continuousOn_const (c := u a)).add
    (_root_.intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc)
  rw [uIcc_of_le hab] at hc
  exact hc.congr hprimitive

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- Two endpoints in a convex set are joined by an affine integral path with constant
square-integrable velocity. -/
theorem affine_primitive_mapsTo_of_convex {a b : ℝ} (hab : a < b) {K : Set F}
    (hK : Convex ℝ K) {p q : F} (hp : p ∈ K) (hq : q ∈ K) :
    MapsTo (fun t ↦ p + ((t - a) / (b - a)) • (q - p)) (Icc a b) K ∧
      p + ((b - a) / (b - a)) • (q - p) = q ∧
      MemLp (fun _ : ℝ ↦ (b - a)⁻¹ • (q - p)) 2 (volume.restrict (Icc a b)) ∧
      ∀ t ∈ Icc a b,
        p + ((t - a) / (b - a)) • (q - p) = p + ∫ _ in a..t, (b - a)⁻¹ • (q - p) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, memLp_const _, ?_⟩
  · intro t ht
    exact hK.add_smul_sub_mem hp hq
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le,
        (div_le_one hba).2 (sub_le_sub_right ht.2 _)⟩
  · simp [hba.ne']
  · intro t _
    simp only [_root_.intervalIntegral.integral_const, smul_smul, div_eq_mul_inv]

/-- An integrable Banach-valued velocity is the classical derivative almost everywhere of
any path given by a constant plus its primitive based at the left endpoint of a closed
interval. -/
theorem ae_hasDerivAt_of_forall_eq_add_integral (hab : a ≤ b) (u : ℝ → E)
    (hf : IntervalIntegrable f volume a b)
    (hprimitive : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, f s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (f t) t := by
  have hFTC := hf.ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at hFTC
  have hmem : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae hFTC, hmem] with t ht htI
  have hd := (ht (Ioo_subset_Icc_self htI) a ⟨le_rfl, hab⟩).const_add (u a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with r hr
  exact hprimitive r (Ioo_subset_Icc_self hr)

/-- On an interval, a path given by a constant plus the primitive of a continuous
Banach-valued velocity based at a point of the interval is `C¹`. Its derivative within
the interval equals the velocity, including at any endpoints. -/
theorem _root_.ContinuousOn.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral
    {s : Set ℝ} [hs : s.OrdConnected] {u q : ℝ → E} {c : E} (hq : ContinuousOn q s) (ha : a ∈ s)
    (hprimitive : ∀ t ∈ s, u t = c + ∫ r in a..t, q r) :
    (∀ t ∈ s, HasDerivWithinAt u (q t) s t) ∧ ContDiffOn ℝ 1 u s := by
  refine ⟨fun t ht ↦ ((hq.hasDerivWithinAt_integral ha ht).const_add c).congr_of_mem
    hprimitive ht, ?_⟩
  have hreg : ContDiffOn ℝ 1 (fun t ↦ ∫ r in a..t, q r) s := by
    simpa using (contDiffOn_zero.mpr hq).contDiffOn_primitive (n := 0) hs a
  exact ((contDiffOn_const (c := c)).add hreg).congr hprimitive

end intervalIntegral

end TauCeti

/-- An interval integral `s ↦ ∫ r in s..b, f r` with variable lower limit is continuous on
`[a, b]` when `f` is integrable on `[a, b]`. This is the `Icc` form of Mathlib's
`intervalIntegral.continuousOn_primitive_interval_left`. -/
theorem MeasureTheory.IntegrableOn.continuousOn_intervalIntegral_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} (hf : IntegrableOn f (Icc a b)) :
    ContinuousOn (fun s ↦ ∫ r in s..b, f r) (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · rw [← uIcc_of_le hab] at hf ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left hf
  · simp [Icc_eq_empty_of_lt hab]

/-- The primitive of a continuous function is `C¹`. -/
theorem Continuous.contDiff_one_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (a : ℝ) : ContDiff ℝ 1 fun z ↦ ∫ s in a..z, f s := by
  simpa using (contDiff_zero.mpr hf).contDiff_add_one_integral (k := 0) a

/-- A continuous function supported inside `Ioo a b` with integral zero has a primitive
whose support is also inside `Ioo a b`. -/
theorem Continuous.exists_hasDerivAt_of_integral_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {φ : ℝ → F} (hφc : Continuous φ) (hφs : tsupport φ ⊆ Ioo a b)
    (hint : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → F, (∀ t, HasDerivAt ψ (φ t) t) ∧ tsupport ψ ⊆ Ioo a b := by
  have hφ0 : ∀ x, x ∉ Ioo a b → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
  rcases le_or_gt b a with hba | hab
  · have hφ0' : φ = 0 := funext fun x ↦ hφ0 x (by simp [Ioo_eq_empty (not_lt.mpr hba)])
    exact ⟨0, fun _ ↦ by simp [hφ0'], by simp⟩
  set ψ : ℝ → F := fun t ↦ ∫ s in a..t, φ s
  have hderiv (t : ℝ) : HasDerivAt ψ (φ t) t :=
    (hφc.integral_hasStrictDerivAt a t).hasDerivAt
  obtain ⟨εa, hεa, hφa⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).1.ne rfl)
  obtain ⟨εb, hεb, hφb⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).2.ne rfl)
  have hleft (t : ℝ) (ht : t < a + εa) : ψ t = 0 :=
    TauCeti.integral_eq_zero_of_lt_add (fun x hx ↦ hφ0 x fun h ↦ h.1.not_ge hx) hφa ht
  have hright (t : ℝ) (ht : b - εb < t) : ψ t = 0 := by
    have hab0 : ∫ s in a..b, φ s = 0 := by
      rw [intervalIntegral.integral_of_le hab.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
          hφ0 s fun h ↦ hs (mem_Ioc.mpr ⟨h.1, h.2.le⟩), hint]
    have htb : ∫ s in t..b, φ s = 0 := by
      rw [← neg_neg t, ← neg_neg b, ← intervalIntegral.integral_comp_neg]
      exact TauCeti.integral_eq_zero_of_lt_add
        (fun x hx ↦ hφ0 _ fun h ↦ h.2.not_ge (le_neg.mp hx))
        (fun y hy ↦ hφb (by rwa [← dist_neg_neg, neg_neg])) (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφc.intervalIntegrable (μ := volume) a t) (hφc.intervalIntegrable t b)
    rwa [htb, add_zero, hab0] at hadd
  have hsupp : tsupport ψ ⊆ Icc (a + εa) (b - εb) := closure_minimal
    (fun t ht ↦ ⟨not_lt.mp fun h ↦ ht (hleft t h), not_lt.mp fun h ↦ ht (hright t h)⟩) isClosed_Icc
  exact ⟨ψ, hderiv, hsupp.trans (Icc_subset_Ioo (lt_add_of_pos_right a hεa) (sub_lt_self b hεb))⟩

/-- A mean-zero `C^n` function supported inside an open interval has a `C^(n + 1)` primitive
supported inside that interval. This includes continuous and smooth functions. -/
theorem ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {n : ℕ∞} {φ : ℝ → F} (hφ : ContDiff ℝ n φ)
    (hφs : tsupport φ ⊆ Ioo a b) (hint : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → F, ContDiff ℝ ((n : ℕ∞ω) + 1) ψ ∧ tsupport ψ ⊆ Ioo a b ∧ deriv ψ = φ := by
  obtain ⟨ψ, hψ, hs⟩ := hφ.continuous.exists_hasDerivAt_of_integral_eq_zero hφs hint
  have hd : deriv ψ = φ := funext fun t ↦ (hψ t).deriv
  refine ⟨ψ, contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hψ t).differentiableAt, ?_, hd ▸ hφ⟩, hs, hd⟩
  exact fun h ↦ (WithTop.coe_ne_top h).elim

/-- Subtracting the integral times an integral-one function gives a supported primitive
whose derivative is the resulting mean-zero function. -/
theorem ContDiff.exists_contDiff_deriv_eq_sub_integral_mul
    {a b : ℝ} {n : ℕ∞} {g ρ : ℝ → ℝ} (hg : ContDiff ℝ n g) (hgS : tsupport g ⊆ Ioo a b)
    (hρ : ContDiff ℝ n ρ) (hρS : tsupport ρ ⊆ Ioo a b) (hρint : ∫ x, ρ x = 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((n : ℕ∞ω) + 1) ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      deriv ψ = fun x ↦ g x - (∫ y, g y) * ρ x := by
  have compact {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo a b) : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hf.trans Ioo_subset_Icc_self)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport (compact hgS)
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport (compact hρS)
  refine (hg.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero ?_ ?_
  · exact (tsupport_sub _ _).trans (union_subset hgS (tsupport_mul_subset_right.trans hρS))
  · rw [integral_sub hgi (hρi.const_mul _), integral_const_mul, hρint, mul_one, sub_self]
