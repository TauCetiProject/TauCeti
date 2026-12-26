/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import TauCeti.Analysis.Calculus.DSlope.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.DSlope.Integral

/-!
# Joint continuity of `dslope`

For `f : 𝕜 → E` continuously differentiable on an open set `U` (over `𝕜 = ℝ` or `ℂ`), the divided
slope `(c, w) ↦ dslope f c w` is jointly continuous on `U ×ˢ U`: off the diagonal it is the
difference quotient, and at a diagonal point strict differentiability of `f` makes the nearby
difference quotients converge to the derivative. For holomorphic `f` this yields, via Cauchy's
estimate, a bound on `‖deriv (dslope f c) w‖` uniform for `c` in a compact set and `w` near a point.
These are the analytic inputs Dixon's proof of the homology Cauchy theorem needs about the map
`(c, w) ↦ dslope f c w`. The divided slopes of a family of functions depend continuously on the
parameter and the two points together, as soon as the derivatives of the family are jointly
continuous; this uses the integral representation of `dslope`.

## Main results

* `TauCeti.continuousOn_dslope_prod` — joint continuity of `(c, w) ↦ dslope f c w` on `U ×ˢ U`.
* `TauCeti.continuousOn_uncurry_dslope`: joint continuity of `(x, c, w) ↦ dslope (f x) c w` on an
  open convex set, for a family `f x` with jointly continuous derivatives.
* `TauCeti.continuousOn_dslope_first_arg` — continuity of `c ↦ dslope f c w₀` on a set `U`, for
  `f` continuous on `U` and differentiable at `w₀` (over any nontrivially normed field).
* `TauCeti.continuous_dslope_dslope` — continuity of the double divided difference
  `dslope (dslope f a) b` for `f` continuous and differentiable at the distinct points `a`, `b`.
* `TauCeti.dslope_dslope_dslope_zero_apply` — closed form of the third divided difference at `0`
  in terms of the limit of the second one, with no continuity hypothesis.
* `TauCeti.deriv_dslope_bounded_on_compact` — for holomorphic `f`, a uniform bound on
  `‖deriv (dslope f c) w‖` for `c` in a compact subset of `U` and `w` near a point of `U`.

## Provenance

Adapted from `DslopeIntegral.lean` in the AINTLIB `LeanModularForms` development.
-/

public section

namespace TauCeti

open Set Filter Topology Metric

section NontriviallyNormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E}

/-- **Continuity of `c ↦ dslope f c w₀` on `U`** for `f` continuous on `U` and differentiable
at `w₀`. -/
theorem continuousOn_dslope_first_arg {U : Set 𝕜} {w₀ : 𝕜}
    (hf : ContinuousOn f U) (hd : DifferentiableAt 𝕜 f w₀) :
    ContinuousOn (fun c ↦ dslope f c w₀) U := by
  simp_rw [dslope_comm f _ w₀]
  intro c hc
  rcases eq_or_ne c w₀ with rfl | hne
  · exact (continuousAt_dslope_same.2 hd).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne hne).2 (hf c hc)

/-- **Continuity of the double divided difference.** For `f` continuous and differentiable at the
two distinct points `a` and `b`, the divided difference `dslope (dslope f a) b` is continuous. -/
theorem continuous_dslope_dslope {a b : 𝕜} (hf : Continuous f) (ha : DifferentiableAt 𝕜 f a)
    (hb : DifferentiableAt 𝕜 f b) (hab : a ≠ b) : Continuous (dslope (dslope f a) b) := by
  have h₁ : Continuous (dslope f a) := continuous_iff_continuousAt.2 fun z ↦ by
    rcases eq_or_ne z a with rfl | hz
    · exact continuousAt_dslope_same.2 ha
    · exact (continuousAt_dslope_of_ne hz).2 hf.continuousAt
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  rcases eq_or_ne z b with rfl | hz
  · exact continuousAt_dslope_same.2 ((differentiableAt_dslope_of_ne hab.symm).2 hb)
  · exact (continuousAt_dslope_of_ne hz).2 h₁.continuousAt

/-- Closed form of the third divided difference at `0`: if
`(q w - q 0 - M * w) / w ^ 2` tends to `C` as `w` tends to `0`, then the third divided difference of
`q` at `w ≠ 0` is `(q w - q 0 - M * w - C * w ^ 2) / w ^ 3`. The limit identifies the value `C` of
the second divided difference at `0`, which is the derivative of the first one, and forces `q` to
have derivative `M` at `0`. -/
theorem dslope_dslope_dslope_zero_apply {q : 𝕜 → 𝕜} {M C : 𝕜}
    (hlim : Tendsto (fun w => (q w - q 0 - M * w) / w ^ 2) (𝓝[≠] (0 : 𝕜)) (𝓝 C)) {w : 𝕜}
    (hw : w ≠ 0) :
    dslope (dslope (dslope q 0) 0) 0 w = (q w - q 0 - M * w - C * w ^ 2) / w ^ 3 := by
  have hq' : HasDerivAt q M 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h : Tendsto (fun w => M + w * ((q w - q 0 - M * w) / w ^ 2)) (𝓝[≠] (0 : 𝕜))
        (𝓝 (M + 0 * C)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hlim)
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    rw [slope_def_field, sub_zero]
    field_simp
    ring
  have hD₁w (w : 𝕜) (hw : w ≠ 0) : dslope q 0 w = (q w - q 0) / w := by
    rw [dslope_of_ne _ hw, slope_def_field, sub_zero]
  have hD₂w (w : 𝕜) (hw : w ≠ 0) : dslope (dslope q 0) 0 w = (dslope q 0 w - M) / w := by
    rw [dslope_of_ne _ hw, slope_def_field, dslope_same, hq'.deriv, sub_zero]
  have hd : HasDerivAt (dslope q 0) C 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    rw [slope_def_field, dslope_same, hq'.deriv, sub_zero, hD₁w w hw0]
    field_simp
  have hD₂0 : dslope (dslope q 0) 0 0 = C := by rw [dslope_same, hd.deriv]
  rw [dslope_of_ne _ hw, slope_def_field, hD₂0, sub_zero, hD₂w w hw, hD₁w w hw]
  field_simp

end NontriviallyNormedField

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}

/-- **Joint continuity of `(c, w) ↦ dslope f c w` on `U ×ˢ U`** for `f` continuously
differentiable on an open set `U`. -/
theorem continuousOn_dslope_prod {U : Set 𝕜} (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U) :
    ContinuousOn (fun p : 𝕜 × 𝕜 ↦ dslope f p.1 p.2) (U ×ˢ U) := by
  rintro ⟨c₀, w₀⟩ ⟨hc₀, hw₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne w₀ c₀ with rfl | hne
  · -- On the diagonal, `dslope f c c = deriv f c` is controlled by continuity of `deriv f`, and
    -- the off-diagonal difference quotients by strict differentiability of `f` at `w₀`.
    have hstrict := ((hf.contDiffAt (hU.mem_nhds hw₀)).hasStrictDerivAt_deriv
      one_ne_zero).tendsto_slope
    have hderiv : Tendsto (fun p : 𝕜 × 𝕜 ↦ deriv f p.1) (𝓝 (w₀, w₀)) (𝓝 (deriv f w₀)) :=
      ((hf.continuousOn_deriv_of_isOpen hU le_rfl).continuousAt
        (hU.mem_nhds hw₀)).tendsto.comp continuousAt_fst
    rw [ContinuousAt, dslope_same]
    refine (tendsto_sup.2 ⟨hstrict.congr' ?_, (hderiv.mono_left inf_le_left).congr' ?_⟩).mono_left
      (nhds_eq_nhdsWithin_sup_nhdsWithin (w₀, w₀)
        (union_compl_self {p : 𝕜 × 𝕜 | p.1 ≠ p.2}).symm).le
    · exact eventually_inf_principal.2 <| Eventually.of_forall fun p hp ↦
        (dslope_of_ne f (Ne.symm hp)).symm
    · refine eventually_inf_principal.2 <| Eventually.of_forall fun p hp ↦ ?_
      dsimp only
      rw [show p.2 = p.1 from (not_not.1 hp).symm, dslope_same]
  · -- Off the diagonal, `dslope` is locally the difference quotient.
    have hcont : ∀ z ∈ U, ContinuousAt f z := fun z hz ↦
      hf.continuousOn.continuousAt (hU.mem_nhds hz)
    have h_eq : (fun p : 𝕜 × 𝕜 ↦ (p.2 - p.1)⁻¹ • (f p.2 - f p.1)) =ᶠ[𝓝 (c₀, w₀)]
        fun p ↦ dslope f p.1 p.2 := by
      filter_upwards [(continuous_snd.sub continuous_fst).continuousAt.eventually_ne
        (sub_ne_zero.2 hne)] with p hp
      rw [dslope_of_ne f (sub_ne_zero.1 hp), slope_def_module]
    exact (((continuousAt_snd.sub continuousAt_fst).inv₀ (sub_ne_zero.2 hne)).smul
      (((hcont w₀ hw₀).comp continuousAt_snd).sub
        ((hcont c₀ hc₀).comp continuousAt_fst))).congr h_eq

/-- **Joint continuity of the divided slopes of a family.** Let `U` be open and convex, and let the
functions `f x`, for `x ∈ s`, be differentiable on `U`, with `(x, z) ↦ deriv (f x) z` continuous on
`s ×ˢ U`. Then `(x, c, w) ↦ dslope (f x) c w` is continuous on `s ×ˢ (U ×ˢ U)`, including on the
diagonal `c = w`. -/
theorem continuousOn_uncurry_dslope [CompleteSpace E] {X : Type*} [TopologicalSpace X]
    {f : X → 𝕜 → E} {s : Set X} {U : Set 𝕜} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hf : ∀ x ∈ s, DifferentiableOn 𝕜 (f x) U)
    (hf' : ContinuousOn (fun q : X × 𝕜 ↦ deriv (f q.1) q.2) (s ×ˢ U)) :
    ContinuousOn (fun q : X × 𝕜 × 𝕜 ↦ dslope (f q.1) q.2.1 q.2.2) (s ×ˢ (U ×ˢ U)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  -- The integrand of `dslope_eq_integral_deriv`, with the time clamped to `[0, 1]`, so that the
  -- point stays in `U` for all times.
  let g (q : X × 𝕜 × 𝕜) (t : ℝ) : E :=
    deriv (f q.1) (q.2.1 + (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • (q.2.2 - q.2.1))
  have hmem {q : X × 𝕜 × 𝕜} (hq : q ∈ s ×ˢ (U ×ˢ U)) (t : ℝ) :
      (q.1, q.2.1 + (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • (q.2.2 - q.2.1)) ∈ s ×ˢ U :=
    ⟨hq.1, hUc.add_smul_sub_mem hq.2.1 hq.2.2 (projIcc 0 1 zero_le_one t).property⟩
  have heq : EqOn (fun q : X × 𝕜 × 𝕜 ↦ dslope (f q.1) q.2.1 q.2.2)
      (fun q ↦ ∫ t in (0 : ℝ)..1, g q t) (s ×ˢ (U ×ˢ U)) := by
    intro q hq
    have hC : ContDiffOn 𝕜 1 (f q.1) U := by
      simpa using (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).2 ⟨hf _ hq.1, by simp,
        contDiffOn_zero.2
        (hf'.comp (f := fun z ↦ (q.1, z)) (by fun_prop) fun _ hz ↦ ⟨hq.1, hz⟩)⟩
    simp only
    rw [dslope_eq_integral_deriv hU hC (hUc.segment_subset hq.2.1 hq.2.2)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [g, projIcc_of_mem _ ht]
  refine ContinuousOn.congr ?_ heq
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun r : (s ×ˢ (U ×ˢ U)) × ℝ ↦ ((r.1 : X × 𝕜 × 𝕜).1,
      (r.1 : X × 𝕜 × 𝕜).2.1 + (projIcc (0 : ℝ) 1 zero_le_one r.2 : ℝ) •
        ((r.1 : X × 𝕜 × 𝕜).2.2 - (r.1 : X × 𝕜 × 𝕜).2.1)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : s ×ˢ (U ×ˢ U)) (t : ℝ) ↦ g q t)
    (hf'.comp_continuous hc fun r ↦ hmem r.1.property r.2) 0 1

end RCLike

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}

/-- **Uniform bound on `deriv (dslope f c) w`.** For `f` complex differentiable on an open set `U`,
with `c` ranging over a compact subset of `U` and `w` over a small ball around a point `w₀ ∈ U`,
the norm `‖deriv (dslope f c) w‖` is bounded by a single constant. -/
theorem deriv_dslope_bounded_on_compact {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {w₀ : ℂ}
    (hw₀ : w₀ ∈ U) :
    ∃ C > 0, ∃ δ > 0, ∀ c ∈ K, ∀ w ∈ ball w₀ δ, ‖deriv (dslope f c) w‖ ≤ C := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hw₀)
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall w₀ r)).bddAbove_image
    ((continuousOn_dslope_prod hU (hf.contDiffOn hU)).mono (prod_mono hKU hrU)).norm
  refine ⟨max M 1 / (r / 2), by positivity, r / 2, by positivity, fun c hc w hw ↦ ?_⟩
  have hwr : closedBall w (r / 2) ⊆ closedBall w₀ r :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (((Complex.differentiableOn_dslope (hU.mem_nhds (hKU hc))).mpr hf).diffContOnCl_ball
      (hwr.trans hrU)) fun z hz ↦ ?_
  exact (hM ⟨(c, z), ⟨hc, hwr (sphere_subset_closedBall hz)⟩, rfl⟩).trans (le_max_left _ _)

end Complex

end TauCeti
