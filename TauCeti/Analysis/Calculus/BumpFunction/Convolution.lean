/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero converges uniformly to
any uniformly continuous Banach-valued function, uniformly on a set `s` to a function that is
uniformly continuous on a neighbourhood of `s` (with no measurability assumption off that
neighbourhood), and uniformly on any compact subset of an open set on which the function is
continuous (`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`). For uniformly
continuous functions, this upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
Mollifying a locally integrable function by a normalized bump gives a smooth function
(`ContDiffBump.contDiff_normed_convolution`).
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`), almost-everywhere membership in a closed convex set
(`ContDiffBump.normed_convolution_mem_of_convex`), and its Lipschitz constant, since it averages
the differences of translates (`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function, and averages
`∫ ρ_i (c - t) • g t dt` of an almost-everywhere strongly measurable function `g` tend to `g c`
at every point `c` of continuity (`ContDiffBump.tendsto_integral_normed_sub_smul`). Integrating
a function `H` on a product `X × G` against normalized bumps in the second variable tends to the
integral of `H (·, 0)` when `H` is continuous near `X × {0}` and vanishes for the first variable
outside a compact set (`ContDiffBump.tendsto_integral_prod_normed_smul`).

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_smul`).
Mollifying a continuous function `h` with `‖h‖ ≤ M` along these bumps approximates it in `L¹` of
any finite measure by smooth functions with `‖ψ‖ ≤ M`, supported in a given closed thickening of
the support of `h` (`Continuous.exists_contDiff_norm_le_lintegral_sub_le`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The inner radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rIn_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rIn = R / (2 * (n + 1)) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The outer radius of `ContDiffBump.shrinking` is twice its inner radius. -/
theorem rOut_shrinking_eq_two_mul_rIn (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = 2 * (shrinking hR n : ContDiffBump c).rIn := by
  simp only [rOut_shrinking, rIn_shrinking]
  field_simp

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- On a compact subset `K` of an open set `Ω`, a shrinking sequence of normalized bump kernels
has every translated support `x - tsupport ((φ n).normed μ)` inside `Ω`. -/
theorem exists_seq_sub_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] {μ : Measure E} {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ φ : ℕ → ContDiffBump (0 : E),
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧
      ∀ n, ∀ x ∈ K, ∀ y ∈ tsupport ((φ n).normed μ), x - y ∈ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨shrinking hδ, tendsto_rOut_shrinking hδ, fun n x hx y hy ↦ ?_⟩
  have hsub : tsupport ((shrinking hδ n : ContDiffBump (0 : E)).normed μ) ⊆
      closedBall 0 (shrinking hδ n : ContDiffBump (0 : E)).rOut := by
    rw [← (shrinking hδ n : ContDiffBump (0 : E)).tsupport_eq]
    have hnorm : ((shrinking hδ n : ContDiffBump (0 : E)).normed μ) =
        fun z ↦ (shrinking hδ n : ContDiffBump (0 : E)) z *
          (∫ w, (shrinking hδ n : ContDiffBump (0 : E)) w ∂μ)⁻¹ :=
      funext fun z ↦ by rw [normed_def, div_eq_mul_inv]
    rw [hnorm]
    exact tsupport_mul_subset_left
  have hy' : ‖y‖ ≤ (shrinking hδ n : ContDiffBump (0 : E)).rOut := by
    simpa [mem_closedBall, dist_zero_right] using hsub hy
  refine hδΩ (mem_cthickening_of_dist_le _ x δ _ hx ?_)
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact hy'.trans (rOut_shrinking_le hδ n)

/-- `ContDiffBump.shrinking hR n` is `ContDiffBump.shrinking hR 0` rescaled by the factor `n + 1`,
so all the bumps of the sequence are rescalings of one kernel. -/
theorem shrinking_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (hR : 0 < R) (n : ℕ) (x : E) :
    (shrinking hR n : ContDiffBump (0 : E)) x =
      (shrinking hR 0 : ContDiffBump (0 : E)) (((n : ℝ) + 1) • x) := by
  rw [apply_eq_apply_smul_of_rOut_div_rIn_eq _ (shrinking hR 0)
    (by simp only [rOut_shrinking, rIn_shrinking]; field_simp)]
  congr 2
  simp only [rIn_shrinking]
  field_simp
  norm_num

/-- Integrating against the normalized bump `ContDiffBump.shrinking hR n` is integrating against
the normalized bump `ContDiffBump.shrinking hR 0` after rescaling the variable by `(n + 1)⁻¹`. -/
theorem integral_shrinking_normed_smul {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hR : 0 < R) (n : ℕ) (f : G → F) :
    ∫ t, (shrinking (c := (0 : G)) hR n).normed μ t • f t ∂μ =
      ∫ s, (shrinking (c := (0 : G)) hR 0).normed μ s • f (((n : ℝ) + 1)⁻¹ • s) ∂μ := by
  have hc : (shrinking (c := (0 : G)) hR 0).rIn / (shrinking (c := (0 : G)) hR n).rIn =
      (n : ℝ) + 1 := by
    simp only [rIn_shrinking]
    field_simp
    norm_num
  simpa only [hc] using integral_normed_smul_eq_of_rOut_div_rIn_eq (μ := μ)
    (shrinking (c := (0 : G)) hR n) (shrinking (c := (0 : G)) hR 0)
    (by simp only [rOut_shrinking, rIn_shrinking]; field_simp) f

end Shrinking

section Local

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized-bump convolution of `g` at `x` only depends on the values of `g` on the ball
of radius `ρ.rOut` around `x`. -/
theorem normed_convolution_eq_of_eqOn (ρ : ContDiffBump (0 : G)) {g₁ g₂ : G → F} {x : G}
    (h : Set.EqOn g₁ g₂ (ball x ρ.rOut)) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₁) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₂) x := by
  simp only [convolution_def]
  congr 1 with t
  by_cases ht : ρ.normed μ t = 0
  · simp [ht]
  · have hρt : ρ t ≠ 0 := fun h0 ↦ ht (by simp [ContDiffBump.normed_def, h0])
    have htr : t ∈ ball (0 : G) ρ.rOut := ρ.support_eq ▸ Function.mem_support.2 hρt
    rw [h (by simpa [dist_eq_norm] using htr)]

/-- Convolution with a nonnegative normalized bump averages the differences of translates: if
`dist (g (x - t)) (g (y - t)) ≤ B` for every `t` in the support `ball 0 ρ.rOut` of the bump, then
the convolutions at `x` and `y` are within `B` of each other. -/
theorem dist_normed_convolution_le_of_dist_sub_le [OpensMeasurableSpace G]
    [SecondCountableTopologyEither G F] {g : G → F} (hg : Continuous g)
    (ρ : ContDiffBump (0 : G)) {x y : G} {B : ℝ}
    (hB : ∀ t ∈ Metric.ball (0 : G) ρ.rOut, dist (g (x - t)) (g (y - t)) ≤ B) :
    dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x) ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) y) ≤ B := by
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB 0 (mem_ball_self ρ.rOut_pos))
  by_cases hI : Integrable ρ μ ∧ ∫ t, ρ t ∂μ ≠ 0
  · obtain ⟨hρi, hIne⟩ := hI
    have hρni : Integrable (ρ.normed μ) μ := hρi.div_const _
    have hρn1 : ∫ t, ρ.normed μ t ∂μ = 1 := by
      simp_rw [normed_def, div_eq_mul_inv]
      rw [integral_mul_const, mul_inv_cancel₀ hIne]
    have hbound (t : G) :
        ‖lsmul ℝ ℝ (ρ.normed μ t) (g (x - t)) - lsmul ℝ ℝ (ρ.normed μ t) (g (y - t))‖ ≤
          ρ.normed μ t * B := by
      simp only [lsmul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
      by_cases ht : t ∈ Metric.ball (0 : G) ρ.rOut
      · exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hB t ht)
          (ρ.nonneg_normed t)
      · have h0 : ρ t = 0 := Function.notMem_support.1 (ρ.support_eq ▸ ht)
        simp [normed_def, h0]
    have hmeas (z : G) : AEStronglyMeasurable (fun t ↦ lsmul ℝ ℝ (ρ.normed μ t) (g (z - t))) μ :=
      hρni.aestronglyMeasurable.smul
        (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hdiff : Integrable (fun t ↦
        lsmul ℝ ℝ (ρ.normed μ t) (g (x - t)) - lsmul ℝ ℝ (ρ.normed μ t) (g (y - t))) μ :=
      (hρni.mul_const B).mono' ((hmeas x).sub (hmeas y)) (.of_forall hbound)
    by_cases hx : Integrable (fun t ↦ lsmul ℝ ℝ (ρ.normed μ t) (g (x - t))) μ
    · have hy : Integrable (fun t ↦ lsmul ℝ ℝ (ρ.normed μ t) (g (y - t))) μ :=
        (hx.sub hdiff).congr (.of_forall fun t ↦ by simp)
      rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub hx hy]
      calc ‖∫ t, (lsmul ℝ ℝ (ρ.normed μ t) (g (x - t)) -
              lsmul ℝ ℝ (ρ.normed μ t) (g (y - t))) ∂μ‖
          ≤ ∫ t, ρ.normed μ t * B ∂μ :=
            norm_integral_le_of_norm_le (hρni.mul_const B) (.of_forall hbound)
        _ = B := by rw [integral_mul_const, hρn1, one_mul]
    · have hy : ¬ Integrable (fun t ↦ lsmul ℝ ℝ (ρ.normed μ t) (g (y - t))) μ := fun hy ↦
        hx ((hy.add hdiff).congr (.of_forall fun t ↦ by simp))
      rw [convolution_def, convolution_def, integral_undef hx, integral_undef hy, dist_self]
      exact hB0
  · have hI0 : ∫ t, ρ t ∂μ = 0 := by
      by_cases hρi : Integrable ρ μ
      · exact not_ne_iff.1 fun hne ↦ hI ⟨hρi, hne⟩
      · exact integral_undef hρi
    have h0 : ρ.normed μ = 0 := funext fun t ↦ by simp [normed_def, hI0]
    simpa [h0, zero_convolution] using hB0

end Local

section FiniteDim

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

/-- The support of a normalized-bump convolution lies in the closed radius-neighborhood
of the support of the other factor, expressed as a Minkowski sum. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : G)) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ closedBall 0 ρ.rOut + tsupport g := by
  apply closure_minimal
  · exact (support_convolution_subset _).trans
      (Set.add_subset_add (fun t ht ↦ ball_subset_closedBall <|
        ρ.support_eq ▸ fun h0 ↦ ht (by simp [normed_def, h0])) subset_closure)
  · exact (isClosed_tsupport g).add_left_of_isCompact (isCompact_closedBall _ _)

/-- Shrinking normalized-bump convolutions and the original function have a common compact
support inside any open set containing the original support. -/
theorem _root_.HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset
    (hg : HasCompactSupport g) {U : Set G} (hU : IsOpen U) (hgU : tsupport g ⊆ U) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (K : Set G), IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ n : ℕ, tsupport ((shrinking (c := (0 : G)) hδ n).normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ K := by
  obtain ⟨δ, hδ, hδU⟩ := hg.isCompact.exists_cthickening_subset_open hU hgU
  let K := closedBall (0 : G) δ + tsupport g
  have hKU : K ⊆ U := by
    simpa only [K, hg.isCompact.closedBall_add hδ.le, zero_vadd] using hδU
  refine ⟨δ, hδ, K, (isCompact_closedBall _ _).add hg.isCompact, hKU, ?_, fun n ↦ ?_⟩
  · exact fun x hx ↦ ⟨0, mem_closedBall_self hδ.le, x, hx, zero_add x⟩
  · exact (shrinking hδ n).tsupport_normed_convolution_subset.trans
      (Set.add_subset_add (closedBall_subset_closedBall (rOut_shrinking_le hδ n)) Set.Subset.rfl)

variable [BorelSpace G]

private theorem normed_eq_zero_or_isFiniteMeasureOnCompacts_and_isNegInvariant
    [μ.IsAddLeftInvariant] (ρ : ContDiffBump (0 : G)) :
    ρ.normed μ = 0 ∨ (IsFiniteMeasureOnCompacts μ ∧ μ.IsNegInvariant) := by
  by_cases hμ : μ (closedBall (0 : G) ρ.rIn) = ⊤
  · left
    have hnot : ¬ Integrable ρ μ := fun hi ↦ by
      have hle : μ (closedBall (0 : G) ρ.rIn) ≤ ∫⁻ x, ‖ρ x‖ₑ ∂μ := by
        calc μ (closedBall (0 : G) ρ.rIn)
            = ∫⁻ _ in closedBall (0 : G) ρ.rIn, 1 ∂μ := by simp
          _ ≤ ∫⁻ x in closedBall (0 : G) ρ.rIn, ‖ρ x‖ₑ ∂μ := setLIntegral_mono'
              measurableSet_closedBall fun x hx ↦ by simp [ρ.one_of_mem_closedBall hx]
          _ ≤ ∫⁻ x, ‖ρ x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      exact hi.hasFiniteIntegral.ne (top_unique (hμ ▸ hle))
    funext t
    simp [normed_def, integral_undef hnot]
  · right
    have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ ball x ρ.rIn) (fun _ ↦ isOpen_ball)
        fun x _ ↦ Set.mem_iUnion.2 ⟨x, mem_ball_self ρ.rIn_pos⟩
      refine (measure_mono ht).trans_lt ((measure_biUnion_finset_le t _).trans_lt
        (ENNReal.sum_lt_top.2 fun x _ ↦ ?_))
      have hball : μ (ball x ρ.rIn) = μ (ball (0 : G) ρ.rIn) := by
        have heq : ball x ρ.rIn = (-x + ·) ⁻¹' ball (0 : G) ρ.rIn := by
          ext y; simp [dist_eq_norm, add_comm, sub_eq_add_neg]
        rw [heq, measure_preimage_add]
      rw [hball]
      exact (measure_mono ball_subset_closedBall).trans_lt (lt_top_iff_ne_top.2 hμ)⟩
    refine ⟨hfin, ?_⟩
    rw [Measure.isAddLeftInvariant_eq_smul μ Measure.addHaar]
    exact ⟨Measure.ext fun s hs ↦ by
      simp [Measure.neg_def, Measure.map_apply measurable_neg hs]⟩

/-- Mollifying a locally integrable function by a normalized bump gives a smooth function. -/
theorem contDiff_normed_convolution [μ.IsAddLeftInvariant] (ρ : ContDiffBump (0 : G))
    (hg : LocallyIntegrable g μ) {n : ℕ∞} : ContDiff ℝ n (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) := by
  rcases normed_eq_zero_or_isFiniteMeasureOnCompacts_and_isNegInvariant (μ := μ) ρ with
    h0 | ⟨_, _⟩
  · rw [h0, zero_convolution]
    exact contDiff_const
  · exact (ρ.hasCompactSupport.comp_left (g := fun r ↦ r / ∫ x, ρ x ∂μ)
      (zero_div _)).contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hg

/-- Every available Fréchet derivative of a `C^N` function commutes with normalized-bump
convolution: `Dᵏ (ρ ⋆ f) = ρ ⋆ Dᵏ f` for `k ≤ N`. No support or growth condition on `f` is
needed, since near each point the convolution only reads `f` on a bounded set. -/
theorem iteratedFDeriv_normed_convolution [μ.IsAddLeftInvariant]
    {f : G → F} {N : WithTop ℕ∞} {k : ℕ} (hf : ContDiff ℝ N f) (ρ : ContDiffBump (0 : G))
    (hk : (k : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℝ k (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) =
      ρ.normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f := by
  rcases normed_eq_zero_or_isFiniteMeasureOnCompacts_and_isNegInvariant (μ := μ) ρ with
    h0 | ⟨_, _⟩
  · simp [h0, zero_convolution]
  · have hL : (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ G) F F).comp
        (lsmul ℝ ℝ) = lsmul ℝ ℝ := by
      ext a m
      simp
    have hfk : ContDiff ℝ (k : ℕ∞) f := hf.of_le hk
    funext x₀
    -- Near `x₀` the convolution only reads `f` on `ball x₀ (ρ.rOut + 1)`, where `f` agrees with
    -- the compactly supported cutoff `f₁ = χ f`.
    let χ : ContDiffBump x₀ := ⟨ρ.rOut + 1, ρ.rOut + 2, by linarith [ρ.rOut_pos], by linarith⟩
    set f₁ : G → F := fun x ↦ χ x • f x
    have hf₁ : ContDiff ℝ (k : ℕ∞) f₁ := χ.contDiff.smul hfk
    have hc₁ : HasCompactSupport f₁ := χ.hasCompactSupport.smul_right
    have heq : Set.EqOn f₁ f (ball x₀ (ρ.rOut + 1)) := fun y hy ↦ by
      simp [f₁, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
    have hsub (x : G) (hx : x ∈ ball x₀ 1) : ball x ρ.rOut ⊆ ball x₀ (ρ.rOut + 1) :=
      ball_subset_ball' (by rw [mem_ball] at hx; linarith)
    have hnear : ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f₁ =ᶠ[𝓝 x₀] ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f :=
      eventually_of_mem (ball_mem_nhds x₀ one_pos) fun x hx ↦
        ρ.normed_convolution_eq_of_eqOn (heq.mono (hsub x hx))
    have hD : Set.EqOn (iteratedFDeriv ℝ k f₁) (iteratedFDeriv ℝ k f) (ball x₀ (ρ.rOut + 1)) :=
      fun y hy ↦ ((eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) heq).iteratedFDeriv ℝ k).eq_of_nhds
    have hcomp : iteratedFDeriv ℝ k (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f₁) =
        ρ.normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f₁ := by
      rw [← hL]
      exact hc₁.iteratedFDeriv_convolution_right (lsmul ℝ ℝ)
        ρ.continuous_normed.locallyIntegrable hf₁ le_rfl
    rw [← (hnear.iteratedFDeriv ℝ k).eq_of_nhds, hcomp]
    exact ρ.normed_convolution_eq_of_eqOn (hD.mono (hsub x₀ (mem_ball_self one_pos)))

/-- On a product `X × G`, multiplying a function `H` that is continuous on `X × ball 0 δ` and
vanishes off `k × G` (with `k` compact) by a normalized bump of outer radius at most `δ / 2` in
the second coordinate yields an integrable function on `X × G`. -/
private theorem integrable_prod_normed_smul [IsLocallyFiniteMeasure μ] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {H : X × G → F} {k : Set X} (hk : IsCompact k)
    (hHk : ∀ x y, x ∉ k → H (x, y) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hH : ContinuousOn H (Set.univ ×ˢ ball (0 : G) δ))
    {ρ : ContDiffBump (0 : G)} (hρ : ρ.rOut ≤ δ / 2) :
    Integrable (fun q : X × G ↦ ρ.normed μ q.2 • H q) (ν.prod μ) := by
  have hball : closedBall (0 : G) (δ / 2) ⊆ ball 0 δ := closedBall_subset_ball (half_lt_self hδ)
  let f : X × G → F := fun q ↦ ρ.normed μ q.2 • H q
  have hf_van : ∀ q ∉ k ×ˢ closedBall (0 : G) (δ / 2), f q = 0 := fun q hq ↦ by
    by_contra hne
    have hq' : ρ.normed μ q.2 ≠ 0 ∧ H q ≠ 0 := by simpa [f, not_or] using hne
    have hy : q.2 ∈ ball (0 : G) ρ.rOut :=
      ρ.support_eq ▸ fun h0 ↦ hq'.1 (by simp [normed_def, h0])
    exact hq ⟨by_contra fun hx ↦ hq'.2 (hHk _ _ hx),
      mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hy).le.trans hρ)⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q.2 ∈ ball (0 : G) δ
    · exact ((ρ.continuous_normed.comp continuous_snd).continuousOn.smul hH).continuousAt
        ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨Set.mem_univ _, hq⟩)
    · have hq' : q.2 ∈ (closedBall (0 : G) (δ / 2))ᶜ := fun h ↦ hq (hball h)
      refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isOpen_univ.prod isClosed_closedBall.isOpen_compl).mem_nhds
        ⟨Set.mem_univ _, hq'⟩] with p hp
      exact (hf_van p fun h ↦ hp.2 h.2).symm
  have hK : IsCompact (k ×ˢ closedBall (0 : G) (δ / 2)) := hk.prod (isCompact_closedBall _ _)
  borelize F
  refine ⟨(stronglyMeasurable_iff_measurable_separable.2
      ⟨hf_cont.measurable, ?_⟩).aestronglyMeasurable, ?_⟩
  · refine ((hK.image hf_cont).insert 0).isSeparable.mono ?_
    rintro _ ⟨q, rfl⟩
    by_cases hq : q ∈ k ×ˢ closedBall (0 : G) (δ / 2)
    · exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hq)
    · exact Set.mem_insert_iff.2 (Or.inl (hf_van q hq))
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
    have hle : ∀ q, ‖f q‖ₑ ≤ (k ×ˢ closedBall (0 : G) (δ / 2)).indicator
        (fun _ ↦ ENNReal.ofReal (max C 0)) q := fun q ↦ by
      by_cases hq : q ∈ k ×ˢ closedBall (0 : G) (δ / 2)
      · rw [Set.indicator_of_mem hq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hC q hq).trans (le_max_left _ _))
      · simp [hf_van q hq, Set.indicator_of_notMem hq]
    exact ((lintegral_mono hle).trans (lintegral_indicator_const_le _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

variable [μ.IsAddHaarMeasure]

/-- Convolution with a nonnegative normalized bump preserves an almost-everywhere bound on the
norm. -/
theorem norm_normed_convolution_le (ρ : ContDiffBump (0 : G)) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (x : G) : ‖(ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ M := by
  simpa only [convolution_def, lsmul_apply, Real.norm_of_nonneg (ρ.nonneg_normed _),
    ρ.integral_normed, one_mul] using
    TauCeti.norm_integral_kernel_smul_sub_le (μ := μ) ρ.integrable_normed
      ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hM)

variable [CompleteSpace F]

/-- **Normalized bumps in the second factor of a product.** Let `H : X × G → F` be continuous on
`X × ball 0 δ` and vanish for `x` outside a compact set. Along any filter of normalized bumps
`ρ i` with outer radii tending to `0`, `∫ (ρ i).normed μ y • H (x, y) d(x, y) → ∫ H (x, 0) dx`.
This is the convergence `ρ_i ⋆ g → g` at `0` (`ContDiffBump.convolution_tendsto_right`) of the
function `g y = ∫ H (x, -y) dx`, which is continuous near `0`. -/
theorem tendsto_integral_prod_normed_smul {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) {H : X × G → F} {k : Set X} (hk : IsCompact k)
    (hHk : ∀ x y, x ∉ k → H (x, y) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hH : ContinuousOn H (Set.univ ×ˢ ball (0 : G) δ)) :
    Tendsto (fun i ↦ ∫ q, (ρ i).normed μ q.2 • H q ∂ν.prod μ)
      l (𝓝 (∫ x, H (x, 0) ∂ν)) := by
  have hball : closedBall (0 : G) (δ / 2) ⊆ ball 0 δ := closedBall_subset_ball (half_lt_self hδ)
  -- `g y = ∫ H (x, -y) dx` is continuous on `closedBall 0 (δ / 2)`.
  set g : G → F := fun y ↦ ∫ x, H (x, -y) ∂ν
  have hg : ContinuousOn g (closedBall 0 (δ / 2)) :=
    continuousOn_integral_of_compact_support (f := fun y x ↦ H (x, -y)) hk
      (hH.comp (continuous_snd.prodMk continuous_fst.neg).continuousOn fun q hq ↦
        ⟨Set.mem_univ _, hball (by simpa using hq.1)⟩) fun y x _ hx ↦ hHk x _ hx
  set g₀ := (closedBall (0 : G) (δ / 2)).indicator g
  have hG0 : ContinuousAt g₀ 0 := (hg.continuousAt (closedBall_mem_nhds _ (half_pos hδ))).congr
    (eventuallyEq_of_mem (closedBall_mem_nhds _ (half_pos hδ)) fun y hy ↦
      (Set.indicator_of_mem hy g).symm)
  have hconv := convolution_tendsto_right (μ := μ) (φ := ρ) (g := fun _ ↦ g₀)
    (k := fun _ ↦ 0) hρ (Eventually.of_forall fun _ ↦
      (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
        (hg.aestronglyMeasurable measurableSet_closedBall)) (hG0.tendsto.comp tendsto_snd)
    tendsto_const_nhds
  have hg₀0 : g₀ 0 = ∫ x, H (x, 0) ∂ν := by
    simp only [g₀, Set.indicator_of_mem (mem_closedBall_self (half_pos hδ).le), g, neg_zero]
  rw [hg₀0] at hconv
  refine hconv.congr' ?_
  filter_upwards [hρ.eventually (ge_mem_nhds (half_pos hδ))] with i hi
  -- By Fubini, `∫ ρ_i (y) • H (x, y)` is the convolution `(ρ_i ⋆ g₀) (0) = ∫ ρ_i (y) • g₀ (-y) dy`.
  have hsupp (y : G) (hy : (ρ i).normed μ y ≠ 0) : -y ∈ closedBall (0 : G) (δ / 2) := by
    have hy' : y ∈ ball (0 : G) (ρ i).rOut := (ρ i).support_normed_eq (μ := μ) ▸ hy
    rw [mem_ball_zero_iff] at hy'
    rw [mem_closedBall_zero_iff, norm_neg]
    exact hy'.le.trans hi
  rw [convolution_def, integral_prod_symm _ (integrable_prod_normed_smul hk hHk hδ hH hi)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [zero_sub, ContinuousLinearMap.lsmul_apply]
  by_cases hy : (ρ i).normed μ y = 0
  · simp [hy]
  · simp [g₀, g, Set.indicator_of_mem (hsupp y hy), integral_smul]

/-- Averages against normalized bumps `ρ i` of outer radii tending to `0`, centred at `c`,
recover the value at `c` of an almost-everywhere strongly measurable function continuous at `c`:
`∫ (ρ i).normed μ (c - t) • g t dt → g c`. -/
theorem tendsto_integral_normed_sub_smul {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0))
    (hmg : AEStronglyMeasurable g μ) {c : G} (hc : ContinuousAt g c) :
    Tendsto (fun i ↦ ∫ t, (ρ i).normed μ (c - t) • g t ∂μ) l (𝓝 (g c)) := by
  have := convolution_tendsto_right (μ := μ) (g := fun _ ↦ g) (k := fun _ ↦ c)
    (φ := ρ) hρ (Eventually.of_forall fun _ ↦ hmg) (hc.tendsto.comp tendsto_snd)
    tendsto_const_nhds
  simpa [convolution_eq_swap] using this

/-- Normalized bumps of shrinking radius approximate a function uniformly on a set `s` when the
function is uniformly continuous on a `δ`-neighbourhood of `s`. Only the values on that
neighbourhood matter, so the function need not be continuous or measurable elsewhere. -/
theorem tendstoUniformlyOn_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {s : Set G}
    {δ : ℝ} (hδ : 0 < δ) (hg : UniformContinuousOn g (thickening δ s)) :
    TendstoUniformlyOn (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l s := by
  set g' : G → F := (thickening δ s).indicator g
  have hmg' : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_indicator_iff isOpen_thickening.measurableSet).2
      (hg.continuousOn.aestronglyMeasurable isOpen_thickening.measurableSet)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuousOn_iff.1 hg (ε / 2) (by positivity)
  filter_upwards [hρ.eventually (gt_mem_nhds (lt_min hη hδ))] with i hi x hx
  have heq : Set.EqOn g g' (ball x (ρ i).rOut) := fun y hy =>
    (Set.indicator_of_mem
      (mem_thickening_iff.2 ⟨x, hx, (mem_ball.1 hy).trans (hi.trans_le (min_le_right _ _))⟩)
      g).symm
  have hgx : g x = g' x := (Set.indicator_of_mem (self_subset_thickening hδ s hx) g).symm
  rw [dist_comm, (ρ i).normed_convolution_eq_of_eqOn heq, hgx]
  refine ((ρ i).dist_normed_convolution_le (μ := μ) hmg' fun y hy => ?_).trans_lt
    (half_lt_self hε)
  have hyx : dist y x < min η δ := (mem_ball.1 hy).trans hi
  rw [← heq hy, ← hgx]
  exact (hgη y (mem_thickening_iff.2 ⟨x, hx, hyx.trans_le (min_le_right _ _)⟩) x
    (self_subset_thickening hδ s hx) (hyx.trans_le (min_le_left _ _))).le

/-- Normalized bumps of shrinking radius approximate a function continuous on an open set `U`
uniformly on every compact subset `K ⊆ U`. -/
theorem tendstoUniformlyOn_normed_convolution_of_continuousOn {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {U K : Set G}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContinuousOn g U) :
    TendstoUniformlyOn (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l K := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact tendstoUniformlyOn_normed_convolution hρ hδ
    (((hK.cthickening.uniformContinuousOn_of_continuous (hg.mono hδU))).mono
      (thickening_subset_cthickening δ K))

/-- Normalized bumps of shrinking radius approximate a uniformly continuous function
uniformly on the whole space. -/
theorem tendstoUniformly_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hg : UniformContinuous g) :
    TendstoUniformly (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l :=
  tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_normed_convolution hρ one_pos
    hg.uniformContinuousOn

/-- As normalized bumps shrink to `0`, integrals against the mollifications of a uniformly
continuous function `g` converge to the integral against `g`: `∫ (ρᵢ ⋆ g) w → ∫ g w` whenever `w`
is integrable. -/
theorem tendsto_integral_normed_convolution_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [SMul F H] [IsBoundedSMul F H] (hg : UniformContinuous g) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {w : G → H} (hw : Integrable w μ) :
    Tendsto (fun i => ∫ x, ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x • w x ∂μ) l
      (𝓝 (∫ x, g x • w x ∂μ)) := by
  by_cases hgw : Integrable (fun x => g x • w x) μ
  · exact (tendstoUniformly_normed_convolution (μ := μ) hρ hg).tendsto_integral_smul_of_integrable
      (Eventually.of_forall fun i =>
        ((ρ i).contDiff_normed_convolution hg.continuous.locallyIntegrable
          (n := ⊤)).continuous.aestronglyMeasurable.smul hw.1)
      hw hgw
  · rw [integral_undef hgw]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_normed_convolution (μ := μ) hρ hg) 1 one_pos] with i hi
    symm
    refine integral_undef fun hgi => hgw ?_
    refine integrable_of_norm_sub_le (hg.continuous.aestronglyMeasurable.smul hw.1) hgi
      hw.norm (.of_forall fun x => ?_)
    rw [← dist_eq_norm, dist_comm]
    have h := dist_pair_smul (g x) (((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hi x).le)

/-- Normalized bumps of radius tending to zero along a filter approximate a function that is
continuous at `x` uniformly on a neighbourhood filter of `x`. This upgrades Mathlib's joint
convergence `ContDiffBump.convolution_tendsto_right` to the form needed for limit theorems of
derivatives such as `hasFDerivAt_of_tendstoUniformlyOnFilter`. -/
theorem tendstoUniformlyOnFilter_normed_convolution {ι : Type*} {l : Filter ι} {x : G}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hgm : AEStronglyMeasurable g μ) (hgx : ContinuousAt g x) :
    TendstoUniformlyOnFilter (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l (𝓝 x) := by
  have hconv : Tendsto (fun p : ι × G => ((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
    ContDiffBump.convolution_tendsto_right (hρ.comp tendsto_fst)
      (Eventually.of_forall fun _ => hgm) (hgx.tendsto.comp tendsto_snd) tendsto_snd
  have hdist : Tendsto (fun p : ι × G =>
      dist (((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2) (g p.2)) (l ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hconv.dist (hgx.tendsto.comp tendsto_snd)
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  simpa only [dist_comm] using (tendsto_order.1 hdist).2 ε hε

/-- Mollifying a locally integrable function with values almost everywhere in a closed convex set
`s` by a normalized bump keeps its values in `s`: the mollification at `x` is the mean of
`g (x - ·)` for the probability measure with density `φ.normed μ`. -/
theorem normed_convolution_mem_of_convex (φ : ContDiffBump (0 : G)) {s : Set F}
    (hs : Convex ℝ s) (hsc : IsClosed s) (hg : LocallyIntegrable g μ) (hgs : ∀ᵐ x ∂μ, g x ∈ s)
    (x : G) : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x ∈ s := by
  have hexists := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (lsmul ℝ ℝ) φ.continuous_normed hg x
  have heq : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x = ∫ t, g (x - t) ∂φ.normedMeasure μ := by
    rw [convolution_def, φ.integral_normedMeasure]
    simp only [lsmul_apply]
  have hae : ∀ᵐ t ∂φ.normedMeasure μ, g (x - t) ∈ s := by
    have hμ : ∀ᵐ t ∂μ, g (x - t) ∈ s :=
      (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hgs
    obtain ⟨M, hsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hμ)
    refine ae_iff.2 (measure_mono_null hsub ?_)
    have hreal : (φ.normedMeasure μ).real M = 0 := by
      have hind : ∫ t, M.indicator (1 : G → ℝ) t ∂φ.normedMeasure μ = 0 := by
        rw [φ.integral_normedMeasure]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [compl_mem_ae_iff.2 hM0] with t ht
        simp [Set.indicator_of_notMem ht]
      rw [integral_indicator_one hMm] at hind
      exact hind
    exact (ENNReal.toReal_eq_zero_iff _).1 hreal |>.resolve_right (measure_ne_top _ _)
  rw [heq]
  refine hs.integral_mem hsc hae ?_
  simpa only [φ.integrable_normedMeasure_iff, ConvolutionExistsAt, lsmul_apply] using hexists

/-- Mollifying a locally integrable function with values almost everywhere in `[a, b]` by a
normalized bump keeps its values in `[a, b]`. -/
theorem normed_convolution_mem_Icc (φ : ContDiffBump (0 : G)) {w : G → ℝ} {a b : ℝ}
    (hw : LocallyIntegrable w μ) (hwab : ∀ᵐ x ∂μ, w x ∈ Set.Icc a b) (x : G) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] w) x ∈ Set.Icc a b :=
  φ.normed_convolution_mem_of_convex (convex_Icc a b) isClosed_Icc hw hwab x

end FiniteDim

end ContDiffBump

/-- Convolution with a nonnegative normalized bump preserves the Lipschitz constant,
including for Banach-valued functions. -/
theorem LipschitzWith.normed_convolution {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [HasContDiffBump G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither G F]
    {g : G → F} {K : ℝ≥0} (hg : LipschitzWith K g) (ρ : ContDiffBump (0 : G)) :
    LipschitzWith K (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ ρ.dist_normed_convolution_le_of_dist_sub_le hg.continuous
    fun t _ ↦ by simpa only [dist_sub_right] using hg.dist_le_mul (x - t) (y - t)

/-- A normalized bump of outer radius `r` changes a Lipschitz function by at most `K * r`. -/
theorem LipschitzWith.dist_normed_convolution_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (φ : ContDiffBump (0 : E)) (x : E) :
    dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ K * φ.rOut := by
  have hint : Integrable (fun t ↦ φ.normed μ t • f (x - t)) μ :=
    (φ.continuous_normed.smul
      (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  have hconst : Integrable (fun t ↦ φ.normed μ t • f x) μ := φ.integrable_normed.smul_const (f x)
  rw [dist_eq_norm, convolution_def]
  conv_lhs => rw [← φ.integral_normed_smul μ (f x)]
  simp only [lsmul_apply]
  rw [← integral_sub hint hconst]
  calc ‖∫ t, (φ.normed μ t • f (x - t) - φ.normed μ t • f x) ∂μ‖
      ≤ ∫ t, φ.normed μ t * ((K : ℝ) * φ.rOut) ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (.of_forall fun t ↦ ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        by_cases ht : t ∈ ball (0 : E) φ.rOut
        · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          rw [← dist_eq_norm]
          exact (hf.dist_le_mul (x - t) x).trans
            (mul_le_mul_of_nonneg_left (by simpa [mem_ball_zero_iff] using (mem_ball.1 ht).le)
              K.coe_nonneg)
        · have h0 : φ.normed μ t = 0 :=
            Function.notMem_support.1 (φ.support_normed_eq (μ := μ) ▸ ht)
          simp [h0]
    _ = K * φ.rOut := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **Smooth bounded approximation in `L¹`.** In `L¹` of a finite measure `ν`, a continuous
function `h` with `‖h x‖ ≤ M` is approximated by smooth functions with `‖ψ x‖ ≤ M`, supported in
any closed thickening of the support of `h`: its mollifications with the normalized bumps
`ContDiffBump.shrinking` converge to it everywhere, hence in `L¹(ν)` by dominated convergence. -/
theorem Continuous.exists_contDiff_norm_le_lintegral_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ν : Measure E}
    [IsFiniteMeasure ν] {h : E → F} (hhc : Continuous h) {M : ℝ} (hhM : ∀ x, ‖h x‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : E → F, ContDiff ℝ ∞ ψ ∧ (∀ x, ‖ψ x‖ ≤ M) ∧ tsupport ψ ⊆ cthickening δ (tsupport h) ∧
      ∫⁻ x, ‖ψ x - h x‖ₑ ∂ν ≤ ε := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  set ψ : ℕ → E → F := fun n => (φ n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] h
  have hψd (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    (φ n).contDiff_normed_convolution hhc.locallyIntegrable
  have hψs (n : ℕ) : tsupport (ψ n) ⊆ cthickening δ (tsupport h) := by
    refine (φ n).tsupport_normed_convolution_subset.trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_cthickening_of_dist_le _ b _ _ hb ?_
    rw [dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
    exact (mem_closedBall.1 ha).trans (ContDiffBump.rOut_shrinking_le hδ n)
  have hψM (n : ℕ) (x : E) : ‖ψ n x‖ ≤ M := (φ n).norm_normed_convolution_le (.of_forall hhM) x
  have he (v : F) (hv : ‖v‖ ≤ M) : ‖v‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hv
  have hlim : Tendsto (fun n => ∫⁻ x, ‖ψ n x - h x‖ₑ ∂ν) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (fun _ => ENNReal.ofReal M + ENNReal.ofReal M) (f := fun _ => 0)
      (fun n => ((hψd n).continuous.sub hhc).eNorm.measurable)
      (fun n => ae_of_all _ fun x =>
        eNorm_sub_le.trans (add_le_add (he _ (hψM n x)) (he _ (hhM x))))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ae_of_all _ fun x => by
        simpa using ((ContDiffBump.convolution_tendsto_right_of_continuous
          (ContDiffBump.tendsto_rOut_shrinking hδ) hhc x).sub_const (h x)).eNorm)
    simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  exact ⟨ψ n, hψd n, hψM n, hψs n, hn.le⟩
