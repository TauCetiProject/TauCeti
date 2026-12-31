/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.MixedDifference
public import TauCeti.Analysis.Sobolev.GraphStep.Couple
import TauCeti.Algebra.Group.ForwardDiff.List
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Sobolev approximants controlled by moduli of smoothness

Let `μ` be a Haar measure on a finite-dimensional real normed space `E` and `1 ≤ p ≤ ∞`. For every
`f ∈ Lᵖ(E; F)` and every scale `t > 0` there is `u ∈ W^{r,p}(E; F)` with

`‖f - u‖ₚ ≤ C ωᵣ(f, t)ₚ` and `‖u‖_{W^{r,p}} ≤ C ∑_{n ≤ r} t⁻ⁿ ωₙ(f, t)ₚ`,

where `C` does not depend on `f` or `t`.

Let `T` be convolution with a normalized bump supported in the ball of radius `t`. The approximant
is `u = f - (1 - T ^ r) ^ r f`. The factor `1 - T ^ r` gains one difference of step at most `t`, so
its `r`-th power is controlled by mixed differences of order `r`. By the geometric sum formula
`u = T ^ r (∑ i < r, (1 - T ^ r) ^ i f)`, so for `n ≤ r` each of `n` derivatives of `u` falls on a
separate factor `T`. The kernel of a differentiated factor has integral zero and `L¹` norm
`O(t⁻¹)`, so each derivative costs `t⁻¹` and gains one difference.

## Main results

* `TauCeti.exists_sobolevGraph_eLpNorm_sub_le_modulusOfSmoothness`: the approximant and its two
  bounds.

## References

* H. Johnen and K. Scherer, *On the equivalence of the K-functional and moduli of continuity*,
  Lecture Notes in Mathematics 571 (1977), 119–140.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 5, §4.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Convolution ENNReal NNReal ContDiff

namespace TauCeti
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (F p) in
/-- Convolution with an integrable scalar kernel, as an operator on `Lᵖ`. -/
private def convLp {k : E → ℝ} (hk : Integrable k μ) : Lp F p μ →L[ℝ] Lp F p μ :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).convolutionLpL μ (by simp) (hk.toL1 k)

private theorem coeFn_convLp {k : E → ℝ} (hk : Integrable k μ) (u : Lp F p μ) :
    convLp F p hk u =ᵐ[μ] k ⋆[lsmul ℝ ℝ, μ] (u : E → F) := by
  refine (coeFn_convolutionLpL _ _ _ u).trans (.of_eq ?_)
  exact convolution_congr _ hk.coeFn_toL1 .rfl

private theorem norm_convLp_le {k : E → ℝ} (hk : Integrable k μ) :
    ‖convLp F p hk‖ ≤ ∫ t, ‖k t‖ ∂μ := by
  refine opNorm_le_bound _ (by positivity) fun u ↦
    (norm_convolutionLpL_apply_apply_le _ _ _ u).trans ?_
  rw [L1.norm_of_fun_eq_integral_norm]
  gcongr
  exact mul_le_of_le_one_left (by positivity) opNorm_lsmul_le

private theorem hasWeakLineDerivOn_convLp [CompleteSpace F] {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : E) (hk : Integrable φ μ)
    (hk' : Integrable (fun x ↦ fderiv ℝ φ x v) μ) (u : Lp F p μ) :
    HasWeakLineDerivOn μ ⊤ (convLp F p hk u) (convLp F p hk' u) v := by
  have hu : LocallyIntegrable u μ := (Lp.memLp u).locallyIntegrable Fact.out
  have hc : ContDiff ℝ 1 (φ ⋆[lsmul ℝ ℝ, μ] (u : E → F)) :=
    hφc.contDiff_convolution_left _ (hφ.of_le (by simp)) hu
  have h := (hc.contDiffOn (s := (⊤ : Opens E))).hasWeakFDerivOn_fderiv (μ := μ)
    |>.hasWeakLineDerivOn v
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · exact ae_restrict_of_ae (coeFn_convLp hk u).symm
  · refine ae_restrict_of_ae ?_
    filter_upwards [coeFn_convLp hk' u] with x hx
    rw [hx, hφc.fderiv_convolution_left_apply _ (hφ.of_le (by simp)) hu]

private theorem convLp_fderiv_comm [CompleteSpace F] {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : E) (hk : Integrable φ μ)
    (hk' : Integrable (fun x ↦ fderiv ℝ φ x v) μ) :
    Commute (convLp F p hk') (convLp F p hk) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  have hloc (w : Lp F p μ) : LocallyIntegrable w μ := (Lp.memLp w).locallyIntegrable Fact.out
  have h := (hasWeakLineDerivOn_top_iff_convolution (hloc _) (hloc _)).1
    (hasWeakLineDerivOn_convLp hφ hφc v hk hk' u) φ hφ hφc
  exact (coeFn_convLp hk' _).trans ((Filter.EventuallyEq.of_eq h).trans (coeFn_convLp hk _).symm)

/-- The derivatives of `T ^ n u`, for `T` convolution with `φ`, distribute over the factors `T`:
along `v₁, …, vₙ` the weak derivative is the product of the convolutions with `∂_{vᵢ} φ`. -/
private theorem hasWeakIteratedLineDerivOn_convLp_pow [CompleteSpace F] {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hk : Integrable φ μ)
    (hk' : ∀ v, Integrable (fun x ↦ fderiv ℝ φ x v) μ) {n : ℕ} (v : Fin n → E) (u : Lp F p μ) :
    HasWeakIteratedLineDerivOn μ ⊤ ((convLp F p hk ^ n) u)
      (((List.ofFn v).reverse.map fun w ↦ convLp F p (hk' w)).prod u) v := by
  induction n generalizing u with
  | zero =>
    simpa using hasWeakIteratedLineDerivOn_self
      (((Lp.memLp u).locallyIntegrable Fact.out).locallyIntegrableOn _) v
  | succ n ih =>
    have hcomm := ((convLp_fderiv_comm (F := F) (p := p) hφ hφc (v 0) hk
      (hk' (v 0))).pow_right n).eq
    have h1 := hasWeakLineDerivOn_convLp hφ hφc (v 0) hk (hk' (v 0)) ((convLp F p hk ^ n) u)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm, ← pow_succ'] at h1
    have h := HasWeakIteratedLineDerivOn.cons h1 (ih (Fin.tail v) (convLp F p (hk' (v 0)) u))
    rw [Fin.cons_self_tail] at h
    simpa [List.ofFn_succ, Fin.tail_def] using h

/-- The increment operator `u ↦ u(· + h) - u` on `Lᵖ`. -/
private def incr (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (h : E) : Lp F p μ →L[ℝ] Lp F p μ :=
  (μ.translateLp (F := F) p h).toContinuousLinearEquiv.toContinuousLinearMap - 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem incr_apply (h : E) (u : Lp F p μ) : incr F p μ h u = μ.translateLp p h u - u := by
  simp [incr]

private theorem commute_convLp_incr {k : E → ℝ} (hk : Integrable k μ) (h : E) :
    Commute (convLp F p hk) (incr F p μ h) := by
  rw [incr]
  refine Commute.sub_right ?_ (Commute.one_right _)
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  have h1 := coeFn_convLp hk (μ.translateLp p h u)
  rw [convolution_congr _ .rfl (Measure.coeFn_translateLp h u)] at h1
  refine h1.trans (.symm ((Measure.coeFn_translateLp h _).trans ?_))
  refine ((measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp
    (coeFn_convLp hk u)).trans (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, convolution_def, add_sub_right_comm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem coeFn_prod_incr (l : List E) (u : Lp F p μ) :
    (l.map (incr F p μ)).prod u =ᵐ[μ] fwdDiffList l u := by
  induction l with
  | nil => simp
  | cons h l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, incr_apply, fwdDiffList_cons]
    filter_upwards [Lp.coeFn_sub (μ.translateLp p h ((l.map (incr F p μ)).prod u))
      ((l.map (incr F p μ)).prod u), Measure.coeFn_translateLp h ((l.map (incr F p μ)).prod u), ih,
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp ih] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, fwdDiff]
    exact congrArg (· - _) h4

/-- If all increments of `u` of step at most `t` are at most `b` and `k` is supported in the ball of
radius `t`, then `‖k ⋆ u - (∫ k) u‖ ≤ ‖k‖₁ b`. -/
private theorem norm_convLp_sub_le {k : E → ℝ} (hkc : HasCompactSupport k) (hk : Continuous k)
    [CompleteSpace F] (hki : Integrable k μ) {t : ℝ} (ht : 0 ≤ t)
    (hkt : Function.support k ⊆ Metric.closedBall 0 t) {u : Lp F p μ} {b : ℝ}
    (hb : ∀ h ∈ Metric.closedBall (0 : E) t, ‖incr F p μ h u‖ ≤ b) :
    ‖convLp F p hki u - (∫ x, k x ∂μ) • u‖ ≤ (∫ x, ‖k x‖ ∂μ) * b := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Metric.mem_closedBall_self ht))
  have key := hkc.eLpNorm_convolution_sub_le_mul hk (L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F))
    (C := 1) (fun a c ↦ by simp [norm_smul]) ((Lp.memLp u).locallyIntegrable Fact.out)
    (Fact.out : 1 ≤ p) (B := ENNReal.ofReal b) fun h hh ↦ by
      have h1 := hb (-h) (by simpa using hkt hh)
      rw [incr_apply, ← ENNReal.ofReal_le_ofReal_iff hb0, ofReal_norm,
        Measure.enorm_translateLp_sub] at h1
      simpa only [sub_eq_add_neg] using h1
  rw [ENNReal.coe_one, one_mul, ← ofReal_integral_norm_eq_lintegral_eNorm hki,
    ← ENNReal.ofReal_mul (by positivity)] at key
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, Lp.eNorm_def]
  refine (eLpNorm_congr_ae ?_).trans_le key
  filter_upwards [Lp.coeFn_sub (convLp F p hki u) ((∫ x, k x ∂μ) • u), coeFn_convLp hki u,
    Lp.coeFn_smul (∫ x, k x ∂μ) u] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, lsmul_apply]

/-- If each operator in the list `Ks` is bounded by `c` times the largest `D i` with `i ∈ s`, and
commutes with every `D i`, then their product is bounded by `c ^ Ks.length` times the largest
product of `Ks.length` operators `D i` with `i ∈ s`. -/
private theorem norm_prod_apply_le {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : ι → X →L[ℝ] X} {s : Set ι} {c : ℝ} {Ks : List (X →L[ℝ] X)}
    (hcomm : ∀ K ∈ Ks, ∀ i, Commute K (D i))
    (hKs : ∀ K ∈ Ks, ∀ (w : X) (b : ℝ), (∀ i ∈ s, ‖D i w‖ ≤ b) → ‖K w‖ ≤ c * b) {u : X} {B : ℝ}
    (hB : ∀ l : List ι, l.length = Ks.length → (∀ i ∈ l, i ∈ s) → ‖(l.map D).prod u‖ ≤ B) :
    ‖Ks.prod u‖ ≤ c ^ Ks.length * B := by
  induction Ks generalizing u with
  | nil => simpa using hB [] rfl (by simp)
  | cons K Ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hcomm hKs
    rw [List.prod_cons, mul_apply_eq_comp, List.length_cons, pow_succ', mul_assoc]
    refine hKs.1 _ _ fun i hi ↦ ?_
    rw [← mul_apply_eq_comp, ← (Commute.list_prod_left _ _ fun K hK ↦ hcomm.2 K hK i).eq,
      mul_apply_eq_comp]
    refine ih hcomm.2 hKs.2 fun l hl hls ↦ ?_
    have := hB (l ++ [i]) (by simp [hl]) (by
      simpa [or_imp, forall_and] using ⟨hls, hi⟩)
    simpa using this

omit [FiniteDimensional ℝ E] in
/-- Mixed differences with steps at most `t` are bounded by the modulus at `t`. -/
private theorem norm_prod_incr_le (f : Lp F p μ) {t : ℝ} (ht : 0 ≤ t) {l : List E}
    (hl : ∀ h ∈ l, h ∈ Metric.closedBall (0 : E) t) :
    ‖(l.map (incr F p μ)).prod f‖ ≤
      2 ^ l.length * l.length ^ l.length * (μ.modulusOfSmoothness p l.length f t).toReal := by
  have hρ : (min 1 p).toReal = 1 := by rw [min_eq_left Fact.out, ENNReal.toReal_one]
  have hfin : μ.modulusOfSmoothness p l.length f t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top f))
      (Measure.modulusOfSmoothness_le_two_pow_rpow_inv_mul (f : E → F) l.length t)
  have h := Measure.eLpNorm_fwdDiffList_rpow_min_le_pow_mul (μ := μ) (p := p) (f : E → F) ht
    fun h hh ↦ mem_closedBall_zero_iff.1 (hl h hh)
  rw [hρ, ENNReal.rpow_one, ENNReal.rpow_one, ← eLpNorm_congr_ae (coeFn_prod_incr l f)] at h
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfin) h).trans_eq ?_
  simp

/-- The properties of the mollifier `T` at scale `t` and of its directional derivatives `K v` that
enter the construction. The operators `1 - T` and `t • K v`, for `v ∈ V`, are both controlled by
increments of step at most `t`. -/
private structure IsSmoothingFamily (t M : ℝ) (T : Lp F p μ →L[ℝ] Lp F p μ)
    (V : Set E) (K : E → Lp F p μ →L[ℝ] Lp F p μ) : Prop where
  norm_le : ‖T‖ ≤ 1
  commute : ∀ h, Commute T (incr F p μ h)
  commute' : ∀ v h, Commute (K v) (incr F p μ h)
  sub_le : ∀ (u : Lp F p μ) (b : ℝ), (∀ h ∈ Metric.closedBall (0 : E) t, ‖incr F p μ h u‖ ≤ b) →
    ‖(1 - T) u‖ ≤ b
  deriv_le : ∀ v ∈ V, ∀ (u : Lp F p μ) (b : ℝ),
    (∀ h ∈ Metric.closedBall (0 : E) t, ‖incr F p μ h u‖ ≤ b) → ‖K v u‖ ≤ t⁻¹ * M * b
  hasWeakIteratedLineDerivOn : ∀ (n : ℕ) (v : Fin n → E) (u : Lp F p μ),
    HasWeakIteratedLineDerivOn μ ⊤ ((T ^ n) u) (((List.ofFn v).reverse.map K).prod u) v

/-- Convolution with the derivative along `v` of a normalized bump `φ` supported in the ball of
radius `t` is controlled by increments of step at most `t`. The constant is that of a reference bump
`ψ` of the same shape, multiplied by the ratio of the radii. -/
private theorem norm_convLp_fderiv_normed_apply_le [CompleteSpace F] {φ ψ : ContDiffBump (0 : E)}
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (v : E)
    (hk : Integrable (fun x ↦ fderiv ℝ (φ.normed μ) x v) μ) {t : ℝ} (ht : 0 ≤ t)
    (hsupp : tsupport (φ.normed μ) ⊆ Metric.closedBall 0 t) {u : Lp F p μ} {b : ℝ}
    (hb : ∀ h ∈ Metric.closedBall (0 : E) t, ‖incr F p μ h u‖ ≤ b) :
    ‖convLp F p hk u‖ ≤ ψ.rIn / φ.rIn * (∫ x, ‖fderiv ℝ (ψ.normed μ) x v‖ ∂μ) * b := by
  have hφc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  have hφ : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have key := norm_convLp_sub_le (hφc.fderiv_apply (𝕜 := ℝ) v) (φ.continuous_fderiv_normed_apply v)
    hk ht (fun x hx ↦ hsupp (support_fderiv_subset ℝ fun h ↦ hx (by simp [h]))) hb
  have hint : ∫ x, fderiv ℝ (φ.normed μ) x v ∂μ = 0 := by
    rw [← integral_apply ((hφ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (hφc.fderiv ℝ)), integral_fderiv_eq_zero_of_hasCompactSupport (hφ.of_le (by simp)) hφc,
      zero_apply]
  rwa [hint, zero_smul, sub_zero, φ.integral_norm_fderiv_normed_apply_eq ψ h] at key

variable (F p μ) in
/-- Convolution with a normalized bump gives a smoothing family at every scale, with a constant `M`
that does not depend on the scale. -/
private theorem exists_isSmoothingFamily [CompleteSpace F] {ι : Type*} [Finite ι] (b : ι → E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∃ (T : Lp F p μ →L[ℝ] Lp F p μ)
      (K : E → Lp F p μ →L[ℝ] Lp F p μ), IsSmoothingFamily t M T (Set.range b) K := by
  cases nonempty_fintype ι
  let ψ : ContDiffBump (0 : E) := ballBump 0 one_pos
  refine ⟨∑ i, ∫ x, ‖fderiv ℝ (ψ.normed μ) x (b i)‖ ∂μ, by positivity, fun t ht ↦ ?_⟩
  let φ : ContDiffBump (0 : E) := ballBump 0 ht
  have hφc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  have hk : Integrable (φ.normed μ) μ := φ.integrable_normed
  have hsupp : tsupport (φ.normed μ) ⊆ Metric.closedBall 0 t :=
    (tsupport_normed_ballBump_subset_ball (μ := μ) 0 ht).trans Metric.ball_subset_closedBall
  have hk' (v : E) : Integrable (fun x ↦ fderiv ℝ (φ.normed μ) x v) μ :=
    (φ.continuous_fderiv_normed_apply v).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) v)
  have hnorm : ∫ x, ‖φ.normed μ x‖ ∂μ = 1 := by
    simp_rw [Real.norm_of_nonneg (φ.nonneg_normed _), φ.integral_normed]
  refine ⟨convLp F p hk, fun v ↦ convLp F p (hk' v), ?_, commute_convLp_incr hk,
    fun v ↦ commute_convLp_incr (hk' v), fun u B hB ↦ ?_, ?_, fun n v u ↦
      hasWeakIteratedLineDerivOn_convLp_pow φ.contDiff_normed hφc hk hk' v u⟩
  · exact (norm_convLp_le hk).trans_eq hnorm
  · have h := norm_convLp_sub_le hφc φ.continuous_normed hk ht.le
      ((subset_tsupport _).trans hsupp) hB
    rwa [hnorm, one_mul, φ.integral_normed, one_smul, norm_sub_rev] at h
  · rintro _ ⟨i, rfl⟩ u B hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self ht.le))
    have hratio : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn := by
      simp only [φ, ψ, ballBump_rIn, ballBump_rOut]
      field_simp
    have hr : ψ.rIn / φ.rIn = t⁻¹ := by
      simp only [φ, ψ, ballBump_rIn]
      field_simp
    refine (norm_convLp_fderiv_normed_apply_le hratio (b i) (hk' (b i)) ht.le hsupp hB).trans ?_
    rw [hr]
    gcongr
    exact Finset.single_le_sum (f := fun i ↦ ∫ x, ‖fderiv ℝ (ψ.normed μ) x (b i)‖ ∂μ)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)

variable {t M : ℝ} {T : Lp F p μ →L[ℝ] Lp F p μ} {V : Set E} {K : E → Lp F p μ →L[ℝ] Lp F p μ}

private theorem norm_pow_le_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : X →L[ℝ] X} {c : ℝ} (hc : 0 ≤ c) (hS : ‖S‖ ≤ c) (n : ℕ) : ‖S ^ n‖ ≤ c ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (by gcongr)

omit [FiniteDimensional ℝ E] in
private theorem IsSmoothingFamily.norm_one_sub_pow_apply_le (hT : IsSmoothingFamily t M T V K)
    (r : ℕ) (u : Lp F p μ) (b : ℝ)
    (hb : ∀ h ∈ Metric.closedBall (0 : E) t, ‖incr F p μ h u‖ ≤ b) :
    ‖(1 - T ^ r) u‖ ≤ r * b := by
  rw [← geom_sum_mul_neg, mul_apply_eq_comp]
  refine (le_opNorm _ _).trans (mul_le_mul ?_ (hT.sub_le u b hb) (norm_nonneg _) r.cast_nonneg)
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_pow_le_pow zero_le_one hT.norm_le i).trans ?_
  simp

omit [FiniteDimensional ℝ E] in
private theorem IsSmoothingFamily.norm_pow_mul_sum_le (hT : IsSmoothingFamily t M T V K)
    (r m : ℕ) : ‖T ^ m * ∑ i ∈ Finset.range r, (1 - T ^ r) ^ i‖ ≤ 2 ^ r := by
  have hT' (n : ℕ) : ‖T ^ n‖ ≤ 1 := by
    simpa using norm_pow_le_pow zero_le_one hT.norm_le n
  have hA : ‖1 - T ^ r‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add norm_id_le (hT' r)).trans_eq one_add_one_eq_two)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hT' m)).trans ?_)
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_pow_le_pow zero_le_two hA i).trans ?_
  rw [geom_sum_eq (by norm_num)]
  norm_num

omit [FiniteDimensional ℝ E] in
/-- The approximant `f - (1 - T ^ r) ^ r f`, with its weak derivatives of order at most `r`. -/
private theorem IsSmoothingFamily.exists_approx (hT : IsSmoothingFamily t M T V K) (ht : 0 < t)
    (r : ℕ) (f : Lp F p μ) :
    ∃ g : Lp F p μ,
      ‖f - g‖ ≤ r ^ r * (2 ^ r * r ^ r * (μ.modulusOfSmoothness p r f t).toReal) ∧
      ∀ n ≤ r, ∀ v : Fin n → E, ∃ d : Lp F p μ, HasWeakIteratedLineDerivOn μ ⊤ g d v ∧
        ((∀ i, v i ∈ V) → ‖d‖ ≤ (t⁻¹ * M) ^ n *
          (2 ^ r * (2 ^ n * n ^ n * (μ.modulusOfSmoothness p n f t).toReal))) := by
  set A : Lp F p μ →L[ℝ] Lp F p μ := 1 - T ^ r with hA
  have hAc (h : E) : Commute A (incr F p μ h) :=
    (Commute.one_left _).sub_left ((hT.commute h).pow_left r)
  have hgeom : T ^ r * ∑ i ∈ Finset.range r, A ^ i = 1 - A ^ r := by
    simpa [hA] using mul_neg_geom_sum A r
  refine ⟨(T ^ r * ∑ i ∈ Finset.range r, A ^ i) f, ?_, fun n hn v ↦ ?_⟩
  · have h := norm_prod_apply_le (Ks := List.replicate r A) (D := incr F p μ) (u := f)
      (s := Metric.closedBall (0 : E) t) (c := r)
      (B := 2 ^ r * r ^ r * (μ.modulusOfSmoothness p r f t).toReal)
      (fun K hK i ↦ by rw [List.eq_of_mem_replicate hK]; exact hAc i)
      (fun K hK w b hb ↦ by
        rw [List.eq_of_mem_replicate hK]; exact hT.norm_one_sub_pow_apply_le r w b hb)
      (fun l hl hs ↦ by
        rw [List.length_replicate] at hl
        simpa only [hl] using norm_prod_incr_le f ht.le hs)
    rw [hgeom]
    simpa using h
  · set Q := T ^ (r - n) * ∑ i ∈ Finset.range r, A ^ i with hQ
    have hQc (h : E) : Commute Q (incr F p μ h) :=
      ((hT.commute h).pow_left _).mul_left (Commute.sum_left _ _ _ fun i _ ↦ (hAc h).pow_left i)
    have hg : T ^ r * ∑ i ∈ Finset.range r, A ^ i = T ^ n * Q := by
      rw [hQ, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]
    refine ⟨((List.ofFn v).reverse.map K).prod (Q f), ?_, fun hv ↦ ?_⟩
    · rw [hg, mul_apply_eq_comp]
      exact hT.hasWeakIteratedLineDerivOn n v (Q f)
    have h := norm_prod_apply_le (Ks := (List.ofFn v).reverse.map K) (D := incr F p μ)
      (u := Q f) (s := Metric.closedBall (0 : E) t) (c := t⁻¹ * M)
      (B := 2 ^ r * (2 ^ n * n ^ n * (μ.modulusOfSmoothness p n f t).toReal)) ?_ ?_ ?_
    · simpa using h
    · simp only [List.mem_map]
      rintro _ ⟨w, -, rfl⟩ i
      exact hT.commute' w i
    · simp only [List.mem_map, List.mem_reverse, List.mem_ofFn]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hT.deriv_le _ (hv i)
    · intro l hl hs
      simp only [List.length_map, List.length_reverse, List.length_ofFn] at hl
      have hc : Commute Q (l.map (incr F p μ)).prod := by
        refine Commute.list_prod_right _ _ fun x hx ↦ ?_
        obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
        exact hQc h
      rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp]
      refine (le_opNorm _ _).trans (mul_le_mul (hT.norm_pow_mul_sum_le r _) ?_ (norm_nonneg _)
        (by positivity))
      simpa only [hl] using norm_prod_incr_le f ht.le hs

/-- Weak derivatives in `Lᵖ` up to order `r` give an element of the Sobolev graph. -/
private theorem exists_sobolevGraph_of_hasWeakIteratedLineDerivOn [CompleteSpace F] {r : ℕ}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) {g : Lp F p μ} {B : ℕ → ℝ}
    (h : ∀ n ≤ r, ∀ v : Fin n → E, ∃ d : Lp F p μ, HasWeakIteratedLineDerivOn μ ⊤ g d v ∧
      ((∀ i, v i ∈ Set.range b) → ‖d‖ ≤ B n)) :
    ∃ u : (sobolevGraph μ ⊤ p F r).Carrier, ⇑((sobolevGraph μ ⊤ p F r).value u) = ⇑g ∧
      ‖u‖ ≤ ∑ n : Fin (r + 1), ‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ ^ (n : ℕ) *
        ((Fintype.card ι : ℝ) ^ (n : ℕ) * B n) := by
  let e := castLpₗᵢ (E := F) (p := p) (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm
  have he (g : Lp F p μ) : ⇑(e g) = ⇑g := funext (coeFn_castLpₗᵢ _ g)
  have hmem : MemWkp r p ⊤ (e g) μ := by
    refine memWkp_iff.2 ⟨Lp.memLp _, fun n hn v ↦ ?_⟩
    obtain ⟨d, hd, -⟩ := h n hn v
    exact ⟨e d, Lp.memLp _, by rwa [he, he]⟩
  obtain ⟨u, hu, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq _).1 hmem
  refine ⟨u, by rw [hu, he], (norm_le_sum_pow_mul_sum_norm_sobolevGraphIteratedLineDerivL b
    u).trans ?_⟩
  gcongr with n
  calc _ ≤ ∑ _w : Fin n → ι, B n := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        obtain ⟨d, hd, hdB⟩ := h n n.is_le (b ∘ w)
        rw [(sobolevGraphIteratedLineDerivL_apply_eq_iff n.is_le (b ∘ w) u (e d)).2
          (by rwa [hu, he, he]), LinearIsometryEquiv.norm_map]
        exact hdB fun i ↦ ⟨w i, rfl⟩
    _ = _ := by simp

variable (F p μ) in
/-- **Sobolev approximation at scale `t`.** There is a constant `C`, depending only on `r`, `p`,
`μ` and the spaces, such that every `f ∈ Lᵖ(E; F)` has for every `t > 0` an approximant
`u ∈ W^{r,p}(E; F)` with `‖f - u‖ₚ ≤ C ωᵣ(f, t)ₚ` and
`‖u‖_{W^{r,p}} ≤ C ∑_{n ≤ r} t⁻ⁿ ωₙ(f, t)ₚ`. -/
theorem exists_sobolevGraph_eLpNorm_sub_le_modulusOfSmoothness [CompleteSpace F] (r : ℕ) :
    ∃ C : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t → ∃ u : (sobolevGraph μ ⊤ p F r).Carrier,
      eLpNorm (⇑f - ⇑((sobolevGraph μ ⊤ p F r).value u)) p μ ≤
        C * μ.modulusOfSmoothness p r f t ∧
      ‖u‖ₑ ≤ C * ∑ n ∈ Finset.range (r + 1),
        ENNReal.ofReal t⁻¹ ^ n * μ.modulusOfSmoothness p n f t := by
  let b := Module.finBasis ℝ E
  obtain ⟨M, hM, hsm⟩ := exists_isSmoothingFamily F μ p b
  let c (n : ℕ) : ℝ := ‖(b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖ ^ n *
    ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) ^ n * (M ^ n * (2 ^ r * (2 ^ n * n ^ n))))
  have hc (n : ℕ) : 0 ≤ c n := by positivity
  let C : ℝ≥0 := ⟨r ^ r * (2 ^ r * r ^ r) + ∑ n ∈ Finset.range (r + 1), c n,
    add_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hc n)⟩
  have hC₀ : (r ^ r * (2 ^ r * r ^ r) : ℝ) ≤ C :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hc n)
  have hCc {n : ℕ} (hn : n ∈ Finset.range (r + 1)) : c n ≤ C :=
    (Finset.single_le_sum (fun n _ ↦ hc n) hn).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨C, fun f t ht ↦ ?_⟩
  have hfin (n : ℕ) : μ.modulusOfSmoothness p n f t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top f))
      (Measure.modulusOfSmoothness_le_two_pow_rpow_inv_mul (f : E → F) n t)
  obtain ⟨T, K, hT⟩ := hsm t ht
  obtain ⟨g, hfg, hg⟩ := hT.exists_approx ht r f
  obtain ⟨u, hu, hun⟩ := exists_sobolevGraph_of_hasWeakIteratedLineDerivOn b hg
  refine ⟨u, ?_, ?_⟩
  · have hfg' : ‖f - g‖ ≤ C * (μ.modulusOfSmoothness p r f t).toReal :=
      hfg.trans (by rw [← mul_assoc]; gcongr)
    rw [hu, ← eLpNorm_congr_ae (Lp.coeFn_sub f g), ← Lp.eNorm_def, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hfg').trans_eq ?_
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal (hfin r)]
  · have hsum : ‖u‖ ≤ C * ∑ n ∈ Finset.range (r + 1),
        t⁻¹ ^ n * (μ.modulusOfSmoothness p n f t).toReal := by
      rw [Finset.mul_sum]
      refine hun.trans ?_
      rw [Finset.sum_range]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      refine le_of_eq_of_le (by simp only [c]; ring) (mul_le_mul_of_nonneg_right
        (hCc (Finset.mem_range.2 n.is_lt)) (by positivity))
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hsum).trans_eq ?_
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    congr! 2 with n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_toReal (hfin n)]

end TauCeti
