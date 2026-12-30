/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Support

/-!
# Integrating a variable bilinear form in two directional derivatives

Let `v` be a compactly supported `C¹` map on a finite-dimensional real space `E` and let `B` be a
`C¹` family of bilinear forms on its target. For constant directions `p` and `q` the antisymmetric
combination `B(∂_p v, ∂_q v) - B(∂_q v, ∂_p v)` is a divergence up to terms with only one
derivative of `v`:

`∫ (B(∂_p v, ∂_q v) - B(∂_q v, ∂_p v)) = ∫ ((∂_q B)(v, ∂_p v) - (∂_p B)(v, ∂_q v))`.

For `v` of class `C²` this is the vanishing of the integrals of `∂_p (B(v, ∂_q v))` and
`∂_q (B(v, ∂_p v))`, in whose difference the second derivatives of `v` cancel. The identity has
only first derivatives of `v`, so it passes to `C¹` maps by smoothing.

If `B` is skew, the left side is `2 ∫ B(∂_p v, ∂_q v)`. So although the integrand is quadratic in
the derivative of `v`, its integral is bounded by `∫ ‖v‖ ‖Dv‖`, also when `p` and `q` are `C¹`
vector fields. This is how the commutator of a symmetric and a skew first-order operator is seen to
be of first order, and how the cross terms in the energy of a Dirac operator are controlled.

## Main results

* `TauCeti.tendsto_integral_bilinear_of_tendstoUniformly`: integrals of a variable bilinear form
  pass to uniform limits of maps supported in a fixed compact set.
* `TauCeti.integral_bilinear_fderiv_sub_swap`: the integral identity for constant directions.
* `TauCeti.exists_abs_integral_bilinear_fderiv_le_of_skew`: for skew `B` and vector fields `p`, `q`,
  `|∫ B(∂_p v, ∂_q v)| ≤ C ∫ ‖v‖ ‖Dv‖`, uniformly for `v` supported in a compact set.
* `TauCeti.two_mul_mul_integral_norm_mul_norm_fderiv_le`:
  `2 t ∫ ‖v‖ ‖Dv‖ ≤ t² ∫ ‖v‖² + ∫ ‖Dv‖²`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §17.2 (integration by parts in Carleman estimates).
-/

public section

open MeasureTheory Filter Module Set
open scoped Topology ContDiff

namespace TauCeti

/-- **Integrals of a variable bilinear form pass to uniform limits.** Let `B` be a continuous family
of bilinear forms, and let the continuous maps `f n`, which vanish off a fixed compact set, and
`g n` converge uniformly to `f₀` and `g₀`. Then `∫ B(f n, g n) → ∫ B(f₀, g₀)`. -/
theorem tendsto_integral_bilinear_of_tendstoUniformly {X α F G H : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopologyEither X H]
    {l : Filter α} [l.IsCountablyGenerated] {B : X → F →L[ℝ] G →L[ℝ] H} (hB : Continuous B)
    {f : α → X → F} {g : α → X → G} {f₀ : X → F} {g₀ : X → G} {K : Set X} (hK : IsCompact K)
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n)) (hf0 : ∀ n, ∀ x ∉ K, f n x = 0)
    (hlf : TendstoUniformly f f₀ l) (hlg : TendstoUniformly g g₀ l) :
    Tendsto (fun n ↦ ∫ x, B x (f n x) (g n x) ∂μ) l (𝓝 (∫ x, B x (f₀ x) (g₀ x) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨CB, hCB⟩ := hK.exists_bound_of_continuousOn (f := B) hB.continuousOn
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn
    (hlf.continuous (.of_forall hf)).continuousOn
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn
    (hlg.continuous (.of_forall hg)).continuousOn
  have hnear {k : α → X → ℝ} {k₀ : X → ℝ} (h : TendstoUniformly k k₀ l) :
      ∀ᶠ n in l, ∀ x, k n x ≤ k₀ x + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos] with n hn x
    have h1 := hn x
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ ↦ CB * (Cf + 1) * (Cg + 1))
    (.of_forall fun n ↦ ((hB.clm_apply (hf n)).clm_apply (hg n)).aestronglyMeasurable) ?_
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (.of_forall fun x ↦ ?_)
  · filter_upwards [hnear (uniformContinuous_norm.comp_tendstoUniformly hlf),
      hnear (uniformContinuous_norm.comp_tendstoUniformly hlg)] with n h1 h2
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hCB0 := (norm_nonneg _).trans (hCB x hx)
      have h1' : ‖f n x‖ ≤ Cf + 1 := (h1 x).trans (add_le_add_left (hCf x hx) 1)
      have h2' : ‖g n x‖ ≤ Cg + 1 := (h2 x).trans (add_le_add_left (hCg x hx) 1)
      calc ‖B x (f n x) (g n x)‖ ≤ ‖B x‖ * ‖f n x‖ * ‖g n x‖ := (B x).le_opNorm₂ _ _
        _ ≤ CB * (Cf + 1) * (Cg + 1) := by
          have := (norm_nonneg _).trans h1'
          gcongr
          exact hCB x hx
    · simp [hx, hf0 n x hx]
  · have hc : Continuous fun z : F × G ↦ B x z.1 z.2 := by fun_prop
    exact (hc.tendsto (f₀ x, g₀ x)).comp ((hlf.tendsto_at x).prodMk_nhds (hlg.tendsto_at x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

section Bilinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The identity `integral_bilinear_fderiv_sub_swap` for maps of class `C²`. -/
private theorem integral_bilinear_fderiv_sub_swap_of_contDiff_two {B : E → F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ContDiff ℝ 1 B) {v : E → F} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v)
    (p q : E) :
    ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ v x q) - B x (fderiv ℝ v x q) (fderiv ℝ v x p)) ∂μ =
      ∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ v x p) - fderiv ℝ B x p (v x) (fderiv ℝ v x q)) ∂μ := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hdv (r : E) : ContDiff ℝ 1 fun x ↦ fderiv ℝ v x r :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf (r : E) : ContDiff ℝ 1 fun x ↦ B x (v x) (fderiv ℝ v x r) :=
    (hB.clm_apply hv1).clm_apply (hdv r)
  have hfc (r : E) : HasCompactSupport fun x ↦ B x (v x) (fderiv ℝ v x r) :=
    hvc.mono_of_eq_zero fun x hx ↦ by simp [hx]
  have hderiv (r s x : E) : fderiv ℝ (fun x ↦ B x (v x) (fderiv ℝ v x r)) x s =
      fderiv ℝ B x s (v x) (fderiv ℝ v x r) + B x (fderiv ℝ v x s) (fderiv ℝ v x r) +
        B x (v x) (fderiv ℝ (fderiv ℝ v) x s r) := by
    have h1 := (hB.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (hv1.differentiable one_ne_zero x).hasFDerivAt
    have h3 := ((hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    rw [((h1.clm_apply h2).clm_apply (h3.clm_apply (hasFDerivAt_const r x))).fderiv]
    simp [add_comm]
  have hint (r s : E) := (integrable_fderiv_apply_of_hasCompactSupport (μ := μ) (hf r) (hfc r) s)
  have h0 := integral_sub (hint q p) (hint p q)
  rw [integral_fderiv_apply_eq_zero_of_hasCompactSupport (hf q) (hfc q) p,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (hf p) (hfc p) q, sub_zero] at h0
  have hsymm (x : E) : fderiv ℝ (fderiv ℝ v) x p q = fderiv ℝ (fderiv ℝ v) x q p :=
    (hv.contDiffAt.isSymmSndFDerivAt (by simp)).eq p q
  have hcont (C : E → F →L[ℝ] F →L[ℝ] ℝ) (hC : Continuous C) (f g : E → F) (hf : Continuous f)
      (hg : Continuous g) (h : ∀ x ∉ tsupport v, g x = 0) :
      Integrable (fun x ↦ C x (f x) (g x)) μ :=
    ((hC.clm_apply hf).clm_apply hg).integrable_of_hasCompactSupport
      (.intro hvc.isCompact fun x hx ↦ by simp [h x hx])
  have hz (r : E) (x) (hx : x ∉ tsupport v) : fderiv ℝ v x r = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hB' (r : E) : Continuous fun x ↦ fderiv ℝ B x r :=
    (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← sub_eq_zero, ← integral_sub, ← h0]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hderiv, hsymm x]
    ring
  · exact (hcont B hB.continuous _ _ (hdv p).continuous (hdv q).continuous (hz q)).sub
      (hcont B hB.continuous _ _ (hdv q).continuous (hdv p).continuous (hz p))
  · exact (hcont _ (hB' q) _ _ hv.continuous (hdv p).continuous (hz p)).sub
      (hcont _ (hB' p) _ _ hv.continuous (hdv q).continuous (hz q))

variable [CompleteSpace F]

/-- **The antisymmetric part of a variable bilinear form in two directional derivatives.** For a
`C¹` family `B` of bilinear forms, a compactly supported `C¹` map `v` and directions `p`, `q`,

`∫ (B(∂_p v, ∂_q v) - B(∂_q v, ∂_p v)) = ∫ ((∂_q B)(v, ∂_p v) - (∂_p B)(v, ∂_q v))`. -/
theorem integral_bilinear_fderiv_sub_swap {B : E → F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ContDiff ℝ 1 B) {v : E → F} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (p q : E) :
    ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ v x q) - B x (fderiv ℝ v x q) (fderiv ℝ v x p)) ∂μ =
      ∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ v x p) - fderiv ℝ B x p (v x) (fderiv ℝ v x q)) ∂μ := by
  obtain ⟨g, K, hK, -, hg, hg0, hg1⟩ :=
    hv.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv hvc isOpen_univ (subset_univ _)
  have hdir (r : E) : TendstoUniformly (fun n x ↦ fderiv ℝ (g n) x r)
      (fun x ↦ fderiv ℝ v x r) atTop :=
    (ContinuousLinearMap.apply ℝ F r).uniformContinuous.comp_tendstoUniformly hg1
  have hgn (n : ℕ) : ContDiff ℝ 1 (g n) := (hg n).1.of_le (by simp)
  have hz0 (n : ℕ) (x) (hx : x ∉ K) : g n x = 0 := image_eq_zero_of_notMem_tsupport
    fun h ↦ hx ((hg n).2 h)
  have hz (r : E) (n : ℕ) (x) (hx : x ∉ K) : fderiv ℝ (g n) x r = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((hg n).2 h)]
  have hc {k : E → F} (hk : ContDiff ℝ 1 k) (r : E) : Continuous fun x ↦ fderiv ℝ k x r :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hB' (r : E) : Continuous fun x ↦ fderiv ℝ B x r :=
    (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint {k : E → F} (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
      {C : E → F →L[ℝ] F →L[ℝ] ℝ} (hC : Continuous C) {f : E → F} (hf : Continuous f) (r : E) :
      Integrable (fun x ↦ C x (f x) (fderiv ℝ k x r)) μ :=
    ((hC.clm_apply hf).clm_apply (hc hk r)).integrable_of_hasCompactSupport
      (.intro hkc.isCompact fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx])
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hg n).2
  have hL := (tendsto_integral_bilinear_of_tendstoUniformly (μ := μ) hB.continuous hK
    (fun n ↦ hc (hgn n) p) (fun n ↦ hc (hgn n) q) (hz p) (hdir p) (hdir q)).sub
    (tendsto_integral_bilinear_of_tendstoUniformly (μ := μ) hB.continuous hK
      (fun n ↦ hc (hgn n) q) (fun n ↦ hc (hgn n) p) (hz q) (hdir q) (hdir p))
  have hR := (tendsto_integral_bilinear_of_tendstoUniformly (μ := μ) (hB' q) hK
    (fun n ↦ (hgn n).continuous) (fun n ↦ hc (hgn n) p) hz0 hg0 (hdir p)).sub
    (tendsto_integral_bilinear_of_tendstoUniformly (μ := μ) (hB' p) hK
      (fun n ↦ (hgn n).continuous) (fun n ↦ hc (hgn n) q) hz0 hg0 (hdir q))
  rw [integral_sub (hint hv hvc hB.continuous (hc hv p) q)
      (hint hv hvc hB.continuous (hc hv q) p),
    integral_sub (hint hv hvc (hB' q) hv.continuous p) (hint hv hvc (hB' p) hv.continuous q)]
  refine tendsto_nhds_unique hL (hR.congr fun n ↦ ?_)
  have h := integral_bilinear_fderiv_sub_swap_of_contDiff_two (μ := μ) hB
    ((hg n).1.of_le (by norm_cast)) (hgc n) p q
  rwa [integral_sub (hint (hgn n) (hgc n) hB.continuous (hc (hgn n) p) q)
      (hint (hgn n) (hgc n) hB.continuous (hc (hgn n) q) p),
    integral_sub (hint (hgn n) (hgc n) (hB' q) (hgn n).continuous p)
      (hint (hgn n) (hgc n) (hB' p) (hgn n).continuous q), eq_comm] at h

/-- The skew estimate for constant directions. -/
private theorem exists_abs_integral_bilinear_fderiv_const_le {B : E → F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ContDiff ℝ 1 B) {K : Set E} (hK : IsCompact K)
    (hskew : ∀ x ∈ K, ∀ a b, B x a b = -B x b a) (p q : E) :
    ∃ C, ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      |∫ x, B x (fderiv ℝ v x p) (fderiv ℝ v x q) ∂μ| ≤ C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  choose C hC using fun r : E ↦ hK.exists_bound_of_continuousOn (f := fun x ↦ fderiv ℝ B x r)
    ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  refine ⟨(C q * ‖p‖ + C p * ‖q‖) / 2, fun v hv hvK ↦ ?_⟩
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hz (x) (hx : x ∉ K) : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hvK h)
  have h := integral_bilinear_fderiv_sub_swap (μ := μ) hB hv hvc p q
  have h2 : ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ v x q) -
      B x (fderiv ℝ v x q) (fderiv ℝ v x p)) ∂μ =
      2 * ∫ x, B x (fderiv ℝ v x p) (fderiv ℝ v x q) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp only [hskew x hx (fderiv ℝ v x q) (fderiv ℝ v x p)]
      ring
    · simp [hz x hx]
  have hbound : |∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ v x p) -
      fderiv ℝ B x p (v x) (fderiv ℝ v x q)) ∂μ| ≤
      ∫ x, (C q * ‖p‖ + C p * ‖q‖) * (‖v x‖ * ‖fderiv ℝ v x‖) ∂μ := by
    have hint : Integrable (fun x ↦ ‖v x‖ * ‖fderiv ℝ v x‖) μ :=
      (hv.continuous.norm.mul
        (hv.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hz x hx])
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have hterm (r s : E) : ‖fderiv ℝ B x r (v x) (fderiv ℝ v x s)‖ ≤
          C r * ‖s‖ * (‖v x‖ * ‖fderiv ℝ v x‖) := by
        calc _ ≤ ‖fderiv ℝ B x r‖ * ‖v x‖ * ‖fderiv ℝ v x s‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ C r * ‖v x‖ * (‖fderiv ℝ v x‖ * ‖s‖) := by
            have := (norm_nonneg _).trans (hC r x hx)
            gcongr
            · exact hC r x hx
            · exact ContinuousLinearMap.le_opNorm _ _
          _ = _ := by ring
      refine (norm_sub_le _ _).trans ((add_le_add (hterm q p) (hterm p q)).trans_eq (by ring))
    · simp [hz x hx]
  rw [← h, h2, integral_const_mul, abs_mul, abs_two] at hbound
  linarith

/-- **A skew form in two directional derivatives integrates to a first-order quantity.** Let `B`
be a `C¹` family of bilinear forms which is skew at the points of a compact set `K`, and let `p`
and `q` be `C¹` vector fields. Then there is a constant `C` with
`|∫ B(∂_p v, ∂_q v)| ≤ C ∫ ‖v‖ ‖Dv‖` for every `C¹` map `v` supported in `K`. -/
theorem exists_abs_integral_bilinear_fderiv_le_of_skew {B : E → F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ContDiff ℝ 1 B) {K : Set E} (hK : IsCompact K)
    (hskew : ∀ x ∈ K, ∀ a b, B x a b = -B x b a) {p q : E → E} (hp : ContDiff ℝ 1 p)
    (hq : ContDiff ℝ 1 q) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      |∫ x, B x (fderiv ℝ v x (p x)) (fderiv ℝ v x (q x)) ∂μ| ≤
        C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  let b := finBasis ℝ E
  have hcoord (k : Fin (finrank ℝ E)) {r : E → E} (hr : ContDiff ℝ 1 r) :
      ContDiff ℝ 1 fun x ↦ b.coord k (r x) :=
    (LinearMap.toContinuousLinearMap (b.coord k)).contDiff.comp hr
  let Bkl (k l : Fin (finrank ℝ E)) (x : E) : F →L[ℝ] F →L[ℝ] ℝ :=
    (b.coord k (p x) * b.coord l (q x)) • B x
  have : IsBoundedSMul ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := F →L[ℝ] F →L[ℝ] ℝ)
  have hBkl (k l) : ContDiff ℝ 1 (Bkl k l) := ((hcoord k hp).mul (hcoord l hq)).smul hB
  choose C hC using fun k l ↦ exists_abs_integral_bilinear_fderiv_const_le (μ := μ) (hBkl k l) hK
    (fun x hx a c ↦ by simp [Bkl, hskew x hx a c]) (b k) (b l)
  refine ⟨∑ k, ∑ l, |C k l|, by positivity, fun v hv hvK ↦ ?_⟩
  have hexp (x : E) : B x (fderiv ℝ v x (p x)) (fderiv ℝ v x (q x)) =
      ∑ k, ∑ l, Bkl k l x (fderiv ℝ v x (b k)) (fderiv ℝ v x (b l)) := by
    conv_lhs => rw [← b.sum_repr (p x), ← b.sum_repr (q x)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      Bkl, smul_eq_mul, Basis.coord_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint (k l) : Integrable (fun x ↦ Bkl k l x (fderiv ℝ v x (b k)) (fderiv ℝ v x (b l))) μ := by
    have hc (r : E) : Continuous fun x ↦ fderiv ℝ v x r :=
      (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (((hBkl k l).continuous.clm_apply (hc _)).clm_apply
      (hc _)).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hvK h)])
  have hJ : 0 ≤ ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := integral_nonneg fun x ↦ by positivity
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [integral_finsetSum _ fun l _ ↦ hint k l, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
    (hC k l v hv hvK).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hJ))

end Bilinear

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **The product of a map and its derivative**, by the weighted arithmetic-geometric mean
inequality: `2 t ∫ ‖v‖ ‖Dv‖ ≤ t² ∫ ‖v‖² + ∫ ‖Dv‖²` for a compactly supported `C¹` map `v`. -/
theorem two_mul_mul_integral_norm_mul_norm_fderiv_le [IsFiniteMeasureOnCompacts μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → F} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (t : ℝ) :
    2 * t * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ ≤
      t ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ + ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ := by
  have hDc := hv.continuous_fderiv one_ne_zero
  have hiv : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
    (hv.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hvc.mono_of_eq_zero fun x hx ↦ by simp [hx])
  have hiD : Integrable (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) μ :=
    (hDc.norm.pow 2).integrable_of_hasCompactSupport
      ((hvc.fderiv (𝕜 := ℝ)).mono_of_eq_zero fun x hx ↦ by simp [hx])
  have hiJ : Integrable (fun x ↦ ‖v x‖ * ‖fderiv ℝ v x‖) μ :=
    (hv.continuous.norm.mul hDc.norm).integrable_of_hasCompactSupport
      (hvc.mono_of_eq_zero fun x hx ↦ by simp [hx])
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiv.const_mul _) hiD]
  refine integral_mono (hiJ.const_mul _) ((hiv.const_mul _).add hiD) fun x ↦ ?_
  dsimp only
  nlinarith [sq_nonneg (t * ‖v x‖ - ‖fderiv ℝ v x‖)]

end TauCeti
