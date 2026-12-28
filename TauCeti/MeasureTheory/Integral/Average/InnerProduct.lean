/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.OfNorm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.MetricSpace.Reach

/-!
# Best constants for square mean oscillation in inner product spaces

In a real inner product space, the square mean oscillation of a function `f` on a set `s` of
finite measure about any constant `c` splits orthogonally about the average `f_s`:
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. Thus the average minimizes the integrated squared
error with no loss. Consequently, on nested sets `s ⊆ t`, the square mean oscillation of `f`
inherits any decay from `t` to `s` of the square mean oscillation of a comparison function `H`, up
to the distance `∫_t ‖f - H‖²`; this is the comparison step of Campanato's method.

Restricted to constants in a subspace `K` admitting an orthogonal projection (in particular, a
real line `ℝ ∙ ν`), the projection of `f_s` onto `K` is the best constant in `K`. For a function
with values in the Euclidean product `ℝ × E`, the same splitting in the first coordinate shows that
among the constants `(c, 0)` the best one is the first coordinate of the average.

## Main results

* `TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add` and
  `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq`: in an inner product
  space the square mean oscillation about a constant splits orthogonally, so the average is the
  best constant, with no loss.
* `MeasureTheory.MemLp.measureReal_univ_mul_integral_norm_sub_average_sq`: the variance identity
  `M ∫ ‖f - ⨍ f‖² = M ∫ ‖f‖² - ‖∫ f‖²` for a finite measure of total mass `M`.
* `MeasureTheory.MemLp.integral_norm_sub_sq_le_iff_dist_average_eq_infDist` characterizes the
  best constants in a set as its nearest points to the average for a nonzero finite measure.
* `MeasureTheory.MemLp.isMinOn_integral_dist_sq_iff_eq_average`: for a nonzero finite measure, the
  average is the only point minimizing the mean squared distance.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_add_of_subset`: the decay of the square mean
  oscillation from `t` to `s ⊆ t` passes from a comparison function `H` to `f`.
* `TauCeti.setIntegral_norm_sub_starProjection_setAverage_sq_le`: for `f` almost everywhere
  strongly measurable on a set `s` of finite measure and a subspace `K` over `ℝ` or `ℂ` that admits
  an orthogonal projection, the projection of the average onto `K` is the best constant in `K`.
* `TauCeti.setIntegral_norm_sub_starProjection_setAverage_sq_le_of_subset`,
  `TauCeti.setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset`: for `s ⊆ t` with
  `μ t < ∞` and `f` square integrable on `t`, among the constants in `K`, or the real multiples of
  `ν`, the integrated squared error on `s` of the projection of the average of `f` over `s` is at
  most the integrated squared error on `t` of any of them.
* `TauCeti.setIntegral_norm_sub_toLp_fst_setAverage_sq_le`: for a function with values in the
  Euclidean product `ℝ × E`, the best constant of the form `(c, 0)`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace

section InnerProduct

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {s : Set X} {f : X → F}

/-- In a real inner product space, the square mean oscillation of `f` on a set `s` of finite
measure about a constant `c` splits orthogonally:
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. -/
theorem setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add (hs : μ s ≠ ⊤)
    (hf : IntegrableOn f s μ) {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - c‖ ^ 2 ∂μ =
      ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ + μ.real s * ‖(⨍ y in s, f y ∂μ) - c‖ ^ 2 := by
  set m := ⨍ y in s, f y ∂μ
  have hfm : Integrable (fun x ↦ f x - m) (μ.restrict s) := hf.sub (integrableOn_const hs)
  -- The cross term vanishes, since `∫_s (f - m) = 0`.
  have hcross : ∫ x in s, ⟪f x - m, m - c⟫_ℝ ∂μ = 0 := by
    simp_rw [real_inner_comm (m - c)]
    rw [integral_inner hfm, integral_sub hf (integrableOn_const hs), setIntegral_const,
      measure_smul_setAverage f hs, sub_self, inner_zero_right]
  have hint : Integrable (fun x ↦ ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) := hfm.inner_const _
  -- Pointwise, `‖f - m‖² = ‖f - c‖² - 2 ⟪f - m, m - c⟫ - ‖m - c‖²`.
  have hpt : ∀ x, ‖f x - m‖ ^ 2 = ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ - ‖m - c‖ ^ 2 :=
    fun x ↦ by
      have := norm_add_sq_real (f x - m) (m - c)
      rw [sub_add_sub_cancel] at this
      linarith
  have h2 : Integrable (fun x ↦ ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) :=
    hfc.sub (hint.const_mul 2)
  simp_rw [hpt]
  rw [integral_sub h2 (integrableOn_const hs), integral_sub hfc (hint.const_mul 2),
    integral_const_mul, hcross, setIntegral_const, smul_eq_mul]
  ring

/-- In a real inner product space, the average of `f` over a set `s` of finite measure minimizes
the square mean oscillation: `∫_s ‖f - f_s‖² ≤ ∫_s ‖f - c‖²` for every constant `c`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq (hs : μ s ≠ ⊤)
    (hf : IntegrableOn f s μ) {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  rw [setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hs hf hfc]
  exact le_add_of_nonneg_right (by positivity)

/-- **Comparison of square mean oscillations on nested sets.** Let `s ⊆ t` with `μ t < ∞`, let `f`
and `H` be square integrable on `t`, and suppose the square mean oscillation of `H` decays from
`t` to `s` with factor `K ≥ 0`, measured about the average of `f` on `t`:
`∫_s ‖H - H_s‖² ≤ K ∫_t ‖H - f_t‖²`. Then the square mean oscillation of `f` decays with the same
factor, up to the distance between `f` and `H`:
`∫_s ‖f - f_s‖² ≤ 4K ∫_t ‖f - f_t‖² + (4K + 2) ∫_t ‖f - H‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_add_of_subset {t : Set X} {f H : X → F}
    (hst : s ⊆ t) (ht : μ t ≠ ⊤) (hf : MemLp f 2 (μ.restrict t)) (hH : MemLp H 2 (μ.restrict t))
    {K : ℝ} (hK : 0 ≤ K)
    (hdecay : ∫ x in s, ‖H x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ ≤
      K * ∫ x in t, ‖H x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤
      4 * K * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ +
        (4 * K + 2) * ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ := by
  have hs : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  have hHint : ∀ c, IntegrableOn (fun x => ‖H x - c‖ ^ 2) t μ :=
    hH.integrableOn_norm_sub_sq_of_subset subset_rfl ht
  have hfH : IntegrableOn (fun x => ‖f x - H x‖ ^ 2) t μ :=
    (hf.sub hH).integrable_norm_pow two_ne_zero
  -- On `s`, compare `f` with the average of `H`, then split off `f - H`.
  have step1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs
    (hf.integrableOn_of_subset one_le_two hst hs)
    (hf.integrableOn_norm_sub_sq_of_subset hst hs (⨍ y in s, H y ∂μ))
  have step2 : ∫ x in s, ‖f x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ ≤
      2 * (∫ x in s, ‖H x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ) + 2 * ∫ x in s, ‖f x - H x‖ ^ 2 ∂μ := by
    simpa only [sub_add_sub_cancel'] using
      MeasureTheory.setIntegral_norm_add_sq_le ((hHint _).mono_set hst) (hfH.mono_set hst)
  -- On `t`, compare `H` with the average of `f`.
  have step3 : ∫ x in t, ‖H x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ ≤
      2 * (∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ) + 2 * ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ := by
    have hHf : IntegrableOn (fun x => ‖H x - f x‖ ^ 2) t μ := by
      simpa only [norm_sub_rev (f _)] using hfH
    simpa only [sub_add_sub_cancel', norm_sub_rev (H _)] using
      MeasureTheory.setIntegral_norm_add_sq_le
        (hf.integrableOn_norm_sub_sq_of_subset subset_rfl ht _) hHf
  have step4 : ∫ x in s, ‖f x - H x‖ ^ 2 ∂μ ≤ ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ :=
    setIntegral_mono_set hfH (ae_of_all _ fun _ => by positivity) hst.eventuallySubset
  have := mul_le_mul_of_nonneg_left step3 hK
  linarith

end InnerProduct

section Subspace

variable {X 𝕜 F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F] {s : Set X} {f : X → F}

/-- **The best constant in a subspace.** Let `f` be almost everywhere strongly measurable on a set
`s` of finite measure. Among the constants `c` in a `𝕜`-subspace `K` that admits an orthogonal
projection, the projection `K.starProjection f_s` of the average `f_s` of `f` over `s` minimizes
the integrated squared error `∫_s ‖f - c‖²`. If such an `f` is not square integrable on `s`, both
sides are `0`. -/
theorem setIntegral_norm_sub_starProjection_setAverage_sq_le (hs : μ s ≠ ⊤)
    (hfm : AEStronglyMeasurable f (μ.restrict s)) (K : Submodule 𝕜 F) [K.HasOrthogonalProjection]
    {c : F} (hc : c ∈ K) :
    ∫ x in s, ‖f x - K.starProjection (⨍ y in s, f y ∂μ)‖ ^ 2 ∂μ ≤
      ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  by_cases hf : MemLp f 2 (μ.restrict s)
  swap
  · -- Off `L²`, no `‖f - d‖²` is integrable, since `f - d ∈ L²` would put `f` in `L²`.
    have h0 (d : F) : ∫ x in s, ‖f x - d‖ ^ 2 ∂μ = 0 := integral_undef fun hi => hf <| by
      simpa using ((memLp_two_iff_integrable_sq_norm (hfm.sub aestronglyMeasurable_const)).2
        hi).add (memLp_const d)
    rw [h0, h0]
  have hint : IntegrableOn f s μ := hf.integrable one_le_two
  have hsq := hf.integrableOn_norm_sub_sq_of_subset subset_rfl hs
  set m := ⨍ y in s, f y ∂μ
  -- The norm also comes from a real inner product on the real scalars of `F`, so the square mean
  -- oscillation about a constant splits orthogonally.
  let : InnerProductSpace ℝ F := InnerProductSpace.ofNorm ℝ (parallelogram_law_with_norm_mul 𝕜)
  rw [setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hs hint
      (hsq (K.starProjection m)),
    setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hs hint (hsq c)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) _
  -- The projection of `m` onto `K` is at least as close to `m` as `c ∈ K`.
  have h := (K.dist_starProjection_eq_infDist m).trans_le (Metric.infDist_le_dist_of_mem hc)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **The best constant in a subspace, on nested sets.** Let `s ⊆ t` with `μ t < ∞`, let `f` be
square integrable on `t`, and let `K` be a `𝕜`-subspace that admits an orthogonal projection. The
integrated squared error `∫_s ‖f - K.starProjection f_s‖²` on `s` of the projection of the average
`f_s` is at most the integrated squared error `∫_t ‖f - c‖²` on `t` of any constant `c ∈ K`. -/
theorem setIntegral_norm_sub_starProjection_setAverage_sq_le_of_subset {t : Set X} (hst : s ⊆ t)
    (ht : μ t ≠ ⊤) (hf : MemLp f 2 (μ.restrict t)) (K : Submodule 𝕜 F) [K.HasOrthogonalProjection]
    {c : F} (hc : c ∈ K) :
    ∫ x in s, ‖f x - K.starProjection (⨍ y in s, f y ∂μ)‖ ^ 2 ∂μ ≤
      ∫ x in t, ‖f x - c‖ ^ 2 ∂μ :=
  (setIntegral_norm_sub_starProjection_setAverage_sq_le (ne_top_of_le_ne_top ht (measure_mono hst))
    (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hst le_rfl)) K hc).trans
    (setIntegral_mono_set (hf.integrableOn_norm_sub_sq_of_subset subset_rfl ht _)
      (ae_of_all _ fun _ => by positivity) hst.eventuallySubset)

end Subspace

section Line

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {s : Set X} {f : X → F}

/-- **The best constant on a line, on nested sets.** Let `s ⊆ t` with `μ t < ∞` and let `f` be
square integrable on `t`. The integrated squared error on `s` of the projection
`(⟪f_s, ν⟫ / ‖ν‖²) ν` of the average `f_s` is at most the integrated squared error on `t` of any
multiple `c ν`. This is `setIntegral_norm_sub_starProjection_setAverage_sq_le_of_subset` for the
real line `ℝ ∙ ν`, with the projection written out. -/
theorem setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset {t : Set X} (hst : s ⊆ t)
    (ht : μ t ≠ ⊤) (hf : MemLp f 2 (μ.restrict t)) (ν : F) (c : ℝ) :
    ∫ x in s, ‖f x - (⟪⨍ y in s, f y ∂μ, ν⟫_ℝ / ‖ν‖ ^ 2) • ν‖ ^ 2 ∂μ ≤
      ∫ x in t, ‖f x - c • ν‖ ^ 2 ∂μ := by
  have h := setIntegral_norm_sub_starProjection_setAverage_sq_le_of_subset hst ht hf (ℝ ∙ ν)
    (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self ν))
  rwa [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, real_inner_comm] at h

end Line

section NormalConstant

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {s : Set X}

/-- **The best normal constant.** Among the vectors `(c, 0)` of the Euclidean product `ℝ × E`, the
first coordinate `((f_s).fst, 0)` of the average `f_s` of `f` over a set `s` of finite measure
minimizes the square mean distance to `f` on `s`. -/
theorem setIntegral_norm_sub_toLp_fst_setAverage_sq_le (hs : μ s ≠ ⊤)
    {f : X → WithLp 2 (ℝ × E)} (hf : MemLp f 2 (μ.restrict s)) (c : ℝ) :
    ∫ x in s, ‖f x - WithLp.toLp 2 ((⨍ y in s, f y ∂μ).fst, 0)‖ ^ 2 ∂μ ≤
      ∫ x in s, ‖f x - WithLp.toLp 2 (c, 0)‖ ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  -- The squared distance to `(d, 0)` splits into the first and second coordinates.
  have hsplit (v : WithLp 2 (ℝ × E)) (d : ℝ) :
      ‖v - WithLp.toLp 2 (d, 0)‖ ^ 2 = (v.fst - d) ^ 2 + ‖v.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hfst : MemLp (fun x => (f x).fst) 2 (μ.restrict s) :=
    (WithLp.fstL 2 ℝ ℝ E).comp_memLp' hf
  have hsnd : Integrable (fun x => ‖(f x).snd‖ ^ 2) (μ.restrict s) :=
    ((WithLp.sndL 2 ℝ ℝ E).comp_memLp' hf).integrable_norm_pow two_ne_zero
  have hnsq (d : ℝ) : IntegrableOn (fun x => ‖(f x).fst - d‖ ^ 2) s μ :=
    (hfst.sub (memLp_const d)).integrable_norm_pow two_ne_zero
  have hsq (d : ℝ) : IntegrableOn (fun x => ((f x).fst - d) ^ 2) s μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hnsq d
  have havg : (⨍ y in s, f y ∂μ).fst = ⨍ y in s, (f y).fst ∂μ := by
    simp only [setAverage_eq, WithLp.smul_fst]
    congr 1
    exact ((WithLp.fstL 2 ℝ ℝ E).integral_comp_comm (hf.integrable one_le_two)).symm
  simp_rw [hsplit, havg]
  rw [integral_add (hsq _) hsnd, integral_add (hsq c) hsnd]
  gcongr ?_ + _
  simpa only [Real.norm_eq_abs, sq_abs] using
    setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs
      (hfst.integrable one_le_two) (hnsq c)

end NormalConstant

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti Metric

variable {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {X : Ω → F} {S : Set F} {p : F}

omit [CompleteSpace F] in
/-- **The variance identity with cleared denominators.** For `X` square integrable with respect to a
finite measure `P` of total mass `M`, `M ∫ ‖X - ⨍ X‖² = M ∫ ‖X‖² - ‖∫ X‖²`. -/
theorem measureReal_univ_mul_integral_norm_sub_average_sq [IsFiniteMeasure P] (hX : MemLp X 2 P) :
    P.real Set.univ * ∫ ω, ‖X ω - ⨍ ω', X ω' ∂P‖ ^ 2 ∂P =
      P.real Set.univ * ∫ ω, ‖X ω‖ ^ 2 ∂P - ‖∫ ω, X ω ∂P‖ ^ 2 := by
  by_cases hF : CompleteSpace F
  swap
  · simp [average_eq, integral_of_not_completeSpace hF]
  have h := setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    (measure_ne_top P Set.univ) (hX.integrable one_le_two).integrableOn (c := 0)
    (by simpa using hX.integrable_norm_pow two_ne_zero)
  simp only [sub_zero, Measure.restrict_univ] at h
  rw [h, ← measure_smul_average P X, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  ring

/-- For a nonzero finite measure and a square-integrable `X`, a point `p` of a set `S` minimizes
`q ↦ ∫ ‖X - q‖²` over `S` exactly when it is a nearest point of `S` to the average `⨍ X`.
Adapted from B. Braams, `lean-CKSD`, `CKSD/Geometry/GeometricStatistics.lean`,
`extrinsic_mean_iff_nearest_expectation`. -/
theorem integral_norm_sub_sq_le_iff_dist_average_eq_infDist [IsFiniteMeasure P] [NeZero P]
    (hX : MemLp X 2 P) (hp : p ∈ S) :
    (∀ q ∈ S, ∫ ω, ‖X ω - p‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - q‖ ^ 2 ∂P) ↔
      dist (⨍ ω, X ω ∂P) p = infDist (⨍ ω, X ω ∂P) S := by
  have hsplit (c : F) : ∫ ω, ‖X ω - c‖ ^ 2 ∂P =
      ∫ ω, ‖X ω - ⨍ ω', X ω' ∂P‖ ^ 2 ∂P + P.real Set.univ * dist (⨍ ω, X ω ∂P) c ^ 2 := by
    have hc : Integrable (fun ω ↦ ‖X ω - c‖ ^ 2) P :=
      (hX.sub (memLp_const c)).integrable_norm_pow two_ne_zero
    simpa only [Measure.restrict_univ, dist_eq_norm] using
      setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add (measure_ne_top P Set.univ)
        (hX.integrable one_le_two).integrableOn hc.integrableOn
  have hP : 0 < P.real Set.univ := measureReal_univ_pos
  have hle (q : F) : ∫ ω, ‖X ω - p‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - q‖ ^ 2 ∂P ↔
      dist (⨍ ω, X ω ∂P) p ≤ dist (⨍ ω, X ω ∂P) q := by
    rw [hsplit p, hsplit q, add_le_add_iff_left, mul_le_mul_iff_right₀ hP,
      pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [hle]
  simpa only [mem_nearestPoints_iff, and_iff_right hp] using
    (mem_nearestPoints_iff_forall_dist_le (K := S) (x := ⨍ ω, X ω ∂P) (y := p)).symm

/-- **In a Hilbert space the centre of mass is the average.** For a square-integrable `X` with
respect to a nonzero finite measure `P`, the point minimizing the mean squared distance to `X` is
`⨍ ω, X ω ∂P`. -/
theorem isMinOn_integral_dist_sq_iff_eq_average [IsFiniteMeasure P] [NeZero P] (hX : MemLp X 2 P) :
    IsMinOn (fun q ↦ ∫ ω, dist q (X ω) ^ 2 ∂P) Set.univ p ↔ p = ⨍ ω, X ω ∂P := by
  have h := hX.integral_norm_sub_sq_le_iff_dist_average_eq_infDist (Set.mem_univ p)
  rw [infDist_zero_of_mem (Set.mem_univ _), dist_eq_zero, eq_comm] at h
  simpa only [isMinOn_univ_iff, Set.mem_univ, true_imp_iff, dist_comm _ (X _), dist_eq_norm] using h

end MeasureTheory.MemLp
