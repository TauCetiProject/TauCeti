/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
-- Private: the derivative of the projection onto a moving line, the Green-integral estimate of
-- the dichotomy and the triangle inequality in `Lᵖ` are used only inside the proofs below.
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.Projection.Deriv
import TauCeti.Analysis.ODE.GreenIntegral.Weighted
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# The semi-Fredholm estimate on the nondegenerate tail of a degenerate trajectory

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` with a degenerate end at
`+∞` and a nondegenerate end at `-∞`, with velocity `v = u_s`. The weighted spaces `W_u` and `L_u`
of the trajectory (`TauCeti.DegenerateEndWeight.weightedSobolev`,
`TauCeti.DegenerateEndWeight.weightedLp`) use the tail weight `σ = TauCeti.tailWeight v c a`, equal
to `‖v‖⁻¹` on `[a + 1, ∞)` and to the constant `c` on `(-∞, a]`, and the projections `Π_L` onto the
lines `ℝ ∙ v s`. They measure a section `ξ` through the `W_u` terms

`‖σ^{1/2} ξ‖_{Lᵠ} + ‖(σ^{1/2} ξ)'‖_{Lᵠ} + ‖σ (Π_L ξ)'‖_{Lᵠ}`

and its image `η = ξ' + B ξ` under the linearized operator through the `L_u` terms
`‖σ^{1/2} η‖_{Lᵠ} + ‖σ Π_L η‖_{Lᵠ}`. At the degenerate end the `W_u` terms of a section supported
on a far tail are bounded by the `L_u` terms of its image
(`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy`). This file proves the
same bound at the nondegenerate end
(`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot`).

There the linearization `B(s)` converges to the linearization `-A` at a nondegenerate critical
point, and `exp (t A)` has an exponential dichotomy on the whole of `E`, with no kernel to split
off. The weight is the constant `c` on the tail, so the first two `W_u` terms are `√c` times the
`W^{1,q}` norm of `ξ`, which the Green integral of the dichotomy bounds by `‖ξ' + B ξ‖_{Lᵠ}` on a
far tail, where `B(s)` is close to `-A`
(`TauCeti.exists_forall_eLpNorm_add_eLpNorm_deriv_le_of_dichotomy`). The derivative of the
longitudinal part is `(Π_L ξ)' = Π_L' ξ + Π_L ξ'`, and the derivative of the projection onto
`ℝ ∙ v` has norm at most `‖v'‖ / ‖v‖` (`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply_le`),
which is bounded on the tail when `v' = O(v)`, as it is when `v' = -B v` with `B` bounded. So the
third term is bounded by the first two.

The estimate is proved for compactly supported `C¹` sections supported in the tail, as at the
degenerate end.

## Main results

* `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot`: the
  semi-Fredholm estimate for `∂_s + B : W_u → L_u` on the tail at the nondegenerate end.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces of a trajectory with a degenerate end).
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics **629**,
  Springer (1978) (exponential dichotomies and the Green function of `u' = A u + g`).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology Asymptotics
open scoped NNReal ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a : ℝ}

omit [InnerProductSpace ℝ E] in
/-- On the part of the line where the tail weight is the constant `c`, weighting a section by a
function `φ` of the tail weight is multiplying it by `φ c`. -/
private theorem tailWeight_smul_eq_const_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    (φ : ℝ → ℝ) {f : ℝ → F} (hf : ∀ t, a < t → f t = 0) :
    (fun t ↦ φ (tailWeight v c a t) • f t) = fun t ↦ φ c • f t := by
  funext t
  rcases le_or_gt t a with ht | ht
  · rw [tailWeight_of_le ht]
  · simp [hf t ht]

/-- **The longitudinal derivative term on a tail where `v' = O(v)`.** If `v` does not vanish and
`‖v'‖ ≤ K ‖v‖` on `(-∞, b)`, then for a `C¹` section `ξ` supported in `(-∞, b)`, the derivative of
its projection onto the lines `ℝ ∙ v s` satisfies `‖(Π_L ξ)'‖_{Lᵠ} ≤ K ‖ξ‖_{Lᵠ} + ‖ξ'‖_{Lᵠ}`. -/
private theorem eLpNorm_deriv_starProjection_le [CompleteSpace E] {ξ : ℝ → E} {b K : ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hv : Differentiable ℝ v) (hξ : ContDiff ℝ 1 ξ)
    (hξb : tsupport ξ ⊆ Iio b) (hK : 0 ≤ K)
    (htail : ∀ t < b, v t ≠ 0 ∧ ‖deriv v t‖ ≤ K * ‖v t‖) :
    eLpNorm (deriv fun t ↦ (ℝ ∙ v t).starProjection (ξ t)) q volume ≤
      ENNReal.ofReal K * eLpNorm ξ q volume + eLpNorm (deriv ξ) q volume := by
  have hsupp : tsupport (fun t ↦ (ℝ ∙ v t).starProjection (ξ t)) ⊆ tsupport ξ :=
    closure_mono (Function.support_subset_iff'.2 fun t ht ↦ by
      simp [Function.notMem_support.1 ht])
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le (A := K.toNNReal) (B := 1) hq
    (aestronglyMeasurable_deriv _ _) hξ.continuous.aestronglyMeasurable
    (hξ.continuous_deriv le_rfl).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)).trans_eq
    (by rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK])
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ hK]
  by_cases ht : t ∈ tsupport ξ
  · obtain ⟨hvt, hv't⟩ := htail t (hξb ht)
    rw [((hv t).hasDerivAt.starProjection_span_singleton_apply hvt
      (hξ.differentiable one_ne_zero t).hasDerivAt).deriv]
    -- `‖Π' ξ‖ ≤ (‖v'‖ / ‖v‖) ‖ξ‖ ≤ K ‖ξ‖` and `‖Π ξ'‖ ≤ ‖ξ'‖`
    have h1 : ‖starProjectionSpanSingletonFDeriv (v t) (deriv v t) (ξ t)‖ ≤ K * ‖ξ t‖ := by
      refine ((starProjectionSpanSingletonFDeriv (v t) (deriv v t)).le_opNorm _).trans ?_
      gcongr
      refine (norm_starProjectionSpanSingletonFDeriv_apply_le _ _).trans ?_
      rwa [div_le_iff₀ (norm_pos_iff.2 hvt)]
    exact (norm_add_le _ _).trans (add_le_add h1 ((ℝ ∙ v t).norm_starProjection_apply_le _))
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsupp (tsupport_deriv_subset h)),
      norm_zero]
    positivity

/-- **The weighted terms on the constant part of the tail weight.** For a `C¹` section `ξ` supported
in `(-∞, b)`, `b ≤ a`, the tail weight is `c` on the support of every section built from `ξ`, so
the `W_u` terms of `ξ` are `√c (‖ξ‖_{Lᵠ} + ‖ξ'‖_{Lᵠ}) + c ‖(Π_L ξ)'‖_{Lᵠ}` and the first `L_u`
term of `ξ' + B ξ` is `√c ‖ξ' + B ξ‖_{Lᵠ}`. -/
private theorem eLpNorm_tailWeight_terms_eq {B : ℝ → E →L[ℝ] E} {ξ : ℝ → E}
    {b : ℝ} {q : ℝ≥0∞} (hc : 0 ≤ c) (hba : b ≤ a) (hξ : ContDiff ℝ 1 ξ)
    (hξb : tsupport ξ ⊆ Iio b) :
    eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s •
            deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) q volume =
        ENNReal.ofReal √c * (eLpNorm ξ q volume + eLpNorm (deriv ξ) q volume) +
          ENNReal.ofReal c *
            eLpNorm (deriv fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) q volume ∧
      eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume =
        ENNReal.ofReal √c * eLpNorm (fun s ↦ deriv ξ s + B s (ξ s)) q volume := by
  -- every section built from `ξ` vanishes off its support, hence on `(a, ∞)`
  have hsub {f : ℝ → E} (hf : ∀ t ∉ tsupport ξ, f t = 0) : tsupport f ⊆ tsupport ξ :=
    closure_minimal (fun t ht ↦ by_contra fun h ↦ ht (hf t h)) (isClosed_tsupport _)
  have hoff {f : ℝ → E} (hf : tsupport f ⊆ tsupport ξ) (t : ℝ) (ht : a < t) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.2 (hba.trans ht.le)) (hξb (hf h))
  have hξ0 (t : ℝ) (ht : t ∉ tsupport ξ) : ξ t = 0 := image_eq_zero_of_notMem_tsupport ht
  have hdξ0 (t : ℝ) (ht : t ∉ tsupport ξ) : deriv ξ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (tsupport_deriv_subset h)
  have hproj : tsupport (deriv fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) ⊆ tsupport ξ :=
    tsupport_deriv_subset.trans
      (hsub (f := fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) fun t ht ↦ by simp [hξ0 t ht])
  have hη : tsupport (fun s ↦ deriv ξ s + B s (ξ s)) ⊆ tsupport ξ :=
    hsub (f := fun s ↦ deriv ξ s + B s (ξ s)) fun t ht ↦ by simp [hξ0 t ht, hdξ0 t ht]
  have e₁ : (fun s ↦ √(tailWeight v c a s) • ξ s) = fun s ↦ √c • ξ s :=
    tailWeight_smul_eq_const_smul Real.sqrt (hoff subset_rfl)
  have e₂ : (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) =
      fun s ↦ c • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s :=
    tailWeight_smul_eq_const_smul id (hoff hproj)
  have e₃ : (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) =
      fun s ↦ √c • (deriv ξ s + B s (ξ s)) :=
    tailWeight_smul_eq_const_smul Real.sqrt (hoff hη)
  have e₄ : (deriv fun s ↦ √c • ξ s) = fun s ↦ √c • deriv ξ s :=
    funext fun s ↦ deriv_const_smul _ (hξ.differentiable one_ne_zero s)
  have hsm {r : ℝ} (hr : 0 ≤ r) (f : ℝ → E) :
      eLpNorm (fun s ↦ r • f s) q volume = ENNReal.ofReal r * eLpNorm f q volume := by
    rw [show (fun s ↦ r • f s) = r • f from rfl, eLpNorm_const_smul, Real.eNorm_of_nonneg hr]
  rw [e₁, e₂, e₃, e₄, hsm (Real.sqrt_nonneg c), hsm (Real.sqrt_nonneg c), hsm hc,
    hsm (Real.sqrt_nonneg c), mul_add]
  exact ⟨rfl, rfl⟩

/-- **The semi-Fredholm estimate at the nondegenerate end.** Let `v` be the velocity of a
trajectory in a Hilbert space `E`, nonvanishing near `-∞` with `v' = O(v)` there, and let
`σ = TauCeti.tailWeight v c a`, `c > 0`, be its tail weight, with longitudinal projections `Π_L(s)`
onto `ℝ ∙ v s`. Let the linearization `B(s)` be continuous with `B(s) → -A` as `s → -∞`, where
`exp (t A)` has an exponential dichotomy on `E` with constant `K`, rate `α > 0` and a projection `P`
commuting with `A`, as for a symmetric invertible limit `-A`.

Then for some `b ≤ a` and `C`, every compactly supported `C¹` section `ξ` supported in `(-∞, b)`
satisfies

`‖σ^{1/2} ξ‖_{Lᵠ} + ‖(σ^{1/2} ξ)'‖_{Lᵠ} + ‖σ (Π_L ξ)'‖_{Lᵠ}
  ≤ C (‖σ^{1/2} (ξ' + B ξ)‖_{Lᵠ} + ‖σ Π_L (ξ' + B ξ)‖_{Lᵠ})`

for `1 ≤ q`: on the tail at the nondegenerate end the `W_u` norm of `ξ` is controlled by the `L_u`
norm of its image under the linearized operator. -/
theorem exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot [CompleteSpace E]
    {B : ℝ → E →L[ℝ] E} {A P : E →L[ℝ] E} {K α : ℝ≥0} {q : ℝ≥0∞} (hv : Differentiable ℝ v)
    (hne : ∀ᶠ s in atBot, v s ≠ 0) (hv' : deriv v =O[atBot] v) (hc : 0 < c)
    (hB : Continuous B) (hBlim : Tendsto B atBot (𝓝 (-A)))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w, ‖exp (t • A) (P w)‖ ≤ K * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w, ‖exp (t • A) (w - P w)‖ ≤ K * Real.exp (α * t) * ‖w‖)
    (hα : 0 < α) (hAP : Commute A P) (hq : 1 ≤ q) :
    ∃ b C : ℝ, b ≤ a ∧ ∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Iio b →
      eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s •
            deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) q volume ≤
        ENNReal.ofReal C *
          (eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
            eLpNorm (fun s ↦ tailWeight v c a s •
              (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s))) q volume) := by
  obtain ⟨C₁, δ, hC₁, hδ, hest⟩ :=
    exists_forall_eLpNorm_add_eLpNorm_deriv_le_of_dichotomy hs hu hα hAP hB hq
  obtain ⟨K₁, hK₁, hK₁v⟩ := hv'.exists_nonneg
  -- on a far tail `v ≠ 0`, `‖v'‖ ≤ K₁ ‖v‖` and `‖B + A‖ ≤ δ`
  have hBA : ∀ᶠ s in atBot, ‖B s + A‖ ≤ δ := by
    simpa [sub_neg_eq_add] using
      (tendsto_iff_norm_sub_tendsto_zero.1 hBlim).eventually (Iic_mem_nhds hδ)
  obtain ⟨b₀, hb₀⟩ := eventually_atBot.1 (hne.and (hK₁v.bound.and hBA))
  refine ⟨min b₀ a, (1 + √c * (K₁ + 1)) * C₁, min_le_right _ _, fun ξ hξ hξc hξb ↦ ?_⟩
  have htail (t : ℝ) (ht : t < min b₀ a) :
      v t ≠ 0 ∧ ‖deriv v t‖ ≤ K₁ * ‖v t‖ ∧ ‖B t + A‖ ≤ δ := by
    obtain ⟨h1, h2, h3⟩ := hb₀ t (ht.le.trans (min_le_left _ _))
    exact ⟨h1, by simpa using h2, h3⟩
  obtain ⟨hL, hR⟩ := eLpNorm_tailWeight_terms_eq (B := B) hc.le (min_le_right _ _) hξ hξb
  rw [hL, hR]
  set Nξ := eLpNorm ξ q volume
  set Nd := eLpNorm (deriv ξ) q volume
  set N := eLpNorm (fun s ↦ deriv ξ s + B s (ξ s)) q volume
  -- the `W^{1,q}` estimate, and the longitudinal term bounded by it
  have hW : Nξ + Nd ≤ ENNReal.ofReal C₁ * N :=
    hest ξ hξ hξc fun t ht ↦ (htail t (hξb ht)).2.2
  have hD : eLpNorm (deriv fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) q volume ≤
      ENNReal.ofReal (K₁ + 1) * (Nξ + Nd) := by
    refine (eLpNorm_deriv_starProjection_le hq hv hξ hξb hK₁ fun t ht ↦
      ⟨(htail t ht).1, (htail t ht).2.1⟩).trans ?_
    rw [ENNReal.ofReal_add hK₁ zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add (by gcongr; exact le_self_add) le_add_self
  have hsc : 0 ≤ √c + c * (K₁ + 1) := by positivity
  calc ENNReal.ofReal √c * (Nξ + Nd) +
        ENNReal.ofReal c * eLpNorm (deriv fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) q volume
      ≤ ENNReal.ofReal √c * (Nξ + Nd) +
          ENNReal.ofReal c * (ENNReal.ofReal (K₁ + 1) * (Nξ + Nd)) := by gcongr
    _ = ENNReal.ofReal (√c + c * (K₁ + 1)) * (Nξ + Nd) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, ← add_mul,
          ← ENNReal.ofReal_add (Real.sqrt_nonneg c) (by positivity)]
    _ ≤ ENNReal.ofReal (√c + c * (K₁ + 1)) * (ENNReal.ofReal C₁ * N) := by gcongr
    _ = ENNReal.ofReal ((1 + √c * (K₁ + 1)) * C₁) * (ENNReal.ofReal √c * N) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hsc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        linear_combination (-(K₁ + 1) * C₁) * Real.mul_self_sqrt hc.le
    _ ≤ _ := by gcongr; exact le_self_add

end TauCeti
