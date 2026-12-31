/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DiracType.Basic
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import TauCeti.Analysis.Calculus.LineDeriv.VariableBilinear
import TauCeti.LinearAlgebra.Dual.SumSq
import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
import TauCeti.Topology.Algebra.Support

/-!
# A Carleman estimate for operators of Dirac type

Let `P u = ∑ i, c i (∂_{e i} u)` be a first-order operator whose coefficients are `C¹` near a
compact subset `K` of a finite-dimensional real space, and which is of Dirac type on `K`
(`TauCeti.frameDiffOperator`, `TauCeti.IsCliffordFrameOn`). Let `h` be a `C²` function near `K`
whose derivative does not vanish on `K`. The main result
(`TauCeti.IsCliffordFrameOn.exists_carleman_estimate`) is the estimate

`R ∫ exp (R (h - a)²) ‖v‖² ≤ C ∫ exp (R (h - a)²) ‖P v‖²`

for all `R ≥ R₀` and all `C¹` maps `v` supported in `K ∩ {|h - a| ≤ T}`, with `T > 0`, `R₀` and `C`
independent of `v`, `R` and the level `a`.

## The proof

Put `s = h - a`, `w = exp (R s² / 2) v`, and let `A = ∑ i, (∂_{e i} h) c i` be the symbol of `P` at
`dh`. Then `exp (R s² / 2) P v = P w - R s A w`. By the Clifford relations `A* A = N` with
`N = ∑ i, (∂_{e i} h)² > 0`, and `A* P = ∂_X + B`, where `X = ∑ i, (∂_{e i} h) e i` is the gradient
of `h` and `B = ∑ j, ω_j ∂_{e j}` has skew coefficients `ω_j = A* c_j - ∂_{e j} h`. So `B` is
symmetric and `∂_X` is skew, up to terms of order zero, and in

`‖A* (P w - R s A w)‖² ≥ 2 ⟪∂_X w, (B - R s N) w⟫`

the two parts of the right side are treated as follows.

* `-2 R s N ⟪∂_X w, w⟫` integrates to `R ∫ div (s N X) ‖w‖²`, and
  `div (s N X) = N² + s div (N X)` is bounded below for small `s`. This is the convexity of the
  weight.
* `2 ⟪∂_X w, B w⟫` is skew in the two derivatives, so its integral is at most
  `C ∫ ‖w‖ ‖Dw‖`. The a priori estimate for `P` bounds this by
  `C ∫ ‖P w - R s A w‖² + C (1 + R T) ∫ ‖w‖²`, which is absorbed when `T` is small and `R` large.

Working with the gradient of `h` directly avoids coordinates adapted to the level sets of `h`.

## Main results

* `TauCeti.IsCliffordFrameOn.exists_carleman_estimate`: the Carleman estimate.

## References

* B. Booß-Bavnbek, M. Marcolli, B.-L. Wang, *Weak UCP and perturbed monopole equations*,
  Internat. J. Math. 13 (2002), 987–1008, Lemma 2.4 and the Appendix.
* B. Booß-Bavnbek, K. P. Wojciechowski, *Elliptic Boundary Problems for Dirac Operators*,
  Birkhäuser, 1993, Chapter 8.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {c : ι → E → F →L[ℝ] F'} {e : ι → E → E} {K U : Set E} {h : E → ℝ}

/-- The symbol `∑ i, (∂_{e i} h) c i` of the operator at `dh`. -/
private def symbolAt (c : ι → E → F →L[ℝ] F') (e : ι → E → E) (h : E → ℝ) (x : E) : F →L[ℝ] F' :=
  ∑ i, fderiv ℝ h x (e i x) • c i x

/-- The gradient `∑ i, (∂_{e i} h) e i` of `h` for the metric with orthonormal frame `e i`. -/
private def frameGrad (e : ι → E → E) (h : E → ℝ) (x : E) : E :=
  ∑ i, fderiv ℝ h x (e i x) • e i x

/-- The squared length `∑ i, (∂_{e i} h)²` of the gradient. -/
private def gradSq (e : ι → E → E) (h : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ h x (e i x) ^ 2

/-- The form `(a, b) ↦ ⟪A a, c j b⟫ - (∂_{e j} h) ⟪a, b⟫`, with `A` the symbol at `dh`. -/
private def crossForm (c : ι → E → F →L[ℝ] F') (e : ι → E → E) (h : E → ℝ) (j : ι) (x : E) :
    F →L[ℝ] F →L[ℝ] ℝ :=
  (innerSL ℝ : F' →L[ℝ] F' →L[ℝ] ℝ).bilinearComp (symbolAt c e h x) (c j x) -
    fderiv ℝ h x (e j x) • (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)

private theorem crossForm_apply (j : ι) (x : E) (a b : F) :
    crossForm c e h j x a b =
      ⟪symbolAt c e h x a, c j x b⟫ - fderiv ℝ h x (e j x) * ⟪a, b⟫ := by
  have hab : (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) a b = ⟪a, b⟫ := innerSL_apply_apply ℝ a b
  simp [crossForm, hab]

private theorem inner_symbolAt_add (H : IsCliffordFrameOn c e K) {x : E} (hx : x ∈ K) (j : ι)
    (a b : F) : ⟪symbolAt c e h x a, c j x b⟫ + ⟪symbolAt c e h x b, c j x a⟫ =
      2 * fderiv ℝ h x (e j x) * ⟪a, b⟫ := by
  classical
  simp only [symbolAt, _root_.sum_apply, _root_.smul_apply, sum_inner, real_inner_smul_left,
    ← Finset.sum_add_distrib, ← mul_add, H.inner_add_inner hx, mul_ite, mul_zero,
    Fintype.sum_ite_eq']
  ring

private theorem crossForm_skew (H : IsCliffordFrameOn c e K) {x : E} (hx : x ∈ K) (j : ι)
    (a b : F) : crossForm c e h j x a b = -crossForm c e h j x b a := by
  have h1 := inner_symbolAt_add (h := h) H hx j a b
  rw [crossForm_apply, crossForm_apply, real_inner_comm a b]
  linarith

private theorem inner_symbolAt_symbolAt (H : IsCliffordFrameOn c e K) {x : E} (hx : x ∈ K)
    (a b : F) : ⟪symbolAt c e h x a, symbolAt c e h x b⟫ = gradSq e h x * ⟪a, b⟫ := by
  have key (a b : F) : ⟪symbolAt c e h x a, symbolAt c e h x b⟫ =
      ∑ j, fderiv ℝ h x (e j x) * ⟪symbolAt c e h x a, c j x b⟫ := by
    have hb : symbolAt c e h x b = ∑ j, fderiv ℝ h x (e j x) • c j x b := by simp [symbolAt]
    simp only [hb, inner_sum, real_inner_smul_right]
  have h2 : ⟪symbolAt c e h x a, symbolAt c e h x b⟫ +
      ⟪symbolAt c e h x b, symbolAt c e h x a⟫ = 2 * (gradSq e h x * ⟪a, b⟫) := by
    rw [key, key, ← Finset.sum_add_distrib, gradSq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, inner_symbolAt_add H hx]
    ring
  rw [real_inner_comm (symbolAt c e h x a) (symbolAt c e h x b)] at h2
  linarith

/-- The pointwise inequality `2 ⟪∂_X w, (B - t N) w⟫ ≤ (M² / 2) ‖P w - t A w‖²`. -/
private theorem two_mul_sum_crossForm_sub_le (H : IsCliffordFrameOn c e K) {x : E} (hx : x ∈ K)
    {M : ℝ} (hM : ‖symbolAt c e h x‖ ≤ M) (w : E → F) (t : ℝ) :
    2 * ∑ j, crossForm c e h j x (fderiv ℝ w x (frameGrad e h x)) (fderiv ℝ w x (e j x)) -
        t * (gradSq e h x * (2 * ⟪w x, fderiv ℝ w x (frameGrad e h x)⟫)) ≤
      M ^ 2 / 2 * ‖frameDiffOperator c e w x - t • symbolAt c e h x (w x)‖ ^ 2 := by
  set z := fderiv ℝ w x (frameGrad e h x) with hz
  set A := symbolAt c e h x with hA
  set y := frameDiffOperator c e w x - t • A (w x) with hy
  have hsum : ∑ j, crossForm c e h j x z (fderiv ℝ w x (e j x)) =
      ⟪A z, frameDiffOperator c e w x⟫ - ‖z‖ ^ 2 := by
    have hz' : z = ∑ j, fderiv ℝ h x (e j x) • fderiv ℝ w x (e j x) := by
      simp [hz, frameGrad]
    have hzz : ‖z‖ ^ 2 = ∑ j, fderiv ℝ h x (e j x) * ⟪z, fderiv ℝ w x (e j x)⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hz']
      simp only [inner_sum, real_inner_smul_right]
    simp only [crossForm_apply, Finset.sum_sub_distrib, frameDiffOperator_def, inner_sum, hzz,
      ← hA]
  have hAz : ⟪A z, A (w x)⟫ = gradSq e h x * ⟪z, w x⟫ := inner_symbolAt_symbolAt H hx z (w x)
  have heq : 2 * ∑ j, crossForm c e h j x z (fderiv ℝ w x (e j x)) -
        t * (gradSq e h x * (2 * ⟪w x, z⟫)) = 2 * ⟪A z, y⟫ - 2 * ‖z‖ ^ 2 := by
    rw [hsum, hy, inner_sub_right, real_inner_smul_right, hAz, real_inner_comm z (w x)]
    ring
  have hle : ⟪A z, y⟫ ≤ M * ‖z‖ * ‖y‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hM z) (norm_nonneg _))
  rw [heq]
  nlinarith [sq_nonneg (M * ‖y‖ - 2 * ‖z‖)]

/-- `N > 0` where `dh ≠ 0`. -/
private theorem gradSq_pos {x : E} (hspan : Submodule.span ℝ (range fun i ↦ e i x) = ⊤)
    (hdh : fderiv ℝ h x ≠ 0) : 0 < gradSq e h x :=
  sum_sq_pos_of_span_eq_top (ξ := (fderiv ℝ h x : E →ₗ[ℝ] ℝ)) hspan
    (ContinuousLinearMap.coe_injective.ne hdh)

omit [Fintype ι] [NormedSpace ℝ E] in
/-- `‖p‖² ≤ 2 ‖p - R s A b‖² + 2 (R T M)² ‖b‖²` when `|s| ≤ T` and `‖A‖ ≤ M`. -/
private theorem norm_sq_le_of_conjugated {A : F →L[ℝ] F'} {M R s T : ℝ} (hM : ‖A‖ ≤ M)
    (hR : 0 ≤ R) (hs : |s| ≤ T) (p : F') (b : F) :
    ‖p‖ ^ 2 ≤ 2 * ‖p - (R * s) • A b‖ ^ 2 + 2 * (R * T * M) ^ 2 * ‖b‖ ^ 2 := by
  have h1 : ‖p‖ ≤ ‖p - (R * s) • A b‖ + R * T * M * ‖b‖ := by
    refine (norm_le_norm_sub_add p ((R * s) • A b)).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, mul_assoc (R * T)]
    have hT := (abs_nonneg s).trans hs
    gcongr
    exact A.le_of_opNorm_le hM b
  have h2 := pow_le_pow_left₀ (norm_nonneg p) h1 2
  nlinarith [sq_nonneg (‖p - (R * s) • A b‖ - R * T * M * ‖b‖)]

/-- The numerical inequality behind the absorption of the first-order term. -/
private theorem two_mul_le_of_absorb {G M t A Y J D P : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hY : 0 ≤ Y) (hJ : 2 * (1 + t) * J ≤ (1 + t) ^ 2 * A + D) (hD : D ≤ G * (P + A))
    (hP : P ≤ 2 * Y + 2 * (t * M) ^ 2 * A) :
    2 * J ≤ (1 + G * (2 * M ^ 2 + 1)) * (1 + t) * A + 2 * G * Y := by
  have h1 : 0 < 1 + t := by linarith
  refine le_of_mul_le_mul_left ?_ h1
  have h2 : D ≤ G * (2 * Y + 2 * (t * M) ^ 2 * A + A) :=
    hD.trans (mul_le_mul_of_nonneg_left (by linarith) hG)
  have h3 : 0 ≤ G * Y * t := by positivity
  have h4 : 0 ≤ G * M ^ 2 * A * (1 + 2 * t) := by positivity
  have h5 : 0 ≤ G * A * (2 * t + t ^ 2) := by positivity
  nlinarith

/-- The numerical inequality which concludes the estimate for the conjugated operator. -/
private theorem le_of_absorb {n C₁ C₂ C₃ M R A Y Q W : ℝ} (hn : 0 < n) (hC₁ : 0 ≤ C₁)
    (hC₃ : 0 ≤ C₃) (hA : 0 ≤ A) (hR : 4 * C₁ / n ≤ R)
    (h1 : 2 * |Q| ≤ C₁ * (1 + R * (n / (4 * (C₁ + C₃ + 1)))) * A + C₂ * Y)
    (h2 : (n - n / (4 * (C₁ + C₃ + 1)) * C₃) * A ≤ -W) (h3 : 2 * Q - R * W ≤ M ^ 2 / 2 * Y) :
    R * A ≤ 2 / n * (M ^ 2 / 2 + C₂) * Y := by
  set T := n / (4 * (C₁ + C₃ + 1)) with hT
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hTn : 4 * (T * (C₁ + C₃ + 1)) = n := by rw [hT]; field_simp
  have : 0 ≤ T := by positivity
  have hR1 : 4 * C₁ ≤ R * n := (div_le_iff₀ hn).1 hR
  have h4 := mul_le_mul_of_nonneg_left h2 hR0
  have h5 := neg_abs_le Q
  have h6 : R * n / 2 * A ≤ (M ^ 2 / 2 + C₂) * Y := by
    have h7 : 0 ≤ R * T * A := by positivity
    have h8 := mul_le_mul_of_nonneg_right hR1 hA
    have h9 : 4 * (T * (C₁ + C₃ + 1)) * (R * A) = n * (R * A) := by rw [hTn]
    nlinarith
  calc R * A = 2 / n * (R * n / 2 * A) := by field_simp
    _ ≤ 2 / n * ((M ^ 2 / 2 + C₂) * Y) := by gcongr
    _ = _ := by ring

omit [Fintype ι] in
private theorem contDiff_deriv_frame (hh : ContDiff ℝ 2 h) (he : ∀ i, ContDiff ℝ 1 (e i)) (i : ι) :
    ContDiff ℝ 1 fun x ↦ fderiv ℝ h x (e i x) :=
  (hh.fderiv_right (m := 1) (by norm_num)).clm_apply (he i)

private theorem contDiff_symbolAt (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i))
    (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (symbolAt c e h) :=
  ContDiff.sum fun i _ ↦ (contDiff_deriv_frame hh he i).smul (hc i)

private theorem contDiff_frameGrad (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (frameGrad e h) :=
  ContDiff.sum fun i _ ↦ (contDiff_deriv_frame hh he i).smul (he i)

private theorem contDiff_gradSq (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (gradSq e h) :=
  ContDiff.sum fun i _ ↦ (contDiff_deriv_frame hh he i).pow 2

private theorem contDiff_crossForm (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i))
    (hh : ContDiff ℝ 2 h) (j : ι) : ContDiff ℝ 1 (crossForm c e h j) := by
  -- Instance search does not match the scalar action on iterated continuous linear maps with that
  -- of the normed space structure, so the instance `ContDiff.smul` needs is supplied by hand.
  have : IsBoundedSMul ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := F →L[ℝ] F →L[ℝ] ℝ)
  exact (contDiffOn_univ.1 (contDiffOn_const.clm_bilinearComp
    (contDiff_symbolAt hc he hh).contDiffOn (hc j).contDiffOn)).sub
    ((contDiff_deriv_frame hh he j).smul contDiff_const)

/-- The derivative of `h` along its gradient is the squared length of the gradient. -/
private theorem fderiv_apply_frameGrad (x : E) :
    fderiv ℝ h x (frameGrad e h x) = gradSq e h x := by
  simp [frameGrad, gradSq, pow_two]

variable [FiniteDimensional ℝ E]

/-- `div (s N X) = N² + s div (N X)` for `s = h - a`. -/
private theorem trace_fderiv_weight (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) (a : ℝ)
    (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (h y - a) • gradSq e h y • frameGrad e h y) x) =
      (h x - a) * LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ gradSq e h y • frameGrad e h y) x) +
        gradSq e h x ^ 2 := by
  have hd := (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x
  have hY : ContDiff ℝ 1 fun y ↦ gradSq e h y • frameGrad e h y :=
    (contDiff_gradSq he hh).smul (contDiff_frameGrad he hh)
  rw [trace_fderiv_smul (hd.sub_const a) (hY.differentiable one_ne_zero x), fderiv_sub_const,
    map_smul, fderiv_apply_frameGrad, smul_eq_mul, pow_two]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [CompleteSpace F]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- The operator itself, in terms of the conjugated one:
`∫ ‖P w‖² ≤ 2 ∫ ‖P w - R s A w‖² + 2 (R T M)² ∫ ‖w‖²`. -/
private theorem integral_norm_sq_le_of_conjugated {w : E → F} {a T M R : ℝ}
    (hiy : Integrable (fun x ↦ ‖frameDiffOperator c e w x -
      (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2) μ) (hiw : Integrable (fun x ↦ ‖w x‖ ^ 2) μ)
    (hR : 0 ≤ R) (hM : ∀ x ∈ tsupport w, ‖symbolAt c e h x‖ ≤ M)
    (ha : ∀ x ∈ tsupport w, |h x - a| ≤ T) :
    ∫ x, ‖frameDiffOperator c e w x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖frameDiffOperator c e w x -
      (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2 ∂μ + 2 * (R * T * M) ^ 2 *
        ∫ x, ‖w x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hiy.const_mul _) (hiw.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
    ((hiy.const_mul _).add (hiw.const_mul _)) (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport w
  · exact norm_sq_le_of_conjugated (hM x hx) hR (ha x hx) _ _
  · simp [frameDiffOperator_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- The square of the conjugated operator `P w - R (h - a) A w` is integrable. -/
private theorem integrable_norm_sq_conjugated [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) {w : E → F}
    (hw : ContDiff ℝ 1 w) (hwK : tsupport w ⊆ K) (R a : ℝ) :
    Integrable (fun x ↦ ‖frameDiffOperator c e w x -
      (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2) μ := by
  have hP := continuous_frameDiffOperator (fun i ↦ (hc i).continuous)
    (fun i ↦ (he i).continuous) hw
  have hA := (contDiff_symbolAt hc he hh).continuous.clm_apply hw.continuous
  have hs : Continuous fun x ↦ R * (h x - a) :=
    continuous_const.mul (hh.continuous.sub continuous_const)
  refine ((hP.sub (hs.smul hA)).norm.pow 2).integrable_of_hasCompactSupport
    (.intro hK fun x hx ↦ ?_)
  have hx' : x ∉ tsupport w := fun h ↦ hx (hwK h)
  simp [frameDiffOperator_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx']

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- The terms `⟪(A* c j - ∂_{e j} h) ∂_{e j} w, ∂_X w⟫` of the commutator are integrable. -/
private theorem integrable_crossForm [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) {w : E → F}
    (hw : ContDiff ℝ 1 w) (hwK : tsupport w ⊆ K) (j : ι) :
    Integrable (fun x ↦ crossForm c e h j x (fderiv ℝ w x (frameGrad e h x))
      (fderiv ℝ w x (e j x))) μ := by
  have hD := hw.continuous_fderiv one_ne_zero
  exact (((contDiff_crossForm hc he hh j).continuous.clm_apply
    (hD.clm_apply (contDiff_frameGrad he hh).continuous)).clm_apply
    (hD.clm_apply (he j).continuous)).integrable_of_hasCompactSupport
    (.intro hK fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hwK h)])

/-- The commutator term is of first order, so by the a priori estimate it is controlled by the
conjugated operator and `(1 + R T) ∫ ‖w‖²`, where `T` bounds `h - a` on the support. -/
private theorem exists_abs_integral_crossForm_le (H : IsCliffordFrameOn c e K) (hK : IsCompact K)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ w : E → F, ContDiff ℝ 1 w → tsupport w ⊆ K →
      ∀ a T : ℝ, 0 ≤ T → (∀ x ∈ tsupport w, |h x - a| ≤ T) → ∀ R : ℝ, 0 ≤ R →
        2 * |∫ x, ∑ j, crossForm c e h j x (fderiv ℝ w x (frameGrad e h x))
            (fderiv ℝ w x (e j x)) ∂μ| ≤
          C₁ * (1 + R * T) * ∫ x, ‖w x‖ ^ 2 ∂μ + C₂ * ∫ x,
            ‖frameDiffOperator c e w x - (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2 ∂μ := by
  choose S hS hSle using fun j ↦ hK.exists_norm_integral_bilinear_fderiv_le_of_skew (μ := μ)
    isOpen_univ (subset_univ K) (contDiff_crossForm hc he hh j).contDiffOn
    (fun x hx a b ↦ crossForm_skew H hx j a b) (contDiff_frameGrad he hh).contDiffOn
    (he j).contDiffOn
  obtain ⟨G, hG, hGle⟩ := H.exists_integral_norm_fderiv_sq_le (μ := μ) hK isOpen_univ
    (subset_univ K) (fun i ↦ (hc i).contDiffOn) fun i ↦ (he i).contDiffOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (contDiff_symbolAt hc he hh).continuous.continuousOn
  have hs : 0 ≤ ∑ j, S j := Finset.sum_nonneg fun j _ ↦ hS j
  refine ⟨(∑ j, S j) * (1 + G * (2 * M ^ 2 + 1)), (∑ j, S j) * (2 * G), by positivity,
    by positivity, fun w hw hwK a T hT ha R hR ↦ ?_⟩
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hw2 : MemLp w 2 μ := hw.continuous.memLp_of_hasCompactSupport hwc
  have hD2 : MemLp (fderiv ℝ w) 2 μ :=
    (hw.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hwc.fderiv ℝ)
  have hcross : |∫ x, ∑ j, crossForm c e h j x (fderiv ℝ w x (frameGrad e h x))
      (fderiv ℝ w x (e j x)) ∂μ| ≤ (∑ j, S j) * ∫ x, ‖w x‖ * ‖fderiv ℝ w x‖ ∂μ := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_crossForm hK hc he hh hw hwK j, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hSle j w hw hwK)
  set A := ∫ x, ‖w x‖ ^ 2 ∂μ
  set Y := ∫ x, ‖frameDiffOperator c e w x - (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2 ∂μ
  set J := ∫ x, ‖w x‖ * ‖fderiv ℝ w x‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ by positivity
  have hY : 0 ≤ Y := integral_nonneg fun x ↦ by positivity
  have hP : ∫ x, ‖frameDiffOperator c e w x‖ ^ 2 ∂μ ≤ 2 * Y + 2 * (R * T * M) ^ 2 * A :=
    integral_norm_sq_le_of_conjugated (integrable_norm_sq_conjugated hK hc he hh hw hwK R a)
      (hw2.integrable_norm_pow two_ne_zero) hR (fun x hx ↦ hM x (hwK hx)) ha
  have hJ := hw2.two_mul_mul_integral_norm_mul_norm_le hD2 (1 + R * T)
  have hfin := two_mul_le_of_absorb hG (mul_nonneg hR hT) hA hY hJ (hGle w hw hwK) hP
  calc _ ≤ 2 * ((∑ j, S j) * J) := by linarith
    _ = (∑ j, S j) * (2 * J) := by ring
    _ ≤ (∑ j, S j) * ((1 + G * (2 * M ^ 2 + 1)) * (1 + R * T) * A + 2 * G * Y) := by gcongr
    _ = _ := by ring

omit [CompleteSpace F] in
/-- The convexity of the weight: `-∫ s N ∂_X ‖w‖² ≥ (n - T C) ∫ ‖w‖²` for `s = h - a`, where `n`
is a lower bound of `N²` on `K` and `T` is a bound of `s` on the support of `w`. -/
private theorem exists_mul_integral_norm_sq_le (H : IsCliffordFrameOn c e K) (hK : IsCompact K)
    (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h) (hdh : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ n > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E → F, ContDiff ℝ 1 w → tsupport w ⊆ K →
      ∀ a T : ℝ, (∀ x ∈ tsupport w, |h x - a| ≤ T) →
        (n - T * C) * ∫ x, ‖w x‖ ^ 2 ∂μ ≤
          -∫ x, (h x - a) * (gradSq e h x * (2 * ⟪w x, fderiv ℝ w x (frameGrad e h x)⟫)) ∂μ := by
  have hNc := contDiff_gradSq he hh
  have hYd : ContDiff ℝ 1 fun y ↦ gradSq e h y • frameGrad e h y :=
    hNc.smul (contDiff_frameGrad he hh)
  have htr {Z : E → E} (hZ : ContDiff ℝ 1 Z) :
      Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E) :=
    ((LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional).comp
      (hZ.continuous_fderiv one_ne_zero)
  obtain ⟨n, hn, hnle⟩ := hK.exists_forall_le' (hNc.continuous.pow 2).continuousOn
    fun x hx ↦ pow_pos (gradSq_pos (H.span_eq_top x hx) (hdh x hx)) 2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (htr hYd).continuousOn
  refine ⟨n, hn, max C 0, le_max_right _ _, fun w hw hwK a T ha ↦ ?_⟩
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hs : ContDiff ℝ 1 fun x ↦ h x - a := (hh.of_le (by norm_num)).sub contDiff_const
  have hZ : ContDiff ℝ 1 fun y ↦ (h y - a) • gradSq e h y • frameGrad e h y := hs.smul hYd
  have hlhs : ∫ x, (h x - a) * (gradSq e h x * (2 * ⟪w x, fderiv ℝ w x (frameGrad e h x)⟫)) ∂μ =
      ∫ x, fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) x ((h x - a) • gradSq e h x • frameGrad e h x) ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [((hw.differentiable one_ne_zero x).hasFDerivAt.norm_sq).fderiv, map_smul]
    simp
  rw [hlhs, integral_fderiv_apply_eq_neg_integral_trace_mul (hw.norm_sq ℝ)
    (hwc.mono_of_eq_zero fun x hx ↦ by simp [hx]) fun x _ ↦ hZ.contDiffAt, neg_neg,
    ← integral_const_mul]
  refine integral_mono ((hw.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hwc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]) |>.const_mul _)
    (((htr hZ).mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (.intro hwc.isCompact fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])) fun x ↦ ?_
  by_cases hx : x ∈ tsupport w
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_of_le_of_eq ?_ (trace_fderiv_weight he hh a x).symm
    have h1 : n ≤ gradSq e h x ^ 2 := hnle x (hwK hx)
    have h2 := (hC x (hwK hx)).trans (le_max_left C 0)
    have h3 := neg_abs_le ((h x - a) *
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ gradSq e h y • frameGrad e h y) x : E →ₗ[ℝ] E))
    rw [abs_mul] at h3
    have h4 := mul_le_mul (ha x hx) h2 (norm_nonneg _) ((abs_nonneg _).trans (ha x hx))
    rw [Real.norm_eq_abs] at h4
    linarith
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The Carleman estimate for the conjugated operator `w ↦ P w - R (h - a) A w`, with globally
defined coefficients. -/
private theorem exists_conjugated_estimate (H : IsCliffordFrameOn c e K) (hK : IsCompact K)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i)) (hh : ContDiff ℝ 2 h)
    (hdh : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ T > 0, ∃ C R₀ : ℝ, 0 ≤ C ∧ 0 ≤ R₀ ∧ ∀ w : E → F, ContDiff ℝ 1 w → tsupport w ⊆ K →
      ∀ a : ℝ, (∀ x ∈ tsupport w, |h x - a| ≤ T) → ∀ R ≥ R₀,
        R * ∫ x, ‖w x‖ ^ 2 ∂μ ≤ C * ∫ x,
          ‖frameDiffOperator c e w x - (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2 ∂μ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hcross⟩ := exists_abs_integral_crossForm_le (μ := μ) H hK hc he hh
  obtain ⟨n, hn, C₃, hC₃, hconv⟩ := exists_mul_integral_norm_sq_le (F := F) (μ := μ) H hK he hh hdh
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (contDiff_symbolAt hc he hh).continuous.continuousOn
  refine ⟨n / (4 * (C₁ + C₃ + 1)), by positivity, 2 / n * (M ^ 2 / 2 + C₂), 4 * C₁ / n,
    by positivity, by positivity, fun w hw hwK a ha R hR ↦ ?_⟩
  set T := n / (4 * (C₁ + C₃ + 1))
  have hT : 0 ≤ T := by positivity
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have h1 := hcross w hw hwK a T hT ha R hR0
  have h2 := hconv w hw hwK a T ha
  have hw0 (x) (hx : x ∉ K) : fderiv ℝ w x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (hwK hx')
  have hi1 := integrable_finsetSum Finset.univ fun j _ ↦
    integrable_crossForm (μ := μ) hK hc he hh hw hwK j
  have hi2 : Integrable (fun x ↦ (h x - a) *
      (gradSq e h x * (2 * ⟪w x, fderiv ℝ w x (frameGrad e h x)⟫))) μ :=
    ((hh.continuous.sub continuous_const).mul ((contDiff_gradSq he hh).continuous.mul
      (continuous_const.mul (hw.continuous.inner ((hw.continuous_fderiv one_ne_zero).clm_apply
        (contDiff_frameGrad he hh).continuous))))).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hw0 x hx])
  have hpt : 2 * ∫ x, ∑ j, crossForm c e h j x (fderiv ℝ w x (frameGrad e h x))
        (fderiv ℝ w x (e j x)) ∂μ - R * ∫ x, (h x - a) *
        (gradSq e h x * (2 * ⟪w x, fderiv ℝ w x (frameGrad e h x)⟫)) ∂μ ≤ M ^ 2 / 2 * ∫ x,
          ‖frameDiffOperator c e w x - (R * (h x - a)) • symbolAt c e h x (w x)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_mono ((hi1.const_mul _).sub (hi2.const_mul _))
      ((integrable_norm_sq_conjugated hK hc he hh hw hwK R a).const_mul _) fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa [mul_assoc] using two_mul_sum_crossForm_sub_le H hx (hM x hx) w (R * (h x - a))
    · simpa [hw0 x hx] using by positivity
  exact le_of_absorb hn hC₁ hC₃ (integral_nonneg fun x ↦ by positivity) hR h1 h2 hpt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Conjugation by the weight: `P w - R s A w = exp (R s² / 2) P v` for `w = exp (R s² / 2) v`. -/
private theorem frameDiffOperator_exp_smul (hh : ContDiff ℝ 2 h) {v : E → F} (hv : ContDiff ℝ 1 v)
    (R a : ℝ) (x : E) :
    frameDiffOperator c e (fun y ↦ Real.exp (R / 2 * (h y - a) ^ 2) • v y) x -
        (R * (h x - a)) • symbolAt c e h x (Real.exp (R / 2 * (h x - a) ^ 2) • v x) =
      Real.exp (R / 2 * (h x - a) ^ 2) • frameDiffOperator c e v x := by
  have hd := ((hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
    x).hasFDerivAt
  have hw := (((hd.sub_const a).pow 2).const_mul (R / 2)).exp
  rw [frameDiffOperator_smul hw.differentiableAt (hv.differentiable one_ne_zero x), hw.fderiv,
    add_sub_assoc, add_eq_left, sub_eq_zero]
  simp only [symbolAt, _root_.sum_apply, _root_.smul_apply, map_smul, Finset.smul_sum, smul_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The square of the weight `exp (R s² / 2)`, for a map which vanishes off `K`. Only the values on
`K` of the function in the weight matter. -/
private theorem integral_norm_exp_smul_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h' : E → ℝ} {f : E → G} {R a : ℝ} (hh : ∀ x ∈ K, h' x = h x) (hf : ∀ x ∉ K, f x = 0) :
    ∫ x, ‖Real.exp (R / 2 * (h' x - a) ^ 2) • f x‖ ^ 2 ∂μ =
      ∫ x, Real.exp (R * (h x - a) ^ 2) * ‖f x‖ ^ 2 ∂μ := by
  have hsq (s : ℝ) : Real.exp (R / 2 * s ^ 2) ^ 2 = Real.exp (R * s ^ 2) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K
  · simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq, hh x hx]
  · simp [hf x hx]

/-- **A Carleman estimate for operators of Dirac type.** Let `K` be a compact subset of an open set
`U`, let the frame `(c, e)` be `C¹` on `U` and satisfy the Clifford relations on `K`, and let `h` be
a `C²` function on `U` whose derivative does not vanish on `K`. Then there are `T > 0`, `C` and `R₀`
such that

`R ∫ exp (R (h - a)²) ‖v‖² ≤ C ∫ exp (R (h - a)²) ‖P v‖²`

for every `R ≥ R₀`, every level `a` and every `C¹` map `v` supported in `K` with `|h - a| ≤ T` on
its support. -/
theorem IsCliffordFrameOn.exists_carleman_estimate (H : IsCliffordFrameOn c e K)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hc : ∀ i, ContDiffOn ℝ 1 (c i) U)
    (he : ∀ i, ContDiffOn ℝ 1 (e i) U) (hh : ContDiffOn ℝ 2 h U)
    (hdh : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ T > 0, ∃ C R₀ : ℝ, 0 ≤ C ∧ 0 ≤ R₀ ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ∀ a : ℝ, (∀ x ∈ tsupport v, |h x - a| ≤ T) → ∀ R ≥ R₀,
        R * ∫ x, Real.exp (R * (h x - a) ^ 2) * ‖v x‖ ^ 2 ∂μ ≤
          C * ∫ x, Real.exp (R * (h x - a) ^ 2) * ‖frameDiffOperator c e v x‖ ^ 2 ∂μ := by
  -- Replace the coefficients and `h` by globally defined ones which agree with them near `K`.
  obtain ⟨c', e', hc', he', H', hP⟩ := H.exists_contDiff_extension (n := 1) hK hU hKU hc he
  obtain ⟨h', hh', -, -, -, hhh'⟩ :=
    hh.exists_contDiff_eventuallyEq_on_isCompact (n := 2) hK hU hKU
  obtain ⟨T, hT, C, R₀, hC, hR₀, hest⟩ := exists_conjugated_estimate (μ := μ) H' hK hc' he' hh'
    fun x hx ↦ by rw [(hhh' x hx).fderiv_eq]; exact hdh x hx
  refine ⟨T, hT, C, R₀, hC, hR₀, fun v hv hvK a ha R hR ↦ ?_⟩
  have hexp : ContDiff ℝ 1 fun x ↦ Real.exp (R / 2 * (h' x - a) ^ 2) :=
    (contDiff_const.mul (((hh'.of_le (by norm_num)).sub contDiff_const).pow 2)).exp
  have hsub : tsupport (fun x ↦ Real.exp (R / 2 * (h' x - a) ^ 2) • v x) ⊆ tsupport v :=
    closure_mono (Function.support_smul_subset_right _ _)
  have key := hest (fun x ↦ Real.exp (R / 2 * (h' x - a) ^ 2) • v x) (hexp.smul hv)
    (hsub.trans hvK) a
    (fun x hx ↦ by rw [(hhh' x (hvK (hsub hx))).eq_of_nhds]; exact ha x (hsub hx)) R hR
  simp_rw [frameDiffOperator_exp_smul hh' hv, hP v hvK] at key
  have hhK (x) (hx : x ∈ K) : h' x = h x := (hhh' x hx).eq_of_nhds
  rwa [integral_norm_exp_smul_sq hhK fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hvK hx'),
    integral_norm_exp_smul_sq hhK fun x hx ↦
      frameDiffOperator_of_notMem_tsupport fun hx' ↦ hx (hvK hx')] at key

end TauCeti
