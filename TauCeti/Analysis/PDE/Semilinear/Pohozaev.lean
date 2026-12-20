/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff

/-!
# The Pohozaev identity

Let `E` be a finite-dimensional real inner product space of dimension `d`, with an additive Haar
measure. Let `G` be a primitive of a function `g : ℝ → ℝ`, and let `u : E → ℝ` be a `C²` solution
of the semilinear equation `-Δu = g(u)` with `∇u ∈ L²` and `G(u) ∈ L¹`. Then
`(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)` (`TauCeti.sub_two_mul_integral_norm_gradient_sq_eq`).

No sign, growth, normalization `G(0) = 0` or dimension restriction is needed, and `u` is not
assumed to decay: the integrability of `‖∇u‖²` and of `G(u)` is enough. For `d ≥ 3` and a
nonlinearity with `G ≤ 0`, for instance, the identity forces `∇u = 0`.

## Main statements

* `TauCeti.integral_mul_pohozaev_eq`: the localized identity. For a compactly supported `C¹`
  function `χ`,
  `∫ χ ((1 - d/2) ‖∇u‖² + d G(u)) = ∫ (⟪x, ∇χ⟫ (‖∇u‖²/2 - G(u)) - ⟪x, ∇u⟫ ⟪∇u, ∇χ⟫)`.
* `TauCeti.sub_two_mul_integral_norm_gradient_sq_eq`: the Pohozaev identity
  `(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)`.

## How it works

Multiply the equation by `χ ⟪x, ∇u⟫` and integrate by parts. Green's first identity, the
pointwise identity `⟪∇u, ∇⟪x, ∇u⟫⟫ = ‖∇u‖² + ⟪x, ∇(‖∇u‖²/2)⟫` (symmetry of the Hessian), and the
divergence identity `∫ χ (d f + ⟪x, ∇f⟫) = -∫ ⟪x, ∇χ⟫ f` for `f = ‖∇u‖²/2` and `f = G(u)` give
the localized identity. Its right side involves only `⟪x, ∇χ⟫` and `∇χ`. For the dilated
cutoffs `χ_R` of `TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le`, `‖x‖ ‖∇χ_R‖` is
bounded uniformly in `R` and vanishes on `ball 0 R`, so dominated convergence sends the right side
to `0` and the left side to `∫ ((1 - d/2) ‖∇u‖² + d G(u))` as `R → ∞`.

## Provenance

Adapted from `PDE.Elliptic.Semilinear.integral_pohozaev_eq` and
`PDE.DistributionTheory.integral_dilation_mul_laplacian_eq` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Elliptic/Semilinear/Pohozaev.lean` and `PDE/DistributionTheory/TestFunction/Rellich.lean`,
Apache-2.0. PDEAtlas proves the identity on `ℝⁿ` for compactly supported `u`, with `G` of class
`C¹` and `G(0) = 0`; here the space is any finite-dimensional inner product space with any Haar
measure, `u` need not have compact support, and the cutoff argument replaces compact support by
integrability of `‖∇u‖²` and `G(u)`.

## References

* H. Berestycki, P.-L. Lions, *Nonlinear scalar field equations, I. Existence of a ground state*,
  Arch. Rational Mech. Anal. 82 (1983), 313–345, Proposition 1, p. 320, and its proof,
  pp. 320–321.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10, AMS,
  2003, Lemma 8.1.2, pp. 257–258.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §9.4.2, (14)–(18), pp. 552–553.
-/

public section

namespace TauCeti

open MeasureTheory Filter Metric
open scoped ContDiff Laplacian Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {g G : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The pointwise Rellich identity behind the Pohozaev multiplier: for `u` of class `C²` at `x`,
`⟪∇u, ∇⟪·, ∇u⟫⟫ = ‖∇u‖² + ⟪x, ∇‖∇u‖²⟫ / 2` at `x`, by symmetry of the Hessian. -/
private theorem inner_gradient_inner_gradient_eq [CompleteSpace E] {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    ⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ =
      ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2 := by
  have hd : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) x :=
    ((hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hP : HasFDerivAt (fun y ↦ ⟪y, ∇ u y⟫_ℝ) _ x := (hasFDerivAt_id x).inner ℝ hd
  have hw : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2) _ x := hd.norm_sq
  rw [inner_gradient_right, inner_gradient_right, hP.fderiv, hw.fderiv]
  simp only [id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_real_eq_id, conj_trivial, smul_apply, coe_innerSL_apply,
    inner_gradient_left, nsmul_eq_mul, Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, mul_div_cancel_left₀]
  rw [← inner_gradient_left, real_inner_comm _ x, real_inner_comm _ (∇ u x),
    inner_fderiv_gradient, inner_fderiv_gradient, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hu.isSymmSndFDerivAt (by simp) x (∇ u x)]
  ring

/-- Along a `C²` solution of `-Δu = g(u)`, a primitive `G` of `g` gives a `C¹` function `G ∘ u`
with gradient `-Δu ∇u`. No continuity of `g` is needed: `g ∘ u = -Δu` is continuous. -/
private theorem contDiff_comp_and_gradient_eq (hu : ContDiff ℝ 2 u)
    (hG : ∀ s, HasDerivAt G (g s) s) (heq : ∀ x, -Δ u x = g (u x)) :
    ContDiff ℝ 1 (fun y ↦ G (u y)) ∧ ∀ x, ∇ (fun y ↦ G (u y)) x = -Δ u x • ∇ u x := by
  have hd (x : E) : HasFDerivAt (fun y ↦ G (u y)) (-Δ u x • fderiv ℝ u x) x := by
    rw [heq]
    exact (hG (u x)).comp_hasFDerivAt x ((hu.differentiable two_ne_zero) x).hasFDerivAt
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x ↦ (hd x).differentiableAt, ?_⟩, fun x ↦ ?_⟩
  · rw [show fderiv ℝ (fun y ↦ G (u y)) = fun x ↦ -Δ u x • fderiv ℝ u x from
      funext fun x ↦ (hd x).fderiv]
    exact (hu.continuous_laplacian.neg).smul (hu.continuous_fderiv two_ne_zero)
  · have h := (hG (u x)).comp_hasGradientAt (g := u)
      ((hu.differentiable two_ne_zero) x).hasGradientAt
    rw [← heq] at h
    exact h.gradient

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The localized Pohozaev identity.** Let `G` be a primitive of `g`, and let `u` be a `C²`
solution of `-Δu = g(u)`. For every compactly supported `C¹` function `χ`,
`∫ χ ((1 - d/2) ‖∇u‖² + d G(u)) = ∫ (⟪x, ∇χ⟫ (‖∇u‖²/2 - G(u)) - ⟪x, ∇u⟫ ⟪∇u, ∇χ⟫)`, where `d` is
the dimension of `E`. Nothing is assumed about `u` at infinity. -/
theorem integral_mul_pohozaev_eq (hu : ContDiff ℝ 2 u) (hG : ∀ s, HasDerivAt G (g s) s)
    (heq : ∀ x, -Δ u x = g (u x)) {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x * ((1 - Module.finrank ℝ E / 2) * ‖∇ u x‖ ^ 2 + Module.finrank ℝ E * G (u x)) ∂μ =
      ∫ x, (⟪x, ∇ χ x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) -
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) ∂μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨hGu, hGgrad⟩ := contDiff_comp_and_gradient_eq hu hG heq
  have hP : ContDiff ℝ 1 (fun y ↦ ⟪y, ∇ u y⟫_ℝ) :=
    contDiff_id.inner ℝ (hu.gradient_right (by norm_num))
  have hw : ContDiff ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2) :=
    (hu.gradient_right (m := 1) (by norm_num)).norm_sq ℝ
  have cχ := hχ.continuous
  have cχ' := hχ.continuous_gradient one_ne_zero
  have cu' := hu.continuous_gradient two_ne_zero
  have cΔ := hu.continuous_laplacian
  have cw' := hw.continuous_gradient one_ne_zero
  have cu := hu.continuous
  have cG : Continuous G := continuous_iff_continuousAt.2 fun s ↦ (hG s).continuousAt
  have hA := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) (u := u)
    (fun x _ ↦ hu.contDiffAt) (hχ.mul hP) hχc.mul_right
  have hB := integral_mul_finrank_add_inner_gradient (μ := μ) (fun x _ ↦ hw.contDiffAt) hχ hχc
  have hC := integral_mul_finrank_add_inner_gradient (μ := μ) (fun x _ ↦ hGu.contDiffAt) hχ hχc
  have hA' : ∀ x, ⟪∇ u x, ∇ (fun y ↦ χ y * ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ =
      χ x * (‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2) +
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ := fun x ↦ by
    rw [gradient_fun_mul (hχ.differentiable one_ne_zero x) (hP.differentiable one_ne_zero x),
      inner_add_right, inner_smul_right, inner_smul_right, inner_gradient_inner_gradient_eq
        hu.contDiffAt]
    simp
  simp_rw [hA', hGgrad, inner_smul_right] at hA hB hC
  have hint {f : E → ℝ} (hf : Continuous f) (h : ∀ x, x ∉ tsupport χ → f x = 0) :
      Integrable f μ :=
    hf.integrable_of_hasCompactSupport (hχc.mono' fun x hx ↦ by_contra fun h' ↦ hx (h x h'))
  have hv (x : E) (hx : x ∉ tsupport χ) : χ x = 0 ∧ ∇ χ x = 0 :=
    eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
  have hT : (fun x ↦ χ x * ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) -
      (⟪x, ∇ χ x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) - ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ)) =
      fun x ↦ ((χ x * (‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2) +
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) + χ x * ⟪x, ∇ u x⟫_ℝ * Δ u x) -
        (χ x * (d * ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ) +
          ⟪x, ∇ χ x⟫_ℝ * ‖∇ u x‖ ^ 2) / 2 +
        (χ x * (d * G (u x) + -Δ u x * ⟪x, ∇ u x⟫_ℝ) + ⟪x, ∇ χ x⟫_ℝ * G (u x)) := by
    funext x
    ring
  have hZ {L R : E → ℝ} (h : ∫ x, L x ∂μ = -∫ x, R x ∂μ) (hL : Integrable L μ)
      (hR : Integrable R μ) : ∫ x, (L x + R x) ∂μ = 0 := by
    rw [integral_add hL hR, h, neg_add_cancel]
  rw [← sub_eq_zero, ← integral_sub ?_ ?_, hT, integral_add ?_ ?_, integral_sub ?_ ?_,
    integral_div, hZ hA ?_ ?_, hZ hB ?_ ?_, hZ hC ?_ ?_]
  · ring
  all_goals exact hint (by fun_prop) fun x hx ↦ by simp [hv x hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a function `χ` equal to `0` near the complement of `closedBall 0 (2R)`, with
`‖Dχ‖ ≤ C/R`, the dilation weight `‖x‖ ‖∇χ x‖` is at most `2C`. -/
private theorem norm_mul_norm_gradient_le [CompleteSpace E] {χ : E → ℝ} {R C : ℝ} (hR : 0 < R)
    (h0 : ∀ x, 2 * R < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / R) (x : E) : ‖x‖ * ‖∇ χ x‖ ≤ 2 * C := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hd 0)
    rwa [le_div_iff₀ hR, zero_mul] at this
  rcases lt_or_ge (2 * R) ‖x‖ with hx | hx
  · simp [gradient, (h0 x hx).fderiv_eq, hC]
  calc ‖x‖ * ‖∇ χ x‖ ≤ (2 * R) * (C / R) := by
        rw [norm_gradient_eq_norm_fderiv]
        exact mul_le_mul hx (hd x) (norm_nonneg _) (by positivity)
    _ = 2 * C := by field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound on the boundary terms of the localized Pohozaev identity: with `a = ∇u`,
`b = ∇χ` and `t = G(u)`, the error is at most `K (3/2 ‖a‖² + |t|)` once `‖x‖ ‖b‖ ≤ K`. -/
private theorem abs_inner_mul_sub_inner_mul_inner_le {x a b : E} {t K : ℝ}
    (hK : ‖x‖ * ‖b‖ ≤ K) :
    |⟪x, b⟫_ℝ * (‖a‖ ^ 2 / 2 - t) - ⟪x, a⟫_ℝ * ⟪a, b⟫_ℝ| ≤ K * (3 / 2 * ‖a‖ ^ 2 + |t|) := by
  have h1 := abs_real_inner_le_norm x b
  have h2 : |⟪x, a⟫_ℝ * ⟪a, b⟫_ℝ| ≤ ‖x‖ * ‖b‖ * ‖a‖ ^ 2 := by
    rw [abs_mul]
    calc |⟪x, a⟫_ℝ| * |⟪a, b⟫_ℝ| ≤ (‖x‖ * ‖a‖) * (‖a‖ * ‖b‖) :=
          mul_le_mul (abs_real_inner_le_norm x a) (abs_real_inner_le_norm a b) (abs_nonneg _)
            (by positivity)
      _ = ‖x‖ * ‖b‖ * ‖a‖ ^ 2 := by ring
  have h3 : |‖a‖ ^ 2 / 2 - t| ≤ ‖a‖ ^ 2 / 2 + |t| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
  have h4 : |⟪x, b⟫_ℝ * (‖a‖ ^ 2 / 2 - t)| ≤ ‖x‖ * ‖b‖ * (‖a‖ ^ 2 / 2 + |t|) := by
    rw [abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
  have hK0 : 0 ≤ 3 / 2 * ‖a‖ ^ 2 + |t| := by positivity
  calc _ ≤ _ := abs_sub _ _
    _ ≤ ‖x‖ * ‖b‖ * (3 / 2 * ‖a‖ ^ 2 + |t|) := by nlinarith [h2, h4]
    _ ≤ K * (3 / 2 * ‖a‖ ^ 2 + |t|) := mul_le_mul_of_nonneg_right hK hK0

/-- **The Pohozaev identity.** Let `G` be a primitive of `g : ℝ → ℝ`, and let `u` be a `C²`
solution of `-Δu = g(u)` on a space `E` of dimension `d`, with `‖∇u‖²` and `G(u)` integrable.
Then `(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)`. -/
theorem sub_two_mul_integral_norm_gradient_sq_eq (hu : ContDiff ℝ 2 u)
    (hG : ∀ s, HasDerivAt G (g s) s) (heq : ∀ x, -Δ u x = g (u x))
    (hgrad : Integrable (fun x ↦ ‖∇ u x‖ ^ 2) μ) (hGu : Integrable (fun x ↦ G (u x)) μ) :
    ((Module.finrank ℝ E : ℝ) - 2) * ∫ x, ‖∇ u x‖ ^ 2 ∂μ =
      2 * Module.finrank ℝ E * ∫ x, G (u x) ∂μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose χ hχ hχc h1 h0 hd _ hχ01 using fun n : ℕ ↦ hC (n + 1) (by positivity)
  have cu' := hu.continuous_gradient two_ne_zero
  have cG : Continuous G := continuous_iff_continuousAt.2 fun s ↦ (hG s).continuousAt
  have cu := hu.continuous
  have hF := (hgrad.const_mul (1 - d / 2)).add (hGu.const_mul d)
  have hev (x : E) : ∀ᶠ n : ℕ in atTop, χ n =ᶠ[𝓝 x] fun _ ↦ 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.2 ⟨N, fun n hn ↦ h1 n x ?_⟩
    have := (Nat.cast_le (α := ℝ)).2 hn
    linarith
  have hL : Tendsto (fun n ↦ ∫ x, χ n x * ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) ∂μ) atTop
      (𝓝 (∫ x, ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hF.norm
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have := (hχ n).continuous
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 n x).1]; exact (hχ01 n x).2)
    · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn ↦ ?_)
      simp [hn.eq_of_nhds]
  have hR : Tendsto (fun n ↦ ∫ x, (⟪x, ∇ (χ n) x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) -
      ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ (χ n) x⟫_ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_)
      (((hgrad.const_mul (3 / 2)).add hGu.abs).const_mul (2 * C))
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have := (hχ n).continuous_gradient (by simp)
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_inner_mul_sub_inner_mul_inner_le
        (norm_mul_norm_gradient_le (by positivity) (h0 n) (hd n) x)
    · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn ↦ ?_)
      have : ∇ (χ n) x = 0 := by simp [gradient, hn.fderiv_eq]
      simp [this]
  have hlim := tendsto_nhds_unique (hL.congr fun n ↦ integral_mul_pohozaev_eq hu hG heq
    ((hχ n).of_le (by simp)) (hχc n)) hR
  rw [integral_add (hgrad.const_mul _) (hGu.const_mul _), integral_const_mul,
    integral_const_mul] at hlim
  linarith

end TauCeti
