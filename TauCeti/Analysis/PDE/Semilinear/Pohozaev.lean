/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The Pohozaev identity

Let `E` be a finite-dimensional real inner product space of dimension `d`, with an additive Haar
measure. Let `G` be a primitive of a function `g : ℝ → ℝ` along the values of `u : E → ℝ`, and let
`u` be a `C²` solution of the semilinear equation `-Δu = g(u)` with `∇u ∈ L²` and `G(u) ∈ L¹`. Then
`(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)` (`ContDiff.finrank_sub_two_mul_integral_norm_gradient_sq_eq`).

No sign, growth, normalization `G(0) = 0` or dimension restriction is needed, and `u` is not
assumed to decay: the integrability of `‖∇u‖²` and of `G(u)` is enough. For `d ≥ 3` and a
nonlinearity with `G ≤ 0`, for instance, the identity forces `∇u = 0`.

## Main statements

* `TauCeti.integral_mul_norm_gradient_sq_add_finrank_mul_eq`: the localized Pohozaev identity.
  For a compactly supported `C¹` function `χ`, assuming `u` is `C²` on `tsupport χ`, `G` is a
  primitive of `g` along `u` near `tsupport χ`, and `-Δu = g(u)` near `tsupport χ`,
  `∫ χ ((1 - d/2) ‖∇u‖² + d G(u)) = ∫ (⟪x, ∇χ⟫ (‖∇u‖²/2 - G(u)) - ⟪x, ∇u⟫ ⟪∇u, ∇χ⟫)`.
* `ContDiff.finrank_sub_two_mul_integral_norm_gradient_sq_eq`: the Pohozaev identity
  `(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)`.

## How it works

Multiply the equation by `χ ⟪x, ∇u⟫` and integrate by parts. Green's first identity, the
pointwise Rellich identity `DifferentiableAt.inner_gradient_inner_gradient_eq` (symmetry of the
Hessian), and the divergence identity `∫ χ (d f + ⟪x, ∇f⟫) = -∫ ⟪x, ∇χ⟫ f` for `f = ‖∇u‖²/2` and
`f = G(u)` give the localized identity. Its right side involves only `⟪x, ∇χ⟫` and `∇χ`. For the
dilated cutoffs `χ_R` of `TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le`,
`‖x‖ ‖∇χ_R‖` is bounded uniformly in `R` (`TauCeti.norm_mul_norm_gradient_le`) and vanishes on
`ball 0 R`, so dominated convergence sends the right side to `0` and the left side to
`∫ ((1 - d/2) ‖∇u‖² + d G(u))` as `R → ∞` (`TauCeti.tendsto_integral_smul_of_eq_one_ball`).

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

/-- Along a solution of `-Δu = g(u)` that is `C²` at `x`, a primitive `G` of `g` along the
values of `u` near `x` gives a `C¹` germ `G ∘ u` at `x` with gradient `-Δu x • ∇u x`. No
continuity of `g` is needed: `g ∘ u = -Δu` is continuous near `x`. -/
private theorem contDiffAt_comp_and_gradient_eq {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (g (u y)) (u y))
    (heq : ∀ᶠ y in 𝓝 x, -Δ u y = g (u y)) :
    ContDiffAt ℝ 1 (fun y ↦ G (u y)) x ∧ ∇ (fun y ↦ G (u y)) x = -Δ u x • ∇ u x := by
  have hgrad : ∀ᶠ y in 𝓝 x, HasGradientAt (fun z ↦ G (u z)) (-Δ u y • ∇ u y) y := by
    filter_upwards [hu.eventually (by simp), hG, heq] with y hy hGy heqy
    have h := hGy.comp_hasGradientAt (hy.differentiableAt two_ne_zero).hasGradientAt
    rwa [← heqy] at h
  have hcont : ∀ᶠ y in 𝓝 x,
      ContinuousAt (fun z ↦ InnerProductSpace.toDual ℝ E (-Δ u z • ∇ u z)) y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact (InnerProductSpace.toDual ℝ E).continuous.continuousAt.comp
      (hy.continuousAt_laplacian.neg.smul
        ((hy.gradient_right (m := 0) (by norm_num)).continuousAt))
  refine ⟨contDiffAt_one_iff.2 ⟨fun y ↦ InnerProductSpace.toDual ℝ E (-Δ u y • ∇ u y),
    {y | ContinuousAt (fun z ↦ InnerProductSpace.toDual ℝ E (-Δ u z • ∇ u z)) y ∧
      HasGradientAt (fun z ↦ G (u z)) (-Δ u y • ∇ u y) y},
    hcont.and hgrad, fun _ hy ↦ hy.1.continuousWithinAt, fun _ hy ↦ hy.2.hasFDerivAt⟩,
    hgrad.self_of_nhds.gradient⟩

omit [FiniteDimensional ℝ E] in
/-- Pointwise Leibniz expansion of `⟪∇u, ∇(χ ⟪·, ∇u⟫)⟫` for a `C¹` cutoff `χ` and `u` of class
`C²` on `tsupport χ`. -/
private theorem inner_gradient_mul_inner_gradient_eq [CompleteSpace E] {χ : E → ℝ}
    (hu : ∀ x ∈ tsupport χ, ContDiffAt ℝ 2 u x) (hχ : ContDiff ℝ 1 χ) (x : E) :
    ⟪∇ u x, ∇ (fun y ↦ χ y * ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ =
      χ x * (‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2) +
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ := by
  by_cases hx : x ∈ tsupport χ
  · have hP : ContDiffAt ℝ 1 (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x :=
      contDiffAt_id.inner ℝ ((hu x hx).gradient_right (by norm_num))
    rw [gradient_fun_mul (hχ.differentiable one_ne_zero x) (hP.differentiableAt one_ne_zero),
      inner_add_right, inner_smul_right, inner_smul_right,
      ((hu x hx).eventually_differentiableAt_gradient le_rfl).self_of_nhds
        |>.inner_gradient_inner_gradient_eq]
    simp
  · have h0 : (fun y ↦ χ y * ⟪y, ∇ u y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy ↦ by simp [hy]
    have ⟨hχ0, hχ'0⟩ := eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
    rw [h0.gradient_eq, hχ0, hχ'0]
    simp

omit [FiniteDimensional ℝ E] in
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

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integrability of the eight compactly supported terms entering the localized Pohozaev
identity. -/
private theorem integrable_pohozaev_terms {χ : E → ℝ} (hu : ∀ x ∈ tsupport χ, ContDiffAt ℝ 2 u x)
    (hGu : ∀ x ∈ tsupport χ, ContDiffAt ℝ 1 (fun y ↦ G (u y)) x)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    let d : ℝ := Module.finrank ℝ E
    Integrable (fun x ↦ χ x * (‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2) +
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) μ ∧
      Integrable (fun x ↦ χ x * ⟪x, ∇ u x⟫_ℝ * Δ u x) μ ∧
      Integrable (fun x ↦ χ x * (d * ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ)) μ ∧
      Integrable (fun x ↦ ⟪x, ∇ χ x⟫_ℝ * ‖∇ u x‖ ^ 2) μ ∧
      Integrable (fun x ↦ χ x * (d * G (u x) + -Δ u x * ⟪x, ∇ u x⟫_ℝ)) μ ∧
      Integrable (fun x ↦ ⟪x, ∇ χ x⟫_ℝ * G (u x)) μ ∧
      Integrable (fun x ↦ χ x * ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x))) μ ∧
      Integrable (fun x ↦ ⟪x, ∇ χ x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) -
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hw (x) (hx : x ∈ tsupport χ) : ContDiffAt ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2) x :=
    ((hu x hx).gradient_right (m := 1) (by norm_num)).norm_sq ℝ
  have cχ := hχ.continuous.continuousOn (s := tsupport χ)
  have cχ' := (hχ.continuous_gradient one_ne_zero).continuousOn (s := tsupport χ)
  have cu' : ContinuousOn (∇ u) (tsupport χ) := fun x hx ↦
    ((hu x hx).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have cΔ : ContinuousOn (Δ u) (tsupport χ) := fun x hx ↦
    (hu x hx).continuousAt_laplacian.continuousWithinAt
  have cw' : ContinuousOn (∇ fun y ↦ ‖∇ u y‖ ^ 2) (tsupport χ) := fun x hx ↦
    ((hw x hx).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have cGu : ContinuousOn (fun y ↦ G (u y)) (tsupport χ) := fun x hx ↦
    (hGu x hx).continuousAt.continuousWithinAt
  have cxu : ContinuousOn (fun x ↦ ⟪x, ∇ u x⟫_ℝ) (tsupport χ) := continuousOn_id.inner (𝕜 := ℝ) cu'
  have cxχ : ContinuousOn (fun x ↦ ⟪x, ∇ χ x⟫_ℝ) (tsupport χ) := continuousOn_id.inner (𝕜 := ℝ) cχ'
  have cxw : ContinuousOn (fun x ↦ ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ) (tsupport χ) :=
    continuousOn_id.inner (𝕜 := ℝ) cw'
  have cnsq : ContinuousOn (fun x ↦ ‖∇ u x‖ ^ 2) (tsupport χ) := cu'.norm.pow 2
  have hv (x : E) (hx : x ∉ tsupport χ) : χ x = 0 ∧ ∇ χ x = 0 :=
    eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
  have hint {f : E → ℝ} (hf : ContinuousOn f (tsupport χ)) :
      (∀ x, x ∉ tsupport χ → f x = 0) → Integrable f μ := fun h0 ↦
    (hf.integrableOn_compact hχc.isCompact).integrable_of_forall_notMem_eq_zero h0
  refine ⟨hint ((cχ.mul (cnsq.add (cxw.div_const 2))).add (cxu.mul (cu'.inner (𝕜 := ℝ) cχ')))
      fun x hx ↦ by simp [hv x hx],
    hint ((cχ.mul cxu).mul cΔ) fun x hx ↦ by simp [hv x hx],
    hint (cχ.mul ((cnsq.const_mul d).add cxw)) fun x hx ↦ by simp [hv x hx],
    hint (cxχ.mul cnsq) fun x hx ↦ by simp [hv x hx],
    hint (cχ.mul ((cGu.const_mul d).add (cΔ.neg.mul cxu))) fun x hx ↦ by simp [hv x hx],
    hint (cxχ.mul cGu) fun x hx ↦ by simp [hv x hx],
    hint (cχ.mul ((cnsq.const_mul (1 - d / 2)).add (cGu.const_mul d)))
      fun x hx ↦ by simp [hv x hx],
    hint ((cxχ.mul ((cnsq.div_const 2).sub cGu)).sub (cxu.mul (cu'.inner (𝕜 := ℝ) cχ')))
      fun x hx ↦ by simp [hv x hx]⟩

/-- **The localized Pohozaev identity.** Let `χ` be a compactly supported `C¹` function, let `u`
be `C²` at every point of `tsupport χ`, let `G` be a primitive of `g` along the values of `u` on a
neighborhood of `tsupport χ`, and let `-Δu = g(u)` on a neighborhood of `tsupport χ`. Then
`∫ χ ((1 - d/2) ‖∇u‖² + d G(u)) = ∫ (⟪x, ∇χ⟫ (‖∇u‖²/2 - G(u)) - ⟪x, ∇u⟫ ⟪∇u, ∇χ⟫)`, where `d` is
the dimension of `E`. Nothing is assumed about `u` away from `tsupport χ`. -/
theorem integral_mul_norm_gradient_sq_add_finrank_mul_eq {χ : E → ℝ}
    (hu : ∀ x ∈ tsupport χ, ContDiffAt ℝ 2 u x)
    (hG : ∀ᶠ x in 𝓝ˢ (tsupport χ), HasDerivAt G (g (u x)) (u x))
    (heq : ∀ᶠ x in 𝓝ˢ (tsupport χ), -Δ u x = g (u x))
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x * ((1 - Module.finrank ℝ E / 2) * ‖∇ u x‖ ^ 2 + Module.finrank ℝ E * G (u x)) ∂μ =
      ∫ x, (⟪x, ∇ χ x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) -
        ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) ∂μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hGu (x) (hx : x ∈ tsupport χ) := contDiffAt_comp_and_gradient_eq (hu x hx)
    (eventually_nhdsSet_iff_forall.1 hG x hx) (eventually_nhdsSet_iff_forall.1 heq x hx)
  have hw (x) (hx : x ∈ tsupport χ) : ContDiffAt ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2) x :=
    ((hu x hx).gradient_right (m := 1) (by norm_num)).norm_sq ℝ
  have hχP : ContDiff ℝ 1 (fun y ↦ χ y * ⟪y, ∇ u y⟫_ℝ) := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul (contDiffAt_id.inner ℝ ((hu x hx).gradient_right (by norm_num)))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy ↦ by
          change χ y * ⟪y, ∇ u y⟫_ℝ = 0; simp [hy])
  have hA := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) (u := u)
    (fun x hx ↦ hu x (tsupport_mul_subset_left hx)) hχP hχc.mul_right
  have hB := integral_mul_finrank_add_inner_gradient (μ := μ) hw hχ hχc
  have hC := integral_mul_finrank_add_inner_gradient (μ := μ) (fun x hx ↦ (hGu x hx).1) hχ hχc
  have hC' (x) : χ x * ((Module.finrank ℝ E : ℝ) * G (u x) + ⟪x, ∇ (fun y ↦ G (u y)) x⟫_ℝ) =
      χ x * (d * G (u x) + -Δ u x * ⟪x, ∇ u x⟫_ℝ) := by
    by_cases hx : x ∈ tsupport χ
    · rw [(hGu x hx).2, inner_smul_right]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simp_rw [inner_gradient_mul_inner_gradient_eq hu hχ] at hA; simp_rw [hC'] at hC
  obtain ⟨hA1, hA2, hB1, hB2, hC1, hC2, hL, hR⟩ :=
    integrable_pohozaev_terms (μ := μ) hu (fun x hx ↦ (hGu x hx).1) hχ hχc
  let A (x) := (χ x * (‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2) +
      ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ) + χ x * ⟪x, ∇ u x⟫_ℝ * Δ u x
  let B (x) := χ x * (d * ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ) +
      ⟪x, ∇ χ x⟫_ℝ * ‖∇ u x‖ ^ 2
  let C (x) := χ x * (d * G (u x) + -Δ u x * ⟪x, ∇ u x⟫_ℝ) + ⟪x, ∇ χ x⟫_ℝ * G (u x)
  have hAi : Integrable A μ := hA1.add hA2
  have hBi : Integrable B μ := hB1.add hB2
  have hCi : Integrable C μ := hC1.add hC2
  have hABi : Integrable (fun x ↦ A x - B x / 2) μ := hAi.sub (hBi.div_const 2)
  have hA0 : ∫ x, A x ∂μ = 0 := (integral_add hA1 hA2).trans (by rw [hA, neg_add_cancel])
  have hB0 : ∫ x, B x ∂μ = 0 := (integral_add hB1 hB2).trans (by rw [hB, neg_add_cancel])
  have hC0 : ∫ x, C x ∂μ = 0 := (integral_add hC1 hC2).trans (by rw [hC, neg_add_cancel])
  have hT : (fun x ↦ χ x * ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) -
      (⟪x, ∇ χ x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) - ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ χ x⟫_ℝ)) =
      fun x ↦ A x - B x / 2 + C x := by funext x; dsimp [A, B, C]; ring
  have hsub : ∫ x, (A x - B x / 2 + C x) ∂μ = 0 := by
    rw [integral_add hABi hCi, integral_sub hAi (hBi.div_const 2), integral_div, hA0, hB0, hC0]
    ring
  rw [← sub_eq_zero, ← integral_sub hL hR, hT, hsub]

/-- **The Pohozaev identity.** Let `u` be a `C²` solution of `-Δu = g(u)` on a space `E` of
dimension `d`, let `G` be a primitive of `g` along the values of `u`, and suppose `‖∇u‖²` and
`G(u)` are integrable. Then `(d - 2) ∫ ‖∇u‖² = 2d ∫ G(u)`. -/
theorem _root_.ContDiff.finrank_sub_two_mul_integral_norm_gradient_sq_eq (hu : ContDiff ℝ 2 u)
    (hG : ∀ x, HasDerivAt G (g (u x)) (u x)) (heq : ∀ x, -Δ u x = g (u x))
    (hgrad : Integrable (fun x ↦ ‖∇ u x‖ ^ 2) μ) (hGu : Integrable (fun x ↦ G (u x)) μ) :
    ((Module.finrank ℝ E : ℝ) - 2) * ∫ x, ‖∇ u x‖ ^ 2 ∂μ =
      2 * Module.finrank ℝ E * ∫ x, G (u x) ∂μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose χ hχ hχc h1 h0 hd _ hχ01 using fun n : ℕ ↦ hC (n + 1) (by positivity)
  have cu' := hu.continuous_gradient two_ne_zero
  have cGu : Continuous (fun x ↦ G (u x)) :=
    continuous_iff_continuousAt.2 fun x ↦ (hG x).continuousAt.comp hu.continuous.continuousAt
  have hF := (hgrad.const_mul (1 - d / 2)).add (hGu.const_mul d)
  have hev (x : E) : ∀ᶠ n : ℕ in atTop, χ n =ᶠ[𝓝 x] fun _ ↦ 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.2 ⟨N, fun n hn ↦ h1 n x ?_⟩
    have := (Nat.cast_le (α := ℝ)).2 hn
    linarith
  have hL : Tendsto (fun n ↦ ∫ x, χ n x * ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) ∂μ) atTop
      (𝓝 (∫ x, ((1 - d / 2) * ‖∇ u x‖ ^ 2 + d * G (u x)) ∂μ)) := by
    simpa only [smul_eq_mul, Pi.add_apply] using tendsto_integral_smul_of_eq_one_ball
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      (fun n ↦ (hχ n).continuous.aestronglyMeasurable)
      (fun n x hx ↦ (h1 n x hx).self_of_nhds) hχ01 hF
  have hR : Tendsto (fun n ↦ ∫ x, (⟪x, ∇ (χ n) x⟫_ℝ * (‖∇ u x‖ ^ 2 / 2 - G (u x)) -
      ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ (χ n) x⟫_ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_)
      (((hgrad.const_mul (3 / 2)).add hGu.abs).const_mul (2 * C))
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have cχ' := (hχ n).continuous_gradient (by simp)
      exact (((continuous_id.inner cχ').mul (((cu'.norm.pow 2).div_const 2).sub cGu)).sub
        ((continuous_id.inner cu').mul (cu'.inner cχ'))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_inner_mul_sub_inner_mul_inner_le
        (norm_mul_norm_gradient_le (by positivity) (h0 n x) (hd n x))
    · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn ↦ ?_)
      simp [hn.gradient_eq]
  have hlim := tendsto_nhds_unique (hL.congr fun n ↦
    integral_mul_norm_gradient_sq_add_finrank_mul_eq (fun _ _ ↦ hu.contDiffAt) (.of_forall hG)
      (.of_forall heq) ((hχ n).of_le (by simp)) (hχc n)) hR
  rw [integral_add (hgrad.const_mul _) (hGu.const_mul _), integral_const_mul,
    integral_const_mul] at hlim
  linarith

end TauCeti
