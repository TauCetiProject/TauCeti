/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.GaffneyCutoff
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Hypoelliptic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Square-integrable solutions of `Δ u = λ u` with `λ > 0` on a complete manifold

On a complete Riemannian manifold without boundary, `Δ u = λ u` with `λ > 0` and `Δ = div grad` has
no nonzero square-integrable solution. For a `C²` solution `a` one integrates the equation against
`χ² a`, for a Gaffney cutoff `χ` with `|∇χ| ≤ ε`: pointwise `-⟨∇(χ² a), ∇a⟩ ≤ |∇χ|² a²`, so Green's
identity gives `λ ∫ χ² a² ≤ ε² ∫ a²`, and `ε` is arbitrary. By hypoellipticity the same holds for
square-integrable functions that solve the equation weakly.

## Main results

* `TauCeti.Manifold.neg_inner_mgradient_sq_mul_le`: the pointwise estimate.
* `TauCeti.Manifold.eq_zero_of_memLp_of_laplaceBeltrami_eq_const_mul`: the statement for `C²`
  functions.
* `TauCeti.Manifold.ae_eq_zero_of_integral_neg_laplaceBeltrami_add_mul_smul_eq_zero`: the statement
  for weak solutions.

## References

* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231.
* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 11.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The pointwise estimate behind the cutoff argument**: `-⟨∇(χ² a), ∇a⟩ ≤ |∇χ|² a²`. It is the
inequality `0 ≤ |χ ∇a + a ∇χ|²`. -/
theorem neg_inner_mgradient_sq_mul_le {χ a : M → ℝ} {x : M} (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) :
    -⟪mgradient I ((fun y ↦ χ y ^ 2) * a) x, mgradient I a x⟫_ℝ ≤
      ‖mgradient I χ x‖ ^ 2 * a x ^ 2 := by
  by_cases ha : MDifferentiableAt I 𝓘(ℝ) a x
  · have hsq := real_inner_self_nonneg (x := χ x • mgradient I a x + a x • mgradient I χ x)
    have hgrad : mgradient I ((fun y ↦ χ y ^ 2) * a) x = χ x ^ 2 • mgradient I a x +
        a x • (2 * χ x) • mgradient I χ x := by
      rw [← hχ.mgradient_sq_apply]
      exact mgradient_mul_apply (hχ.pow 2) ha
    rw [hgrad]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (mgradient I a x) (mgradient I χ x), real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsq ⊢
    linarith
  · rw [mgradient_eq_zero_iff.2 (mvfderiv_zero_of_not_mdifferentiableAt ha), inner_zero_right,
      neg_zero]
    positivity

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The estimate `λ ∫_K a² ≤ ε² ∫ a²` for a compact set `K` and a square-integrable solution `a` of
`Δ a = λ a`, obtained by testing the equation with `χ² a` for a cutoff `χ` with `|∇χ| ≤ ε`. -/
private theorem mul_setIntegral_sq_le_of_laplaceBeltrami_eq_mul {lam : ℝ} (hlam : 0 ≤ lam)
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) 2 a) (haL : MemLp a 2 (riemannianVolume I M))
    (h : ∀ x, laplaceBeltrami I a x = lam * a x) {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    lam * ∫ x in K, a x ^ 2 ∂riemannianVolume I M ≤
      ε ^ 2 * ∫ x, a x ^ 2 ∂riemannianVolume I M := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨χ, hχ, hχc, -, hχK, hχd⟩ := exists_contMDiff_hasCompactSupport_norm_mgradient_le I hK hε
  have hχ2 : HasCompactSupport fun x ↦ χ x ^ 2 :=
    hχc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  let f : M → ℝ := (fun x ↦ χ x ^ 2) * a
  have hf : ContMDiff I 𝓘(ℝ) 2 f := ((hχ.of_le (by simp)).pow 2).mul ha
  have hfc : HasCompactSupport f := hχ2.mul_right
  have hgreen := integral_mul_laplaceBeltrami (hf.of_le (by norm_num)) hfc ha
  have hfa : Integrable (fun x ↦ lam * (χ x ^ 2 * a x ^ 2)) (riemannianVolume I M) := by
    have hc := hχ.continuous
    have hc' := ha.continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hχ2.mul_right.mul_left
  calc lam * ∫ x in K, a x ^ 2 ∂riemannianVolume I M
      = ∫ x in K, lam * (χ x ^ 2 * a x ^ 2) ∂riemannianVolume I M := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
        simp [Filter.Eventually.self_of_nhdsSet hχK x hx]
    _ ≤ ∫ x, lam * (χ x ^ 2 * a x ^ 2) ∂riemannianVolume I M :=
        setIntegral_le_integral hfa (.of_forall fun x ↦ by positivity)
    _ = ∫ x, -⟪mgradient I f x, mgradient I a x⟫_ℝ ∂riemannianVolume I M := by
        rw [integral_neg, ← hgreen]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [f, h]; ring)
    _ ≤ ∫ x, ε ^ 2 * a x ^ 2 ∂riemannianVolume I M := by
        refine integral_mono ?_ (haL.integrable_sq.const_mul _) fun x ↦ ?_
        · exact (continuous_inner_mgradient (hf.of_le (by norm_num))
            (ha.of_le (by norm_num))).neg.integrable_of_hasCompactSupport
            (hfc.inner_mgradient _).neg
        · refine (neg_inner_mgradient_sq_mul_le (hχ.mdifferentiable (by simp) x)).trans ?_
          gcongr
          exact hχd x
    _ = ε ^ 2 * ∫ x, a x ^ 2 ∂riemannianVolume I M := integral_const_mul _ _

/-- **No square-integrable solutions of `Δ a = λ a` for `λ > 0`.** On a complete Riemannian manifold
without boundary, a square-integrable `C²` function `a` with `Δ a = λ a`, where `Δ = div grad` and
`λ > 0`, vanishes. -/
theorem eq_zero_of_memLp_of_laplaceBeltrami_eq_const_mul {lam : ℝ} (hlam : 0 < lam) {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) 2 a) (haL : MemLp a 2 (riemannianVolume I M))
    (h : ∀ x, laplaceBeltrami I a x = lam * a x) : a = 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  funext x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have : 0 ≤ ∫ x, a x ^ 2 ∂riemannianVolume I M := integral_nonneg fun x ↦ sq_nonneg _
  have hle : lam * ∫ x in K, a x ^ 2 ∂riemannianVolume I M ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hq : 0 < δ / (∫ x, a x ^ 2 ∂riemannianVolume I M + 1) := by positivity
    refine (mul_setIntegral_sq_le_of_laplaceBeltrami_eq_mul hlam.le ha haL h hK
      (Real.sqrt_pos.2 hq)).trans ?_
    rw [Real.sq_sqrt hq.le, zero_add, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hzero : ∫ x in K, a x ^ 2 ∂riemannianVolume I M = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hlam)
      (integral_nonneg fun x ↦ sq_nonneg _)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg _)
    haL.integrable_sq.integrableOn] at hzero
  have hae : (fun x ↦ a x ^ 2) =ᵐ[(riemannianVolume I M).restrict (interior K)] 0 :=
    ae_restrict_of_ae_restrict_of_subset interior_subset hzero
  simpa using Measure.eqOn_open_of_ae_eq hae isOpen_interior (ha.continuous.pow 2).continuousOn
    continuousOn_const (mem_interior_iff_mem_nhds.2 hxK)

/-- A smooth square-integrable real function `a` with `∫ (-Δ Φ + λ Φ) a dV = 0` for every smooth
compactly supported `Φ`, where `λ > 0`, vanishes on a complete Riemannian manifold. -/
private theorem eq_zero_of_integral_neg_laplaceBeltrami_add_mul {lam : ℝ} (hlam : 0 < lam)
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (haL : MemLp a 2 (riemannianVolume I M))
    (h : ∀ Φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Φ → HasCompactSupport Φ →
      ∫ x, (-laplaceBeltrami I Φ x + lam * Φ x) * a x ∂riemannianVolume I M = 0) : a = 0 := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have ha2 : ContMDiff I 𝓘(ℝ) 2 a := ha.of_le (by simp)
  have hΔ := continuous_laplaceBeltrami ha2
  have hcont : Continuous fun x ↦ -laplaceBeltrami I a x + lam * a x :=
    hΔ.neg.add (continuous_const.mul ha.continuous)
  refine eq_zero_of_memLp_of_laplaceBeltrami_eq_const_mul hlam ha2 haL fun x ↦ ?_
  have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    (hcont.locallyIntegrable (μ := riemannianVolume I M)) fun Φ hΦ hΦc ↦ ?_
  · have hx := congrFun ((hcont.ae_eq_iff_eq _ continuous_const).1 hae) x
    linarith
  · have hΦ2 : ContMDiff I 𝓘(ℝ) 2 Φ := hΦ.of_le (by simp)
    have hΔΦ := continuous_laplaceBeltrami hΦ2
    have hi₁ : Integrable (fun x ↦ Φ x * laplaceBeltrami I a x) (riemannianVolume I M) :=
      (hΦ.continuous.mul hΔ).integrable_of_hasCompactSupport hΦc.mul_right
    have hi₂ : Integrable (fun x ↦ laplaceBeltrami I Φ x * a x) (riemannianVolume I M) :=
      (hΔΦ.mul ha.continuous).integrable_of_hasCompactSupport (hΦc.laplaceBeltrami I).mul_right
    have hi₃ : Integrable (fun x ↦ lam * (Φ x * a x)) (riemannianVolume I M) :=
      ((hΦ.continuous.mul ha.continuous).integrable_of_hasCompactSupport
        hΦc.mul_right).const_mul lam
    have hgreen := integral_mul_laplaceBeltrami_right_eq_left hΦ2 hΦc ha2
    rw [← h Φ hΦ hΦc]
    calc ∫ x, Φ x • (-laplaceBeltrami I a x + lam * a x) ∂riemannianVolume I M
        = ∫ x, lam * (Φ x * a x) - Φ x * laplaceBeltrami I a x ∂riemannianVolume I M :=
          integral_congr_ae (.of_forall fun x ↦ by simp only [smul_eq_mul]; ring)
      _ = ∫ x, lam * (Φ x * a x) - laplaceBeltrami I Φ x * a x ∂riemannianVolume I M := by
          rw [integral_sub hi₃ hi₁, integral_sub hi₃ hi₂, hgreen]
      _ = ∫ x, (-laplaceBeltrami I Φ x + lam * Φ x) * a x ∂riemannianVolume I M :=
          integral_congr_ae (.of_forall fun x ↦ by ring)

/-- **No weak square-integrable solutions of `Δ u = λ u` for `λ > 0`.** On a complete Riemannian
manifold without boundary, a square-integrable complex function `u` with
`∫ (-Δ Φ + λ Φ) u dV = 0` for every smooth compactly supported real function `Φ`, where
`Δ = div grad` and `λ > 0`, vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_neg_laplaceBeltrami_add_mul_smul_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {u : M → ℂ} (hu : MemLp u 2 (riemannianVolume I M))
    (h : ∀ Φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Φ → HasCompactSupport Φ →
      ∫ x, (-laplaceBeltrami I Φ x + lam * Φ x) • u x ∂riemannianVolume I M = 0) :
    u =ᵐ[riemannianVolume I M] 0 := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨g, hg, hug⟩ := (hu.locallyIntegrable (by norm_num))
    |>.exists_contMDiff_ae_eq_of_neg_laplaceBeltrami (V := fun _ ↦ lam) contMDiff_const
      (f := 0) contMDiff_const fun Φ hΦ hΦc ↦ by simpa using h Φ hΦ hΦc
  have hgL : MemLp g 2 (riemannianVolume I M) := hu.ae_eq hug
  have hgint (Φ : M → ℝ) (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦc : HasCompactSupport Φ) :
      Integrable (fun x ↦ (-laplaceBeltrami I Φ x + lam * Φ x) • g x) (riemannianVolume I M) :=
    Continuous.integrable_of_hasCompactSupport
      (((continuous_laplaceBeltrami (hΦ.of_le (by simp))).neg.add
        (continuous_const.mul hΦ.continuous)).smul hg.continuous)
      ((hΦc.laplaceBeltrami I).neg.add hΦc.mul_left).smul_right
  have hgzero (Φ : M → ℝ) (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦc : HasCompactSupport Φ) :
      ∫ x, (-laplaceBeltrami I Φ x + lam * Φ x) • g x ∂riemannianVolume I M = 0 := by
    rw [← h Φ hΦ hΦc]
    exact integral_congr_ae (hug.mono fun x hx ↦ by simp only [hx])
  -- The equation is real, so it holds for the real and the imaginary part.
  have hpart (L : ℂ →L[ℝ] ℝ) : (fun x ↦ L (g x)) = 0 := by
    refine eq_zero_of_integral_neg_laplaceBeltrami_add_mul hlam (L.contDiff.comp_contMDiff hg)
      (L.comp_memLp' hgL) fun Φ hΦ hΦc ↦ ?_
    simpa only [map_smul, smul_eq_mul, hgzero Φ hΦ hΦc, map_zero] using
      L.integral_comp_comm (hgint Φ hΦ hΦc)
  refine hug.trans (.of_forall fun x ↦ Complex.ext ?_ ?_)
  · exact congrFun (hpart Complex.reCLM) x
  · exact congrFun (hpart Complex.imCLM) x

end TauCeti.Manifold
