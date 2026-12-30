/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Integral
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.Pullback

/-!
# Uniform Sobolev bounds for the Witten integrals

Let `f` be a Morse function on a compact manifold with a Morse–Smale adapted pseudo-gradient. The
Witten integration map integrates `e^{t f} θ` over the unstable manifold `W^u(q)` of a critical
point `q`. As `f ≤ f q` on `W^u(q)`, the integral is at most `e^{t f(q)} ∫ |θ|` for `t ≥ 0`, and the
last integral is bounded in Sobolev norm
(`TauCeti.SquareChartPartition.exists_integral_norm_mpullback_apply_le`). So forms which are close
in Sobolev norm have close Witten integrals, uniformly in `t` after scaling by `e^{-t f(q)}`. No
metric is involved.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_abs_unstableIntegral_expSMulEquiv_le`: the
  integral of `e^{t f} θ` over `W^u(q)` is at most `C e^{t f(q)} ‖θ‖_{H^s}` for `dim M < 2 s`.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Module
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] {k : ℕ}
  {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) x}
  {hX : IsAdaptedPseudoGradient (⇑f) X}

/-- **The Witten integrals are bounded in Sobolev norm, uniformly in the parameter.** For
`dim M < 2 s`, the integral of `e^{t f} θ` over the unstable manifold of a critical point `q` is at
most `C e^{t f(q)} ‖θ‖_{H^s}`, for every `t ≥ 0`. -/
theorem IsMorseSmale.exists_abs_unstableIntegral_expSMulEquiv_le (h : hX.IsMorseSmale)
    (𝔬 : MorseOrientation (⇑f) X) (hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f)
    (q : {q : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f q = k}) {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      Real.exp (-(t * f q.val.val)) * |hX.unstableIntegral (𝔬.orientation q) q.property
        (expSMulEquiv k f t θ).val| ≤
        C * ‖P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)‖ := by
  have hφ := 𝔬.coord_mfderiv_chart q
  set u := hX.unstableParam (𝔬.chart q)
  let b := finBasisOfFinrankEq ℝ ({i // (𝔬.chart q).weight i < 0} → ℝ)
    ((𝔬.chart q).finrank_negativeWeight_fun.trans q.property)
  obtain ⟨C, hC, hCθ⟩ := P.exists_integral_norm_mpullback_apply_le hs u b (μ := b.addHaar)
    fun θ hθ ↦ h.integrable_mpullback_unstableParam hφ hf q.property hθ b
  refine ⟨C, hC, fun t ht θ ↦ le_trans ?_ (hCθ θ)⟩
  have hint (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :=
    h.integrable_mpullback_unstableParam hφ hf q.property (η.isSmoothForm.of_le (by simp)) b
  rw [abs_unstableIntegral _ b, ← Real.abs_exp, ← abs_mul, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono ((hint (expSMulEquiv k f t θ)).const_mul _).abs (hint θ).norm fun c ↦ ?_)
  have hval : mpullback 𝓘(ℝ, {i // (𝔬.chart q).weight i < 0} → ℝ) 𝓘(ℝ, CoordinateSpace n) u
      (expSMulEquiv k f t θ).val c b = Real.exp (t * f (u c)) *
        mpullback 𝓘(ℝ, {i // (𝔬.chart q).weight i < 0} → ℝ) 𝓘(ℝ, CoordinateSpace n) u
          θ.val c b := by
    rw [coe_expSMulEquiv, mpullback_fun_smul]
    exact smul_apply _ _ _
  dsimp only
  rw [hval, ← mul_assoc, ← Real.exp_add, abs_mul, Real.abs_exp, Real.norm_eq_abs]
  -- The weight is at most `1`, as `f ≤ f q` on the unstable manifold of `q`.
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have hle := hX.apply_le_of_mem_unstableSet (hX.unstableParam_mem_unstableSet hφ hf c)
  nlinarith

end TauCeti.IsAdaptedPseudoGradient
