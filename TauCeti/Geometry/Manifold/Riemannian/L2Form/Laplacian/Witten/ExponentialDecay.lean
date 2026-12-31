/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Analysis.Normed.Module.Seminorm.QuadraticPencil

/-!
# Exponentially small iterated Witten Laplacians

Let `f` and `g` be smooth functions on a compact oriented Riemannian manifold and `Δ_t` the Witten
Laplacian of `f`. Conjugating `Δ_t` by `e^{-t g}` gives the Laplacian of the twisted differentials
`d_{f-g,t}` and `d^*_{f+g,t}` (`ContMDiffMap.wittenLaplacian_expSMulEquiv_neg`), which is a
quadratic pencil `P₀ + t P₁ + t² P₂` of operators independent of `t`
(`ContMDiffMap.exists_wittenLaplacian_pow_expSMulEquiv_neg_eq`). So the `L²` norms of its iterates
on a fixed form grow at most polynomially in `t`. Hence, if `Δ_t (e^{-t g} β)` vanishes at every
point where `g < c`, then for every `i ≥ 1` the `L²` norm of `Δ_tⁱ (e^{-t g} β)` is
`O((1 + t²)ⁱ e^{-c t})` for `t ≥ 0`
(`TauCeti.exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le`). When `c > 0` this is
exponentially small as `t → ∞`.

This is how the cut-off Gaussian ground state at a critical point of a Morse function is seen to be
a quasimode of `Δ_t` with an exponentially small error, together with its iterated Witten
Laplacians. In an isometric Morse chart, in which `f` is the quadratic model with weights `aᵢ`,
the function `g` is `∑ᵢ |aᵢ| yᵢ² / 2` near the critical point, which is half the squared distance to
it when every `aᵢ` is `±1`, and `β` is a constant form there.

## Main results

* `TauCeti.exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le`: the exponential bound.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompactSpace M]
  {m k l : ℕ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

open compactlySupportedForms

/-- If `e^{-t g} η` vanishes at every point where `g < c`, then its `L²` norm is at most `e^{-c t}`
times that of `η`, for `t ≥ 0`. -/
private theorem norm_toL2Form_expSMulEquiv_neg_le (g : C^∞⟮I, M; ℝ⟯) {c t : ℝ} (ht : 0 ≤ t)
    {η : SmoothForm I M ℝ k} (h : ∀ x, g x < c → (expSMulEquiv k g (-t) η).val x = 0) :
    ‖toL2Form I M k (ofCompactSpace I M k (expSMulEquiv k g (-t) η))‖ ≤
      Real.exp (-c * t) * ‖toL2Form I M k (ofCompactSpace I M k η)‖ := by
  rw [norm_toL2Form, norm_toL2Form, ← ENNReal.toReal_ofReal (Real.exp_pos (-c * t)).le,
    ← ENNReal.toReal_mul]
  have hmeas := (ContMDiffSection.memLp_norm_of_mem_compactlySupported (p := 2)
    (μ := riemannianVolume I M) (toContinuousSection I M k
      (ofCompactSpace I M k (expSMulEquiv k g (-t) η))).property).aestronglyMeasurable
  simp only [toContinuousSection_apply] at hmeas
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (eLpNorm_toWithFiberMetric_ne_top _)) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
      (.of_forall fun x ↦ ?_) 2)
  rw [norm_norm, norm_norm, coe_ofCompactSpace, coe_ofCompactSpace]
  rcases lt_or_ge (g x) c with hx | hx
  · rw [h x hx, map_zero, norm_zero]
    positivity
  · rw [coe_expSMulEquiv]
    dsimp only
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

/-- **Exponential bounds for iterated Witten Laplacians.** On a compact oriented Riemannian
manifold, let `Δ_t` be the Witten Laplacian of `f`, `g` a smooth function and `β` a smooth
`k`-form. If, for all `t ≥ 0`, the form `Δ_t (e^{-t g} β)` vanishes at every point where `g < c`,
then for every `i` the `L²` norm of `Δ_tⁱ⁺¹ (e^{-t g} β)` is at most a constant times
`(1 + t²)ⁱ⁺¹ e^{-c t}` for `t ≥ 0`. For `c > 0` this decays exponentially. -/
theorem exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le
    (o : Manifold.Orientation I M (Fin m)) (f g : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) {c : ℝ}
    {β : SmoothForm I M ℝ k}
    (h : ∀ t, 0 ≤ t → ∀ x, g x < c →
      (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val x = 0) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖toL2Form I M k (ofCompactSpace I M k
        ((wittenLaplacian o f t hkl ^ (i + 1)) (expSMulEquiv k g (-t) β)))‖ ≤
      C * (1 + t ^ 2) ^ (i + 1) * Real.exp (-c * t) := by
  obtain ⟨P₀, P₁, P₂, hP⟩ := f.exists_wittenLaplacian_pow_expSMulEquiv_neg_eq g o hkl
  obtain ⟨C, hC, hCt⟩ := ((normSeminorm ℝ _).comp (toL2Form I M k ∘ₗ
    (ofCompactSpace I M k).toLinearMap)).exists_forall_apply_pow_add_smul_add_smul_le P₀ P₁ P₂
      (i + 1) β
  simp only [Real.norm_eq_abs, sq_abs] at hCt
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  -- Every iterate vanishes where `g < c`, an open set, as `Δ_t` is local.
  have hopen : IsOpen {x | g x < c} := isOpen_lt g.contMDiff.continuous continuous_const
  have hsupp : ∀ j : ℕ, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      ((wittenLaplacian o f t hkl ^ (j + 1)) (expSMulEquiv k g (-t) β)).val ⊆
        {x | g x < c}ᶜ := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_one]
      exact closure_minimal (fun x hx hxc ↦ hx (h t ht x hxc)) hopen.isClosed_compl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (tsupport_wittenLaplacian_subset o f t hkl _).trans ih
  have hle := norm_toL2Form_expSMulEquiv_neg_le g ht (c := c)
    (η := ((P₀ + t • P₁ + t ^ 2 • P₂) ^ (i + 1)) β) fun x hx ↦ by
      rw [← hP]
      exact image_eq_zero_of_notMem_tsupport fun hx' ↦ hsupp i hx' hx
  rw [hP]
  refine hle.trans ?_
  rw [mul_comm]
  gcongr
  exact hCt t

end TauCeti
