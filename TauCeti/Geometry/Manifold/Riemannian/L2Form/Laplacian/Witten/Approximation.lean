/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Sobolev
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.SpectralProjection
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.ExponentialDecay

/-!
# Low-lying eigenforms close to a quasimode, in Sobolev norm

Let `Δ_t` be the Witten Laplacian of a smooth function `f` on the `k`-forms of a compact oriented
Riemannian manifold. Suppose that `ψ_t = e^{-t g} β`, for a smooth function `g` and a smooth form
`β` independent of `t`, satisfies `Δ_t ψ_t = 0` where `g < c`, for every `t ≥ 0`. Then for every
`ε > 0` and every `N` there are forms `α_t` in the span of the eigenforms of `Δ_t` with eigenvalue
at most `ε` whose distance to `ψ_t` in the Sobolev norm `H^{2N}` is `O((1 + t²)^{2N + 1} e^{-c t})`
(`TauCeti.SquareChartPartition.exists_mem_pointSpectralSubspace_norm_ofContMDiffSection_sub_le`).
When `c > 0`, the forms `ψ_t` are therefore exponentially close to low-lying ones as `t → ∞`.

The forms `α_t` are the spectral projections of `ψ_t`. By the spectral theorem, in `L²`,
`‖ψ_t - α_t‖ ≤ ε⁻¹ ‖Δ_t ψ_t‖`, and `‖Δ_tⁱ (ψ_t - α_t)‖ ≤ ‖Δ_tⁱ ψ_t‖` for `i ≥ 1`. Since `Δ_t ψ_t`
vanishes where `g < c`, both right sides are bounded by `e^{-c t}` up to polynomial factors in `t`,
and the Sobolev norm is controlled by these iterated Witten Laplacians with a constant polynomial
in `t`.

## Main results

* `TauCeti.SquareChartPartition.exists_mem_pointSpectralSubspace_norm_ofContMDiffSection_sub_le`:
  the approximation.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k l m : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Low-lying eigenforms close to a quasimode.** Suppose that `Δ_t (e^{-t g} β)` vanishes where
`g < c`, for every `t ≥ 0`. For every `ε > 0` and `N` there is a constant `C` such that for every
`t ≥ 0` some form `α` in the span of the eigenforms of `Δ_t` with eigenvalue at most `ε` satisfies
`‖e^{-t g} β - α‖_{H^{2N}} ≤ C (1 + t²)^{2N + 1} e^{-c t}`. -/
theorem exists_mem_pointSpectralSubspace_norm_ofContMDiffSection_sub_le {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = m) {c : ℝ}
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (h : ∀ t, 0 ≤ t → ∀ x, g x < c →
      (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val x = 0)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ∃ α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε),
        ‖P.ofContMDiffSection (N * 2)
            (SmoothBundleForm.toContMDiffSection (expSMulEquiv k g (-t) β - α))‖ ≤
          C * (1 + t ^ 2) ^ (2 * N + 1) * Real.exp (-c * t) := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨C₀, hC₀, hSob⟩ := P.exists_norm_ofContMDiffSection_le_mul_sum_norm_toL2Form o f hkl N
  choose D hD hDt using fun i ↦
    exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le o f g hkl h i
  -- Constants bounding the `L²` norms of the iterated Witten Laplacians of the difference.
  let D' : ℕ → ℝ := fun i ↦ i.rec (ε⁻¹ * D 0) fun j _ ↦ D j
  have hD' : ∀ i, 0 ≤ D' i
    | 0 => mul_nonneg (inv_pos.2 hε).le (hD 0)
    | i + 1 => hD i
  refine ⟨C₀ * ∑ i ∈ Finset.range (N + 1), D' i,
    mul_nonneg hC₀ (Finset.sum_nonneg fun i _ ↦ hD' i), fun t ht ↦ ?_⟩
  obtain ⟨α, hα, hαε, hαi⟩ := exists_mem_pointSpectralSubspace_wittenLaplacian_norm_sub_le o f t
    hkl hε.le (expSMulEquiv k g (-t) β)
  refine ⟨α, hα, (hSob t _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  have hterm : ∀ i ∈ Finset.range (N + 1), ‖compactlySupportedForms.toL2Form
      𝓘(ℝ, CoordinateSpace n) M k (compactlySupportedForms.ofCompactSpace
        𝓘(ℝ, CoordinateSpace n) M k
          ((wittenLaplacian o f t hkl ^ i) (expSMulEquiv k g (-t) β - α)))‖ ≤
      D' i * ((1 + t ^ 2) ^ (N + 1) * Real.exp (-c * t)) := by
    intro i hi
    rcases i with _ | i
    · have h0 := hDt 0 t ht
      rw [zero_add, pow_one, pow_one] at h0
      replace h0 := hαε.trans h0
      rw [pow_zero, one_apply_eq_self]
      simp only [D', Nat.rec_zero]
      rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hε]
      refine h0.trans ?_
      rw [mul_assoc]
      have := hD 0
      gcongr
      exact le_self_pow₀ h1 (by omega)
    · refine (hαi (i + 1)).trans ((hDt i t ht).trans ?_)
      simp only [D']
      rw [mul_assoc]
      have := hD i
      have hi' : i + 1 ≤ N + 1 := (Finset.mem_range.1 hi).le
      gcongr
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

end TauCeti.SquareChartPartition
