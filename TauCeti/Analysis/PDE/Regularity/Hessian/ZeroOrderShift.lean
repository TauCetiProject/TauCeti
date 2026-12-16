/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift.Agmon
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.InnerProductSpace.Euclidean.HyperplaneReflection
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# The `W^{2,p}` estimate with a zero-order shift, for VMO coefficients

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation. This file proves the `W^{2,p}` estimate with a zero-order shift, on the whole space
and on a half-space.

* **The whole space.** For `1 < p < ∞` there is `λ₀ > 0` such that for every `μ ≥ λ₀` every
  `u ∈ W^{2,p}(ℝ^{n+1})` satisfies

  `μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖_{Lᵖ}`,

  with `C` depending only on `n`, `p`, `λ` and `Λ`, and `λ₀` depending on `a` through the radius
  below which its mean oscillation is small
(`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`).
  The estimate without the shift,
  `TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, keeps `‖u‖` on the
  right side; here it is absorbed, so the shifted operator is injective on `W^{2,p}(ℝ^{n+1})` for
  `μ ≥ λ₀` (`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO`). This
  is the a priori estimate of Krylov's whole-space theorem.
* **A half-space.** For `1 < p < ∞` the same estimate holds, with norms on `H`, for every
  `u ∈ W^{2,p}(H)` vanishing on the boundary of a half-space `H = {x | c₀ < ⟪x, ν⟫}`, with `λ₀`
  independent of `H`
(`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`),
  and the shifted operator is injective there
  (`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt`).
  The estimate without the shift is
  `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, whose range `1 < p` this
  inherits. Odd reflection reduces the half-space case to the whole space for the Laplacian, but
  for variable coefficients it changes the sign of the mixed entries `a₁ⱼ` below the hyperplane,
  so the reflected coefficient need not have vanishing mean oscillation. So the argument is
  repeated on the half-space.

The threshold `λ₀` depends on `a` only through `λ`, `Λ` and its VMO modulus `η_a`: there are `K`
and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, such that `λ₀ = K r₀⁻²` serves for every
radius `r₀ > 0` with `η_a(16 r₀) ≤ δ`. This is stated for operators whose coefficients are
only locally integrable, uniformly elliptic and of small VMO modulus at the one scale `16 r₀`, on
the whole space
(in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`) and on
a half-space
(`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt`); the
statements for coefficients of vanishing mean oscillation follow by choosing such a radius.

On the whole space, bounded lower-order terms raise the threshold and double the constant, which
stays independent of `B` and `G`: with measurable `b`, `c` and `r₀ ‖b‖_∞ ≤ B`, `r₀² ‖c‖_∞ ≤ G`,
the estimate holds with constant `2 C` for `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u - μ u` and every
`μ ≥ K r₀⁻²`, where `K` depends moreover on `B` and `G` (in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le`).
Above the threshold, `C ‖b‖_∞ ≤ √μ / 4` and `C ‖c‖_∞ ≤ μ / 4`, so the terms `‖b‖_∞ ‖∇u‖` and
`‖c‖_∞ ‖u‖` are absorbed by the left side.

Solvability of the shifted equation is not treated here.

## The argument

The estimate for the zero-order term is Agmon's device of an extra variable: for `C²` functions
`φ` with compact support, the coefficient `ã(y) = diag(1, a(x))` on `ℝ^{n+2} = ℝ × ℝ^{n+1}` and
the tensor `v(t, x) = φ(x) η(t)` with an oscillating cutoff `η` give `μ ‖φ‖ ≤ 4 C ‖g‖` for
`g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ` and `μ ≥ λ₀`. That part is in
`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift.Agmon`.

* **A half-space.** On a half-space `H`, `v` is restricted to the half-space
  `{y | x ∈ H}` of `ℝ^{n+2}`, whose normal is `(0, ν)`. When `φ` is odd with respect to the
  reflection `ρ` in `∂H`, `v` is odd with respect to the reflection in the new boundary, so it
  vanishes there (`TauCeti.W1p.restrictL_mem_w1p0Submodule_of_odd`) and the half-space estimate
  applies to it.
* **Density.** Both sides are continuous on `W^{2,p}(ℝ^{n+1})`, in which the test functions are
  dense, so the bound holds for every `u`. On a half-space, `T w = (w - w ∘ ρ)|_H`
  (`TauCeti.Wkp.restrictSubCompHyperplaneReflectionL`) is continuous from `W^{2,p}(ℝ^{n+1})` to
  `W^{2,p}(H)` and maps test functions to odd smooth functions, so the bound holds for every
  `T w`. Every `u ∈ W^{2,p}(H)` vanishing on `∂H` is `T (w / 2)` for its odd reflection `w`
  (`TauCeti.Wkp.exists_restrictSubCompHyperplaneReflectionL_eq`).
* **Higher derivatives.** The estimate without shift for `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f + μ u` bounds `‖D²u‖`
  once `μ ≥ r₀⁻²`, and the interpolation inequality with step `1 / √μ` bounds `√μ ‖∇u‖`; on a
  half-space this is `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 and its use of Agmon's idea.
* S. Agmon, *On the eigenfunctions and on the eigenvalues of general elliptic boundary value
  problems*, Comm. Pure Appl. Math. **15** (1962), 119–147 (the extra variable).
-/
public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open EuclideanSpace Matrix

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Density -/

section Density

variable {m : ℕ}

/-- The shifted operator `w ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` with bounded measurable coefficients maps
`W^{2,p}(Ω)` into `Lᵖ(Ω)`, with norm at most `m² Λ + |μ|`. -/
private theorem memLp_contraction_sub_mul_and_lpNorm_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) :
    MemLp (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ∧
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ (m ^ 2 * Λ + |μ|) * ‖w‖ := by
  obtain ⟨hc, hcn⟩ := Matrix.memLp_contraction_and_lpNorm_le ha.restrict
    (.of_forall fun x => hΛ x) (Lp.memLp (Wkp.iteratedGradient 1 w))
  have hv := (Lp.memLp (Wkp.value 2 w)).const_mul μ
  refine ⟨hc.sub hv, (lpNorm_sub_le hc Fact.out).trans ?_⟩
  have h1 : lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict Ω) ≤ ‖w‖ := by
    rw [← Lp.norm_eq_lpNorm_of_ae_eq .rfl]; exact Wkp.norm_iteratedGradient_le 1 w
  have h2 : lpNorm (fun x => μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ |μ| * ‖w‖ := by
    rw [show (fun x => μ * Wkp.value 2 w x) = μ • ⇑(Wkp.value 2 w) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul], lpNorm_const_smul,
      ← Lp.norm_eq_lpNorm_of_ae_eq .rfl]
    simpa using mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 w) (abs_nonneg μ)
  calc _ ≤ m ^ 2 * Λ * ‖w‖ + |μ| * ‖w‖ :=
        add_le_add (hcn.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) h2
    _ = _ := by ring

/-- The `Lᵖ(Ω)` norm of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` is continuous, indeed Lipschitz, in
`w ∈ W^{2,p}(Ω)`, since the shifted operator is linear up to null sets. -/
private theorem continuous_lpNorm_contraction_sub_mul
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ) :
    Continuous fun w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2 =>
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) := by
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hF := memLp_contraction_sub_mul_and_lpNorm_le (p := p) (Ω := Ω) ha hΛ0 hΛ μ
  have hlip : ∀ w w', lpNorm (F w) p (volume.restrict Ω) ≤
      lpNorm (F w') p (volume.restrict Ω) + (m ^ 2 * Λ + |μ|) * dist w w' := by
    intro w w'
    have hsub : F w - F w' =ᵐ[volume.restrict Ω] F (w - w') := by
      filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 w) (Wkp.iteratedGradient 1 w'),
        Lp.coeFn_sub (Wkp.value 2 w) (Wkp.value 2 w')] with x hDx hvx
      simp only [F, Pi.sub_apply]
      rw [Wkp.iteratedGradient_sub, Wkp.value_sub, hDx, hvx, Pi.sub_apply, Pi.sub_apply, map_sub]
      ring
    rw [dist_eq_norm]
    exact (lpNorm_le_lpNorm_add_lpNorm_sub' (hF w').1 Fact.out).trans
      (add_le_add_right ((lpNorm_congr_ae hsub).trans_le (hF (w - w')).2) _)
  exact (LipschitzWith.of_le_add_mul' _ hlip).continuous

/-- **Density.** A bound `μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` for `C²` functions with compact
support extends to all of `W^{2,p}(ℝ^m)`, `p < ∞`, since both sides are continuous there. -/
private theorem mul_norm_value_le_of_forall_contDiff (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p volume →
      (∀ x, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p volume ≤ K * lpNorm g p volume)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p volume := by
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hcont : Continuous fun w => lpNorm (F w) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      continuous_lpNorm_contraction_sub_mul (p := p) (Ω := ⊤) ha hΛ0 hΛ μ
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u (isClosed_le ?_
    (continuous_const.mul hcont)) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul (Wkp.valueL 2).continuous.norm
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hval := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hH := (Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hψ.contDiffOn
    (hval.filter_mono (Measure.ae_restrict_coe_opens_top _).le)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top
  have hFg : F (Wkp.ofTestFunctionₗ 2 ψ) =ᵐ[volume] fun x => ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * ψ x := by
    filter_upwards [hH, hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  have hnorm : ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 ψ)‖ =
      lpNorm ψ p volume := by
    rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]
    exact lpNorm_congr_ae hval
  have hFm : MemLp (F (Wkp.ofTestFunctionₗ 2 ψ)) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      (memLp_contraction_sub_mul_and_lpNorm_le (p := p) ha hΛ0 hΛ μ (Wkp.ofTestFunctionₗ 2 ψ)).1
  rw [hnorm, lpNorm_congr_ae hFg]
  exact hsmooth hψ ψ.hasCompactSupport (hFm.ae_eq hFg) fun x => rfl
end Density

/-! ### The estimate on the whole space -/

variable {n : ℕ}

/-- **The threshold of the shifted estimate.** If `r₀ > 0` and `μ ≥ max K 1 · r₀⁻²`, then
`μ ≥ K r₀⁻²`, `μ ≥ r₀⁻²` and `μ > 0`. -/
private theorem mul_inv_sq_le_of_max_one_mul_inv_sq_le {K r₀ μ : ℝ} (hr₀ : 0 < r₀)
    (hμ : max K 1 * (r₀ ^ 2)⁻¹ ≤ μ) : K * (r₀ ^ 2)⁻¹ ≤ μ ∧ (r₀ ^ 2)⁻¹ ≤ μ ∧ 0 < μ := by
  have hρ : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ1 : (r₀ ^ 2)⁻¹ ≤ μ := (le_mul_of_one_le_left hρ.le (le_max_right _ _)).trans hμ
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le).trans hμ, hμ1, hρ.trans_le hμ1⟩

/-- **The arithmetic of the shifted estimate.** Suppose the zero-order bound
`μ ‖v‖ ≤ 4 C₁ ‖f‖`, the Hessian bound `D ≤ C₂ (‖f + μ v‖ + ρ ‖v‖)` given by the estimate without
shift with `ρ ≤ μ`, and the interpolation inequality `G ≤ ε D + (K / ε) ‖v‖` with the step
`ε = 1 / √μ`. Then `μ ‖v‖ + √μ G + D ≤ (4 C₁ + 2 C₂ (1 + 8 C₁) + 4 K C₁) ‖f‖`. -/
private theorem mul_norm_add_sqrt_mul_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f v : E} {μ ρ K G D : ℝ} {C₁ C₂ : ℝ≥0} (hμ : 0 < μ) (hρ : ρ ≤ μ)
    (hK : 0 ≤ K) (hU : μ * ‖v‖ ≤ 4 * C₁ * ‖f‖) (hD : D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖))
    (hG : G ≤ (√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) :
    μ * ‖v‖ + √μ * G + D ≤ (4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * K * C₁) * ‖f‖ := by
  -- The Hessian, by `‖f + μ v‖ ≤ ‖f‖ + μ ‖v‖`, `ρ ≤ μ` and the zero-order bound.
  have hD' : D ≤ C₂ * (1 + 8 * C₁) * ‖f‖ := by
    have hfU : ‖f + μ • v‖ ≤ ‖f‖ + μ * ‖v‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
    have hr : ρ * ‖v‖ ≤ μ * ‖v‖ := mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    calc D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖) := hD
      _ ≤ C₂ * (‖f‖ + μ * ‖v‖ + μ * ‖v‖) := by gcongr
      _ ≤ C₂ * (‖f‖ + 4 * C₁ * ‖f‖ + 4 * C₁ * ‖f‖) := by gcongr
      _ = C₂ * (1 + 8 * C₁) * ‖f‖ := by ring
  -- The gradient: multiply the interpolation inequality by `√μ`.
  have hG' : √μ * G ≤ D + K * (μ * ‖v‖) := by
    calc √μ * G ≤ √μ * ((√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) := by gcongr
      _ = D + K * (√μ * √μ * ‖v‖) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hμ.le]
  have hU' := mul_le_mul_of_nonneg_left hU hK
  calc μ * ‖v‖ + √μ * G + D ≤ μ * ‖v‖ + (D + K * (μ * ‖v‖)) + D := by gcongr
    _ ≤ 4 * C₁ * ‖f‖ + (C₂ * (1 + 8 * C₁) * ‖f‖ + K * (4 * C₁ * ‖f‖)) +
        C₂ * (1 + 8 * C₁) * ‖f‖ := by gcongr
    _ = _ := by ring

/-- A function `u ∈ W^{2,p}(Ω)` with `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ 0` for some `μ > 0` is zero. -/
private theorem eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2} {μ : ℝ} (hμ : 0 < μ)
    (h : μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ ≤ 0) : u = 0 := by
  have hv : ‖Wkp.value 2 u‖ = 0 := by
    have := mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg (Wkp.iteratedGradient 0
      (Wkp.lowerOrder 1 u)))
    nlinarith [norm_nonneg (Wkp.value 2 u), norm_nonneg (Wkp.iteratedGradient 1 u)]
  exact Wkp.ext 2 (by rw [norm_eq_zero.1 hv, ← Wkp.valueL_apply, map_zero])

/-- **The zero-order term of the shifted estimate.** For `1 < p < ∞` there are `C`, `K > 0` and
`δ > 0`, depending on `n`, `p`, `λ`, `Λ`, such that for every uniformly elliptic coefficient field
`a` whose VMO modulus satisfies `η_a(16 r₀) ≤ δ` at a radius `r₀ > 0`, every
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `μ ‖u‖ ≤ 4 C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖` for every `μ ≥ K r₀⁻²`. -/
private theorem exists_mul_norm_value_le_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ ≤ 4 * C * ‖f‖ := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le
    (n := n + 1) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, hK, hsmooth⟩ := exists_mul_lpNorm_le_of_contDiff (p := p) (m := n + 1) C.coe_nonneg
  refine ⟨C, K, δ / 2 ^ (n + 1 + 3), hK, by positivity,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f heq => ?_⟩
  have hest : ExtCoeffEstimate p a C r₀ := hC (locallyIntegrable_toEuclideanCLM_extCoeff hell hloc)
    (uniformlyEllipticOn_extCoeff hell) hr₀ (vmoModulus_extCoeff_le_ofReal hloc hη)
  have ha : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable
  have h := mul_norm_value_le_of_forall_contDiff hp_top ha hell.upper_nonneg
    (fun x i j => hell.abs_apply_le (mem_univ x) i j) (hsmooth hr₀ hest μ hμ) u
  have hf : (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) -
      μ * Wkp.value 2 u x) =ᵐ[volume] f := by
    filter_upwards [heq] with x hx
    rw [Matrix.contraction_apply, hx]
  rwa [lpNorm_congr_ae hf, ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top] at h

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, explicit in the VMO
modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C`, `K > 0` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are
locally integrable and uniformly elliptic with constants `λ, Λ`, and let `r₀ > 0` be a radius at
which the VMO modulus satisfies `η_a(16 r₀) ≤ δ`. Then for every `μ ≥ K r₀⁻²`, every
`u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

So the threshold `λ₀ = K r₀⁻²` depends on `a` only through `λ`, `Λ` and its VMO modulus. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, (Lp.coeFn_add f (μ • Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top, (Lp.coeFn_smul μ (Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top] with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le hp_top u (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (sq_nonneg _)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK u f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) u _ heq')
    hG).trans_eq ?_
  push_cast
  ring

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift and lower-order terms,
explicit in the VMO modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, and for all bounds `B, G ≥ 0` a constant
`K > 0`, depending moreover on `B` and `G`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are
locally integrable and uniformly elliptic with constants `λ, Λ`, let `r₀ > 0` be a radius at which
the VMO modulus satisfies `η_a(16 r₀) ≤ δ`, and let `b`, `c` be measurable with `r₀ ‖b‖ ≤ B` and
`r₀² |c| ≤ G` almost everywhere. Then for every `μ ≥ K r₀⁻²`, every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

So the lower-order terms raise the threshold `λ₀ = K r₀⁻²`, while the constant `C` depends only
on `n`, `p`, `λ` and `Λ`, not on `B` or `G`: it is twice the constant of the estimate without
lower-order terms. The coefficients enter only through `λ`, `Λ`, the VMO modulus of `a` and the
dimensionless bounds `r₀ ‖b‖_∞` and `r₀² ‖c‖_∞`. The theorem generalises, in the `TauCeti.PDE`
namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`: with
`b = 0` and `c = 0` it recovers that estimate up to a factor `2` in the constant. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ K : ℝ, 0 < K ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G) →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K₁, δ, hK₁, hδ, hC₁⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨2 * C₁, δ, hδ, fun B G => ⟨max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)),
    lt_max_of_lt_left hK₁, fun {a b c r₀} hloc hell hr₀ hη hb hbB hc hcG μ hμ u f heq => ?_⟩⟩
  have hr₀2 : 0 < r₀ ^ 2 := by positivity
  have hρ : 0 < (r₀ ^ 2)⁻¹ := inv_pos.2 hr₀2
  have hμK : ∀ {K : ℝ}, K ≤ max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)) →
      K * (r₀ ^ 2)⁻¹ ≤ μ := fun hK => (mul_le_mul_of_nonneg_right hK hρ.le).trans hμ
  have hμ0 : 0 ≤ μ := (mul_pos hK₁ hρ).le.trans (hμK (le_max_left _ _))
  -- Move the lower-order terms to the right side, with `‖b‖ ≤ r₀⁻¹ B` and `|c| ≤ r₀⁻² G`.
  obtain ⟨g, hg, hgf⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq
    (P := fun x => ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x)
    hb.restrict (ae_restrict_of_ae (hbB.mono fun _ hx => (le_inv_mul_iff₀ hr₀).2 hx)) hc.restrict
    (ae_restrict_of_ae (hcG.mono fun _ hx => (Real.norm_eq_abs _).trans_le
      ((le_inv_mul_iff₀ hr₀2).2 hx))) _ (Wkp.value 2 u) f
    (ae_restrict_of_ae (by filter_upwards [heq] with x hx; rw [← hx]; ring))
  have hS := hC₁ hloc hell hr₀ hη μ (hμK (le_max_left _ _)) u g
    (hg.filter_mono Measure.ae_le_ae_restrict_coe_opens_top)
  set D := ‖Wkp.iteratedGradient 1 u‖
  set U := ‖Wkp.value 2 u‖
  set V := ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
  -- Above the threshold, `C₁ ‖b‖ ≤ √μ / 4` and `C₁ |c| ≤ μ / 4`.
  have hbμ : (C₁ : ℝ) * (r₀⁻¹ * B) ≤ √μ / 4 := by
    have h : 4 * C₁ * B * r₀⁻¹ ≤ √μ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C₁ * B * r₀⁻¹)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, inv_pow]
      exact hμK ((le_max_left _ _).trans (le_max_right _ _))
    linarith
  have hcμ : (C₁ : ℝ) * ((r₀ ^ 2)⁻¹ * G) ≤ μ / 4 := by
    have h := hμK ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hSf : μ * U + √μ * V + D ≤ C₁ * ‖f‖ + √μ / 4 * V + μ / 4 * U :=
    calc μ * U + √μ * V + D ≤ C₁ * ‖g‖ := hS
      _ ≤ C₁ * (‖f‖ + r₀⁻¹ * B * V + (r₀ ^ 2)⁻¹ * G * U) := by gcongr
      _ = C₁ * ‖f‖ + (C₁ * (r₀⁻¹ * B)) * V + (C₁ * ((r₀ ^ 2)⁻¹ * G)) * U := by ring
      _ ≤ _ := by gcongr
  -- The last two terms are at most half of the left side, which absorbs them.
  have hD : 0 ≤ D := norm_nonneg _
  have hV : 0 ≤ √μ * V := by positivity
  have hU : 0 ≤ μ * U := by positivity
  push_cast
  linarith

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, for coefficients of
vanishing mean oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)` have vanishing mean
oscillation. Then there is `λ₀ > 0` such that for every `μ ≥ λ₀`, every `u ∈ W^{2,p}(ℝ^{n+1})`
with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

The threshold `λ₀` depends on `a` through the radius below which its mean oscillation is small;
the estimate in terms of the VMO modulus is, in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. Unlike
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, the right side does not
contain `‖u‖`; in particular `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is injective on `W^{2,p}` for `μ ≥ λ₀`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **Uniqueness for the shifted equation.** For `1 < p < ∞` and a uniformly elliptic coefficient
field `a` of vanishing mean oscillation on `ℝ^{n+1}`, there is `λ₀ > 0` such that for `μ ≥ λ₀` the
only `u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = 0` almost everywhere is `u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ u hu => ?_⟩
  have h := hest μ hμ u 0 (by
    filter_upwards [hu, (Lp.coeFn_zero ℝ p _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

/-! ### The estimate on a half-space -/

section HalfSpace

variable {m : ℕ}

/-- **Agmon's inequality on a half-space.** Suppose the Calderón–Zygmund estimate
`‖D²V‖ ≤ C (‖∑ᵢⱼ ãᵢⱼ ∂ᵢ∂ⱼV‖ + r₀⁻² ‖V‖)` holds for the coefficient `ã = diag(1, a)` on every
half-space of `ℝ^{m+1}`, for every `V` vanishing on the boundary hyperplane. Let
`H = {x | c₀ < ⟪x, ν⟫}`, let `φ` be `C²` with compact support and odd with respect to the
reflection `ρ` in `∂H`, and let `g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ` on `H`. Then Agmon's hypothesis holds
for `A = ‖φ‖_{Lᵖ(H)}` and `G = ‖g‖_{Lᵖ(H)}`: the tensor `y ↦ φ(x) η(t)` restricted to the
half-space `{y | c₀ < ⟪y, (0, ν)⟫}` of `ℝ^{m+1}` is odd with respect to the reflection in its
boundary, so it vanishes there. -/
private theorem agmonBound_of_inner_lt {C r₀ μ : ℝ} (hC : 0 ≤ C) (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hest : ∀ {H' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))}
      {ν' : EuclideanSpace ℝ (Fin (m + 1))} {c' : ℝ}, ν' ≠ 0 →
      (∀ y, y ∈ H' ↔ c' < ⟪y, ν'⟫_ℝ) →
      ∀ V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H' p 2,
        Wkp.firstOrder 1 V ∈ w1p0Submodule volume H' p →
      ∀ F : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict H'),
        (∀ᵐ y ∂volume.restrict (H' : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ∑ i, ∑ j, extCoeff a y i j * ⟪Wkp.iteratedGradient 1 V y (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = F y) →
        ‖Wkp.iteratedGradient 1 V‖ ≤ C * (‖F‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 V‖))
    {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))} {ν : EuclideanSpace ℝ (Fin m)}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hodd : ∀ x, φ (hyperplaneReflection ν c₀ x) = -φ x)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : MemLp g p (volume.restrict H))
    (hgeq : ∀ x ∈ H, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) :
    AgmonBound p C r₀ μ (lpNorm φ p (volume.restrict H)) (lpNorm g p (volume.restrict H)) := by
  intro η hη hηc
  set ν' := consEquivL ℝ m (0, ν)
  have hν' : ν' ≠ 0 := fun h => hν (by
    simpa using congrArg Prod.snd ((consEquivL ℝ m).injective (h.trans (map_zero _).symm)))
  let H' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{y | c₀ < ⟪y, ν'⟫_ℝ}, isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  have hH' : ∀ y, y ∈ H' ↔ c₀ < ⟪y, ν'⟫_ℝ := fun y => Iff.rfl
  have hS' : (H' : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun y => ((consEquivL ℝ m).symm y).2) ⁻¹' H := Set.ext fun y => by
    rw [SetLike.mem_coe, hH', inner_consEquivL_zero, mem_preimage, SetLike.mem_coe, hH]
  obtain ⟨V₀, hV₀, -⟩ := exists_wkp_tensor (p := p) hφ hφc hη hηc
  set V := Wkp.restrictL (le_top : H' ≤ ⊤) 2 V₀
  have hV : (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict H']
      fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1 :=
    (Wkp.value_restrictL_ae le_top 2 V₀).trans (ae_restrict_of_ae hV₀)
  -- The tensor is odd with respect to the reflection in `∂H'`, so it vanishes on `∂H'`.
  have hodd' : ∀ᵐ y, W1p.value (Wkp.lowerOrder 1 V₀) (hyperplaneReflection ν' c₀ y) =
      -W1p.value (Wkp.lowerOrder 1 V₀) y := by
    rw [Wkp.value_lowerOrder_one]
    filter_upwards [hV₀, (measurePreserving_hyperplaneReflection volume ν' c₀
      ).quasiMeasurePreserving.ae_eq_comp hV₀] with y h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2]
    obtain ⟨z, rfl⟩ := (consEquivL ℝ m).surjective y
    rw [hyperplaneReflection_consEquivL]
    simp [hodd]
  have hV0 : Wkp.firstOrder 1 V ∈ w1p0Submodule volume H' p := by
    rw [Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
    exact W1p.restrictL_mem_w1p0Submodule_of_odd hp_top hH' _ hodd'
  exact lpNorm_iteratedDeriv_two_mul_lpNorm_le hC H.isOpen.measurableSet hS' hφ hφc hη hηc hg
    hgeq V hV (hest hν' hH' V hV0)

/-- **Density on a half-space.** Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, `p < ∞`. A bound
`μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` on `H` for the `C²` functions `φ` with compact support that are
odd with respect to the reflection `ρ` in `∂H` extends to every `u ∈ W^{2,p}(H)` vanishing on
`∂H`. The odd part `T w = (w - w ∘ ρ)|_H` is continuous from `W^{2,p}(ℝ^m)` to `W^{2,p}(H)` and
sends test functions to odd smooth functions, so the bound holds for every `T w`, and every such
`u` is some `T w`. -/
private theorem mul_norm_value_le_of_forall_contDiff_of_inner_lt (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))} {ν : EuclideanSpace ℝ (Fin m)}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, φ (hyperplaneReflection ν c₀ x) = -φ x) →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p (volume.restrict H) →
      (∀ x ∈ H, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p (volume.restrict H) ≤ K * lpNorm g p (volume.restrict H))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p (volume.restrict H) := by
  set ρ := hyperplaneReflection ν c₀
  set T := Wkp.restrictSubCompHyperplaneReflectionL (p := p) 2 ν c₀ H
  set F := fun (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 v x) - μ * Wkp.value 2 v x
  obtain ⟨w, rfl⟩ := Wkp.exists_restrictSubCompHyperplaneReflectionL_eq hν hH u hu
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on w (isClosed_le ?_
    (continuous_const.mul ((continuous_lpNorm_contraction_sub_mul ha hΛ0 hΛ μ).comp
      T.continuous))) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul ((Wkp.valueL 2).continuous.comp T.continuous).norm
  -- On a test function `ψ`, `T ψ` is the odd smooth function `φ = ψ - ψ ∘ ρ` on `H`.
  set φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => ψ x - ψ (ρ x)
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hφ : ContDiff ℝ 2 φ := hψ.sub (hψ.comp ρ.toAffineIsometry.toContinuousAffineMap.contDiff)
  have hφc : HasCompactSupport φ :=
    ψ.hasCompactSupport.sub (ψ.hasCompactSupport.comp_homeomorph ρ.toHomeomorph)
  have hodd : ∀ x, φ (ρ x) = -φ x := fun x => by
    simp only [φ, ρ, hyperplaneReflection_hyperplaneReflection]
    ring
  have hψv := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hval : (Wkp.value 2 (T (Wkp.ofTestFunctionₗ 2 ψ)) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume.restrict H] φ := by
    filter_upwards [Wkp.value_restrictSubCompHyperplaneReflectionL_ae 2 ν c₀ H
      (Wkp.ofTestFunctionₗ (p := p) 2 ψ),
      ae_restrict_of_ae hψv, ae_restrict_of_ae ((measurePreserving_hyperplaneReflection volume ν
        c₀).quasiMeasurePreserving.ae_eq_comp hψv)] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
  have hFg : F (T (Wkp.ofTestFunctionₗ 2 ψ)) =ᵐ[volume.restrict H] fun x => ∑ i, ∑ j,
      a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * φ x := by
    filter_upwards [Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hφ.contDiffOn hval,
      hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  rw [Lp.norm_eq_lpNorm_of_ae_eq hval, lpNorm_congr_ae hFg]
  exact hsmooth hφ hφc hodd ((memLp_contraction_sub_mul_and_lpNorm_le ha hΛ0 hΛ μ
    (T (Wkp.ofTestFunctionₗ 2 ψ))).1.ae_eq hFg) fun x _ => rfl

end HalfSpace

/-- **The zero-order term of the shifted estimate on a half-space.** For `1 < p < ∞` there are
`C`, `K > 0` and `δ > 0`, depending on `n`, `p`, `λ`, `Λ`, such that for every uniformly elliptic
coefficient field `a` whose VMO modulus satisfies `η_a(16 r₀) ≤ δ` at a radius `r₀ > 0`, every
half-space `H = {x | c₀ < ⟪x, ν⟫}` and every `u ∈ W^{2,p}(H)` vanishing on `∂H`,
`μ ‖u‖ ≤ 4 C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖` for every `μ ≥ K r₀⁻²`. -/
private theorem exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ ≤ 4 * C * ‖f‖ := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt
    (n := n + 1) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, hK, hshift⟩ := exists_mul_le_of_agmonBound_of_mul_inv_sq_le (p := p) C.coe_nonneg
  refine ⟨C, K, δ / 2 ^ (n + 1 + 3), hK, by positivity,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  have hli := locallyIntegrable_toEuclideanCLM_extCoeff hell hloc
  have hηext := vmoModulus_extCoeff_le_ofReal hloc hη
  have ha : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable
  have h := mul_norm_value_le_of_forall_contDiff_of_inner_lt hp_top ha hell.upper_nonneg
    (fun x i j => hell.abs_apply_le (mem_univ x) i j) hν hH
    (fun hφ hφc hodd g hg hgeq => hshift hr₀ μ hμ lpNorm_nonneg lpNorm_nonneg
      (agmonBound_of_inner_lt C.coe_nonneg hp_top
        (fun hν' hH' V hV F hF => hC hli (uniformlyEllipticOn_extCoeff hell) hr₀ hηext hν' hH' V hV
          F hF)
        hν hH hφ hφc hodd hg hgeq)) u hu
  have hf : (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) -
      μ * Wkp.value 2 u x) =ᵐ[volume.restrict H] f := by
    filter_upwards [heq] with x hx
    rw [Matrix.contraction_apply, hx]
  rwa [lpNorm_congr_ae hf, ← Lp.norm_eq_lpNorm_of_ae_eq .rfl] at h

/-- **The `W^{2,p}` estimate on a half-space with a zero-order shift, explicit in the VMO
modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C`, `K > 0` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}` whose operators `a(x)` are locally integrable and uniformly elliptic with
constants `λ, Λ`, and let `r₀ > 0` be a radius at which the VMO modulus satisfies
`η_a(16 r₀) ≤ δ`. Then for every `μ ≥ K r₀⁻²`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with
`ν ≠ 0`, and every `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that its
first-order part lies in `W^{1,p}_0(H)`, with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost everywhere
on `H`,

`μ ‖u‖_{Lᵖ(H)} + √μ ‖∇u‖_{Lᵖ(H)} + ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

This is the half-space counterpart of the whole-space estimate (in the `TauCeti.PDE` namespace)
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 16 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, Lp.coeFn_add f (μ • Wkp.value 2 u), Lp.coeFn_smul μ (Wkp.value 2 u)]
      with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt hp_top hν hH hu
    (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (by positivity)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK hν hH
      u hu f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hν hH u hu _
      heq') hG).trans_eq ?_
  push_cast
  ring

/-- **The `W^{2,p}` estimate on a half-space with a zero-order shift, for coefficients of
vanishing mean oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)` have vanishing mean
oscillation. Then there is `λ₀ > 0` such that for every `μ ≥ λ₀`, every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and every `u ∈ W^{2,p}(H)` vanishing on the boundary
hyperplane, in the sense that its first-order part lies in `W^{1,p}_0(H)`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost everywhere on `H`,

`μ ‖u‖_{Lᵖ(H)} + √μ ‖∇u‖_{Lᵖ(H)} + ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

The threshold `λ₀` depends on `a` through the radius below which its mean oscillation is small,
and not on `H`. Unlike `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, the
right side does not contain `‖u‖`. This is the half-space counterpart of the whole-space estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`.
-/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **Uniqueness for the shifted equation on a half-space.** For `1 < p < ∞` and a uniformly
elliptic coefficient field `a` of vanishing mean oscillation on `ℝ^{n+1}`, there is `λ₀ > 0` such
that for `μ ≥ λ₀` and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, the only
`u ∈ W^{2,p}(H)` vanishing on `∂H` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = 0` almost everywhere on `H` is
`u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ H ν c₀ hν hH u hu hu0 => ?_⟩
  have h := hest μ hμ hν hH u hu 0 (by
    filter_upwards [hu0, Lp.coeFn_zero ℝ p (volume.restrict (H : Set (EuclideanSpace ℝ
      (Fin (n + 1)))))] with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

end PDE

end TauCeti
