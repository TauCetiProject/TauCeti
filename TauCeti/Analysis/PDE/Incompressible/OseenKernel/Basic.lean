/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Oseen kernel

On a finite-dimensional real inner product space `E` of dimension `d`, the operator
`e^{tΔ} ℙ div`, the heat evolution of the Leray projection of the divergence of a matrix field
`F : E → E →L[ℝ] E` (divergence in the second index), is convolution with the **Oseen kernel**
`O_t`. Since `e^{tΔ} ℙ` has the matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, with symbol
`e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`, and `K_s` is the explicit Gaussian heat kernel, `O_t(x)` is an
explicit linear map of the matrix `A = F(y)` built from `K_t(x)` and the two time integrals
`∫_t^∞ K_s(x)/s² ds` and `∫_t^∞ K_s(x)/s³ ds`. This file defines `O_t`, checks it against the
two cases where `e^{tΔ} ℙ div` vanishes, and proves the decay and integrability estimates that
make `e^{tΔ} ℙ div` bounded from `Lᵖ` to `L^q` for all `1 ≤ p ≤ q ≤ ∞`, including the endpoints
where, for `d ≥ 2`, `ℙ` alone is unbounded. These estimates drive the bilinear estimates for mild
solutions of the Navier–Stokes equations.

## Main declarations

* `TauCeti.oseenKernel`, `TauCeti.oseenKernel_apply`: the kernel and its defining formula.
* `TauCeti.oseenKernel_apply_id`: `O_t` annihilates the identity matrix, since `div (φ 1) = ∇φ`
  and `ℙ` kills gradients; `TauCeti.oseenKernel_eq_zero_of_finrank_eq_one`: on the line, where
  `ℙ = 0`, the kernel vanishes.
* `TauCeti.oseenKernel_eq_smul_oseenKernel_one`: parabolic scaling,
  `O_t(x) = t^(-(d+1)/2) O_1(x/√t)`.
* `TauCeti.continuous_oseenKernel`, `TauCeti.continuousAt_oseenKernel_time`: continuity in the
  space variable and in time.
* `TauCeti.exists_norm_oseenKernel_le`: `‖O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1))`.
* `TauCeti.exists_eLpNorm_oseenKernel_le`: `‖O_t‖_r ≤ C t^(-1/2 - (d/2)(1 - 1/r))` for
  `1 ≤ r ≤ ∞`; at `r = 1` this is the integrability `‖O_t‖₁ ≤ C t^(-1/2)`. In particular
  `O_t ∈ Lʳ` (`TauCeti.memLp_oseenKernel`).
* `TauCeti.exists_eLpNorm_oseenKernel_convolution_le`: the `Lᵖ`–`L^q` estimate
  `‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`.

In each estimate the constant `C` is chosen for the space `E` before `t`, `x`, `r`, `p`, `q` and
`F`.

## Implementation notes

The decay of the time integrals of the heat kernel
(`TauCeti.exists_norm_pow_mul_integral_heatKernel_div_pow_le`) gives the decay
`(‖x‖ + √t)^(-(d + 1))`, and the `Lʳ` bounds on that weight
(`TauCeti.exists_eLpNorm_rpow_neg_norm_add_le`) give the `Lʳ` bounds on `O_t`. The heat equation
`∂ₛK_s = ΔK_s` gives the identity relating the two time integrals to `K_t(x)/(2t)`
(`TauCeti.integral_heatKernel_div_sq_sub`), which is both the cancellation in
`TauCeti.oseenKernel_apply_id` and the bound of the heat term by the time integrals.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  (1.13)–(1.14), for `d = 3`.
* C. Wang, *Introduction of the Navier–Stokes equations*, lecture notes, Beijing Normal
  University, 2013, Lemma 6.10, for every `d`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Kernel

variable [FiniteDimensional ℝ E]

/-- The **Oseen kernel** `O_t(x)`, a linear map from matrices to vectors. The operator
`e^{tΔ} ℙ` is convolution with the matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, whose symbol is
`e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`. For a matrix field `F : E → E →L[ℝ] E` with divergence taken in
the second index, `(div F)ⱼ = ∂ₖFⱼₖ`, moving the divergence onto this kernel writes
`e^{tΔ} ℙ div F` as the convolution `∫ O_t(x - y) (F y) dy`, where `O_t(x) A` is
`A(∇K_t(x)) + ∫_t^∞ ∇³K_s(x) ds` contracted with `A`. With the Gaussian `K_s` this is
`-(K_t(x)/(2t)) A x + (∫_t^∞ K_s(x)/s² ds / 4) (tr A x + A x + A† x)
  - (∫_t^∞ K_s(x)/s³ ds / 8) ⟪x, A x⟫ x`,
which is the definition used here. It is meaningful for `t > 0`. -/
def oseenKernel (t : ℝ) (x : E) : (E →L[ℝ] E) →L[ℝ] E :=
  let ev := ContinuousLinearMap.apply ℝ E x
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (starL' ℝ).toContinuousLinearMap
  (-(heatKernel t x / (2 * t))) • ev +
    ((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
      ((traceCLM ℝ E).smulRight x + ev + ev.comp adj) -
    ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8) • ((innerSL ℝ x).comp ev).smulRight x

/-- The defining formula of the Oseen kernel. -/
theorem oseenKernel_apply (t : ℝ) (x : E) (A : E →L[ℝ] E) :
    oseenKernel t x A = (-(heatKernel t x / (2 * t))) • A x +
      ((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
        (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • x + A x + ContinuousLinearMap.adjoint A x) -
      ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8 * ⟪x, A x⟫) • x :=
  by simp only [oseenKernel, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, traceCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
    starL'_apply, ContinuousLinearMap.star_eq_adjoint, innerSL_apply_apply, mul_smul]

/-- The Oseen kernel annihilates the identity matrix: `e^{tΔ} ℙ div (φ 1) = e^{tΔ} ℙ ∇φ = 0`. -/
@[simp]
theorem oseenKernel_apply_id {t : ℝ} (ht : 0 < t) (x : E) :
    oseenKernel t x (ContinuousLinearMap.id ℝ E) = 0 := by
  have h := integral_heatKernel_div_sq_sub ht x
  rw [oseenKernel_apply, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]
  set I₂ := ∫ s in Ioi t, heatKernel s x / s ^ 2
  set I₃ := ∫ s in Ioi t, heatKernel s x / s ^ 3
  have hc : -(heatKernel t x / (2 * t)) + I₂ / 4 * (Module.finrank ℝ E + 2) -
      I₃ / 8 * ‖x‖ ^ 2 = 0 := by linear_combination h
  calc _ = (-(heatKernel t x / (2 * t)) + I₂ / 4 * (Module.finrank ℝ E + 2) -
        I₃ / 8 * ‖x‖ ^ 2) • x := by
        rw [Nat.cast_smul_eq_nsmul]
        module
    _ = 0 := by rw [hc, zero_smul]

/-- On the real line the Leray projection is zero, and so is the Oseen kernel. -/
theorem oseenKernel_eq_zero_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) {t : ℝ}
    (ht : 0 < t) (x : E) : oseenKernel t x = 0 := by
  ext1 A
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hE (A : E →ₗ[ℝ] E)
  have hA : A = c • ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id]
    exact hc
  rw [hA, map_smul, oseenKernel_apply_id ht, smul_zero, zero_apply]

/-- **Parabolic scaling of the Oseen kernel.** For `t > 0`,
`O_t(x) = (√t)⁻¹ ^ (d + 1) O_1((√t)⁻¹ • x)`, that is `O_t(x) = t^(-(d+1)/2) O_1(x/√t)`. -/
theorem oseenKernel_eq_smul_oseenKernel_one {t : ℝ} (ht : 0 < t) (x : E) :
    oseenKernel t x =
      (√t)⁻¹ ^ (Module.finrank ℝ E + 1) • oseenKernel 1 ((√t)⁻¹ • x) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ t = u ^ 2 := ⟨√t, sqrt_pos.2 ht, (sq_sqrt ht.le).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = u • y := ⟨u⁻¹ • x, (smul_inv_smul₀ hu.ne' x).symm⟩
  have hu0 : u ≠ 0 := hu.ne'
  ext1 A
  rw [smul_apply, oseenKernel_apply, oseenKernel_apply,
    integral_heatKernel_div_pow_eq_mul_integral_Ioi_one ht 2,
    integral_heatKernel_div_pow_eq_mul_integral_Ioi_one ht 3,
    heatKernel_eq_mul_heatKernel_one_smul ht.le]
  simp only [sqrt_sq hu.le, inv_smul_smul₀ hu.ne', map_smul, real_inner_smul_left,
    real_inner_smul_right]
  rw [pow_succ u⁻¹ (Module.finrank ℝ E)]
  set c := u⁻¹ ^ Module.finrank ℝ E
  set I₂ := ∫ s in Ioi 1, heatKernel s y / s ^ 2
  set I₃ := ∫ s in Ioi 1, heatKernel s y / s ^ 3
  match_scalars <;> field_simp

/-- The Oseen kernel is continuous in the space variable at every positive time. -/
theorem continuous_oseenKernel {t : ℝ} (ht : 0 < t) :
    Continuous (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) := by
  refine continuous_clm_apply.2 fun A => ?_
  simp only [oseenKernel_apply]
  have h2 := continuous_integral_heatKernel_div_pow (E := E) ht le_rfl
  have h3 := continuous_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3)
  have hK := (contDiff_heatKernel (E := E) (k := 0) t).continuous
  fun_prop

/-- The Oseen kernel is continuous in time at every positive time. -/
theorem continuousAt_oseenKernel_time {t : ℝ} (ht : 0 < t) (x : E) :
    ContinuousAt (fun s ↦ oseenKernel s x) t := by
  have hsqrt : ContinuousAt (fun s : ℝ ↦ (√s)⁻¹) t :=
    continuous_sqrt.continuousAt.inv₀ (sqrt_pos.2 ht).ne'
  refine ContinuousAt.congr (f := fun s ↦ (√s)⁻¹ ^ (Module.finrank ℝ E + 1) •
    oseenKernel 1 ((√s)⁻¹ • x)) ?_
    ((lt_mem_nhds ht).mono fun s hs ↦ (oseenKernel_eq_smul_oseenKernel_one hs x).symm)
  exact (hsqrt.pow _).smul
    ((continuous_oseenKernel one_pos).continuousAt.comp (hsqrt.smul continuousAt_const))

/-- The operator bound on `O_t(x) A` by the time integrals, given a bound `|tr A| ≤ T ‖A‖`:
the heat term is absorbed using `K_t(x)/(2t) ≤ (d + 2)/4 ∫_t^∞ K_s(x)/s² ds`. -/
private theorem norm_oseenKernel_apply_le {T : ℝ}
    (hτ : ∀ A : E →L[ℝ] E, |LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)| ≤ T * ‖A‖) {t : ℝ}
    (ht : 0 < t) (x : E) (A : E →L[ℝ] E) :
    ‖oseenKernel t x A‖ ≤ ‖A‖ * ((Module.finrank ℝ E + T + 4) / 4 *
      (‖x‖ * ∫ s in Ioi t, heatKernel s x / s ^ 2) +
        ‖x‖ ^ 3 * (∫ s in Ioi t, heatKernel s x / s ^ 3) / 8) := by
  set I₂ := ∫ s in Ioi t, heatKernel s x / s ^ 2
  set I₃ := ∫ s in Ioi t, heatKernel s x / s ^ 3
  have hI : ∀ n : ℕ, 0 ≤ ∫ s in Ioi t, heatKernel s x / s ^ n := fun n =>
    integral_heatKernel_div_pow_nonneg ht.le n x
  have hK : heatKernel t x / (2 * t) ≤ (Module.finrank ℝ E + 2) / 4 * I₂ := by
    rw [← integral_heatKernel_div_sq_sub ht x]
    nlinarith [mul_nonneg (sq_nonneg ‖x‖) (hI 3)]
  have hAx : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
  have hA'x : ‖ContinuousLinearMap.adjoint A x‖ ≤ ‖A‖ * ‖x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (ContinuousLinearMap.adjoint A).le_opNorm x
  have hin : |⟪x, A x⟫| ≤ ‖A‖ * ‖x‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg A])
  have hK0 : 0 ≤ heatKernel t x / (2 * t) := div_nonneg (heatKernel_pos ht x).le (by positivity)
  have hI₂ := hI 2
  have hI₃ := hI 3
  rw [oseenKernel_apply]
  calc ‖(-(heatKernel t x / (2 * t))) • A x + (I₂ / 4) • (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • x
        + A x + ContinuousLinearMap.adjoint A x) - (I₃ / 8 * ⟪x, A x⟫) • x‖
      ≤ heatKernel t x / (2 * t) * ‖A x‖ +
          I₂ / 4 * (|LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)| * ‖x‖ + ‖A x‖ +
            ‖ContinuousLinearMap.adjoint A x‖) + I₃ / 8 * |⟪x, A x⟫| * ‖x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ ?_)) ?_)
        · rw [norm_smul, norm_neg, Real.norm_of_nonneg hK0]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          refine norm_add₃_le.trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (Module.finrank ℝ E + 2) / 4 * I₂ * (‖A‖ * ‖x‖) +
          I₂ / 4 * (T * ‖A‖ * ‖x‖ + ‖A‖ * ‖x‖ + ‖A‖ * ‖x‖) +
            I₃ / 8 * (‖A‖ * ‖x‖ ^ 2) * ‖x‖ := by
        gcongr
        exact hτ A
    _ = _ := by ring

/-- The pointwise bound at time one: `‖O_1(x)‖ ≤ C (1 + ‖x‖)^(-(d + 1))`. -/
private theorem exists_norm_oseenKernel_one_le :
    ∃ C, 0 ≤ C ∧ ∀ x : E,
      ‖oseenKernel 1 x‖ ≤ C * (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_pow_mul_integral_heatKernel_div_pow_le (E := E) le_rfl
  obtain ⟨C₃, hC₃⟩ :=
    exists_norm_pow_mul_integral_heatKernel_div_pow_le (E := E) (by norm_num : 2 ≤ 3)
  have hC₂0 : 0 ≤ C₂ := by simpa using hC₂ 0
  have hC₃0 : 0 ≤ C₃ := by simpa using hC₃ 0
  -- The trace is a continuous linear functional on the finite-dimensional space `E →L[ℝ] E`.
  let τ := traceCLM ℝ E
  have hτ : ∀ A : E →L[ℝ] E, |LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)| ≤ ‖τ‖ * ‖A‖ := fun A => by
    simpa only [τ, traceCLM_apply, Real.norm_eq_abs] using τ.le_opNorm A
  set a : ℝ := (Module.finrank ℝ E + ‖τ‖ + 4) / 4
  refine ⟨a * C₂ + C₃ / 8, by positivity, fun x => ?_⟩
  have h2 : ‖x‖ * (∫ s in Ioi 1, heatKernel s x / s ^ 2) ≤
      C₂ * (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
    simpa only [Nat.reduceMul, Nat.reduceSub, pow_one] using hC₂ x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
  refine (norm_oseenKernel_apply_le hτ one_pos x A).trans ?_
  calc ‖A‖ * (a * (‖x‖ * ∫ s in Ioi 1, heatKernel s x / s ^ 2) +
        ‖x‖ ^ 3 * (∫ s in Ioi 1, heatKernel s x / s ^ 3) / 8)
      ≤ ‖A‖ * (a * (C₂ * (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ))) +
          C₃ * (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) / 8) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (div_le_div_of_nonneg_right (hC₃ x) (by norm_num))) (norm_nonneg A)
    _ = _ := by ring

/-- **Pointwise bound on the Oseen kernel.** There is a constant `C`, independent of `t` and `x`,
such that `‖O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1))` for all `t > 0` and `x`. -/
theorem exists_norm_oseenKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E,
      ‖oseenKernel t x‖ ≤ C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_oseenKernel_one_le (E := E)
  refine ⟨C, hC0, fun t ht x => ?_⟩
  have hu : 0 < √t := sqrt_pos.2 ht
  have e1 : (√t)⁻¹ ^ (Module.finrank ℝ E + 1) =
      √t ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
    rw [rpow_neg hu.le, inv_pow, ← rpow_natCast, Nat.cast_add_one]
  have e2 : √t * (1 + ‖(√t)⁻¹ • x‖) = ‖x‖ + √t := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hu.le]
    field_simp
    ring
  -- Instance search does not find `NormSMulClass` on this doubly nested operator space, so the
  -- instance is supplied from its `NormedSpace` structure; `norm_smul` needs it.
  have : NormSMulClass ℝ ((E →L[ℝ] E) →L[ℝ] E) :=
    @NormedSpace.toNormSMulClass ℝ ((E →L[ℝ] E) →L[ℝ] E) _ _ _
  rw [oseenKernel_eq_smul_oseenKernel_one ht, norm_smul, norm_pow, norm_inv,
    Real.norm_of_nonneg hu.le]
  calc (√t)⁻¹ ^ (Module.finrank ℝ E + 1) * ‖oseenKernel 1 ((√t)⁻¹ • x)‖
      ≤ (√t)⁻¹ ^ (Module.finrank ℝ E + 1) *
          (C * (1 + ‖(√t)⁻¹ • x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ))) := by
        gcongr
        exact hC _
    _ = C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
        rw [e1, mul_left_comm, ← mul_rpow hu.le (by positivity), e2]

variable [MeasurableSpace E] [BorelSpace E]

/-- **`Lʳ` bounds on the Oseen kernel.** There is a constant `C`, independent of `t` and `r`,
such that `‖O_t‖_r ≤ C t^(-1/2 - (d/2)(1 - 1/r))` for all `t > 0` and `1 ≤ r ≤ ∞`.
At `r = 1` this is the integrability `‖O_t‖₁ ≤ C t^(-1/2)`. -/
theorem exists_eLpNorm_oseenKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃r : ℝ≥0∞⦄, 1 ≤ r →
      eLpNorm (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume ≤
        ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 - 1 / r.toReal))) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_oseenKernel_le (E := E)
  obtain ⟨M, hM, hMb⟩ := exists_eLpNorm_rpow_neg_norm_add_le (volume : Measure E)
    (s := Module.finrank ℝ E + 1) (by linarith)
  refine ⟨C₀ * M, by positivity, fun t ht r hr => ?_⟩
  -- The weight's scaling exponent at `c = √t`.
  have hexp : √t ^ ((Module.finrank ℝ E : ℝ) / r.toReal - (Module.finrank ℝ E + 1)) =
      t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 - 1 / r.toReal)) := by
    rw [sqrt_eq_rpow, ← rpow_mul ht.le]
    congr 1
    ring
  have hm : AEStronglyMeasurable (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) volume :=
    (continuous_oseenKernel ht).aestronglyMeasurable
  calc eLpNorm (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume
      ≤ eLpNorm (C₀ • fun x : E => (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ))) r volume := by
        -- Naming the codomain fixes the operator-norm topology before `hm` is checked.
        refine eLpNorm_mono_real (F := (E →L[ℝ] E) →L[ℝ] E) hm fun x => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        exact hb ht x
    _ ≤ _ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC₀, mul_assoc,
          ENNReal.ofReal_mul hC₀, ← hexp]
        gcongr
        exact hMb (sqrt_pos.2 ht) hr

/-- At every positive time the Oseen kernel lies in `Lʳ` for every `1 ≤ r ≤ ∞`. -/
theorem memLp_oseenKernel {t : ℝ} (ht : 0 < t) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume := by
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  exact (hC ht hr).trans_lt ENNReal.ofReal_lt_top

/-- **The `Lᵖ`–`L^q` estimate for `e^{tΔ} ℙ div`.** There is a constant `C`, independent of `t`,
`p`, `q` and `F`, such that, for all `t > 0`, all `1 ≤ p ≤ q ≤ ∞` and every matrix field `F`,
`‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`. The endpoints `p = 1` and `q = ∞` are
included, although for `d ≥ 2` the Leray projection alone is unbounded there. -/
theorem exists_eLpNorm_oseenKernel_convolution_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃p q : ℝ≥0∞⦄, 1 ≤ p → p ≤ q →
      ∀ ⦃F : E → E →L[ℝ] E⦄, AEStronglyMeasurable F volume →
        eLpNorm (convolution (𝕜 := ℝ) (oseenKernel t) F
            (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume) q volume ≤
          ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 *
            (1 / p.toReal - 1 / q.toReal))) * eLpNorm F p volume := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  refine ⟨C, hC, fun t ht p q hp hpq F hF => ?_⟩
  -- Young's inequality with the exponent `r` given by `1/r + 1/p = 1 + 1/q`.
  obtain ⟨hr, hrp, he⟩ := ENNReal.inv_one_add_inv_sub_inv_spec hp hpq
  set r : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹
  -- The spaces are named, and the kernel's measurability is elaborated last, because unifying
  -- the operator-norm topology with the topology of the operator space needs them fixed first.
  have h := eLpNorm_convolution_le_of_inv_add_inv_eq (𝕜 := ℝ) (μ := volume)
    (E := (E →L[ℝ] E) →L[ℝ] E) (E' := E →L[ℝ] E) (F := E)
    (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) hr hp hrp
    (by exact (continuous_oseenKernel ht).aestronglyMeasurable) hF
  calc _ ≤ _ := h
    _ ≤ 1 * ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 *
          (1 - 1 / r.toReal))) * eLpNorm F p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
        · exact hb ht hr
    _ = _ := by rw [one_mul, he]

end Kernel

end TauCeti
