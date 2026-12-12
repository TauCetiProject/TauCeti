/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homothety
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Oseen kernel

On a finite-dimensional real inner product space `E` of dimension `d`, the **Oseen kernel** `O_t`
is an explicit kernel, with values in the linear maps from matrices to vectors, that is convolved
with matrix fields `F : E → E →L[ℝ] E`. The value `O_t(x) A` at a matrix `A` is built from the
Gaussian heat kernel `K_t(x)` and the two time integrals `∫_t^∞ K_s(x)/s² ds` and
`∫_t^∞ K_s(x)/s³ ds`. The formula comes from the matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, whose
symbol is `e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`.

This file defines `O_t` by its formula. It proves that `O_t` annihilates the identity matrix and
vanishes in dimension one, and that `O_t` is smooth, with the decay estimates of all its
derivatives. Since `O_t` is integrable, convolution with it is bounded from `Lᵖ` to `L^q` for all
`1 ≤ p ≤ q ≤ ∞`. This includes the endpoints where, for `d ≥ 2`, the Leray projection `ℙ` is
unbounded. These estimates drive the bilinear estimates for mild solutions of the Navier–Stokes
equations.

The results in this file do not use the Leray projection.
`TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection` proves that `O_t ⋆ F` is
`ℙ e^{tΔ} div F` when `F` and its weak divergence, taken in the second index, are in `L²`.

## Main declarations

* `TauCeti.oseenKernel`, `TauCeti.oseenKernel_apply`: the kernel and its defining formula.
* `TauCeti.oseenKernel_apply_id`: `O_t` annihilates the identity matrix, which corresponds to
  `div (φ 1) = ∇φ` and `ℙ ∇φ = 0`; `TauCeti.oseenKernel_eq_zero_of_finrank_eq_one`: on the line,
  where `ℙ = 0`, the kernel vanishes.
* `TauCeti.oseenKernel_eq_smul_oseenKernel_one`: parabolic scaling,
  `O_t(x) = t^(-(d+1)/2) O_1(x/√t)`.
* `TauCeti.contDiff_oseenKernel`, `TauCeti.isSymbolAtInfinity_oseenKernel`: `O_t` is smooth, and
  it is a symbol of order `-(d + 1)` at infinity.
* `TauCeti.continuous_oseenKernel`, `TauCeti.continuousAt_oseenKernel_time`: continuity in the
  space variable and in time.
* `TauCeti.exists_norm_iteratedFDeriv_oseenKernel_le`:
  `‖D^k O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1 + k))` for every `k`; the case `k = 0` is
  `TauCeti.exists_norm_oseenKernel_le`.
* `TauCeti.exists_eLpNorm_oseenKernel_le`: `‖O_t‖_r ≤ C t^(-1/2 - (d/2)(1 - 1/r))` for
  `1 ≤ r ≤ ∞`; at `r = 1` this is the integrability `‖O_t‖₁ ≤ C t^(-1/2)`. In particular
  `O_t ∈ Lʳ` (`TauCeti.memLp_oseenKernel`).
* `TauCeti.exists_eLpNorm_oseenKernel_convolution_le`: the `Lᵖ`–`L^q` estimate
  `‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`.

In each estimate the constant `C` is chosen for the space `E`, and for the order `k` of the
derivative, before `t`, `x`, `r`, `p`, `q` and `F`.

## Implementation notes

The time integrals of the heat kernel are symbols at infinity
(`TauCeti.isSymbolAtInfinity_integral_heatKernel_div_pow`), and the heat equation `∂ₛK_s = ΔK_s`
writes `K_t(x)/(2t)` through them (`TauCeti.integral_heatKernel_div_pow_succ_sub`); the same
identity is the cancellation in `TauCeti.oseenKernel_apply_id`. Since products of symbols add their
orders, `O_t` is a symbol of order `-(d + 1)`. At `t = 1` this bounds the derivatives by powers of
`1 + ‖x‖`, parabolic scaling gives the bounds at every time, and the `Lʳ` bounds on the weight
`(‖x‖ + √t)^(-(d + 1))` (`TauCeti.exists_eLpNorm_rpow_neg_norm_add_le`) give the `Lʳ` bounds on
`O_t`.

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

open MeasureTheory Real Set Filter Topology Bornology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Kernel

variable [FiniteDimensional ℝ E]

/-- The **Oseen kernel** `O_t(x)`, a linear map from matrices to vectors. It comes from the
matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, whose symbol is `e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`, by
moving onto this kernel the divergence in the second index, `(div F)ⱼ = ∂ₖFⱼₖ`, of a matrix field
`F : E → E →L[ℝ] E`. The value `O_t(x) A` is then the sum of `A(∇K_t(x))` and of
`∫_t^∞ ∇³K_s(x) ds` contracted with `A`. With the Gaussian `K_s` this is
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

/-- The Oseen kernel annihilates the identity matrix. This corresponds to `div (φ 1) = ∇φ` and
`ℙ ∇φ = 0` for the Leray projection `ℙ`. -/
@[simp]
theorem oseenKernel_apply_id {t : ℝ} (ht : 0 < t) (x : E) :
    oseenKernel t x (ContinuousLinearMap.id ℝ E) = 0 := by
  have h := integral_heatKernel_div_pow_succ_sub ht le_rfl x
  rw [oseenKernel_apply, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]
  set I₂ := ∫ s in Ioi t, heatKernel s x / s ^ 2
  set I₃ := ∫ s in Ioi t, heatKernel s x / s ^ 3
  have hc : -(heatKernel t x / (2 * t)) + I₂ / 4 * (Module.finrank ℝ E + 2) -
      I₃ / 8 * ‖x‖ ^ 2 = 0 := by
    rw [Nat.cast_one, pow_one] at h
    rw [mul_comm 2 t, ← div_div]
    linear_combination h / 2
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

/-- Rescaling both space and time of the Oseen kernel gives its spatial homogeneity of
degree `-(dim E + 1)`. -/
theorem oseenKernel_sq_mul_smul {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : E) :
    oseenKernel (r ^ 2 * t) (r • x) =
      r⁻¹ ^ (Module.finrank ℝ E + 1) • oseenKernel t x := by
  rw [oseenKernel_eq_smul_oseenKernel_one (mul_pos (sq_pos_of_pos hr) ht),
    oseenKernel_eq_smul_oseenKernel_one ht, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le,
    mul_inv_rev, mul_pow, smul_smul]
  simp [smul_smul, hr.ne', mul_comm]

/-- **The Oseen kernel is smooth** in the space variable at every positive time. -/
theorem contDiff_oseenKernel {t : ℝ} (ht : 0 < t) {n : ℕ∞} :
    ContDiff ℝ n (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) := by
  refine contDiff_clm_apply_iff.2 fun A => ?_
  simp only [oseenKernel_apply]
  have h2 := contDiff_integral_heatKernel_div_pow (E := E) ht le_rfl (k := n)
  have h3 := contDiff_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3) (k := n)
  have hK := contDiff_heatKernel (E := E) (k := n) t
  have hin : ContDiff ℝ n fun x => ⟪x, A x⟫ := contDiff_id.inner ℝ A.contDiff
  have hadj : ContDiff ℝ n (ContinuousLinearMap.adjoint A) := ContinuousLinearMap.contDiff _
  fun_prop

/-- The Oseen kernel is continuous in the space variable at every positive time. -/
theorem continuous_oseenKernel {t : ℝ} (ht : 0 < t) :
    Continuous (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) :=
  (contDiff_oseenKernel ht (n := 0)).continuous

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

/-- **The Oseen kernel is a symbol of order `-(d + 1)` at infinity**: for `t > 0`, its `j`-th
derivative is `O(‖x‖^(-(d + 1) - j))` as `x → ∞`, for every `j`. -/
theorem isSymbolAtInfinity_oseenKernel {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IsSymbolAtInfinity k (-(Module.finrank ℝ E + 1 : ℝ))
      (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have h2 := isSymbolAtInfinity_integral_heatKernel_div_pow (E := E) ht le_rfl k
  have h3 := isSymbolAtInfinity_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3) k
  have e2 : -(d + 2 * (2 : ℕ) - 2) = -(d + 1) - 1 := by push_cast; ring
  have e3 : -(d + 2 * (3 : ℕ) - 2) = -(d + 1) - 3 := by push_cast; ring
  rw [← hd, e2] at h2
  rw [← hd, e3] at h3
  have hid := (ContinuousLinearMap.id ℝ E).isSymbolAlong (l := cobounded E) (n := k)
  -- The heat equation writes the heat term through the two time integrals.
  have hK : IsSymbolAtInfinity k (-(d + 1) - 1) fun x : E => -(heatKernel t x / (2 * t)) := by
    have hsq := (hid.bilinear hid (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).mul h3
    have e : 1 + 1 + (-(d + 1) - 3) = -(d + 1) - 1 := by ring
    rw [e] at hsq
    convert (hsq.const_smul (1 / 8 : ℝ)).sub (h2.const_smul ((d + 2) / 4)) using 1
    ext x
    have hx : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    have h := integral_heatKernel_div_pow_succ_sub ht le_rfl x
    rw [Nat.cast_one, pow_one, ← hd] at h
    simp only [smul_eq_mul, ContinuousLinearMap.id_apply, hx]
    rw [mul_comm 2 t, ← div_div, ← h]
    ring
  let ev : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  let M : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E →L[ℝ] E) E (traceCLM ℝ E) + ev +
      ((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) (E →L[ℝ] E) E).flip
        (starL' ℝ).toContinuousLinearMap).comp ev
  let B : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) E ℝ).flip.comp ev).flip.comp
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  -- Scalars multiply `x` before the linear maps act, and the value spaces are named, because
  -- instance search fails on the nested operator space `(E →L[ℝ] E) →L[ℝ] E`.
  have hev := IsSymbolAlong.continuousLinearMap_comp (G := (E →L[ℝ] E) →L[ℝ] E)
    (hK.smul hid) ev
  have hM := IsSymbolAlong.continuousLinearMap_comp (G := (E →L[ℝ] E) →L[ℝ] E)
    ((h2.const_smul (1 / 4 : ℝ)).smul hid) M
  have hB := IsSymbolAlong.bilinear (F := (E →L[ℝ] E) →L[ℝ] ℝ) (G := E)
    (H := (E →L[ℝ] E) →L[ℝ] E) (hid.bilinear hid B) ((h3.const_smul (1 / 8 : ℝ)).smul hid)
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E →L[ℝ] E) E)
  have e : 1 + 1 + (-(d + 1) - 3 + 1) = -(d + 1) := by ring
  rw [sub_add_cancel] at hev hM
  rw [e] at hB
  have h := (hev.add hM).sub hB
  convert h using 1
  ext x A
  simp [oseenKernel_apply, ev, M, B, ContinuousLinearMap.star_eq_adjoint, div_eq_inv_mul,
    mul_smul]

/-- **Pointwise bounds on the derivatives of the Oseen kernel.** For every `k` there is a constant
`C`, independent of `t` and `x`, such that `‖D^k O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1 + k))` for all
`t > 0` and `x`. -/
theorem exists_norm_iteratedFDeriv_oseenKernel_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ k (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) x‖ ≤
        C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 + k : ℝ)) := by
  have hO := contDiff_oseenKernel (E := E) one_pos (n := k)
  obtain ⟨C, hC⟩ :=
    (isSymbolAtInfinity_oseenKernel (E := E) one_pos k).exists_norm_iteratedFDeriv_le hO le_rfl
  refine ⟨C, by simpa using (norm_nonneg _).trans (hC 0), fun t ht x => ?_⟩
  have hscale (y : E) : oseenKernel t y =
      √t ^ (-(Module.finrank ℝ E + 1 : ℝ)) • oseenKernel 1 ((√t)⁻¹ • y) := by
    rw [oseenKernel_eq_smul_oseenKernel_one ht, rpow_neg (sqrt_nonneg t), inv_pow]
    norm_cast
  rw [neg_add']
  exact norm_iteratedFDeriv_le_of_eq_rpow_smul_comp_smul (sqrt_pos.2 ht) hscale (hC _)

/-- **Pointwise bound on the Oseen kernel.** There is a constant `C`, independent of `t` and `x`,
such that `‖O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1))` for all `t > 0` and `x`. -/
theorem exists_norm_oseenKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E,
      ‖oseenKernel t x‖ ≤ C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  simpa using exists_norm_iteratedFDeriv_oseenKernel_le (E := E) 0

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
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne').2
    ((hC ht hr).trans_lt ENNReal.ofReal_lt_top)

/-- **The `Lᵖ`–`L^q` estimate for convolution with the Oseen kernel.** There is a constant
`C`, independent of `t`, `p`, `q` and `F`, such that, for all `t > 0`, all `1 ≤ p ≤ q ≤ ∞` and
every almost everywhere strongly measurable matrix field `F`,
`‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`. The endpoints `p = 1` and `q = ∞` are
included, although for `d ≥ 2` the Leray projection is unbounded on `L¹` and on `L^∞`. -/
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
