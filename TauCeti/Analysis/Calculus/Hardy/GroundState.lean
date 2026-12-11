/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Divergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Algebra.Support

/-!
# The ground state identity for Hardy's inequality

Let `E` be a real inner product space of dimension `n` and `b = (n - 2) / 2`. Away from the
origin the function `ω = ‖x‖ ^ (-b)` solves `-Δω = b² ω / ‖x‖²`: it is the ground state of the
Hardy operator `-Δ - b² / ‖x‖²`. Writing a function `u` with compact support away from the origin as
`u = ‖x‖ ^ (-b) v` and integrating the cross term by parts gives the *ground state identity*

`∫ ‖∇u‖² - b² ∫ u² / ‖x‖² = ∫ ‖x‖ ^ (2 - n) ‖∇(‖x‖ ^ b u)‖²`

against every additive Haar measure (`TauCeti.groundState_identity`). Its right-hand side is
nonnegative, so it is an identity form of Hardy's inequality `b² ∫ u² / ‖x‖² ≤ ∫ ‖∇u‖²` with an
explicit remainder.

The proof is pointwise followed by one integration by parts. For every real `b` and `x ≠ 0`,

`‖x‖ ^ (-2b) ‖D(‖x‖ ^ b u)‖² = ‖Du‖² + b ‖x‖ ^ (-2) D(u²)(x) x + b² ‖x‖ ^ (-2) u²`,

and the divergence of the field `‖x‖ ^ (-2) x` is `(n - 2) ‖x‖ ^ (-2)`, so the middle term
integrates to `-(n - 2) b ∫ u² / ‖x‖² = -2b² ∫ u² / ‖x‖²`
(`TauCeti.integral_norm_rpow_mul_fderiv_apply_self`).

## Main results

* `TauCeti.norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul`: the pointwise identity above.
* `TauCeti.groundState_identity`: the ground state identity.

## References

* R. L. Frank, *Sobolev inequalities and uncertainty principles in mathematical physics, part I*,
  lecture notes, LMU Munich, 2011, Lemma 1.5 and the proof of Theorem 1.4: the ground state
  substitution `u = ω v` for a positive solution `ω` of `-Δω + Vω = 0`, here
  `ω = ‖x‖ ^ (-(n - 2) / 2)` and `V = -((n - 2) / 2)² / ‖x‖²`.
-/

public section

namespace TauCeti

open MeasureTheory Module InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The pointwise ground state identity.** For every real `b`, a function `u` differentiable
at a point `x ≠ 0` satisfies
`‖x‖ ^ (-2b) ‖D(‖x‖ ^ b u)(x)‖² = ‖Du(x)‖² + b ‖x‖ ^ (-2) D(u²)(x) x + b² ‖x‖ ^ (-2) u(x)²`. -/
theorem norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) (b : ℝ) :
    ‖x‖ ^ (-(2 * b)) * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x‖ ^ 2 =
      ‖fderiv ℝ u x‖ ^ 2 + b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) +
        b ^ 2 * (‖x‖ ^ (-2 : ℝ) * u x ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- the gradient of `u` at `x`, and that of `‖x‖ ^ b u` in terms of it
  set g := (toDual ℝ E).symm (fderiv ℝ u x) with hg
  have hgv (v : E) : ⟪g, v⟫ = fderiv ℝ u x v := toDual_symm_apply
  have hL : fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x =
      toDual ℝ E (‖x‖ ^ b • g + (u x * (b * ‖x‖ ^ (b - 2))) • x) := by
    rw [fderiv_fun_mul (hasFDerivAt_norm_rpow_of_ne b hx).differentiableAt hu,
      (hasFDerivAt_norm_rpow_of_ne b hx).fderiv]
    ext v
    simp [hgv]
    ring
  have hsq : fderiv ℝ (fun y ↦ u y ^ 2) x x = 2 * u x * fderiv ℝ u x x := by
    rw [(hu.hasFDerivAt.pow 2).fderiv]
    simp
  have h₁ : ‖x‖ ^ (-(2 * b)) = ((‖x‖ ^ b) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, mul_comm, Real.rpow_mul hr.le, Real.rpow_two]
  have h₂ : ‖x‖ ^ (b - 2) = ‖x‖ ^ b / ‖x‖ ^ 2 := by rw [Real.rpow_sub hr, Real.rpow_two]
  have h₃ : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  rw [hL, LinearIsometryEquiv.norm_map, hsq, ← hgv, h₁, h₂, h₃,
    show ‖fderiv ℝ u x‖ = ‖g‖ by simp [hg], ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq g]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x g, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **The ground state identity.** For a real `C¹` function `u` with compact support away from
the origin of an inner product space of dimension `n`,
`∫ ‖∇u‖² - ((n - 2) / 2)² ∫ u² / ‖x‖² = ∫ ‖x‖ ^ (2 - n) ‖∇(‖x‖ ^ ((n - 2) / 2) u)‖²`
against every additive Haar measure. -/
theorem groundState_identity {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : E) ∉ tsupport u) :
    (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) -
        (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ =
      ∫ x, ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) *
        ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (((finrank ℝ E : ℝ) - 2) / 2) * u y) x‖ ^ 2 ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set b : ℝ := (n - 2) / 2 with hb
  have hne {x : E} (hx : x ∈ tsupport u) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hdu := hu.differentiable one_ne_zero
  have hsub : tsupport (fun y ↦ u y ^ 2) ⊆ tsupport u :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u
  have hpt (x : E) : ‖x‖ ^ (2 - n) * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x‖ ^ 2 =
      ‖fderiv ℝ u x‖ ^ 2 + b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) +
        b ^ 2 * (‖x‖ ^ (-2 : ℝ) * u x ^ 2) := by
    by_cases hx : x ∈ tsupport u
    · rw [show 2 - n = -(2 * b) by rw [hb]; ring]
      exact norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul (hdu x) (hne hx) b
    · have h₁ : x ∉ tsupport fun y ↦ ‖y‖ ^ b * u y := fun h ↦ hx (tsupport_mul_subset_right h)
      simp [fderiv_of_notMem_tsupport ℝ h₁, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h), image_eq_zero_of_notMem_tsupport hx]
  -- integrability of the three terms
  have hint (s : ℝ) {g : E → ℝ} (hg : Continuous g) (hgu : ∀ x ∉ tsupport u, g x = 0) :
      Integrable (fun x ↦ ‖x‖ ^ s * g x) μ := by
    have hgs : tsupport g ⊆ {0}ᶜ := fun x hx ↦ hne <|
      closure_minimal (fun y hy ↦ not_imp_comm.1 (hgu y) hy) (isClosed_tsupport u) hx
    have hcont : Continuous fun x ↦ ‖x‖ ^ s * g x := by
      simpa only [smul_eq_mul] using hg.smul_of_continuousOn_of_tsupport_subset hgs
        fun x hx ↦ (contDiffAt_norm_rpow_of_ne (n := 0) s hx).continuousAt.continuousWithinAt
    exact hcont.integrable_of_hasCompactSupport
      (hc.mono' (Function.support_subset_iff'.2 fun x hx ↦ by simp [hgu x hx]))
  have hA : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (hc.mono' (Function.support_subset_iff'.2 fun x hx ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hx]))
  have hu2 : ContDiff ℝ 1 fun y ↦ u y ^ 2 := hu.pow 2
  have hB : Integrable (fun x ↦ ‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) μ :=
    hint (-2) ((hu2.continuous_fderiv one_ne_zero).clm_apply continuous_id)
    fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h)]
  have hC : Integrable (fun x ↦ ‖x‖ ^ (-2 : ℝ) * u x ^ 2) μ :=
    hint (-2) (hu.continuous.pow 2) fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- the cross term integrates by parts against the field `‖x‖ ^ (-2) x`
  have hrad := integral_norm_rpow_mul_fderiv_apply_self (μ := μ) (-2) hu2
    (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)) fun h ↦ h0 (hsub h)
  have hC' : ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ = ∫ x, ‖x‖ ^ (-2 : ℝ) * u x ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp [Real.rpow_neg (norm_nonneg x), div_eq_inv_mul])
  have hAB : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 +
      b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x)) μ := hA.add (hB.const_mul b)
  simp_rw [hpt]
  rw [integral_add hAB (hC.const_mul _), integral_add hA (hB.const_mul b),
    integral_const_mul, integral_const_mul, hrad, hC', hb]
  ring

end TauCeti
