/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.Convex.Legendre.Regularity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Power Hamiltonians and loss of second derivatives under Legendre duality

The Legendre transform exchanges the normalized powers of the norm with conjugate exponents.
In particular the smooth strictly convex Hamiltonian `p ↦ p ^ 4 / 4` on the line has transform
`q ↦ 3 / 4 * |q| ^ (4 / 3 : ℝ)`. This function is continuously differentiable everywhere,
but the Hessian criterion
`StrictConvexOn.contDiffAt_legendreTransformToReal_iff_of_superlinear` detects the loss of
twice continuous differentiability precisely at zero.
-/

public section

namespace TauCeti

open Set Filter
open scoped Gradient InnerProductSpace

/-- The Legendre transform exchanges normalized powers of the norm with Hölder conjugate
exponents. This formula also holds in incomplete real inner product spaces. -/
theorem _root_.Real.HolderConjugate.legendreTransformToReal_norm_rpow_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r s : ℝ}
    (hrs : r.HolderConjugate s) (q : E) :
    legendreTransformToReal (fun p : E ↦ ‖p‖ ^ r / r) q = ‖q‖ ^ s / s := by
  -- Choose a point parallel to q at which Young's inequality is an equality.
  let p := (‖q‖ ^ (s - 1) / ‖q‖) • q
  have hradius : ‖q‖ * (‖q‖ ^ (s - 1) / ‖q‖) = ‖q‖ ^ (s - 1) := by
    by_cases hq : q = 0
    · simp [hq, Real.zero_rpow hrs.symm.sub_one_ne_zero]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.2 hq)
  have hp : ‖p‖ = ‖q‖ ^ (s - 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm, hradius]
  have hpair : ⟪p, q⟫_ℝ = ‖p‖ * ‖q‖ := by
    rw [inner_eq_norm_mul_iff_real, hp, smul_smul, hradius]
  have heq : ⟪p, q⟫_ℝ - ‖p‖ ^ r / r = ‖q‖ ^ s / s := by
    rw [hpair, sub_eq_iff_eq_add', Real.young_inequality_eq_iff_of_nonneg
      (norm_nonneg p) (norm_nonneg q) hrs, hp, ← Real.rpow_mul (norm_nonneg q),
      hrs.symm.sub_one_mul_conj]
  have hmax : IsMaxOn (fun z ↦ ⟪z, q⟫_ℝ - ‖z‖ ^ r / r) univ p := by
    refine isMaxOn_univ_iff.2 fun z ↦ ?_
    rw [heq, sub_le_iff_le_add']
    exact (real_inner_le_norm z q).trans
      (Real.young_inequality_of_nonneg (norm_nonneg z) (norm_nonneg q) hrs)
  exact hmax.legendreTransformToReal_eq.trans heq

/-- The real Legendre transform of the normalized quartic on the line. -/
@[simp↓]
theorem legendreTransformToReal_pow_four_div_four (q : ℝ) :
    legendreTransformToReal (fun p : ℝ ↦ p ^ 4 / 4) q = 3 / 4 * |q| ^ (4 / 3 : ℝ) := by
  have h : Real.HolderConjugate 4 (4 / 3) := by norm_num [Real.holderConjugate_iff]
  have heq := h.legendreTransformToReal_norm_rpow_div q
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)] at heq
  rw [heq]
  ring

/-- The normalized quartic has a continuously differentiable transform. -/
theorem contDiff_legendreTransformToReal_pow_four_div_four :
    ContDiff ℝ 1 (legendreTransformToReal (fun p : ℝ ↦ p ^ 4 / 4)) := by
  rw [funext legendreTransformToReal_pow_four_div_four]
  refine contDiff_const.mul ?_
  simpa only [Real.norm_eq_abs, Nat.cast_one] using
    contDiff_norm_rpow_of_lt (E := ℝ) (k := 1) (p := 4 / 3) (by norm_num)

/-- The transform of the normalized quartic is twice continuously differentiable exactly
away from zero. Strict convexity alone does not ensure a `C²` transform. -/
theorem contDiffAt_legendreTransformToReal_pow_four_div_four_iff (q : ℝ) :
    ContDiffAt ℝ 2 (legendreTransformToReal (fun p : ℝ ↦ p ^ 4 / 4)) q ↔ q ≠ 0 := by
  let H : ℝ → ℝ := fun p ↦ p ^ 4 / 4
  have h₂ : ContDiff ℝ 2 H := by unfold H; fun_prop
  have hd := h₂.differentiable (by decide)
  have hg : ∇ H = fun p ↦ p ^ 3 := by
    funext p
    rw [gradient_eq_deriv', deriv_div_const, deriv_pow_field]
    norm_num
  have hc : StrictConvexOn ℝ univ H := by
    apply StrictMono.strictConvexOn_univ_of_deriv h₂.continuous
    have he : deriv H = ∇ H := funext fun _ ↦ gradient_eq_deriv'.symm
    rw [he, hg]
    exact Odd.strictMono_pow (by decide)
  have hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact ℝ) atTop := by
    have h := (tendsto_pow_div_pow_atTop_atTop (p := 4) (q := 1) (by decide)).comp
      (tendsto_norm_cocompact_atTop (E := ℝ))
    simpa only [H, Function.comp_def, pow_one, Real.norm_eq_abs,
      Even.pow_abs (by decide : Even 4), div_right_comm _ (4 : ℝ)] using
        h.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  let p := ∇ (legendreTransformToReal H) q
  have hp : p ^ 3 = q := by
    rw [← congrFun hg p]
    exact hc.rightInverse_gradient_legendreTransformToReal_of_superlinear hs hd q
  have hzero : q ≠ 0 ↔ p ≠ 0 := by rw [← hp]; simp
  -- The Hessian at the primal point is multiplication by 3p².
  rw [hc.contDiffAt_legendreTransformToReal_iff_of_superlinear hs hd le_rfl h₂.contDiffAt, hzero]
  rw [← fderiv_gradient, hg, ← toSpanSingleton_deriv,
    ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
  norm_num [deriv_pow_field, p]

end TauCeti
