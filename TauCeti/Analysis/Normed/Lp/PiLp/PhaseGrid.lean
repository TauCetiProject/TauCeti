/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Complex.RootsOfUnity.Norming
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex ℓ¹ embeddings by phase grids

For `J ≥ 3`, the `J`-th roots of unity give an embedding of complex ℓ¹ in dimension
`n + 1` into a supremum space with exactly `J ^ n` coordinates. The coordinate
indexed by `k : Fin n → Fin J` is `x 0 + ∑ i, ω ^ (k i : ℕ) * x i.succ`, where
`ω = (Circle.exp (2 * π / J) : ℂ)`: the first phase is `1`, and the others range
over the `J`-th roots of unity.
The map is contractive and bounded below by `cos (π / J)`, hence has distortion
at most `sec (π / J)`. These embeddings transfer finite supremum blocks to
finite ℓ¹ blocks with arbitrarily small additional distortion.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §7.1, pp. 60–61, and §7.3, pp. 96–98.
-/

public noncomputable section

open scoped Real
open Finset

namespace TauCeti

/-- The phase-grid embedding has coordinate
`x 0 + ∑ i, ω ^ (k i : ℕ) * x i.succ` at `k : Fin n → Fin J`, where
`ω = (Circle.exp (2 * π / J) : ℂ)`. The first coefficient has phase `1`, and
the remaining coefficients are multiplied by the chosen `J`-th roots of unity. -/
def l1PhaseEmbedding (J n : ℕ) :
    PiLp 1 (fun _ : Fin (n + 1) ↦ ℂ) →L[ℂ] ((Fin n → Fin J) → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ PiLp.proj 1 _ 0 +
    ∑ i : Fin n, (Circle.exp (2 * π * k i / J) : ℂ) • PiLp.proj 1 _ i.succ

/-- The coordinates of the phase-grid embedding. -/
@[simp]
theorem l1PhaseEmbedding_apply (J n : ℕ) (x : PiLp 1 (fun _ : Fin (n + 1) ↦ ℂ))
    (k : Fin n → Fin J) :
    l1PhaseEmbedding J n x k = x 0 + ∑ i : Fin n,
      (Circle.exp (2 * π * k i / J) : ℂ) * x i.succ := by
  simp [l1PhaseEmbedding]

/-- The phase-grid embedding is contractive. -/
theorem norm_l1PhaseEmbedding_apply_le (J n : ℕ)
    (x : PiLp 1 (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖l1PhaseEmbedding J n x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro k
  rw [l1PhaseEmbedding_apply, PiLp.norm_eq_of_L1, Fin.sum_univ_succ]
  calc
    ‖x 0 + ∑ i : Fin n, (Circle.exp (2 * π * k i / J) : ℂ) * x i.succ‖ ≤
        ‖x 0‖ + ∑ i : Fin n, ‖(Circle.exp (2 * π * k i / J) : ℂ) * x i.succ‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = ‖x 0‖ + ∑ i : Fin n, ‖x i.succ‖ := by
      simp only [Complex.norm_mul, Circle.norm_coe, one_mul]

/-- A phase-grid coordinate recovers at least `cos (π / J)` times the ℓ¹ norm.
Only `J > 0` is needed for this inequality; it is a positive lower bound for `J ≥ 3`. -/
theorem cos_mul_norm_le_norm_l1PhaseEmbedding_apply {J : ℕ} (hJ : 0 < J) (n : ℕ)
    (x : PiLp 1 (fun _ : Fin (n + 1) ↦ ℂ)) :
    Real.cos (π / J) * ‖x‖ ≤ ‖l1PhaseEmbedding J n x‖ := by
  let u : Circle := Circle.exp (-Complex.arg (x 0))
  have hu : ((u : ℂ) * x 0).re = ‖x 0‖ := by
    simp only [u, Circle.coe_exp, mul_comm (Complex.exp _) (x 0),
      Complex.re_mul_exp_ofReal_mul_I_eq_norm_mul_cos, add_neg_cancel, Real.cos_zero, mul_one]
  choose k hk using fun i : Fin n ↦
    Complex.exists_cos_mul_norm_le_re_circleExp_mul ((u : ℂ) * x i.succ) hJ
  simp only [Complex.norm_mul, Circle.norm_coe, one_mul] at hk
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ hk i
  have hre : ((u : ℂ) * l1PhaseEmbedding J n x k).re = ‖x 0‖ +
      ∑ i : Fin n, ((Circle.exp (2 * π * k i / J) : ℂ) * ((u : ℂ) * x i.succ)).re := by
    rw [l1PhaseEmbedding_apply, mul_add, mul_sum, Complex.add_re, hu, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  calc
    Real.cos (π / J) * ‖x‖ ≤ ((u : ℂ) * l1PhaseEmbedding J n x k).re := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_succ, mul_add, mul_sum, hre]
      exact add_le_add (by nlinarith [Real.cos_le_one (π / J), norm_nonneg (x 0)]) hsum
    _ ≤ ‖(u : ℂ) * l1PhaseEmbedding J n x k‖ := Complex.re_le_norm _
    _ = ‖l1PhaseEmbedding J n x k‖ := by
      simp only [Complex.norm_mul, Circle.norm_coe, one_mul]
    _ ≤ ‖l1PhaseEmbedding J n x‖ := norm_le_pi_norm _ _

/-- For `J ≥ 3`, phase synthesis has inverse Lipschitz constant `sec (π / J)`.
In particular, it is injective and has closed range. -/
theorem antilipschitzWith_l1PhaseEmbedding {J : ℕ} (hJ : 3 ≤ J) (n : ℕ) :
    AntilipschitzWith (Real.toNNReal ((Real.cos (π / J))⁻¹)) (l1PhaseEmbedding J n) := by
  have hc : 0 < Real.cos (π / J) := cos_pi_div_pos (by exact_mod_cast hJ)
  apply (l1PhaseEmbedding J n).antilipschitz_of_bound
  intro x
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), le_inv_mul_iff₀ hc]
  exact cos_mul_norm_le_norm_l1PhaseEmbedding_apply (by omega) n x

/-- Complex ℓ¹ in dimension `n + 1` embeds contractively into a supremum space
with `J ^ n` coordinates, with distortion at most `sec (π / J)` for `J ≥ 3`. -/
theorem exists_continuousLinearMap_l1_fin_pi {J : ℕ} (hJ : 3 ≤ J) (n : ℕ) :
    ∃ T : PiLp 1 (fun _ : Fin (n + 1) ↦ ℂ) →L[ℂ] (Fin (J ^ n) → ℂ),
      ‖T‖ ≤ 1 ∧ AntilipschitzWith (Real.toNNReal ((Real.cos (π / J))⁻¹)) T := by
  let e : (Fin n → Fin J) ≃ Fin (J ^ n) := finFunctionFinEquiv
  -- Both `piCongrLeft'` wrappers coerce definitionally to `Equiv.piCongrLeft'`,
  -- so the isometry proof below applies to the linear map's underlying function.
  let R : ((Fin n → Fin J) → ℂ) →ₗᵢ[ℂ] (Fin (J ^ n) → ℂ) :=
    (LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) e).toLinearMap.toLinearIsometry
      (IsometryEquiv.piCongrLeft' e).isometry
  refine ⟨R.toContinuousLinearMap.comp (l1PhaseEmbedding J n), ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map, one_mul] using norm_l1PhaseEmbedding_apply_le J n x
  · simpa only [mul_one, ContinuousLinearMap.coe_comp,
      LinearIsometry.coe_toContinuousLinearMap] using
      R.isometry.antilipschitzWith.comp (antilipschitzWith_l1PhaseEmbedding hJ n)

end TauCeti
