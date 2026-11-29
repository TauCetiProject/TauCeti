/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.ComplexSymmetricCongruence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Topology.Instances.Matrix

/-!
# Analytic charts reducing a family of quadratic forms

`TauCeti.exists_bounded_analytic_quadratic_chart`: an analytic family `B x` of complex symmetric
matrices on a ball in `ℂⁿ`, bounded by `M` and with `B 0` in a compact set of nonsingular
matrices, admits an analytic chart `f` with `f 0 = 0` and `Df 0 = id`, bounded on a ball of
uniform radius, such that `(B x) (x, x) = (B 0) (f x, f x)`. The chart is `f x = R (B x) x` for the
square-root congruence `R` of `TauCeti.eventually_complex_symmetric_congr`, and the uniform radius
comes from the Cauchy estimates for `B`. Applied to the Taylor matrix of a holomorphic function
(`TauCeti.exists_bounded_analytic_taylor_matrix`), this is a holomorphic Morse lemma with uniform
bounds.
-/

public section

open Filter LinearMap Matrix Metric Set Topology

namespace TauCeti

open scoped Matrix.Norms.Operator

/-- An analytic family of quadratic forms with nonsingular value at zero can be reduced to
that value by a bounded analytic map with identity derivative. The radius and bound are uniform
for a bounded family of forms whose values at zero lie in a fixed compact nonsingular set. -/
theorem exists_bounded_analytic_quadratic_chart {n : ℕ} {K : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hK : IsCompact K) (hKdet : ∀ H ∈ K, H.det ≠ 0) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ R A : ℝ, 0 < R ∧ R ≤ r ∧ 0 ≤ A ∧
      ∀ (B : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
        AnalyticOnNhd ℂ B (Metric.ball 0 r) → (∀ x ∈ Metric.ball 0 r, ‖B x‖ ≤ M) →
        B 0 ∈ K → (∀ x ∈ Metric.ball 0 r, (B x).IsSymm) →
        ∃ f : (Fin n → ℂ) → (Fin n → ℂ), AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
          (∀ x ∈ Metric.ball 0 R, ‖f x‖ ≤ A) ∧ f 0 = 0 ∧
          fderiv ℂ f 0 = ContinuousLinearMap.id ℂ _ ∧
          ∀ x ∈ Metric.ball 0 R, (B x).toBilin' x x = (B 0).toBilin' (f x) (f x) := by
  let E := Fin n → ℂ
  let Mat := Matrix (Fin n) (Fin n) ℂ
  -- Step 1: `T` bounds `‖H⁻¹‖` on `K`, `C` bounds `‖DB‖`, and `ε` keeps `sqrtNearOne` bounded;
  -- together they fix the radius `R`.
  obtain ⟨T, hT⟩ := hK.bddAbove_image (f := fun H ↦ ‖(H : Mat)⁻¹‖)
    (fun H hH ↦ (continuous_id.continuousAt.matrix_inv (hKdet H hH)).norm.continuousWithinAt)
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball
    (E := E) (F := Mat) 1 (c := 0) (show r / 2 < r by linarith)
  let D := max 1 T * max 1 (C * M)
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (zero_lt_one.trans_le (le_max_left ..))
  have hfun : ∀ᶠ z in 𝓝 (1 : Mat), ‖sqrtNearOne Mat z‖ < ‖(1 : Mat)‖ + 1 := by
    apply continuousAt_sqrtNearOne.norm.eventually_lt continuousAt_const
    simp
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hfun
  let R := min (r / 2) (min 1 ε / D)
  have hR : 0 < R := lt_min (by positivity) (div_pos (lt_min one_pos hε) hD)
  have hRr : R ≤ r := (min_le_left ..).trans (by linarith)
  have hsub : Metric.ball (0 : E) R ⊆ Metric.ball 0 r := Metric.ball_subset_ball hRr
  refine ⟨R, (‖(1 : Mat)‖ + 1) * R, hR, hRr, by positivity, fun B hB hb hK₀ hsym ↦ ?_⟩
  let H := B 0
  have hunit := isUnit_iff_ne_zero.mpr (hKdet H hK₀)
  let Z := fun x ↦ H⁻¹ * B x
  have hZ (x : E) (hx : x ∈ Metric.ball 0 R) : ‖Z x - 1‖ < min 1 ε := by
    have hz : Z x - 1 = H⁻¹ * (B x - B 0) := by
      rw [Matrix.mul_sub, H.nonsing_inv_mul hunit]
    have hBdiff : ‖B x - B 0‖ ≤ max 1 (C * M) * ‖x‖ := by
      simpa only [sub_zero] using (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hB y (hsub hy)).differentiableAt)
        (fun y hy ↦ by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℂ)]
          exact (hC B M hB hb y
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left ..) hy))).trans
              (le_max_right ..)) (Metric.mem_ball_self hR) hx
    rw [hz]
    calc
      _ ≤ ‖H⁻¹‖ * ‖B x - B 0‖ := norm_mul_le ..
      _ ≤ max 1 T * (max 1 (C * M) * ‖x‖) := by
        gcongr
        exact (hT (mem_image_of_mem (fun H : Mat ↦ ‖H⁻¹‖) hK₀)).trans (le_max_right ..)
      _ = D * ‖x‖ := by dsimp only [D]; ring
      _ < _ := by
        have hlt := (mem_ball_zero_iff.1 hx).trans_le (min_le_right ..)
        simpa only [mul_comm D] using (lt_div_iff₀ hD).1 hlt
  -- Step 2: the chart `f x = Q x *ᵥ x` with `Q x = √((B 0)⁻¹ * B x)`, and its properties.
  let Q := fun x ↦ sqrtNearOne Mat (Z x)
  have hQ : AnalyticOnNhd ℂ Q (Metric.ball 0 R) := fun x hx ↦
    (analyticOnNhd_complex_sqrtNearOne _ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hZ x hx).trans_le (min_le_left ..))).comp
        (analyticAt_const.mul (hB x (hsub hx)))
  have hQ0 : Q 0 = 1 := by simp [Q, Z, show H⁻¹ * B 0 = 1 from H.nonsing_inv_mul hunit]
  let Aop := ((Matrix.toLin' (R := ℂ) (m := Fin n) (n := Fin n)).trans
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E))).toContinuousLinearEquiv
  let f (x : E) := Aop (Q x) x
  have hF : AnalyticOnNhd ℂ f (Metric.ball 0 R) :=
    (show DifferentiableOn ℂ f (Metric.ball 0 R) from fun x hx ↦
      ((Aop.toContinuousLinearMap.differentiableAt.comp x (hQ x hx).differentiableAt).clm_apply
        differentiableAt_id).differentiableWithinAt).analyticOnNhd_of_finiteDimensional
        Metric.isOpen_ball
  have ha (x : E) : f x = (Q x).toLin' x := rfl
  refine ⟨f, hF, ?_, by simp [f], ?_, ?_⟩
  · intro x hx
    have hmem : Z x ∈ Metric.ball 1 ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hZ x hx).trans_le (min_le_right ..)
    rw [ha, Matrix.toLin'_apply']
    exact (linfty_opNorm_mulVec _ _).trans
      (mul_le_mul (hεB hmem).le (mem_ball_zero_iff.1 hx).le
        (norm_nonneg _) (by positivity))
  · have h := (Aop.toContinuousLinearMap.differentiableAt.comp 0
      (hQ 0 (Metric.mem_ball_self hR)).differentiableAt).hasFDerivAt.clm_apply
        (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    have he := h.fderiv
    -- `he` concerns the unfolded composite, whose local name is `f`.
    change fderiv ℂ f 0 = _ at he
    rw [he]
    ext x i
    simp only [ContinuousLinearMap.comp_apply, id_eq, map_zero, add_zero,
      Function.comp_apply, hQ0]
    -- `Aop 1` is `Matrix.toLin' 1`, which acts by `mulVec`.
    change (Matrix.toLin' (1 : Mat) x) i = x i
    -- Restate the goal with the local definitions unfolded.
    change ((1 : Mat) *ᵥ x) i = x i
    rw [Matrix.one_mulVec]
  · intro x hx
    have hcon := sqrtNearOne_matrix_congr (hsym 0 (Metric.mem_ball_self hr))
      (hsym x (hsub hx)) ((hZ x hx).trans_le (min_le_left ..))
    rw [ha, ← LinearMap.BilinForm.comp_apply, Matrix.toBilin'_comp, hcon]

end TauCeti
