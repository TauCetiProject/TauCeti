/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection
public import TauCeti.NumericalAnalysis.Parabolic.ThetaScheme

import TauCeti.Analysis.Calculus.Deriv.IncrementLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Error of the backward Euler Galerkin method

Let `u` be a strong solution of the abstract parabolic problem
`⟪ι u', ι v⟫ + a(u, v) = ⟪f, ι v⟫` on nonnegative time (`TauCeti.PDE.IsStrongSolution`), and `U`
the backward Euler approximation in a finite-dimensional trial space `S` with time step `k`: the
θ-scheme with `θ = 1` and forcing `f ((n + 1) k)` (`TauCeti.IsThetaSchemeSolution`). With `Ru t`
and `Rdu t` the Ritz projections of `u t` and `u'(t)` onto `S`, and `u2` the second time
derivative of `ι ∘ u`, the error at the time `n k` is bounded by the initial error against the
Ritz projection, the Ritz defect at `n k`, the integrated Ritz defect of `u'` and the time
discretization error:

`‖ι (U n - u (n k))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru (n k) - u (n k))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`  + k ∫₀^{nk} ‖u2‖`

(`TauCeti.backwardEuler_error_le`). This is the fully discrete counterpart of
`TauCeti.semidiscrete_error_le`, with the additional term of first order in `k`.

## Main results

* `TauCeti.IsThetaSchemeSolution.norm_succ_le`, `TauCeti.IsThetaSchemeSolution.norm_le_add_sum`:
  stability of the backward Euler method for a form that is nonnegative on the trial space,
  `‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k ∑_{j < n} ‖F j‖`.
* `TauCeti.PDE.IsStrongSolution.isThetaSchemeSolution_of_isRitzProjection`: the Ritz projections
  of a strong solution at the time steps solve the backward Euler method with a defect forcing.
* `TauCeti.backwardEuler_error_le`: the error bound.

## Proof route

The error is split as `U n - u (n k) = θ n + (Ru (n k) - u (n k))` with `θ n = U n - Ru (n k)`.
By Galerkin orthogonality and the equation of `u` at `(n + 1) k`, `θ` solves the backward Euler
method with forcing `-k⁻¹ D n`, where
`D n = ι (Ru ((n + 1) k) - Ru (n k)) - k ι u'((n + 1) k)`, and stability bounds `‖ι (θ n)‖` by
`‖ι (θ 0)‖ + ∑_{j < n} ‖D j‖`. Each `D j` is the increment of the Ritz defect `ι (Ru - u)` over
`[j k, (j + 1) k]`, at most `∫ ‖ι (Rdu - u')‖` there
(`TauCeti.eNorm_sub_le_lintegral_eNorm_deriv_right`), plus the Taylor remainder of `ι ∘ u` at the
right end point, at most `k ∫ ‖u2‖` there (`TauCeti.eNorm_sub_sub_smul_le_mul_lintegral`).

All bounds are in `ℝ≥0∞`, with lower Lebesgue integrals, so they need no integrability or
measurability of the Ritz defect or of `u2`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.5 and its proof, (1.47)–(1.52), pp. 14–15.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V} {k : ℝ} {F : ℕ → H}
  {U : ℕ → V}

/-! ### Stability -/

/-- **Stability of one backward Euler step.** If the form `a` is nonnegative on the trial space
and `0 ≤ k`, a step of the backward Euler method increases the pivot norm by at most `k ‖F n‖`:
`‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k ‖F n‖`. -/
theorem IsThetaSchemeSolution.norm_succ_le (h : IsThetaSchemeSolution ι a S 1 k F U)
    (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k * ‖F n‖ := by
  -- Test the step with `χ = U (n + 1)` and drop the nonnegative term `k a(U (n + 1), U (n + 1))`.
  have h1 := h.inner_add_eq n (h.mem (n + 1))
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := mul_nonneg hk (hnn _ (h.mem (n + 1)))
  have h3 := real_inner_le_norm (ι (U n)) (ι (U (n + 1)))
  have h4 := mul_le_mul_of_nonneg_left (real_inner_le_norm (F n) (ι (U (n + 1)))) hk
  have hsq : ‖ι (U (n + 1))‖ * ‖ι (U (n + 1))‖ ≤
      (‖ι (U n)‖ + k * ‖F n‖) * ‖ι (U (n + 1))‖ := by
    nlinarith
  rcases (norm_nonneg (ι (U (n + 1)))).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right hsq h0

/-- **Stability of the backward Euler method.** If the form `a` is nonnegative on the trial space
and `0 ≤ k`, then `‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k ∑_{j < n} ‖F j‖`. -/
theorem IsThetaSchemeSolution.norm_le_add_sum (h : IsThetaSchemeSolution ι a S 1 k F U)
    (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k * ∑ j ∈ Finset.range n, ‖F j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [h.norm_succ_le hnn hk n]

/-! ### The Ritz projections of a strong solution -/

namespace PDE

/-- The Ritz projections `Ru (n k)` of a strong solution `u` at the time steps solve the backward
Euler method with forcing `f ((n + 1) k) + k⁻¹ ι (Ru ((n + 1) k) - Ru (n k)) - ι u'((n + 1) k)`:
the forcing of `u` corrected by the difference between the difference quotient of the Ritz
projections and the derivative of `u`. -/
theorem IsStrongSolution.isThetaSchemeSolution_of_isRitzProjection {f : ℝ → H} {u Ru : ℝ → V}
    (hu : IsStrongSolution ι a f (Ici 0) u) (hk : 0 < k)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection a S (u t) (Ru t)) :
    IsThetaSchemeSolution ι a S 1 k
      (fun n ↦ f ((n + 1) * k) + k⁻¹ • ι (Ru ((n + 1) * k) - Ru (n * k)) -
        ι (derivWithin u (Ici 0) ((n + 1) * k)))
      (fun n ↦ Ru (n * k)) := by
  have hmem (n : ℕ) : (n : ℝ) * k ∈ Ici (0 : ℝ) := mul_nonneg n.cast_nonneg hk.le
  refine isThetaSchemeSolution_one_iff.2 ⟨fun n ↦ (hR _ (hmem n)).mem, fun n χ hχ ↦ ?_⟩
  have h1 := (hR _ (hmem (n + 1))).apply_eq χ hχ
  have h2 := hu.equation _ (hmem (n + 1)) χ
  push_cast at h1 h2 ⊢
  rw [h1, inner_sub_left, inner_add_left, real_inner_smul_left, mul_sub, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  linear_combination k * h2

end PDE

open PDE

/-! ### The error bound -/

variable {f : ℝ → H} {u Ru Rdu : ℝ → V} {u2 : ℝ → H}

/-- The defect of one backward Euler step, `ι (Ru t - Ru s) - (t - s) ι u'(t)` on `[s, t]`, is
the increment of the Ritz defect `ι (Ru - u)` plus the Taylor remainder of `ι ∘ u` at `t`. -/
private theorem eNorm_defect_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) (hu : IsStrongSolution ι a f (Ici 0) u)
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection a S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection a S (derivWithin u (Ici 0) t) (Rdu t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖ι (Ru t - Ru s) - (t - s) • ι (derivWithin u (Ici 0) t)‖ₑ ≤
      (∫⁻ x in Icc s t, ‖ι (Rdu x - derivWithin u (Ici 0) x)‖ₑ) +
        ENNReal.ofReal (t - s) * ∫⁻ x in Icc s t, ‖u2 x‖ₑ := by
  have hsub : Icc s t ⊆ Ici 0 := fun x hx ↦ hs.trans hx.1
  have hud (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) x :=
    (hu.differentiableOn x hx).hasDerivWithinAt
  -- The Ritz defect `ι (Ru - u)` has derivative `ι (Rdu - u')`.
  have hρ (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun y ↦ ι (Ru y - u y))
      (ι (Rdu x - derivWithin u (Ici 0) x)) (Ici 0) x :=
    ι.hasFDerivAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hud x hx) (hRd x hx) hx).sub (hud x hx))
  have h1 := eNorm_sub_le_lintegral_eNorm_deriv_right hst
    (fun x hx ↦ (hρ x (hsub hx)).continuousWithinAt.mono hsub)
    (fun x hx ↦ (hρ x (hsub (Ioo_subset_Icc_self hx))).mono
      fun y hy ↦ (hs.trans hx.1.le).trans (le_of_lt hy))
  have h2 := eNorm_sub_sub_smul_le_mul_lintegral hst
    (fun x hx ↦ (ι.hasFDerivAt.comp_hasDerivWithinAt x (hud x (hsub hx))).mono hsub)
    (fun x hx ↦ (hu2 x (hsub hx)).mono hsub)
  calc ‖ι (Ru t - Ru s) - (t - s) • ι (derivWithin u (Ici 0) t)‖ₑ =
        ‖(ι (Ru t - u t) - ι (Ru s - u s)) +
          (ι (u t) - ι (u s) - (t - s) • ι (derivWithin u (Ici 0) t))‖ₑ := by
        simp only [map_sub]
        congr 1
        abel
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add h1 h2)

/-- **Error of the backward Euler Galerkin method.** Let `a` be nondegenerate and nonnegative on
the finite-dimensional trial space `S`, `k > 0`, `u` a strong solution on nonnegative time, `u2`
the second time derivative of `ι ∘ u`, and `U` the backward Euler approximation with forcing
`f ((n + 1) k)`. With Ritz projections `Ru t` of `u t` and `Rdu t` of `u'(t)`, the error
`‖ι (U n - u (n k))‖` is at most
`‖ι (U 0 - Ru 0)‖ + ‖ι (Ru (n k) - u (n k))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖ + k ∫₀^{nk} ‖u2‖`. Both
hypotheses on `a` hold when `a(χ, χ) > 0` for `χ ∈ S \ {0}`. -/
theorem backwardEuler_error_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 < k)
    (hu : IsStrongSolution ι a f (Ici 0) u)
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hU : IsThetaSchemeSolution ι a S 1 k (fun n ↦ f ((n + 1) * k)) U)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection a S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection a S (derivWithin u (Ici 0) t) (Rdu t)) (n : ℕ) :
    ‖ι (U n - u (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal k * ∫⁻ s in Icc 0 (n * k), ‖u2 s‖ₑ := by
  -- `θ j = U j - Ru (j k)` solves backward Euler with forcing `-k⁻¹ D j`, where `D j` is the
  -- defect of the step from `j k` to `(j + 1) k`.
  set D : ℕ → H := fun j ↦ ι (Ru ((j + 1) * k) - Ru (j * k)) -
    k • ι (derivWithin u (Ici 0) ((j + 1) * k)) with hD
  have hθ : ‖ι (U n - Ru (n * k))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ∑ j ∈ Finset.range n, ‖D j‖ := by
    convert (hU.sub (hu.isThetaSchemeSolution_of_isRitzProjection hk hR)).norm_le_add_sum
      hnn hk.le n using 3
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← norm_smul_of_nonneg hk.le, ← norm_neg, hD]
      congr 1
      simp only [Pi.sub_apply, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      abel
  -- Each defect is bounded on its own time interval.
  have hDle (j : ℕ) : ‖D j‖ₑ ≤
      (∫⁻ x in Icc (j * k) ((j + 1) * k), ‖ι (Rdu x - derivWithin u (Ici 0) x)‖ₑ) +
        ENNReal.ofReal k * ∫⁻ x in Icc (j * k) ((j + 1) * k), ‖u2 x‖ₑ := by
    have h := eNorm_defect_le hnd hu hu2 hR hRd (mul_nonneg j.cast_nonneg hk.le)
      (by nlinarith : (j : ℝ) * k ≤ (j + 1) * k)
    rwa [show (j + 1 : ℝ) * k - j * k = k by ring] at h
  have hθe : ‖ι (U n - Ru (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ∑ j ∈ Finset.range n, ‖D j‖ₑ := by
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _,
      ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hθ
  calc ‖ι (U n - u (n * k))‖ₑ = ‖ι (U n - Ru (n * k)) + ι (Ru (n * k) - u (n * k))‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ := eNorm_add_le _ _
    _ ≤ ‖ι (U 0 - Ru 0)‖ₑ + (∑ j ∈ Finset.range n,
          ((∫⁻ x in Icc (j * k) ((j + 1) * k), ‖ι (Rdu x - derivWithin u (Ici 0) x)‖ₑ) +
            ENNReal.ofReal k * ∫⁻ x in Icc (j * k) ((j + 1) * k), ‖u2 x‖ₑ)) +
          ‖ι (Ru (n * k) - u (n * k))‖ₑ := by
        gcongr
        exact hθe.trans (by gcongr with j; exact hDle j)
    _ = _ := by
        -- The integrals over the time intervals add up to integrals over `[0, n k]`.
        have hmono : Monotone fun j : ℕ ↦ (j : ℝ) * k :=
          fun i j hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hk.le
        have hsum (g : ℝ → ℝ≥0∞) : ∑ j ∈ Finset.range n, ∫⁻ x in Icc (j * k) ((j + 1) * k), g x =
            ∫⁻ x in Icc 0 (n * k), g x := by
          simpa only [← setLIntegral_congr (μ := volume) Ioc_ae_eq_Icc, Nat.cast_zero, zero_mul,
            Nat.cast_succ] using sum_setLIntegral_Ioc_adjacent_intervals (μ := volume) (f := g)
              hmono n
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum]
        ring

end TauCeti
