/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection
public import TauCeti.NumericalAnalysis.Parabolic.ThetaScheme
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Error of the backward Euler Galerkin method

Let `u` be a strong solution of the abstract parabolic problem
`⟪ι u', ι v⟫ + a(u, v) = ⟪f, ι v⟫` on nonnegative time (`TauCeti.PDE.IsStrongSolution`), and let
`U` solve the backward Euler method in a finite-dimensional trial space `S` with step `k ≥ 0`,
the θ-scheme with `θ = 1` and forcing `f((n + 1) k)` (`TauCeti.IsThetaSchemeSolution`). With
`Ru t` and `Rdu t` the Ritz projections of `u t` and `u'(t)` onto `S`, and `u2` the second time
derivative of `ι ∘ u`, the error at the time `n k` is bounded by

`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`  + k ∫₀^{nk} ‖u2‖`

(`TauCeti.backwardEuler_error_le`). The form `a` is not assumed symmetric.

## Main results

* `TauCeti.IsThetaSchemeSolution.norm_succ_le`: **stability of the θ-scheme step** for
  `1/2 ≤ θ ≤ 1`, `‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k ‖F n‖` if `a` is nonnegative on `S` and `k ≥ 0`.
* `TauCeti.PDE.IsStrongSolution.isThetaSchemeSolution_one_of_isRitzProjection`: the Ritz
  projections of a strong solution at the times `n k` solve the backward Euler method with a
  perturbed forcing.
* `TauCeti.backwardEuler_error_le`: the error bound.

## Proof route

As for the semidiscrete method (`TauCeti.semidiscrete_error_le`), the error is split as
`U n - u(nk) = θ n + (Ru(nk) - u(nk))` with `θ n = U n - Ru(nk)`. By Galerkin orthogonality and
the equation at `t = (n + 1) k`, `θ` solves the backward Euler method with forcing `-k⁻¹ ω n`,
where `ω n = ι (Ru((n + 1)k) - Ru(nk)) - k ι u'((n + 1)k)`. The defect splits as the increment of
`ι (Ru - u)` over `[nk, (n + 1)k]`, bounded by `∫ ‖ι (Rdu - u')‖`, and the Taylor remainder
`ι u((n + 1)k) - ι u(nk) - k ι u'((n + 1)k)`, the increment of
`ψ s = ι u s - ι u(nk) - (s - nk) ι u'(s)`, whose derivative is `-(s - nk) u2 s`, bounded by
`k ∫ ‖u2‖`. Both increments are bounded with
`TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le`, so all bounds are in `ℝ≥0∞`,
with lower Lebesgue integrals, and need no integrability of `Rdu - u'` or `u2`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.5 and its proof, (1.49)–(1.52), p. 15.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {k : ℝ}

/-- **Stability of the θ-scheme step**, for `1/2 ≤ θ ≤ 1`, in particular of the backward Euler
(`θ = 1`) and Crank–Nicolson (`θ = 1/2`) steps. If `a` is nonnegative on the trial space and
`k ≥ 0`, a solution of the θ-scheme with forcing `F` satisfies
`‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k ‖F n‖`. -/
theorem IsThetaSchemeSolution.norm_succ_le {θ : ℝ} {F : ℕ → H} {U : ℕ → V}
    (h : IsThetaSchemeSolution ι A S θ k F U) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hnn : ∀ χ ∈ S, 0 ≤ A χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k * ‖F n‖ := by
  -- Test the step with `w = θ U (n + 1) + (1 - θ) U n`.
  set w := θ • U (n + 1) + (1 - θ) • U n
  have hw : w ∈ S := S.add_mem (S.smul_mem _ (h.mem _)) (S.smul_mem _ (h.mem _))
  have heq := h.step n w hw
  set x := ι (U (n + 1))
  set y := ι (U n)
  have hιw : ι w = θ • x + (1 - θ) • y := by simp [w, x, y]
  have hin : ⟪ι (U (n + 1) - U n), ι w⟫_ℝ =
      θ * ‖x‖ ^ 2 + (1 - 2 * θ) * ⟪x, y⟫_ℝ - (1 - θ) * ‖y‖ ^ 2 := by
    -- `x` and `y` are local definitions, so `map_sub` gives `ι (U (n + 1) - U n) = x - y`.
    rw [show ι (U (n + 1) - U n) = x - y from map_sub _ _ _, hιw]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  -- `s = θ ‖x‖ + (1 - θ) ‖y‖` bounds `‖ι w‖`.
  have hs : 0 ≤ θ * ‖x‖ + (1 - θ) * ‖y‖ :=
    add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
      (mul_nonneg (by linarith) (norm_nonneg _))
  have hwn : ‖ι w‖ ≤ θ * ‖x‖ + (1 - θ) * ‖y‖ := by
    rw [hιw]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
  -- Since `1 - 2θ ≤ 0`, the left side is at least `(‖x‖ - ‖y‖) s`; the right side is at most
  -- `k ‖F n‖ s`.
  have h1 := mul_le_mul_of_nonpos_left (real_inner_le_norm x y) (by linarith : 1 - 2 * θ ≤ 0)
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (F n) (ι w)) hk
  have h3 := mul_le_mul_of_nonneg_left hwn (mul_nonneg hk (norm_nonneg (F n)))
  have h4 := mul_nonneg hk (hnn w hw)
  have key : (‖x‖ - ‖y‖) * (θ * ‖x‖ + (1 - θ) * ‖y‖) ≤
      k * ‖F n‖ * (θ * ‖x‖ + (1 - θ) * ‖y‖) := by
    nlinarith
  rcases hs.eq_or_lt with h0 | hpos
  · -- `s = 0` forces `x = 0`, since `θ > 0`.
    nlinarith [mul_nonneg (sub_nonneg.2 hθ) (norm_nonneg x),
      mul_nonneg (sub_nonneg.2 hθ1) (norm_nonneg y), norm_nonneg y,
      mul_nonneg hk (norm_nonneg (F n))]
  · exact (sub_le_iff_le_add').1 (le_of_mul_le_mul_right key hpos)

namespace PDE

/-- The Ritz projections `Ru (n k)` of a strong solution `u` at the times `n k` solve the backward
Euler method with forcing `f((n + 1) k) + k⁻¹ (ι (Ru((n + 1) k) - Ru(n k)) - k ι u'((n + 1) k))`.
-/
theorem IsStrongSolution.isThetaSchemeSolution_one_of_isRitzProjection {f : ℝ → H}
    {u Ru : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u) (hk : 0 < k)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t)) :
    IsThetaSchemeSolution ι A S 1 k
      (fun n ↦ f ((n + 1) * k) + k⁻¹ • (ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 1) * k))))
      (fun n ↦ Ru (n * k)) := by
  refine isThetaSchemeSolution_one_iff.2
    ⟨fun n ↦ (hR _ (mul_nonneg n.cast_nonneg hk.le)).mem, fun n χ hχ ↦ ?_⟩
  have ht : ((n : ℝ) + 1) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  simp only [Nat.cast_add, Nat.cast_one]
  rw [(hR _ ht).apply_eq χ hχ, inner_add_left, ← hu.equation _ ht χ, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left]
  field_simp
  ring

end PDE

open PDE

/-- The defect of the Ritz projections in one backward Euler step from `a` to `a + k` is
bounded by the integrated Ritz defect of `u'` and `k` times the integral of `‖u2‖`. -/
private theorem enorm_defect_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {f : ℝ → H} {u Ru Rdu : ℝ → V}
    {u2 : ℝ → H} (hu : IsStrongSolution ι A f (Ici 0) u)
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t))
    {a : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) :
    ‖ι (Ru (a + k) - Ru a) - k • ι (derivWithin u (Ici 0) (a + k))‖ₑ ≤
      (∫⁻ s in Icc a (a + k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
        ENNReal.ofReal k * ∫⁻ s in Icc a (a + k), ‖u2 s‖ₑ := by
  set u' := derivWithin u (Ici 0)
  have hab : a ≤ a + k := le_add_of_nonneg_right hk
  have hs (s : ℝ) (h : s ∈ Icc a (a + k)) : s ∈ Ici (0 : ℝ) := ha.trans h.1
  have hus (s : ℝ) (h : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt u (u' s) (Ici 0) s :=
    (hu.differentiableOn s h).hasDerivWithinAt
  -- The increment of the Ritz defect `ι (Ru - u)`.
  have hρ := enorm_sub_le_lintegral_of_hasDerivWithinAt (φ := fun s ↦ ι (Ru s - u s)) hab
    fun s h ↦ (ι.hasFDerivAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hus s (hs s h)) (hRd s (hs s h))
        (hs s h)).sub (hus s (hs s h)))).mono (Ici_subset_Ici.2 ha)
  -- The Taylor remainder `ψ s = ι u s - ι u a - (s - a) ι u'(s)`, with `ψ' s = -(s - a) u2 s`.
  have hψ := enorm_sub_le_lintegral_of_hasDerivWithinAt
    (φ := fun s ↦ ι (u s) - ι (u a) - (s - a) • ι (u' s)) (φ' := fun s ↦ -((s - a) • u2 s))
    hab fun s h ↦ by
      have hc : HasDerivWithinAt (fun s : ℝ ↦ s - a) 1 (Ici 0) s :=
        (hasDerivWithinAt_id s _).sub_const a
      exact ((((ι.hasFDerivAt.comp_hasDerivWithinAt s (hus s (hs s h))).sub_const
        (ι (u a))).sub (hc.smul (hu2 s (hs s h)))).congr_deriv
          (by rw [one_smul]; abel)).mono (Ici_subset_Ici.2 ha)
  have hψle : ∫⁻ s in Icc a (a + k), ‖-((s - a) • u2 s)‖ₑ ≤
      ENNReal.ofReal k * ∫⁻ s in Icc a (a + k), ‖u2 s‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s h ↦ ?_
    rw [eNorm_neg, eNorm_smul, Real.eNorm_eq_ofReal (sub_nonneg.2 h.1)]
    gcongr
    linarith [h.2]
  calc _ = ‖(ι (Ru (a + k) - u (a + k)) - ι (Ru a - u a)) +
        ((ι (u (a + k)) - ι (u a) - (a + k - a) • ι (u' (a + k))) -
          (ι (u a) - ι (u a) - (a - a) • ι (u' a)))‖ₑ := by
        congr 1
        simp only [map_sub, add_sub_cancel_left, sub_self, zero_smul, sub_zero]
        abel
    _ ≤ _ := eNorm_add_le _ _
    _ ≤ _ := add_le_add hρ (hψ.trans hψle)

/-- With step `k = 0`, the backward Euler method does not move `ι ∘ U`. -/
private theorem map_eq_map_zero_of_step_zero {F : ℕ → H} {U : ℕ → V}
    (h : IsThetaSchemeSolution ι A S 1 0 F U) (n : ℕ) : ι (U n) = ι (U 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq := h.step n _ (S.sub_mem (h.mem (n + 1)) (h.mem n))
    simp only [zero_mul, add_zero, real_inner_self_eq_norm_sq, map_sub] at heq
    rw [← ih, ← sub_eq_zero]
    simpa using heq

/-- **Backward Euler error bound.** Let `a` be nondegenerate and nonnegative on the
finite-dimensional trial space `S`, and `k ≥ 0`. For a strong solution `u` whose derivative has
`ι`-derivative `u2` on nonnegative time, a solution `U` of the backward Euler method with
forcing `f((n + 1) k)`, and Ritz projections `Ru t` of `u t` and `Rdu t` of `u'(t)`,
`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`+ k ∫₀^{nk} ‖u2‖`. Both hypotheses on `a` hold when `a(χ, χ) > 0` for `χ ∈ S \ {0}`. -/
theorem backwardEuler_error_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) (hnn : ∀ χ ∈ S, 0 ≤ A χ χ) (hk : 0 ≤ k)
    {f : ℝ → H} {u Ru Rdu : ℝ → V} {U : ℕ → V} {u2 : ℝ → H}
    (hu : IsStrongSolution ι A f (Ici 0) u)
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hU : IsThetaSchemeSolution ι A S 1 k (fun n ↦ f ((n + 1) * k)) U)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) (n : ℕ) :
    ‖ι (U n - u (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal k * ∫⁻ s in Icc 0 (n * k), ‖u2 s‖ₑ := by
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` every time level is `0` and `ι ∘ U` is constant.
    simp only [mul_zero, Icc_self, ENNReal.ofReal_zero, zero_mul, add_zero]
    calc ‖ι (U n - u 0)‖ₑ = ‖ι (U 0 - Ru 0) + ι (Ru 0 - u 0)‖ₑ := by
          rw [← map_add, sub_add_sub_cancel, map_sub, map_sub, map_eq_map_zero_of_step_zero hU n]
      _ ≤ _ := eNorm_add_le _ _
      _ ≤ _ := le_add_right le_rfl
  -- `θ n = U n - Ru (n k)` solves the backward Euler method with forcing `-k⁻¹ ω n`.
  have hθ := hU.sub (hu.isThetaSchemeSolution_one_of_isRitzProjection hk hR)
  have hnk (n : ℕ) : 0 ≤ (n : ℝ) * k := mul_nonneg n.cast_nonneg hk.le
  have hstep (n : ℕ) : ‖ι (U (n + 1) - Ru (((n + 1 : ℕ) : ℝ) * k))‖ₑ ≤
      ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 1) * k))‖ₑ := by
    have h := hθ.norm_succ_le (by norm_num) le_rfl hnn hk.le n
    simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hk, mul_inv_cancel_left₀ hk.ne'] at h
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  have hclaim (n : ℕ) : ‖ι (U n - Ru (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal k * ∫⁻ s in Icc 0 (n * k), ‖u2 s‖ₑ := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact le_add_right (le_add_right le_rfl)
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * k = n * k + k := by push_cast; ring
      have e' : ((n : ℝ) + 1) * k = n * k + k := by ring
      have h1 := hstep n
      rw [e, e'] at h1
      rw [e]
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add ih (enorm_defect_le hnd hu hu2 hR hRd (hnk n) hk.le)
        _ = _ := by
          rw [← setLIntegral_Icc_add_setLIntegral_Icc (hnk n) (le_add_of_nonneg_right hk.le),
            ← setLIntegral_Icc_add_setLIntegral_Icc (g := fun s ↦ ‖u2 s‖ₑ) (hnk n)
              (le_add_of_nonneg_right hk.le), mul_add]
          ring
  calc ‖ι (U n - u (n * k))‖ₑ = ‖ι (U n - Ru (n * k)) + ι (Ru (n * k) - u (n * k))‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ := eNorm_add_le _ _
    _ ≤ (‖ι (U 0 - Ru 0)‖ₑ +
          (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
          ENNReal.ofReal k * ∫⁻ s in Icc 0 (n * k), ‖u2 s‖ₑ) +
          ‖ι (Ru (n * k) - u (n * k))‖ₑ := add_le_add_left (hclaim n) _
    _ = _ := by ring

end TauCeti
