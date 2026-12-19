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
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Error of the Crank–Nicolson Galerkin method

Let `u` be a strong solution of the abstract parabolic problem
`⟪ι u', ι v⟫ + a(u, v) = ⟪f, ι v⟫` on nonnegative time (`TauCeti.PDE.IsStrongSolution`), and let
`U` solve the Crank–Nicolson method in a finite-dimensional trial space `S` with step `k ≥ 0`,
the θ-scheme with `θ = 1/2` and forcing `f((n + 1/2) k)` (`TauCeti.IsThetaSchemeSolution`).
Let `Ru t` and `Rdu t` be the Ritz projections of `u t` and `u'(t)` onto `S`, `u3` the third time
derivative of `ι ∘ u`, and `w t ∈ H` a representative of `a(u t, ·)` on `S`,
`a(u t, χ) = ⟪w t, ι χ⟫` (for the heat equation `w = -Δu`), with second derivative `w2`. Then the
error at the time `n k` is bounded by

`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`  + (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`

(`TauCeti.crankNicolson_error_le`). The form `a` is not assumed symmetric.

## Main results

* `TauCeti.PDE.IsStrongSolution.isThetaSchemeSolution_inv_two_of_isRitzProjection`: the Ritz
  projections of a strong solution at the times `n k` solve the Crank–Nicolson method with a
  perturbed forcing.
* `TauCeti.crankNicolson_error_le`: the error bound.

## Proof route

As for the backward Euler method (`TauCeti.backwardEuler_error_le`), the error is split as
`U n - u(nk) = θ n + (Ru(nk) - u(nk))` with `θ n = U n - Ru(nk)`. By Galerkin orthogonality and
the equation at the midpoint `t = (n + 1/2) k`, `θ` solves the Crank–Nicolson method with forcing
`-k⁻¹ ω n`, where
`ω n = ι (Ru((n + 1)k) - Ru(nk)) - k ι u'((n + 1/2)k)`
`  + k ((w((n + 1)k) + w(nk)) / 2 - w((n + 1/2)k))`.
The defect splits as the increment of `ι (Ru - u)` over the step, bounded by `∫ ‖ι (Rdu - u')‖`,
the midpoint-rule remainder of `ι ∘ u`, bounded by `(k² / 8) ∫ ‖u3‖`
(`TauCeti.eNorm_sub_sub_smul_midpoint_le_mul_lintegral`), and `k` times the difference of the
trapezoid average and the midpoint value of `w`, bounded by `(k / 4) ∫ ‖w2‖`
(`TauCeti.eNorm_inv_two_smul_add_sub_midpoint_le_mul_lintegral`). All bounds are in `ℝ≥0∞`, with
lower Lebesgue integrals, and need no integrability of `Rdu - u'`, `u3` or `w2`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.6 and its proof, (1.54)–(1.57), pp. 16–17.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {k : ℝ}

/-- The Ritz projections `Ru (n k)` of a strong solution `u` at the times `n k` solve the
Crank–Nicolson method with forcing `f((n + 1/2) k) + k⁻¹ ω n`, where
`ω n = ι (Ru((n + 1)k) - Ru(nk)) - k ι u'((n + 1/2)k)`
`  + k ((w((n + 1)k) + w(nk)) / 2 - w((n + 1/2)k))`
and `w t` represents `a(u t, ·)` on `S`. -/
theorem IsStrongSolution.isThetaSchemeSolution_inv_two_of_isRitzProjection {f w : ℝ → H}
    {u Ru : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u) (hk : 0 ≤ k)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ S, A (u t) χ = ⟪w t, ι χ⟫_ℝ) :
    IsThetaSchemeSolution ι A S 2⁻¹ k
      (fun n ↦ f ((n + 2⁻¹) * k) + k⁻¹ • (ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 2⁻¹) * k)) +
        k • ((2⁻¹ : ℝ) • (w ((n + 1) * k) + w (n * k)) - w ((n + 2⁻¹) * k))))
      (fun n ↦ Ru (n * k)) := by
  refine isThetaSchemeSolution_inv_two_iff.2
    ⟨fun n ↦ (hR _ (mul_nonneg n.cast_nonneg hk)).mem, fun n χ hχ ↦ ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` every time level is `0`, so both sides vanish.
    simp
  have ht0 : (n : ℝ) * k ∈ Ici (0 : ℝ) := mul_nonneg n.cast_nonneg hk.le
  have ht1 : ((n : ℝ) + 1) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  have htm : ((n : ℝ) + 2⁻¹) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  simp only [Nat.cast_add, Nat.cast_one]
  rw [map_smul, map_add, smul_apply, add_apply, smul_eq_mul, (hR _ ht1).apply_eq χ hχ,
    (hR _ ht0).apply_eq χ hχ, hw _ ht1 χ hχ, hw _ ht0 χ hχ, inner_add_left,
    ← hu.equation _ htm χ, hw _ htm χ hχ]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  field_simp
  ring

end PDE

open PDE

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {k : ℝ}

/-- The defect of the Ritz projections in one Crank–Nicolson step from `a` to `a + k` is bounded
by the integrated Ritz defect of `u'`, `k² / 8` times the integral of `‖u3‖` and `k² / 4` times
the integral of `‖w2‖`. -/
private theorem enorm_defect_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {u Ru Rdu : ℝ → V}
    {u2 u3 w w1 w2 : ℝ → H} (hu : DifferentiableOn ℝ u (Ici 0))
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hu3 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u2 (u3 t) (Ici 0) t)
    (hw1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w1 t) (Ici 0) t)
    (hw2 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w1 (w2 t) (Ici 0) t)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t))
    {a : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) :
    ‖ι (Ru (a + k) - Ru a) - k • ι (derivWithin u (Ici 0) ((a + (a + k)) / 2)) +
        k • ((2⁻¹ : ℝ) • (w (a + k) + w a) - w ((a + (a + k)) / 2))‖ₑ ≤
      (∫⁻ s in Icc a (a + k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc a (a + k), ‖u3 s‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc a (a + k), ‖w2 s‖ₑ := by
  set u' := derivWithin u (Ici 0)
  have hab : a ≤ a + k := le_add_of_nonneg_right hk
  have hsub : Icc a (a + k) ⊆ Ici 0 := fun s h ↦ ha.trans h.1
  have hus (s : ℝ) (h : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt u (u' s) (Ici 0) s :=
    (hu s h).hasDerivWithinAt
  -- Derivatives within `[0, ∞)` restrict to derivatives within the step `[a, a + k]`.
  have hres {φ φ' : ℝ → H} (hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ici 0) s)
      (s : ℝ) (h : s ∈ Icc a (a + k)) : HasDerivWithinAt φ (φ' s) (Icc a (a + k)) s :=
    (hφ s (hsub h)).mono hsub
  -- The increment of the Ritz defect `ι (Ru - u)`.
  have hρ := enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt
    (φ := fun s ↦ ι (Ru s - u s)) (g := fun s ↦ ‖ι (Rdu s - u' s)‖ₑ) (c := 1) hab
    (fun s h ↦ hres (fun s hs ↦ ι.hasFDerivAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hus s hs) (hRd s hs) hs).sub (hus s hs)))
      s h)
    fun s _ ↦ by rw [ENNReal.ofReal_one, one_mul]
  rw [ENNReal.ofReal_one, one_mul] at hρ
  -- The midpoint-rule remainder of `ι ∘ u`.
  have hm := eNorm_sub_sub_smul_midpoint_le_mul_lintegral hab
    (hres fun s hs ↦ ι.hasFDerivAt.comp_hasDerivWithinAt s (hus s hs)) (hres hu2) (hres hu3)
  -- The trapezoid average of `w` against its midpoint value.
  have ht := eNorm_inv_two_smul_add_sub_midpoint_le_mul_lintegral hab (hres hw1) (hres hw2)
  rw [add_sub_cancel_left] at hm ht
  calc _ = ‖(ι (Ru (a + k) - u (a + k)) - ι (Ru a - u a)) +
        (ι (u (a + k)) - ι (u a) - k • ι (u' ((a + (a + k)) / 2))) +
        k • ((2⁻¹ : ℝ) • (w a + w (a + k)) - w ((a + (a + k)) / 2))‖ₑ := by
        congr 1
        simp only [map_sub, add_comm (w (a + k))]
        abel
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [eNorm_smul, Real.eNorm_of_nonneg hk]
        refine add_le_add (add_le_add hρ hm) ((mul_le_mul_of_nonneg_left ht zero_le).trans_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk]
        congr 2
        ring

/-- For the step `k = 0` every time level is `0` and `ι ∘ U` is constant, so the error is at
most `‖ι (U 0 - Ru 0)‖ + ‖ι (Ru 0 - u 0)‖`. -/
private theorem enorm_sub_le_of_step_zero {θ : ℝ} {F : ℕ → H} {u Ru : ℝ → V} {U : ℕ → V}
    {e₁ e₂ e₃ : ℝ≥0∞} (hU : IsThetaSchemeSolution ι A S θ 0 F U) (n : ℕ) :
    ‖ι (U n - u (n * 0))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru (n * 0) - u (n * 0))‖ₑ + e₁ + e₂ + e₃ := by
  have h0 : ‖ι (U n - U 0)‖ₑ = 0 := by
    rw [← ofReal_norm, hU.norm_map_sub_eq_zero_of_step_zero n, ENNReal.ofReal_zero]
  rw [mul_zero]
  calc ‖ι (U n - u 0)‖ₑ = ‖ι (U n - U 0) + (ι (U 0 - Ru 0) + ι (Ru 0 - u 0))‖ₑ := by
        rw [← map_add, ← map_add, sub_add_sub_cancel, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - U 0)‖ₑ + (‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru 0 - u 0)‖ₑ) :=
        (eNorm_add_le _ _).trans (add_le_add_right (eNorm_add_le _ _) _)
    _ ≤ _ := by
        rw [h0, zero_add]
        exact le_add_right (le_add_right (le_add_right le_rfl))

/-- **Crank–Nicolson error bound.** Let `a` be nondegenerate and nonnegative on the
finite-dimensional trial space `S`, and `k ≥ 0`. Let `u` be a strong solution such that `ι ∘ u'`
has derivative `u2` and `u2` has derivative `u3` on nonnegative time, let `w t` represent
`a(u t, ·)` on `S`, `a(u t, χ) = ⟪w t, ι χ⟫`, with derivative `w1` and second derivative `w2`, let
`U` solve the Crank–Nicolson method with forcing `f((n + 1/2) k)`, and let `Ru t` and `Rdu t` be
Ritz projections of `u t` and `u'(t)`. Then
`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`+ (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`. Both hypotheses on `a` hold when
`a(χ, χ) > 0` for `χ ∈ S \ {0}`. -/
theorem crankNicolson_error_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) (hnn : ∀ χ ∈ S, 0 ≤ A χ χ) (hk : 0 ≤ k)
    {f : ℝ → H} {u Ru Rdu : ℝ → V} {U : ℕ → V} {u2 u3 w w1 w2 : ℝ → H}
    (hu : IsStrongSolution ι A f (Ici 0) u)
    (hu2 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ι (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t)
    (hu3 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u2 (u3 t) (Ici 0) t)
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ S, A (u t) χ = ⟪w t, ι χ⟫_ℝ)
    (hw1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w1 t) (Ici 0) t)
    (hw2 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w1 (w2 t) (Ici 0) t)
    (hU : IsThetaSchemeSolution ι A S 2⁻¹ k (fun n ↦ f ((n + 2⁻¹) * k)) U)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) (n : ℕ) :
    ‖ι (U n - u (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc 0 (n * k), ‖u3 s‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc 0 (n * k), ‖w2 s‖ₑ := by
  rcases hk.eq_or_lt with rfl | hk
  · exact enorm_sub_le_of_step_zero hU n
  -- `θ n = U n - Ru (n k)` solves the Crank–Nicolson method with forcing `-k⁻¹ ω n`.
  have hθ := hU.sub (hu.isThetaSchemeSolution_inv_two_of_isRitzProjection hk.le hR hw)
  have hnk (n : ℕ) : 0 ≤ (n : ℝ) * k := mul_nonneg n.cast_nonneg hk.le
  have hm (n : ℕ) : ((n : ℝ) + 2⁻¹) * k = (n * k + (n * k + k)) / 2 := by ring
  have hstep (n : ℕ) : ‖ι (U (n + 1) - Ru (((n + 1 : ℕ) : ℝ) * k))‖ₑ ≤
      ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 2⁻¹) * k)) +
        k • ((2⁻¹ : ℝ) • (w ((n + 1) * k) + w (n * k)) - w ((n + 2⁻¹) * k))‖ₑ := by
    have h := hθ.norm_succ_le (by norm_num) hnn hk.le n
    simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hk, mul_inv_cancel_left₀ hk.ne'] at h
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  have hclaim (n : ℕ) : ‖ι (U n - Ru (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc 0 (n * k), ‖u3 s‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc 0 (n * k), ‖w2 s‖ₑ := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact le_add_right (le_add_right (le_add_right le_rfl))
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * k = n * k + k := by push_cast; ring
      have e' : ((n : ℝ) + 1) * k = n * k + k := by ring
      have h1 := hstep n
      rw [e, e', hm n] at h1
      rw [e]
      have hsplit (g : ℝ → ℝ≥0∞) : ∫⁻ s in Icc 0 (n * k + k), g s =
          (∫⁻ s in Icc 0 (n * k), g s) + ∫⁻ s in Icc (n * k) (n * k + k), g s :=
        (setLIntegral_Icc_add_setLIntegral_Icc (hnk n) (le_add_of_nonneg_right hk.le)
          Real.volume_singleton).symm
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add ih (enorm_defect_le hnd hu.differentiableOn hu2 hu3 hw1 hw2 hR hRd
            (hnk n) hk.le)
        _ = _ := by
          rw [hsplit, hsplit, hsplit, mul_add, mul_add]
          ring
  calc ‖ι (U n - u (n * k))‖ₑ = ‖ι (U n - Ru (n * k)) + ι (Ru (n * k) - u (n * k))‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ := eNorm_add_le _ _
    _ ≤ _ := (add_le_add_left (hclaim n) _).trans_eq (by ring)

end TauCeti
