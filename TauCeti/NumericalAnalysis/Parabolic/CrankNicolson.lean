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
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Error of the Crank–Nicolson Galerkin method

Let `u` be a strong solution of the abstract parabolic problem
`⟪ι u', ι v⟫ + a(u, v) = ⟪f, ι v⟫` on nonnegative time (`TauCeti.PDE.IsStrongSolution`), and let
`U` solve the Crank–Nicolson method in a finite-dimensional trial space `S` with step `k ≥ 0`,
the θ-scheme with `θ = 1 / 2` and forcing `f((n + 1/2) k)` (`TauCeti.IsThetaSchemeSolution`).
Let `w t ∈ H` represent the form, `a(u t, χ) = ⟪w t, ι χ⟫` for `χ ∈ S` (for the heat equation
`w = -Δu`), with time derivatives `w1` and `w2`, and let `u2`, `u3` be the second and third time
derivatives of `ι ∘ u`. With `Ru t` and `Rdu t` the Ritz projections of `u t` and `u'(t)` onto
`S`, the error at the time `n k` is bounded by

`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`  + (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`

(`TauCeti.crankNicolson_error_le`), second order in `k`. The form `a` is not assumed symmetric.

## Main results

* `TauCeti.PDE.IsStrongSolution.isThetaSchemeSolution_half_of_isRitzProjection`: the Ritz
  projections of a strong solution at the times `n k` solve the Crank–Nicolson method with a
  perturbed forcing.
* `TauCeti.crankNicolson_error_le`: the error bound.

## Proof route

As for the backward Euler method (`TauCeti.backwardEuler_error_le`), the error is split as
`U n - u(nk) = θ n + (Ru(nk) - u(nk))` with `θ n = U n - Ru(nk)`. By Galerkin orthogonality,
the representation `w` and the equation at the midpoint `t = (n + 1/2) k`, `θ` solves the
Crank–Nicolson method with forcing `-k⁻¹ ω n`, where, with `a = nk`, `b = (n + 1) k` and
`m = (n + 1/2) k`,
`ω n = ι (Ru b - Ru a) - k ι u'(m) + k ((w a + w b) / 2 - w m)`. The stability of the
θ-scheme for `θ ≥ 1/2` (`TauCeti.IsThetaSchemeSolution.norm_succ_le`) gives
`‖ι (θ (n + 1))‖ ≤ ‖ι (θ n)‖ + ‖ω n‖`. The defect splits into three parts:

* the increment of `ι (Ru - u)` over `[a, b]`, bounded by `∫ ‖ι (Rdu - u')‖`;
* the consistency error of the midpoint derivative, `ι u b - ι u a - k ι u'(m)`, bounded by
  `(k² / 8) ∫ ‖u3‖` (`TauCeti.eNorm_sub_sub_smul_midpoint_le_mul_lintegral`);
* `k` times the trapezoidal average of `w` against its midpoint value, bounded by
  `k (k / 4) ∫ ‖w2‖` (`TauCeti.eNorm_inv_two_smul_add_sub_midpoint_le_mul_lintegral`).

All bounds are in `ℝ≥0∞`, with lower Lebesgue integrals, and need no integrability of
`Rdu - u'`, `u3` or `w2`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.6 and its proof, (1.55)–(1.57), pp. 16–17, which bounds the time terms by `C k²`;
  the constants `1 / 8` and `1 / 4` are the maxima of the Peano kernels of the two consistency
  errors.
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
Crank–Nicolson method with forcing `f((n + 1/2) k) + k⁻¹ ω n`, where `w` represents the form on
`S`, `A (u t) χ = ⟪w t, ι χ⟫`, and
`ω n = ι (Ru((n + 1) k) - Ru(n k)) - k ι u'((n + 1/2) k)`
`  + k ((w (n k) + w ((n + 1) k)) / 2 - w ((n + 1/2) k))`. -/
theorem IsStrongSolution.isThetaSchemeSolution_half_of_isRitzProjection {f w : ℝ → H}
    {u Ru : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u) (hk : 0 ≤ k)
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ S, A (u t) χ = ⟪w t, ι χ⟫_ℝ)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t)) :
    IsThetaSchemeSolution ι A S (1 / 2) k
      (fun n ↦ f ((n + 1 / 2) * k) + k⁻¹ • (ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 1 / 2) * k)) +
        k • ((2⁻¹ : ℝ) • (w (n * k) + w ((n + 1) * k)) - w ((n + 1 / 2) * k))))
      (fun n ↦ Ru (n * k)) := by
  refine isThetaSchemeSolution_iff.2
    ⟨fun n ↦ (hR _ (mul_nonneg n.cast_nonneg hk)).mem, fun n χ hχ ↦ ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` every time level is `0`, so both sides vanish.
    simp
  have h0 : (n : ℝ) * k ∈ Ici (0 : ℝ) := mul_nonneg n.cast_nonneg hk.le
  have h1 : ((n : ℝ) + 1) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  have hm : ((n : ℝ) + 1 / 2) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  have heq := hu.equation _ hm χ
  rw [hw _ hm χ hχ] at heq
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [(hR _ h1).apply_eq χ hχ, (hR _ h0).apply_eq χ hχ, hw _ h1 χ hχ, hw _ h0 χ hχ,
    inner_add_left, ← heq]
  simp only [real_inner_smul_left, inner_add_left, inner_sub_left]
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
        k • ((2⁻¹ : ℝ) • (w a + w (a + k)) - w ((a + (a + k)) / 2))‖ₑ ≤
      (∫⁻ s in Icc a (a + k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc a (a + k), ‖u3 s‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc a (a + k), ‖w2 s‖ₑ := by
  set u' := derivWithin u (Ici 0)
  have hab : a ≤ a + k := le_add_of_nonneg_right hk
  have hs (s : ℝ) (h : s ∈ Icc a (a + k)) : s ∈ Ici (0 : ℝ) := ha.trans h.1
  have hus (s : ℝ) (h : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt u (u' s) (Ici 0) s :=
    (hu s h).hasDerivWithinAt
  -- Derivatives within `[0, ∞)` restrict to `[a, a + k]`.
  have hIcc {φ φ' : ℝ → H} (hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ici 0) s) :
      ∀ s ∈ Icc a (a + k), HasDerivWithinAt φ (φ' s) (Icc a (a + k)) s :=
    fun s h ↦ (hφ s (hs s h)).mono fun x hx ↦ hs x hx
  -- The increment of the Ritz defect `ι (Ru - u)`.
  have hρ := enorm_sub_le_lintegral_of_hasDerivWithinAt (φ := fun s ↦ ι (Ru s - u s))
    (φ' := fun s ↦ ι (Rdu s - u' s)) hab
    (fun s h ↦ (ι.hasFDerivAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hus s (hs s h)) (hRd s (hs s h))
        (hs s h)).sub (hus s (hs s h)))).continuousWithinAt.mono fun x hx ↦ hs x hx)
    fun s h ↦ (ι.hasFDerivAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hus s (hs s (Ioo_subset_Icc_self h)))
        (hRd s (hs s (Ioo_subset_Icc_self h))) (hs s (Ioo_subset_Icc_self h))).sub
          (hus s (hs s (Ioo_subset_Icc_self h))))).mono
      (Ioi_subset_Ici (hs s (Ioo_subset_Icc_self h)))
  -- The consistency error of the midpoint derivative of `ι ∘ u`.
  have hmid := eNorm_sub_sub_smul_midpoint_le_mul_lintegral (f := fun s ↦ ι (u s))
    (f' := fun s ↦ ι (u' s)) hab
    (hIcc fun s h ↦ ι.hasFDerivAt.comp_hasDerivWithinAt s (hus s h)) (hIcc hu2) (hIcc hu3)
  -- The trapezoidal average of `w` against its midpoint value.
  have htrap := eNorm_inv_two_smul_add_sub_midpoint_le_mul_lintegral hab (hIcc hw1) (hIcc hw2)
  simp only [add_sub_cancel_left] at hmid htrap
  have hc : ENNReal.ofReal k * ENNReal.ofReal (k / 4) = ENNReal.ofReal (k ^ 2 / 4) := by
    rw [← ENNReal.ofReal_mul hk]
    ring_nf
  calc _ = ‖(ι (Ru (a + k) - u (a + k)) - ι (Ru a - u a)) +
        (ι (u (a + k)) - ι (u a) - k • ι (u' ((a + (a + k)) / 2))) +
        k • ((2⁻¹ : ℝ) • (w a + w (a + k)) - w ((a + (a + k)) / 2))‖ₑ := by
        congr 1
        simp only [map_sub]
        abel
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ ≤ _ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal hk, ← hc, mul_assoc]
        gcongr

/-- **Crank–Nicolson error bound.** Let the form `A` be nondegenerate and nonnegative on the
finite-dimensional trial space `S`, and `k ≥ 0`. Let `u` be a strong solution on nonnegative
time such that `ι ∘ u'` has derivative `u2` and `u2` has derivative `u3` there, and let `w`
represent the form on `S`, `A (u t) χ = ⟪w t, ι χ⟫` for `χ ∈ S`, with derivative `w1` and second
derivative `w2`. For a solution `U` of the Crank–Nicolson method with forcing `f((n + 1/2) k)`,
and Ritz projections `Ru t` of `u t` and `Rdu t` of `u'(t)`,
`‖ι (U n - u(nk))‖ ≤ ‖ι (U 0 - Ru 0)‖ + ‖ι (Ru(nk) - u(nk))‖ + ∫₀^{nk} ‖ι (Rdu - u')‖`
`+ (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`. Both hypotheses on `A` hold when
`A χ χ > 0` for `χ ∈ S \ {0}`. -/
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
    (hU : IsThetaSchemeSolution ι A S (1 / 2) k (fun n ↦ f ((n + 1 / 2) * k)) U)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) (n : ℕ) :
    ‖ι (U n - u (n * k))‖ₑ ≤ ‖ι (U 0 - Ru 0)‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ +
      (∫⁻ s in Icc 0 (n * k), ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc 0 (n * k), ‖u3 s‖ₑ) +
      ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc 0 (n * k), ‖w2 s‖ₑ := by
  -- `θ n = U n - Ru (n k)` solves the Crank–Nicolson method with forcing `-k⁻¹ ω n`.
  have hθ := hU.sub (hu.isThetaSchemeSolution_half_of_isRitzProjection hk hw hR)
  have hnk (n : ℕ) : 0 ≤ (n : ℝ) * k := mul_nonneg n.cast_nonneg hk
  have hstep (n : ℕ) : ‖ι (U (n + 1) - Ru (((n + 1 : ℕ) : ℝ) * k))‖ₑ ≤
      ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 1 / 2) * k)) +
        k • ((2⁻¹ : ℝ) • (w (n * k) + w ((n + 1) * k)) - w ((n + 1 / 2) * k))‖ₑ := by
    have h := hθ.norm_succ_le (le_refl _) hnn hk n
    simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_nonneg hk] at h
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    -- `k (k⁻¹ ‖ω‖) ≤ ‖ω‖`, with equality unless `k = 0`.
    gcongr
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_inv_le_one)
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
      have em : ((n : ℝ) + 1 / 2) * k = (n * k + (n * k + k)) / 2 := by ring
      have h1 := hstep n
      rw [e, e', em] at h1
      rw [e]
      have hsplit (g : ℝ → ℝ≥0∞) : ∫⁻ s in Icc 0 (n * k + k), g s =
          (∫⁻ s in Icc 0 (n * k), g s) + ∫⁻ s in Icc (n * k) (n * k + k), g s :=
        (setLIntegral_Icc_add_setLIntegral_Icc (hnk n) (le_add_of_nonneg_right hk)
          Real.volume_singleton).symm
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add ih
            (enorm_defect_le hnd hu.differentiableOn hu2 hu3 hw1 hw2 hR hRd (hnk n) hk)
        _ = _ := by
          rw [hsplit, hsplit, hsplit, mul_add, mul_add]
          ring
  calc ‖ι (U n - u (n * k))‖ₑ = ‖ι (U n - Ru (n * k)) + ι (Ru (n * k) - u (n * k))‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ := eNorm_add_le _ _
    _ ≤ _ := (add_le_add_left (hclaim n) _).trans_eq (by ring)

end TauCeti
