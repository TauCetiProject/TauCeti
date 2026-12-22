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

* `TauCeti.PDE.IsStrongSolution.isThetaSchemeSolution_one_of_isRitzProjection`: the Ritz
  projections of a strong solution at the times `n k` solve the backward Euler method with a
  perturbed forcing.
* `TauCeti.enorm_sub_le_lintegral_of_isRitzProjection`: the increment of the Ritz defect
  `ι (Ru - u)` over `[a, b]` is bounded by `∫ₐᵇ ‖ι (Rdu - u')‖`.
* `TauCeti.backwardEuler_error_le`: the error bound.

## Proof route

As for the semidiscrete method (`TauCeti.semidiscrete_error_le`), the error is split as
`U n - u(nk) = θ n + (Ru(nk) - u(nk))` with `θ n = U n - Ru(nk)`. By Galerkin orthogonality and
the equation at `t = (n + 1) k`, `θ` solves the backward Euler method with forcing `-k⁻¹ ω n`,
where `ω n = ι (Ru((n + 1)k) - Ru(nk)) - k ι u'((n + 1)k)`, so that the stability of the θ-scheme
(`TauCeti.IsThetaSchemeSolution.enorm_map_sub_le_add_sum`) bounds `θ n` by `θ 0` and the sum of
the `ω j`, `j < n`. The defect splits as the increment of `ι (Ru - u)` over `[nk, (n + 1)k]`,
bounded by `∫ ‖ι (Rdu - u')‖` (`TauCeti.enorm_sub_le_lintegral_of_isRitzProjection`), and the
Taylor remainder `ι u((n + 1)k) - ι u(nk) - k ι u'((n + 1)k)`, the increment of
`ψ s = ι u s - ι u(nk) - (s - nk) ι u'(s)`, whose derivative is `-(s - nk) u2 s`, bounded by
`k ∫ ‖u2‖`. Both increments are bounded with `TauCeti.enorm_sub_le_lintegral_of_hasDerivWithinAt`
(which comes from `TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le` through a
norming functional), so all bounds are in `ℝ≥0∞`, with lower Lebesgue integrals, and need no
integrability of `Rdu - u'` or `u2`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.5 and its proof, (1.49)–(1.52), p. 15.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {k : ℝ}

/-- The Ritz projections `Ru (n k)` of a strong solution `u` at the times `n k` solve the backward
Euler method with forcing `f((n + 1) k) + k⁻¹ (ι (Ru((n + 1) k) - Ru(n k)) - k ι u'((n + 1) k))`.
-/
theorem IsStrongSolution.isThetaSchemeSolution_one_of_isRitzProjection {f : ℝ → H}
    {u Ru : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u) (hk : 0 ≤ k)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t)) :
    IsThetaSchemeSolution ι A S 1 k
      (fun n ↦ f ((n + 1) * k) + k⁻¹ • (ι (Ru ((n + 1) * k) - Ru (n * k)) -
        k • ι (derivWithin u (Ici 0) ((n + 1) * k))))
      (fun n ↦ Ru (n * k)) := by
  refine isThetaSchemeSolution_one_iff.2
    ⟨fun n ↦ (hR _ (mul_nonneg n.cast_nonneg hk)).mem, fun n χ hχ ↦ ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` every time level is `0`, so both sides vanish.
    simp
  have ht : ((n : ℝ) + 1) * k ∈ Ici (0 : ℝ) := mul_nonneg (by positivity) hk.le
  simp only [Nat.cast_add, Nat.cast_one]
  rw [(hR _ ht).apply_eq χ hχ, inner_add_left, ← hu.equation _ ht χ, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left]
  field_simp
  ring

end PDE

open PDE

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {k : ℝ}

/-- The increment over `[a, b]` of the Ritz defect `ι (Ru - u)` of a curve `u` with derivative
`u'` is bounded by the integrated Ritz defect `∫ₐᵇ ‖ι (Rdu - u')‖` of `u'`, where `Ru t` and
`Rdu t` are Ritz projections of `u t` and `u' t` onto a finite-dimensional trial space on which
the form is nondegenerate. -/
theorem enorm_sub_le_lintegral_of_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {u u' Ru Rdu : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hR : ∀ t ∈ Icc a b, IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Icc a b, IsRitzProjection A S (u' t) (Rdu t)) :
    ‖ι (Ru b - u b) - ι (Ru a - u a)‖ₑ ≤ ∫⁻ t in Icc a b, ‖ι (Rdu t - u' t)‖ₑ := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ ι (Ru s - u s)) (ι (Rdu t - u' t)) (Icc a b) t :=
    ι.hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hu t ht) (hRd t ht) ht).sub (hu t ht))
  exact enorm_sub_le_lintegral_of_hasDerivWithinAt hab (fun t ht ↦ (hd t ht).continuousWithinAt)
    fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)

/-- The defect of the Ritz projections in one backward Euler step from `a` to `a + k` is
bounded by the integrated Ritz defect of `u'` and `k` times the integral of `‖u2‖`. -/
private theorem enorm_defect_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {u Ru Rdu : ℝ → V}
    {u2 : ℝ → H} (hu : DifferentiableOn ℝ u (Ici 0))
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
    (hu s h).hasDerivWithinAt
  -- A derivative within `[0, ∞)` on `[a, a + k]` gives continuity on `[a, a + k]` and right
  -- derivatives on `(a, a + k)`.
  have hinc {φ φ' : ℝ → H} (hφ : ∀ s ∈ Icc a (a + k), HasDerivWithinAt φ (φ' s) (Ici 0) s) :
      ‖φ (a + k) - φ a‖ₑ ≤ ∫⁻ s in Icc a (a + k), ‖φ' s‖ₑ :=
    enorm_sub_le_lintegral_of_hasDerivWithinAt hab
      (fun s h ↦ (hφ s h).continuousWithinAt.mono fun x hx ↦ hs x hx)
      fun s h ↦ (hφ s (Ioo_subset_Icc_self h)).mono
        (Ioi_subset_Ici (hs s (Ioo_subset_Icc_self h)))
  -- The increment of the Ritz defect `ι (Ru - u)`.
  have hρ := enorm_sub_le_lintegral_of_isRitzProjection (ι := ι) hnd hab
    (fun s h ↦ (hus s (hs s h)).mono fun x hx ↦ hs x hx) (fun s h ↦ hR s (hs s h))
    fun s h ↦ hRd s (hs s h)
  -- The Taylor remainder `ψ s = ι u s - ι u a - (s - a) ι u'(s)`, with `ψ' s = -(s - a) u2 s`.
  have hψ := hinc
    (φ := fun s ↦ ι (u s) - ι (u a) - (s - a) • ι (u' s)) (φ' := fun s ↦ -((s - a) • u2 s))
    fun s h ↦ by
      have hc : HasDerivWithinAt (fun s : ℝ ↦ s - a) 1 (Ici 0) s :=
        (hasDerivWithinAt_id s _).sub_const a
      exact (((ι.hasFDerivAt.comp_hasDerivWithinAt s (hus s (hs s h))).sub_const
        (ι (u a))).sub (hc.smul (hu2 s (hs s h)))).congr_deriv (by rw [one_smul]; abel)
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
  -- `U n - Ru (n k)` is bounded by the sum of the defects of the Ritz projections.
  have hθ := hU.enorm_map_sub_le_add_sum
    (hu.isThetaSchemeSolution_one_of_isRitzProjection hk hR) (by norm_num) hnn hk n
  simp only [Nat.cast_zero, zero_mul] at hθ
  have hnk (j : ℕ) : 0 ≤ (j : ℝ) * k := mul_nonneg j.cast_nonneg hk
  -- The integrals over the steps add up to the integral over `[0, n k]`.
  have hsum (g : ℝ → ℝ≥0∞) : ∑ j ∈ Finset.range n, ∫⁻ s in Icc (j * k) ((j + 1) * k), g s =
      ∫⁻ s in Icc 0 (n * k), g s := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] using
      sum_range_setLIntegral_Icc (g := g) (t := fun j : ℕ ↦ (j : ℝ) * k)
        (fun i j hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hk)
        (fun _ ↦ Real.volume_singleton) n
  have hdef := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦ by
    have h := enorm_defect_le hnd hu.differentiableOn hu2 hR hRd (hnk j) hk
    rw [← add_one_mul] at h
    exact h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum] at hdef
  calc ‖ι (U n - u (n * k))‖ₑ = ‖ι (U n - Ru (n * k)) + ι (Ru (n * k) - u (n * k))‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (U n - Ru (n * k))‖ₑ + ‖ι (Ru (n * k) - u (n * k))‖ₑ := eNorm_add_le _ _
    _ ≤ _ := (add_le_add_left (hθ.trans (add_le_add_right hdef _)) _).trans_eq (by ring)

end TauCeti
