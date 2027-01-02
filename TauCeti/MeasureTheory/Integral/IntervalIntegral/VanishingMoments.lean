/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-!
# A function with vanishing moments has many zeros

Let `g : ℝ → ℝ` be integrable on `[a, b]`, `a < b`, and continuous on `(a, b)`. If the moments
`∫ x in a..b, g x * x ^ k` vanish for all `k < N`, that is, if `g` is orthogonal on `[a, b]` to the
polynomials of degree less than `N`, then `g` has at least `N` distinct zeros in `(a, b)`. With
`g = w * h` for a weight `w` without zeros in `(a, b)`, this gives the zeros of a function `h`
orthogonal to polynomials for the weight `w`: of an orthogonal polynomial, or of the error of a
weighted least-squares approximation, which therefore interpolates at `N` points.

## Main results

* `TauCeti.exists_finset_card_eq_forall_eq_zero_of_integral_mul_pow_eq_zero`: `N` vanishing moments
  give `N` zeros in the open interval.

## References

* G. Szegő, *Orthogonal Polynomials*, American Mathematical Society Colloquium Publications 23,
  §3.3, where the zeros are found from the changes of sign.
-/

public section

open MeasureTheory Set intervalIntegral

namespace TauCeti

/-- **Vanishing moments give zeros.** If `g` is integrable on `[a, b]`, `a < b`, continuous on
`(a, b)`, and `∫ x in a..b, g x * x ^ k = 0` for all `k < N`, then `g` vanishes at `N` distinct
points of `(a, b)`. -/
theorem exists_finset_card_eq_forall_eq_zero_of_integral_mul_pow_eq_zero {a b : ℝ} (hab : a < b)
    {N : ℕ} {g : ℝ → ℝ} (hgi : IntervalIntegrable g volume a b) (hg : ContinuousOn g (Ioo a b))
    (h : ∀ k < N, ∫ x in a..b, g x * x ^ k = 0) :
    ∃ Z : Finset ℝ, Z.card = N ∧ (∀ x ∈ Z, x ∈ Ioo a b) ∧ ∀ x ∈ Z, g x = 0 := by
  induction N generalizing g with
  | zero => exact ⟨∅, by simp⟩
  | succ N ih =>
    -- The primitive `G` of `g` with `G a = 0` has `G b = 0` and `N` vanishing moments, so it has
    -- `N + 2` zeros in `[a, b]`; Rolle's theorem gives `N + 1` zeros of `G' = g` between them.
    set G : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t with hG
    have hGa : G a = 0 := integral_same
    have hGb : G b = 0 := by simpa using h 0 N.succ_pos
    have hGc : ContinuousOn G (uIcc a b) := continuousOn_primitive_interval' hgi left_mem_uIcc
    have hGd (x) (hx : x ∈ Ioo a b) : HasDerivAt G (g x) x :=
      integral_hasDerivAt_right
        (hgi.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx)))
        (hg.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hg.continuousAt (isOpen_Ioo.mem_nhds hx))
    have hmom (k) (hk : k < N) : ∫ x in a..b, G x * x ^ k = 0 := by
      have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := G) (u' := g)
        (v := fun x ↦ x ^ (k + 1)) (v' := fun x ↦ ((k + 1 : ℕ) : ℝ) * x ^ k) hGc
        (by fun_prop) (by simpa [hab.le] using hGd)
        (fun x _ ↦ by simpa using hasDerivAt_pow (k + 1) x) hgi
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hGa, hGb, h (k + 1) (by omega)] at hparts
      simp only [mul_left_comm (G _), intervalIntegral.integral_const_mul] at hparts
      simpa [k.cast_add_one_ne_zero (R := ℝ)] using hparts
    obtain ⟨Z, hcard, hZ, hZ0⟩ := ih (hGc.intervalIntegrable)
      (hGc.mono (by simpa [hab.le] using Ioo_subset_Icc_self)) hmom
    have haZ : a ∉ insert b Z := by
      simpa [hab.ne] using fun ha ↦ lt_irrefl a (hZ a ha).1
    have hbZ : b ∉ Z := fun hb ↦ lt_irrefl b (hZ b hb).2
    have hIcc (x) (hx : x ∈ insert a (insert b Z)) : x ∈ Icc a b := by
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le, Ioo_subset_Icc_self (hZ x hx)]
    have hne : (insert a (insert b Z)).Nonempty := Finset.insert_nonempty _ _
    obtain ⟨Z', hcard', hderiv, hbetween, -⟩ := exists_finset_deriv_eq_zero (f := G) hne
      (hGc.mono (uIcc_of_le hab.le ▸ Icc_subset_Icc (hIcc _ (Finset.min'_mem _ hne)).1
        (hIcc _ (Finset.max'_mem _ hne)).2)) (by simpa [hGa, hGb] using hZ0)
    have hZ' (x) (hx : x ∈ Z') : x ∈ Ioo a b := by
      obtain ⟨y, hy, z, hz, hyx, hxz⟩ := hbetween x hx
      exact ⟨(hIcc y hy).1.trans_lt hyx, hxz.trans_le (hIcc z hz).2⟩
    refine ⟨Z', ?_, hZ', fun x hx ↦ (hGd x (hZ' x hx)).deriv ▸ hderiv x hx⟩
    rw [Finset.card_insert_of_notMem haZ, Finset.card_insert_of_notMem hbZ, hcard] at hcard'
    omega

end TauCeti
