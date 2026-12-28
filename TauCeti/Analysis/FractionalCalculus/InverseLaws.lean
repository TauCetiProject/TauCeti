/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Analysis.FractionalCalculus.RiemannLiouvilleDeriv
import TauCeti.Analysis.FractionalCalculus.Differentiation
import TauCeti.Analysis.FractionalCalculus.IntegrationByParts
import TauCeti.Analysis.FractionalCalculus.Semigroup

/-!
# Inverse laws of the Riemann–Liouville derivative

Let `I^μ g(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) g(t) dt` be the Riemann–Liouville integral
(`TauCeti.fractionalIntegral`) and `D^α = D^m I^(m - α)`, `m = ⌊α⌋₊ + 1`, the Riemann–Liouville
derivative (`TauCeti.riemannLiouvilleDeriv`), both with base point `0`. For `f` integrable on
`(0, T]`:

* `D^α I^α f = f` almost everywhere on `(0, T]` for Banach-valued `f` and `α > 0`:
  the derivative is a left inverse of the integral.
* for `0 < α < 1` and real `f`, if `I^(1 - α) f` agrees on `(0, T)` with a function `g` absolutely
  continuous on `[0, T]`, then `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on
  `(0, T]`: the derivative is a right inverse of the integral up to a correction term.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.14, p. 30, and Theorem 2.23, p. 39.
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, Berlin, 2014, (E.3.6), p. 335.
* The proof of the left inverse law follows the one for complex order and base point `a` in
  B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
  `SFIT/FractionalIntegral/RiemannLiouville.lean`
  (`riemannLiouvilleDeriv_riemannLiouvilleIntegral`,
  `hasDerivAt_riemannLiouvilleIntegral_natCast_add_one`,
  `iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Left inverse law**: for `α > 0` and Banach-valued `f` integrable on `(0, T]`,
the Riemann–Liouville derivative of order `α` of `I^α f` is `f` almost everywhere on `(0, T]`. -/
theorem riemannLiouvilleDeriv_fractionalIntegral_ae [CompleteSpace E] {α T : ℝ} (hα : 0 < α)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      riemannLiouvilleDeriv α (fractionalIntegral α f) x = f x := by
  set m : ℕ := ⌊α⌋₊ with hm
  have hμ : 0 < ((m + 1 : ℕ) : ℝ) - α := by
    rw [hm, Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  -- `I^(m + 1 - α) I^α f = I^(m + 1) f` on `(0, T)`, by the semigroup law at every point
  have hEq : EqOn (fractionalIntegral (((m + 1 : ℕ) : ℝ) - α) (fractionalIntegral α f))
      (fractionalIntegral ((m : ℝ) + 1) f) (Ioo 0 T) := fun y hy ↦ by
    rw [fractionalIntegral_fractionalIntegral hμ hα hf
      (Or.inl (by rw [sub_add_cancel, Nat.cast_add_one]; linarith [m.cast_nonneg (α := ℝ)]))
      (Ioo_subset_Ioc_self hy), sub_add_cancel, Nat.cast_add_one]
  have h1 := hf.ae_hasDerivAt_fractionalIntegral_one
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1 ⊢
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxT
  have hn := isOpen_Ioo.mem_nhds hxT
  rw [riemannLiouvilleDeriv_def, (hEq.eventuallyEq_of_mem hn).iteratedDeriv_eq, iteratedDeriv_succ,
    ((eqOn_iteratedDeriv_fractionalIntegral_natCast_add_of_one_le m le_rfl hf).eventuallyEq_of_mem
      hn).deriv_eq]
  exact hx.deriv

/-- **Inverse law with correction term**: for `0 < α < 1` and a real function `f` integrable on
`(0, T]` such that `I^(1 - α) f` agrees on `(0, T)` with a function `g` absolutely continuous on
`[0, T]`, `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on `(0, T]`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv_ae {α T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T)) (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hgf : EqOn g (fractionalIntegral (1 - α) f) (Ioo 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      fractionalIntegral α (riemannLiouvilleDeriv α f) x =
        f x - g 0 / Real.Gamma α * x ^ (α - 1) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hhI : IntegrableOn (deriv g) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hg.intervalIntegrable_deriv
  -- `D^α f = g'` on `(0, T)`
  have hD : EqOn (riemannLiouvilleDeriv α f) (deriv g) (Ioo 0 T) := fun x hx ↦ by
    rw [riemannLiouvilleDeriv_of_lt_one hα1]
    exact (hgf.symm.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  -- `I^1 f = I^α g = g(0) x^α / Γ(α + 1) + I^1 I^α g'` on `(0, T)`
  have hprim : ∀ y ∈ Ioo 0 T, fractionalIntegral 1 f y = g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α +
      fractionalIntegral 1 (fractionalIntegral α (deriv g)) y := fun y hy ↦ by
    have e1 := fractionalIntegral_fractionalIntegral hα h1α hf (Or.inl (by linarith))
      (Ioo_subset_Ioc_self hy)
    rw [add_sub_cancel, fractionalIntegral_congr hy.1.le
      (hgf.symm.mono (Ioc_subset_Ioo_right hy.2))] at e1
    have hgy : AbsolutelyContinuousOnInterval g 0 y := hg.mono (by
      rw [uIcc_of_le hy.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right hy.2.le)
    rw [← e1, fractionalIntegral_eq_of_absolutelyContinuousOnInterval hα hgy, add_comm α,
      fractionalIntegral_fractionalIntegral one_pos hα hhI (Or.inl (by linarith))
        (Ioo_subset_Ioc_self hy)]
  have hf1 := hf.ae_hasDerivAt_fractionalIntegral_one
  have hh1 := (integrableOn_fractionalIntegral hα.le hhI).ae_hasDerivAt_fractionalIntegral_one
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf1 hh1 ⊢
  filter_upwards [hf1, hh1, ae_restrict_mem measurableSet_Ioo] with x hfx hhx hx
  have hpow : HasDerivAt (fun y ↦ g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α)
      (g 0 * (Real.Gamma (α + 1))⁻¹ * (α * x ^ (α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _
  have heq := hfx.unique ((hpow.add hhx).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hprim y hy))
  -- the coefficient identity `α / Γ(α + 1) = 1 / Γ(α)`
  have hΓ : g 0 * (Real.Gamma (α + 1))⁻¹ * (α * x ^ (α - 1)) =
      g 0 / Real.Gamma α * x ^ (α - 1) := by
    rw [Real.Gamma_add_one hα.ne']
    field_simp
  rw [fractionalIntegral_congr hx.1.le (hD.mono (Ioc_subset_Ioo_right hx.2)), heq, hΓ,
    add_sub_cancel_left]

end TauCeti
