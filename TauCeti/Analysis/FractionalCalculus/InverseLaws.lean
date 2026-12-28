/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouvilleDeriv
public import TauCeti.Analysis.FractionalCalculus.Semigroup
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Inverse laws of the Riemann–Liouville derivative

Let `I^μ` be the Riemann–Liouville integral (`TauCeti.fractionalIntegral`) and
`D^α = D^m I^(m - α)`, `m = ⌊α⌋₊ + 1`, the Riemann–Liouville derivative
(`TauCeti.riemannLiouvilleDeriv`), both with base point `0`, and let `f` be integrable on
`(0, T]`. This file proves that `D^α` is a left inverse of `I^α`: `D^α I^α f = f` almost everywhere
on `(0, T]` for `α > 0`. In the other order there is a correction term: for `0 < α < 1`, if
`I^(1 - α) f` is absolutely continuous on `[0, T]` with value `g(0)` at `0`, then
`I^α D^α f = f - g(0) x^(α - 1) / Γ(α)`. On the range of `I^α` the two operators are mutually
inverse, `I^α D^α f = f` for `f = I^α φ`, and the composition law `D^μ D^ν f = D^(μ + ν) f` holds
for `f = I^(μ + ν) φ`. These laws are how the Riemann–Liouville derivative turns fractional
differential equations into integral equations.

## Main results

* `TauCeti.continuousOn_fractionalIntegral_of_one_le`: for `μ ≥ 1`, `I^μ f` is continuous on
  `[0, T]`.
* `TauCeti.hasDerivAt_fractionalIntegral_add_one`: for `μ ≥ 1`, `(I^(μ + 1) f)' = I^μ f` on
  `(0, T)`.
* `TauCeti.ae_hasDerivAt_fractionalIntegral_one`: `(I^1 f)' = f` almost everywhere on `(0, T]`.
* `TauCeti.iteratedDeriv_fractionalIntegral_natCast`: `D^n I^n f = f` almost everywhere on
  `(0, T]` for integers `n ≥ 1`, with `D^n` the iterated derivative.
* `TauCeti.riemannLiouvilleDeriv_zero`: `D^0 f = f` almost everywhere on `(0, T]`.
* `TauCeti.riemannLiouvilleDeriv_fractionalIntegral`: the left-inverse law `D^α I^α f = f`
  almost everywhere on `(0, T]`, for `α > 0`.
* `TauCeti.fractionalIntegral_riemannLiouvilleDeriv`: the correction term,
  `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on `(0, T]`, for `0 < α < 1`.
* `TauCeti.fractionalIntegral_riemannLiouvilleDeriv_of_eqOn`: `I^α D^α f = f` on `(0, T]` when
  `f = I^α φ` there, with `φ` integrable and `α ≥ 0`.
* `TauCeti.riemannLiouvilleDeriv_riemannLiouvilleDeriv`: `D^μ D^ν f = D^(μ + ν) f` almost
  everywhere on `(0, T]` when `f = I^(μ + ν) φ` there, for `μ, ν ≥ 0`.

## Implementation notes

By the semigroup law at every point (`TauCeti.fractionalIntegral_fractionalIntegral`, applicable
because `(m - α) + α = m ≥ 1`), `I^(m - α) I^α f = I^m f` on `(0, T]`. For `μ ≥ 1`, `I^μ f` is
continuous on `[0, T]` and `I^(μ + 1) f` is its primitive, so on `(0, T)` the derivative of
`I^(μ + 1) f` is `I^μ f`; hence the `(m - 1)`-st derivative of `I^m f` is `I^1 f` on `(0, T)`,
and one last derivative gives `f` almost everywhere by the Lebesgue differentiation theorem. For
the correction term, `D^α f = g'` on `(0, T)` and `g = g(0) + I^1 g'`
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), so the semigroup law gives
`I^1 f = I^α g = g(0) x^α / Γ(α + 1) + I^1 I^α g'` on `(0, T]`, which is differentiated almost
everywhere.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.13, p. 29, Theorem 2.14, p. 30, and Theorems 2.22 and
  2.23, p. 39.
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, Berlin, 2014, (E.3.6), p. 335.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E}

/-- Almost every point of `(0, T]` lies in `(0, T)`. -/
private lemma ae_restrict_Ioc_mem_Ioo (T : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) T)), x ∈ Ioo 0 T := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

/-- In an incomplete space every Bochner integral, hence every fractional integral, is `0`. -/
private lemma fractionalIntegral_of_not_completeSpace (hE : ¬CompleteSpace E) (μ : ℝ)
    (g : ℝ → E) : fractionalIntegral μ g = 0 :=
  funext fun _ ↦ by
    simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]

/-- In an incomplete space every Riemann–Liouville derivative is `0`. -/
private lemma riemannLiouvilleDeriv_of_not_completeSpace (hE : ¬CompleteSpace E) (α : ℝ)
    (g : ℝ → E) : riemannLiouvilleDeriv α g = 0 :=
  funext fun _ ↦ by
    simp [riemannLiouvilleDeriv_def, fractionalIntegral_of_not_completeSpace hE]

/-! ### Regularity of `I^μ f` for `μ ≥ 1` -/

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, the fractional integral `I^μ f` is continuous on
`[0, T]`. -/
theorem continuousOn_fractionalIntegral_of_one_le {μ : ℝ} (hμ : 1 ≤ μ)
    (hf : IntegrableOn f (Ioc 0 T)) : ContinuousOn (fractionalIntegral μ f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  -- on `[0, T]`, `I^μ f` is the primitive of `f` (for `μ = 1`) or of `I^(μ - 1) f` (for `μ > 1`)
  obtain ⟨g, hg, hfg⟩ : ∃ g : ℝ → E, IntegrableOn g (Ioc 0 T) ∧
      EqOn (fractionalIntegral μ f) (fun x ↦ ∫ t in (0 : ℝ)..x, g t) (Icc 0 T) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · exact ⟨f, hf, fun x _ ↦ fractionalIntegral_one f x⟩
    refine ⟨fractionalIntegral (μ - 1) f, integrableOn_fractionalIntegral (by linarith) hf,
      fun x hx ↦ ?_⟩
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp [fractionalIntegral_def]
    have h := fractionalIntegral_fractionalIntegral (ν := μ - 1) one_pos (by linarith) hf
      (Or.inl (by linarith)) ⟨hx0, hx.2⟩
    rw [add_sub_cancel, fractionalIntegral_one] at h
    exact h.symm
  refine ContinuousOn.congr ?_ hfg
  have hg' : IntegrableOn g (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).2 hg
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hg'

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, the derivative of `I^(μ + 1) f` is `I^μ f` at
every point of `(0, T)`. -/
theorem hasDerivAt_fractionalIntegral_add_one {μ x : ℝ} (hμ : 1 ≤ μ)
    (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [fractionalIntegral_of_not_completeSpace hE]
    exact hasDerivAt_const x 0
  have hc := continuousOn_fractionalIntegral_of_one_le hμ hf
  have hg : IntegrableOn (fractionalIntegral μ f) (Ioc 0 x) :=
    (integrableOn_fractionalIntegral (by linarith) hf).mono_set (Ioc_subset_Ioc_right hx.2.le)
  -- near `x`, `I^(μ + 1) f` is the primitive of `I^μ f`
  have heq : fractionalIntegral (μ + 1) f =ᶠ[𝓝 x]
      fun y ↦ ∫ t in (0 : ℝ)..y, fractionalIntegral μ f t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [← fractionalIntegral_one, fractionalIntegral_fractionalIntegral one_pos (by linarith) hf
      (Or.inl (by linarith)) (Ioo_subset_Ioc_self hy), add_comm 1 μ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  exact intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2 hg)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- **Lebesgue differentiation** for `I^1`: if `f` is integrable on `(0, T]`, then `I^1 f` has
derivative `f(x)` at almost every `x ∈ (0, T]`. -/
theorem ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E] (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT.le]
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hf
  rw [funext (fractionalIntegral_one f)]
  filter_upwards [ae_restrict_of_ae hfi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with x hx hxT
  exact hx (Icc_subset_uIcc (Ioc_subset_Icc_self hxT)) 0 left_mem_uIcc

/-! ### The left-inverse law -/

/-- On `(0, T)`, the `n`-th derivative of `I^(n + 1) f` is `I^1 f`. -/
private lemma eqOn_iteratedDeriv_fractionalIntegral_add_one (hf : IntegrableOn f (Ioc 0 T))
    (n : ℕ) :
    EqOn (iteratedDeriv n (fractionalIntegral (n + 1) f)) (fractionalIntegral 1 f) (Ioo 0 T) := by
  induction n with
  | zero => simp [EqOn]
  | succ n ih =>
    intro x hx
    have hderiv : EqOn (deriv (fractionalIntegral ((n + 1 : ℝ) + 1) f))
        (fractionalIntegral (n + 1) f) (Ioo 0 T) := fun y hy ↦
      (hasDerivAt_fractionalIntegral_add_one (le_add_of_nonneg_left n.cast_nonneg) hf hy).deriv
    rw [Nat.cast_succ, iteratedDeriv_succ', hderiv.iteratedDeriv_of_isOpen isOpen_Ioo n hx, ih hx]

/-- **Left inverse at integer order**: for an integer `n ≥ 1` and `f` integrable on `(0, T]`,
the `n`-th derivative of `I^n f` is `f` almost everywhere on `(0, T]`. -/
theorem iteratedDeriv_fractionalIntegral_natCast [CompleteSpace E] {n : ℕ} (hn : n ≠ 0)
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), iteratedDeriv n (fractionalIntegral n f) x = f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  filter_upwards [ae_hasDerivAt_fractionalIntegral_one hf, ae_restrict_Ioc_mem_Ioo T]
    with x hx hxT
  rw [iteratedDeriv_succ, Nat.cast_succ,
    ((eqOn_iteratedDeriv_fractionalIntegral_add_one hf n).eventuallyEq_of_mem
      (Ioo_mem_nhds hxT.1 hxT.2)).deriv_eq, hx.deriv]

/-- The Riemann–Liouville derivative of order `0` of a function `f` integrable on `(0, T]` is `f`
almost everywhere on `(0, T]`. -/
theorem riemannLiouvilleDeriv_zero [CompleteSpace E] (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), riemannLiouvilleDeriv 0 f x = f x := by
  simpa [riemannLiouvilleDeriv_def] using iteratedDeriv_fractionalIntegral_natCast one_ne_zero hf

/-- **Left-inverse law of the Riemann–Liouville derivative**: for `α > 0` and `f` integrable on
`(0, T]`, `D^α I^α f = f` almost everywhere on `(0, T]`. -/
theorem riemannLiouvilleDeriv_fractionalIntegral [CompleteSpace E] {α : ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      riemannLiouvilleDeriv α (fractionalIntegral α f) x = f x := by
  set m : ℕ := ⌊α⌋₊ + 1 with hm
  have hmα : 0 < (m : ℝ) - α := by
    rw [hm, Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  have hm1 : 1 ≤ (m : ℝ) - α + α := by
    rw [sub_add_cancel, hm, Nat.cast_add_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- `I^(m - α) I^α f = I^m f` at every point of `(0, T]`
  have hI : EqOn (fractionalIntegral ((m : ℝ) - α) (fractionalIntegral α f))
      (fractionalIntegral m f) (Ioo 0 T) := fun x hx ↦ by
    rw [fractionalIntegral_fractionalIntegral hmα hα hf (Or.inl hm1) (Ioo_subset_Ioc_self hx),
      sub_add_cancel]
  filter_upwards [iteratedDeriv_fractionalIntegral_natCast (Nat.succ_ne_zero _) hf,
    ae_restrict_Ioc_mem_Ioo T] with x hx hxT
  rw [riemannLiouvilleDeriv_def, hI.iteratedDeriv_of_isOpen isOpen_Ioo _ hxT, hx]

/-- If `f = I^α φ` almost everywhere on `(0, T]`, then `D^α f = φ` almost everywhere there. -/
private lemma riemannLiouvilleDeriv_ae_eq [CompleteSpace E] {α : ℝ} (hα : 0 < α) {φ : ℝ → E}
    (hφ : IntegrableOn φ (Ioc 0 T))
    (hf : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral α φ) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), riemannLiouvilleDeriv α f x = φ x := by
  filter_upwards [riemannLiouvilleDeriv_fractionalIntegral hα hφ, ae_restrict_Ioc_mem_Ioo T]
    with x hx hxT
  rw [riemannLiouvilleDeriv_congr_ae hf hxT, hx]

/-! ### Consequences on the range of `I^α` -/

/-- **`I^α` inverts `D^α` on its range**: for `α ≥ 0`, if `f = I^α φ` on `(0, T]` for some `φ`
integrable on `(0, T]`, then `I^α D^α f = f` at every point of `(0, T]`. For `α = 0` both sides
vanish there, through Mathlib's `Γ(0)⁻¹ = 0`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv_of_eqOn {α : ℝ} (hα : 0 ≤ α) {φ : ℝ → E}
    (hφ : IntegrableOn φ (Ioc 0 T)) (hf : EqOn f (fractionalIntegral α φ) (Ioc 0 T)) :
    EqOn (fractionalIntegral α (riemannLiouvilleDeriv α f)) f (Ioc 0 T) := by
  intro x hx
  by_cases hE : CompleteSpace E
  swap
  · simp [hf hx, fractionalIntegral_of_not_completeSpace hE]
  rcases hα.eq_or_lt with rfl | hα
  · rw [hf hx, fractionalIntegral_zero, fractionalIntegral_zero]
  have h := riemannLiouvilleDeriv_ae_eq hα hφ ((ae_restrict_iff' measurableSet_Ioc).2
    (ae_of_all _ hf))
  rw [hf hx, fractionalIntegral_congr_ae hx.1.le
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) h)]

/-- **Composition law of the Riemann–Liouville derivative**: for `μ, ν ≥ 0`, if `f = I^(μ + ν) φ`
on `(0, T]` for some `φ` integrable on `(0, T]`, then `D^μ D^ν f = D^(μ + ν) f` almost everywhere
on `(0, T]`. Both sides are then `φ` almost everywhere. Without the condition on `f` the law
fails: `D^(1/2) D^(1/2) t^(-1/2) = 0`, while `D^1 t^(-1/2) = -t^(-3/2)/2`. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleDeriv {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {φ : ℝ → E} (hφ : IntegrableOn φ (Ioc 0 T))
    (hf : EqOn f (fractionalIntegral (μ + ν) φ) (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      riemannLiouvilleDeriv μ (riemannLiouvilleDeriv ν f) x =
        riemannLiouvilleDeriv (μ + ν) f x := by
  by_cases hE : CompleteSpace E
  swap
  · exact ae_of_all _ fun x ↦ by simp [riemannLiouvilleDeriv_of_not_completeSpace hE]
  have hf' : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral (μ + ν) φ :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hf)
  rcases hν.eq_or_lt with rfl | hν
  · -- `D^0 f = f` almost everywhere, and `D^μ` only sees `f` almost everywhere
    have hfi : IntegrableOn f (Ioc 0 T) :=
      (integrableOn_fractionalIntegral (by linarith) hφ).congr_fun hf.symm measurableSet_Ioc
    filter_upwards [ae_restrict_Ioc_mem_Ioo T] with x hxT
    rw [riemannLiouvilleDeriv_congr_ae (riemannLiouvilleDeriv_zero hfi) hxT, add_zero]
  rcases hμ.eq_or_lt with rfl | hμ
  · -- `D^ν f = φ` almost everywhere, and `D^0` fixes integrable functions almost everywhere
    rw [zero_add] at hf'
    have h := riemannLiouvilleDeriv_ae_eq hν hφ hf'
    filter_upwards [riemannLiouvilleDeriv_zero (hφ.congr (h.mono fun _ hx ↦ hx.symm))] with x hx
    rw [hx, zero_add]
  -- `f = I^ν I^μ φ` almost everywhere, so `D^ν f = I^μ φ` and `D^μ D^ν f = φ = D^(μ + ν) f`
  have hνμ : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral ν (fractionalIntegral μ φ) := by
    filter_upwards [hf', fractionalIntegral_fractionalIntegral_ae hν hμ hφ] with x hx h
    rw [hx, h, add_comm]
  have h₁ := riemannLiouvilleDeriv_ae_eq hν (integrableOn_fractionalIntegral hμ.le hφ) hνμ
  filter_upwards [riemannLiouvilleDeriv_ae_eq hμ hφ h₁, riemannLiouvilleDeriv_ae_eq
    (add_pos hμ hν) hφ hf'] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-! ### The correction term -/

/-- The identity behind the correction term: if `I^(1 - α) f = g` on `(0, T]` with `g`
absolutely continuous on `[0, T]`, then `I^1 f = g(0) x^α / Γ(α + 1) + I^1 I^α g'` on `(0, T]`. -/
private lemma fractionalIntegral_one_eq_of_absolutelyContinuousOnInterval {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioc 0 T)) {x : ℝ} (hx : x ∈ Ioc 0 T) :
    fractionalIntegral 1 f x = g 0 * x ^ α / Real.Gamma (α + 1) +
      fractionalIntegral 1 (fractionalIntegral α (deriv g)) x := by
  have hT : 0 ≤ T := hx.1.le.trans hx.2
  have hh : IntegrableOn (deriv g) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg.intervalIntegrable_deriv
  -- `g - g(0) = I^1 g'` on `(0, x]`
  have hgI : EqOn (fun t ↦ g t - g 0) (fractionalIntegral 1 (deriv g)) (Ioc 0 x) := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right (ht.2.trans hx.2)
    rw [fractionalIntegral_one, (hg.mono hsub).integral_deriv_eq_sub]
  -- the integrals defining `I^α g(x)` and `I^α g(0)` converge
  have hk : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1)) volume 0 x := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
      (a := x - 0) (b := 0)).comp_sub_left x
  have hsub : uIcc 0 x ⊆ uIcc 0 T := by
    rw [uIcc_of_le hx.1.le, uIcc_of_le hT]
    exact Icc_subset_Icc_right hx.2
  have h₁ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g t) volume 0 x :=
    hk.mul_continuousOn (hg.continuousOn.mono hsub)
  have h₂ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g 0) volume 0 x := hk.mul_const _
  -- `I^α` of the constant `g(0)` is `g(0) x^α / Γ(α + 1)`
  have hconst : fractionalIntegral α (fun _ ↦ g 0) x = g 0 * x ^ α / Real.Gamma (α + 1) := by
    have h := fractionalIntegral_rpow hα₀ (β := 0) (by norm_num) hx.1
    simp only [Real.rpow_zero, zero_add, Real.Gamma_one] at h
    rw [show (fun _ : ℝ ↦ g 0) = fun _ ↦ g 0 • (1 : ℝ) by simp, fractionalIntegral_smul, h,
      smul_eq_mul]
    ring
  calc fractionalIntegral 1 f x
      = fractionalIntegral α (fractionalIntegral (1 - α) f) x := by
        rw [fractionalIntegral_fractionalIntegral hα₀ (by linarith) hf (Or.inl (by linarith)) hx,
          add_sub_cancel]
    _ = fractionalIntegral α g x :=
        fractionalIntegral_congr hx.1.le (hfg.mono (Ioc_subset_Ioc_right hx.2))
    _ = fractionalIntegral α (fun _ ↦ g 0) x + fractionalIntegral α (fun t ↦ g t - g 0) x := by
        rw [fractionalIntegral_sub (g₂ := fun _ ↦ g 0) h₁ h₂]
        abel
    _ = _ := by
        rw [hconst, fractionalIntegral_congr hx.1.le hgI,
          fractionalIntegral_fractionalIntegral hα₀ one_pos hh (Or.inl (by linarith)) hx,
          fractionalIntegral_fractionalIntegral one_pos hα₀ hh (Or.inl (by linarith)) hx,
          add_comm α 1]

/-- **The correction term in `I^α D^α f`**: for `0 < α < 1` and `f` real and integrable on
`(0, T]` such that `I^(1 - α) f` agrees on `(0, T]` with a function `g` absolutely continuous on
`[0, T]`, `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on `(0, T]`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T)) (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      fractionalIntegral α (riemannLiouvilleDeriv α f) x =
        f x - g 0 * x ^ (α - 1) / Real.Gamma α := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT.le]
  have hh : IntegrableOn (deriv g) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg.intervalIntegrable_deriv
  -- `D^α f = g'` on `(0, T)`
  have hD : riemannLiouvilleDeriv α f =ᵐ[volume.restrict (Ioc 0 T)] deriv g := by
    filter_upwards [ae_restrict_Ioc_mem_Ioo T] with x hx
    rw [riemannLiouvilleDeriv_of_lt_one hα₁, ((hfg.mono Ioo_subset_Ioc_self).eventuallyEq_of_mem
      (Ioo_mem_nhds hx.1 hx.2)).deriv_eq]
  -- differentiate `I^1 f = g(0) x^α / Γ(α + 1) + I^1 I^α g'` almost everywhere
  filter_upwards [ae_hasDerivAt_fractionalIntegral_one hf,
    ae_hasDerivAt_fractionalIntegral_one (integrableOn_fractionalIntegral hα₀.le hh),
    ae_restrict_Ioc_mem_Ioo T] with x h₁ h₂ hx
  have heq : (fun y ↦ g 0 * y ^ α / Real.Gamma (α + 1) +
      fractionalIntegral 1 (fractionalIntegral α (deriv g)) y) =ᶠ[𝓝 x]
      fractionalIntegral 1 f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (fractionalIntegral_one_eq_of_absolutelyContinuousOnInterval hα₀ hα₁ hf hg hfg
      (Ioo_subset_Ioc_self hy)).symm
  have h₃ := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).const_mul (g 0)).div_const
    (Real.Gamma (α + 1))).add h₂
  have hfx := (h₁.congr_of_eventuallyEq heq).unique h₃
  have hΓ := (Real.Gamma_pos_of_pos hα₀).ne'
  rw [fractionalIntegral_congr_ae hx.1.le
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2.le) hD), hfx,
    Real.Gamma_add_one hα₀.ne']
  field_simp
  ring

end TauCeti
