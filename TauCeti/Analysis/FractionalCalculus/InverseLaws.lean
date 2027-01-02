/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Deriv
public import TauCeti.Analysis.FractionalCalculus.Semigroup
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Continuity
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.AbsolutelyContinuousCurve

/-!
# Inverse laws of the Riemann–Liouville derivative

Let `I^μ` be the Riemann–Liouville integral (`TauCeti.fractionalIntegral`) and
`D^α = D^m I^(m - α)`, `m = ⌊α⌋₊ + 1`, the Riemann–Liouville derivative
(`TauCeti.riemannLiouvilleDeriv`), both with base point `0`, and let `f` be integrable on
`(0, T]` with values in a Banach space. This file proves that `D^α` is a left inverse of `I^α`:
`D^α I^α f = f` almost everywhere on `(0, T]` for `α > 0`. In the other order there is a correction
term: for `0 < α < 1` and `f` with values in a space with the Radon–Nikodým property, such as `ℝ`,
if `I^(1 - α) f` agrees on `(0, T)` with a function `g` absolutely continuous on `[0, T]`, then
`I^α D^α f = f - x^(α - 1) / Γ(α) • g(0)` almost everywhere on `(0, T]`. On the range of `I^α`
the two operators are mutually inverse: `I^α D^α f = f` on `(0, T]` for `α ≥ 0` and `f = I^α φ`
with `φ` integrable on `(0, T]`, and the composition law `D^μ D^ν f = D^(μ + ν) f` holds almost
everywhere on `(0, T]` for `μ, ν ≥ 0` and `f = I^(μ + ν) φ` almost everywhere on `(0, T]` with `φ`
integrable there. These laws are how the Riemann–Liouville derivative turns fractional
differential equations into integral equations.

## Main results

* `MeasureTheory.IntegrableOn.iteratedDeriv_fractionalIntegral_add_natCast_of_continuousAt` gives
  `D^n I^(μ + n) f = I^μ f` at `x ∈ (0, T)` for `μ > 0` when `I^μ f` is continuous at `x`.
* `TauCeti.fractionalIntegral_eq_of_absolutelyContinuousOnInterval` gives
  `I^α g(x) = x^α / Γ(α + 1) • g(0) + I^(α + 1) g'(x)` for `α > 0`, `x ≥ 0` and absolutely
  continuous `g` on `[0, x]` with values in a space with the Radon–Nikodým property.
* `MeasureTheory.IntegrableOn.eqOn_iteratedDeriv_fractionalIntegral_add_natCast`: for `μ ≥ 1`,
  the `n`-th derivative of `I^(μ + n) f` is `I^μ f` at every point of `(0, T)`.
* `TauCeti.iteratedDeriv_fractionalIntegral_natCast`: for `E` complete, `D^n I^n f = f` almost
  everywhere on `(0, T]` for integers `n ≥ 1`, with `D^n` the iterated derivative.
* `MeasureTheory.IntegrableOn.riemannLiouvilleDeriv_zero_ae`: for `E` complete, `D^0 f = f`
  almost everywhere on `(0, T]`.
* `TauCeti.riemannLiouvilleDeriv_fractionalIntegral`: for `E` complete, the left-inverse law
  `D^α I^α f = f` almost everywhere on `(0, T]`, for `α > 0`.
* `TauCeti.fractionalIntegral_riemannLiouvilleDeriv`: the correction term,
  `I^α D^α f = f - x^(α - 1) / Γ(α) • g(0)` almost everywhere on `(0, T]`, for `0 < α < 1` and
  values in a space with the Radon–Nikodým property.
* `TauCeti.riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral`: for `E` complete, `D^α f = φ`
  almost everywhere on `(0, T]` when `f = I^α φ` almost everywhere there, with `φ` integrable and
  `α > 0`.
* `TauCeti.fractionalIntegral_riemannLiouvilleDeriv_of_eqOn_fractionalIntegral`: `I^α D^α f = f` on
  `(0, T]` when `f = I^α φ` there, with `φ` integrable and `α ≥ 0`.
* `TauCeti.riemannLiouvilleDeriv_riemannLiouvilleDeriv`: `D^μ D^ν f = D^(μ + ν) f` almost
  everywhere on `(0, T]` when `f = I^(μ + ν) φ` almost everywhere there with `φ` integrable on
  `(0, T]`, for `μ, ν ≥ 0`.

## Implementation notes

By the semigroup law at every point (`TauCeti.fractionalIntegral_fractionalIntegral`, applicable
because `(m - α) + α = m ≥ 1`), `I^(m - α) I^α f = I^m f` on `(0, T]`. For `μ ≥ 1`, `I^μ f` is
continuous on `[0, T]` and `I^(μ + 1) f` is its primitive, so on `(0, T)` the derivative of
`I^(μ + 1) f` is `I^μ f` (`TauCeti.continuousOn_fractionalIntegral_of_one_le`,
`TauCeti.hasStrictDerivAt_fractionalIntegral_add_one_of_one_le`). Thus the `(m - 1)`-st derivative
of `I^m f` is `I^1 f` on `(0, T)`, and one last derivative gives `f` almost everywhere by the
Lebesgue differentiation theorem. For the correction term, `D^α f = g'` on `(0, T)` and
`g = g(0) + I^1 g'` (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_hasRNP`), so the
semigroup law gives `I^1 f = I^α g = x^α / Γ(α + 1) • g(0) + I^1 I^α g'` on `(0, T)`, which is
differentiated almost everywhere.

## References

* B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/FractionalIntegral/RiemannLiouville.lean`. The proofs of
  `riemannLiouvilleDeriv_fractionalIntegral` and
  `MeasureTheory.IntegrableOn.eqOn_iteratedDeriv_fractionalIntegral_add_natCast` follow
  `riemannLiouvilleDeriv_riemannLiouvilleIntegral` and
  `iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`, respectively, adapted to real
  orders and base point zero.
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

/-! ### The left-inverse law -/

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, the `n`-th derivative of `I^(μ + n) f` is `I^μ f`
at every point of `(0, T)`. -/
theorem _root_.MeasureTheory.IntegrableOn.eqOn_iteratedDeriv_fractionalIntegral_add_natCast
    (hf : IntegrableOn f (Ioc 0 T)) {μ : ℝ} (hμ : 1 ≤ μ) (n : ℕ) :
    EqOn (iteratedDeriv n (fractionalIntegral (μ + n) f)) (fractionalIntegral μ f) (Ioo 0 T) := by
  induction n with
  | zero => simp [EqOn]
  | succ n ih =>
    intro x hx
    have hderiv : EqOn (deriv (fractionalIntegral (μ + n + 1) f))
        (fractionalIntegral (μ + n) f) (Ioo 0 T) := fun y hy ↦
      (hasStrictDerivAt_fractionalIntegral_add_one_of_one_le
        (le_add_of_le_of_nonneg hμ n.cast_nonneg) hf hy).hasDerivAt.deriv
    rw [Nat.cast_succ, ← add_assoc, iteratedDeriv_succ',
      hderiv.iteratedDeriv_of_isOpen isOpen_Ioo n hx, ih hx]

/-- For `μ > 0` and `f` integrable on `(0, T]`, the `n`-th derivative of `I^(μ + n) f` equals
`I^μ f` at any `x ∈ (0, T)` where `I^μ f` is continuous. -/
theorem
    _root_.MeasureTheory.IntegrableOn.iteratedDeriv_fractionalIntegral_add_natCast_of_continuousAt
    (hf : IntegrableOn f (Ioc 0 T)) {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo 0 T)
    (hc : ContinuousAt (fractionalIntegral μ f) x) (n : ℕ) :
    iteratedDeriv n (fractionalIntegral (μ + n) f) x = fractionalIntegral μ f x := by
  cases n with
  | zero => simp
  | succ n =>
    have heq := hf.eqOn_iteratedDeriv_fractionalIntegral_add_natCast
      (show 1 ≤ μ + 1 by linarith) n
    rw [Nat.cast_succ, add_comm (n : ℝ) 1, ← add_assoc, iteratedDeriv_succ,
      (heq.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq]
    exact (hasStrictDerivAt_fractionalIntegral_add_one hμ hf hx hc).hasDerivAt.deriv

/-- **Left inverse at integer order**: for an integer `n ≥ 1` and `f` integrable on `(0, T]`
with values in a Banach space, the `n`-th derivative of `I^n f` is `f` almost everywhere on
`(0, T]`. -/
theorem iteratedDeriv_fractionalIntegral_natCast [CompleteSpace E] {n : ℕ} (hn : n ≠ 0)
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), iteratedDeriv n (fractionalIntegral n f) x = f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  filter_upwards [hf.ae_hasDerivAt_fractionalIntegral_one, ae_restrict_Ioc_mem_Ioo 0 T]
    with x hx hxT
  rw [iteratedDeriv_succ, Nat.cast_succ, add_comm (n : ℝ) 1,
    ((hf.eqOn_iteratedDeriv_fractionalIntegral_add_natCast le_rfl n).eventuallyEq_of_mem
      (Ioo_mem_nhds hxT.1 hxT.2)).deriv_eq, hx.deriv]

/-- The Riemann–Liouville derivative of order `0` of a function `f` integrable on `(0, T]` with
values in a Banach space is `f` almost everywhere on `(0, T]`. -/
theorem _root_.MeasureTheory.IntegrableOn.riemannLiouvilleDeriv_zero_ae [CompleteSpace E]
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), riemannLiouvilleDeriv 0 f x = f x := by
  simpa [riemannLiouvilleDeriv_def] using iteratedDeriv_fractionalIntegral_natCast one_ne_zero hf

/-- **Left-inverse law of the Riemann–Liouville derivative**: for `α > 0` and `f` integrable on
`(0, T]` with values in a Banach space, `D^α I^α f = f` almost everywhere on `(0, T]`. -/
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
  filter_upwards [iteratedDeriv_fractionalIntegral_natCast (n := m) (by simp [hm]) hf,
    ae_restrict_Ioc_mem_Ioo 0 T] with x hx hxT
  rw [riemannLiouvilleDeriv_def, ← hm, hI.iteratedDeriv_of_isOpen isOpen_Ioo _ hxT, hx]

/-! ### Consequences on the range of `I^α` -/

/-- **`D^α` inverts `I^α` on its range**: for `α > 0` and `φ` integrable on `(0, T]` with values
in a Banach space, if `f = I^α φ` almost everywhere on `(0, T]`, then `D^α f = φ` almost
everywhere there. -/
theorem riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral [CompleteSpace E] {α : ℝ} (hα : 0 < α)
    {φ : ℝ → E} (hφ : IntegrableOn φ (Ioc 0 T))
    (hf : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral α φ) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), riemannLiouvilleDeriv α f x = φ x := by
  filter_upwards [riemannLiouvilleDeriv_fractionalIntegral hα hφ, ae_restrict_Ioc_mem_Ioo 0 T]
    with x hx hxT
  rw [hf.riemannLiouvilleDeriv_eq hxT, hx]

/-- **`I^α` inverts `D^α` on its range**: for `α ≥ 0`, if `f = I^α φ` on `(0, T]` for some `φ`
integrable on `(0, T]`, then `I^α D^α f = f` at every point of `(0, T]`. For `α = 0` both sides
vanish there, through Mathlib's `Γ(0)⁻¹ = 0`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv_of_eqOn_fractionalIntegral {α : ℝ} (hα : 0 ≤ α)
    {φ : ℝ → E} (hφ : IntegrableOn φ (Ioc 0 T)) (hf : EqOn f (fractionalIntegral α φ) (Ioc 0 T)) :
    EqOn (fractionalIntegral α (riemannLiouvilleDeriv α f)) f (Ioc 0 T) := by
  intro x hx
  by_cases hE : CompleteSpace E
  swap
  · simp [hf hx, fractionalIntegral_of_not_completeSpace hE]
  rcases hα.eq_or_lt with rfl | hα
  · rw [hf hx, fractionalIntegral_zero, fractionalIntegral_zero]
  have h := riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral hα hφ
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hf))
  rw [hf hx, fractionalIntegral_congr_ae hx.1.le
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) h)]

/-- **Composition law of the Riemann–Liouville derivative**: for `μ, ν ≥ 0`, if `f = I^(μ + ν) φ`
almost everywhere on `(0, T]` for some `φ` integrable on `(0, T]`, then `D^μ D^ν f = D^(μ + ν) f`
almost everywhere on `(0, T]`. When `μ + ν > 0` and `E` is complete, both sides are `φ` almost
everywhere. Without the condition on `f` the law fails: `D^(1/2) D^(1/2) t^(-1/2) = 0`, while
`D^1 t^(-1/2) = -t^(-3/2)/2`. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleDeriv {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {φ : ℝ → E} (hφ : IntegrableOn φ (Ioc 0 T))
    (hf : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral (μ + ν) φ) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      riemannLiouvilleDeriv μ (riemannLiouvilleDeriv ν f) x =
        riemannLiouvilleDeriv (μ + ν) f x := by
  by_cases hE : CompleteSpace E
  swap
  · exact ae_of_all _ fun x ↦ by simp [riemannLiouvilleDeriv_of_not_completeSpace hE]
  rcases hν.eq_or_lt with rfl | hν
  · -- `D^0 f = f` almost everywhere, and `D^μ` only sees `f` almost everywhere
    have hfi : IntegrableOn f (Ioc 0 T) :=
      (integrableOn_fractionalIntegral (by linarith) hφ).congr hf.symm
    filter_upwards [ae_restrict_Ioc_mem_Ioo 0 T] with x hxT
    rw [EventuallyEq.riemannLiouvilleDeriv_eq hfi.riemannLiouvilleDeriv_zero_ae hxT, add_zero]
  rcases hμ.eq_or_lt with rfl | hμ
  · -- `D^ν f = φ` almost everywhere, and `D^0` fixes integrable functions almost everywhere
    rw [zero_add] at hf
    have h := riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral hν hφ hf
    filter_upwards [IntegrableOn.riemannLiouvilleDeriv_zero_ae
      (hφ.congr (h.mono fun _ hx ↦ hx.symm))] with x hx
    rw [hx, zero_add]
  -- `f = I^ν I^μ φ` almost everywhere, so `D^ν f = I^μ φ` and `D^μ D^ν f = φ = D^(μ + ν) f`
  have hνμ : f =ᵐ[volume.restrict (Ioc 0 T)] fractionalIntegral ν (fractionalIntegral μ φ) := by
    filter_upwards [hf, fractionalIntegral_fractionalIntegral_ae hν hμ hφ] with x hx h
    rw [hx, h, add_comm]
  have h₁ := riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral hν
    (integrableOn_fractionalIntegral hμ.le hφ) hνμ
  filter_upwards [riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral hμ hφ h₁,
    riemannLiouvilleDeriv_of_ae_eq_fractionalIntegral (add_pos hμ hν) hφ hf] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-! ### The correction term -/

/-- For `α > 0`, `x ≥ 0` and `g` absolutely continuous on `[0, x]` with values in a space
with the Radon–Nikodým property, `I^α g(x) = x^α / Γ(α + 1) • g(0) + I^(α + 1) g'(x)`.
The initial value gives the correction term in `I^α D^α f`. -/
theorem fractionalIntegral_eq_of_absolutelyContinuousOnInterval (hE : HasRNP E) {α x : ℝ}
    (hα₀ : 0 < α) (hx : 0 ≤ x) {g : ℝ → E} (hg : AbsolutelyContinuousOnInterval g 0 x) :
    fractionalIntegral α g x = (x ^ α / Real.Gamma (α + 1)) • g 0 +
      fractionalIntegral (α + 1) (deriv g) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hα₀.ne']
  have := hE.completeSpace
  have hh : IntegrableOn (deriv g) (Ioc 0 x) :=
    hg.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace.left
  have hsub {t : ℝ} (ht : t ∈ Ioc 0 x) : uIcc 0 t ⊆ uIcc 0 x :=
    uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1.le ht.2)
  -- `g - g(0) = I^1 g'` on `(0, x]`
  have hgI : EqOn (fun t ↦ g t - g 0) (fractionalIntegral 1 (deriv g)) (Ioc 0 x) := fun t ht ↦ by
    rw [fractionalIntegral_one, (hg.mono (hsub ht)).integral_deriv_eq_sub_of_hasRNP hE]
  -- the integrals defining `I^α g(x)` and the integral of the constant function converge
  have hk := intervalIntegrable_sub_rpow (by linarith : -1 < α - 1) 0 x
  have h₁ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g t) volume 0 x :=
    hk.smul_continuousOn hg.continuousOn
  have h₂ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g 0) volume 0 x :=
    hk.smul_continuousOn continuousOn_const
  -- `I^α` of the constant `g(0)` is `x^α / Γ(α + 1) • g(0)`
  have hconst : fractionalIntegral α (fun _ ↦ g 0) x = (x ^ α / Real.Gamma (α + 1)) • g 0 := by
    have h := fractionalIntegral_smul_const α (fun t ↦ t ^ (0 : ℝ)) (g 0) x
    rw [fractionalIntegral_rpow hα₀ (by norm_num) hx] at h
    simpa [div_eq_inv_mul] using h
  calc fractionalIntegral α g x
      = fractionalIntegral α (fun _ ↦ g 0) x + fractionalIntegral α (fun t ↦ g t - g 0) x := by
        rw [fractionalIntegral_sub (g₂ := fun _ ↦ g 0) h₁ h₂, add_sub_cancel]
    _ = _ := by
        rw [hconst, fractionalIntegral_congr hx.le hgI,
          fractionalIntegral_fractionalIntegral hα₀ one_pos hh (Or.inl (by linarith))
            (right_mem_Ioc.2 hx)]

/-- **The correction term in `I^α D^α f`**: for `0 < α < 1` and `f` integrable on `(0, T]` with
values in a space with the Radon–Nikodým property, such that `I^(1 - α) f` agrees on `(0, T)` with
a function `g` absolutely continuous on `[0, T]`, `I^α D^α f = f - x^(α - 1) / Γ(α) • g(0)` almost
everywhere on `(0, T]`. For real-valued `f` the hypothesis on the space is
`TauCeti.hasRNP_rclike`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv (hE : HasRNP E) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {g : ℝ → E} (hf : IntegrableOn f (Ioc 0 T))
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioo 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      fractionalIntegral α (riemannLiouvilleDeriv α f) x =
        f x - (x ^ (α - 1) / Real.Gamma α) • g 0 := by
  have := hE.completeSpace
  have hh : IntegrableOn (deriv g) (Ioc 0 T) :=
    hg.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace.left
  -- `D^α f = g'` on `(0, T)`
  have hD : riemannLiouvilleDeriv α f =ᵐ[volume.restrict (Ioc 0 T)] deriv g := by
    filter_upwards [ae_restrict_Ioc_mem_Ioo 0 T] with x hx
    rw [riemannLiouvilleDeriv_of_lt_one hα₁, (hfg.eventuallyEq_of_mem
      (Ioo_mem_nhds hx.1 hx.2)).deriv_eq]
  -- differentiate `I^1 f = x^α / Γ(α + 1) • g(0) + I^1 I^α g'` almost everywhere
  filter_upwards [hf.ae_hasDerivAt_fractionalIntegral_one,
    (integrableOn_fractionalIntegral hα₀.le hh).ae_hasDerivAt_fractionalIntegral_one,
    ae_restrict_Ioc_mem_Ioo 0 T] with x h₁ h₂ hx
  have heq : (fun y ↦ (y ^ α / Real.Gamma (α + 1)) • g 0 +
      fractionalIntegral 1 (fractionalIntegral α (deriv g)) y) =ᶠ[𝓝 x]
      fractionalIntegral 1 f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hgy := hg.mono (uIcc_subset_uIcc_left (mem_uIcc_of_le hy.1.le hy.2.le))
    have hy' := Ioo_subset_Ioc_self hy
    have heq : EqOn (fractionalIntegral (1 - α) f) g (Ioc 0 y) :=
      hfg.mono (Ioc_subset_Ioo_right hy.2)
    rw [fractionalIntegral_fractionalIntegral one_pos hα₀ hh (Or.inl (by linarith)) hy',
      add_comm 1 α,
      ← fractionalIntegral_eq_of_absolutelyContinuousOnInterval hE hα₀ hy.1.le hgy,
      ← fractionalIntegral_congr hy.1.le heq,
      fractionalIntegral_fractionalIntegral hα₀ (by linarith) hf (Or.inl (by linarith)) hy',
      add_sub_cancel]
  have h₃ := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).div_const
    (Real.Gamma (α + 1))).smul_const (g 0)).add h₂
  rw [fractionalIntegral_congr_ae hx.1.le
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2.le) hD),
    (h₁.congr_of_eventuallyEq heq).unique h₃, Real.Gamma_add_one hα₀.ne',
    mul_div_mul_left _ _ hα₀.ne', add_sub_cancel_left]

end TauCeti
