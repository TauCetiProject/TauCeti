/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.MeasureTheory.Function.Monotone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Weak derivatives on an interval

Let `F` be a Banach space and `u, u' : ℝ → F` locally integrable on the open interval `(a, b)`.
This file proves that `u'` is the weak derivative of `u` on `(a, b)` exactly when `u` is, almost
everywhere, a constant plus the primitive of `u'`:

`u t = c + ∫ s in t₀..t, u' s` for almost every `t ∈ (a, b)`,

for any base point `t₀ ∈ (a, b)`. When `u'` is integrable on the whole interval, `u` therefore has
a representative `v` continuous on `[a, b]`, every such representative satisfies the fundamental
theorem of calculus `v t - v s = ∫ r in s..t, u' r` on `[a, b]`, and, when `a < b`, it is bounded
by

`‖v t‖ ≤ ⨍ s in (a, b), ‖u s‖ + ∫ s in (a, b), ‖u' s‖`.

Since `v` oscillates by at most `∫ s in (a, b), ‖u' s‖` on `[a, b]`, Hölder's inequality gives the
Poincaré–Wirtinger inequality `‖u - ⨍ s in (a, b), u s‖_{Lᵖ(a, b)} ≤ (b - a) ‖u'‖_{Lᵖ(a, b)}`
for `1 ≤ p ≤ ∞`.

For values in a real inner product space and `a ≤ b`, a continuous representative `v` on `[a, b]`
of `u` with integrable weak derivative `u'` on `(a, b)` satisfies

`‖v b‖² - ‖v a‖² = ∫ t in a..b, 2 * ⟪v t, u' t⟫_ℝ`.

This is the inner-product version of `integral_mul_eq_half_sq_sub` in PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `69b65dd`,
`PDE/Spaces/Sobolev/Calculus/Slicing/WeakQuadraticFTC.lean` (Apache-2.0).
The chain rule on the interval suffices; no global weak derivative is assumed.

This is the theory of the vector-valued Sobolev space `W^{1,1}(a, b; F)`. It is the analytic
input for evolution equations, whose solutions are functions of time `t ∈ (0, T)` with values in a
function space `F`, and whose time derivatives are weak derivatives in this sense. The weak
derivative is `TauCeti.HasWeakLineDerivOn` for Lebesgue measure on `ℝ`, the open set `(a, b)` and
the direction `1`, so the test functions are the real smooth functions with compact support in
`(a, b)`.

## Proof

The primitive `w t = ∫ s in t₀..t, u' s` has weak derivative `u'`: against a test function `φ`
supported in `[α, β] ⊆ (a, b)`, the integration by parts
`TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le`, proved with Fubini's
theorem, turns `∫ φ' t • ∫ s in α..t, u' s` into `-∫ φ s • u' s`. Then
`u - w` has weak derivative `0`, so it is almost everywhere constant by the du Bois-Reymond lemma
`MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero`.

## Main declarations

* `TauCeti.hasWeakLineDerivOn_intervalIntegral`: the primitive of a locally integrable function
  is weakly differentiable, with weak derivative the function.
* `TauCeti.hasWeakLineDerivOn_intervalIntegral_left`: the same for the primitive from the left
  endpoint of the interval, when the function is integrable on the whole interval.
* `TauCeti.hasWeakLineDerivOn_of_intervalIntegral_test`: interval integration against smooth
  tests with support in the open interval gives the weak derivative there.
* `TauCeti.HasWeakLineDerivOn.exists_ae_eq_const`: a function with weak derivative `0` on an
  interval is almost everywhere constant there.
* `TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral` and
  `TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral`: a function is weakly
  differentiable on an interval exactly when it is almost everywhere a constant plus the primitive
  of its weak derivative.
* `TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_left`: the same with the primitive
  taken from the left endpoint, when the weak derivative is integrable.
* `TauCeti.HasWeakLineDerivOn.exists_eqOn_add_intervalIntegral_left`: if moreover the function is
  continuous on the open interval, the identity holds at every point of it.
* `TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_top`: the same on the whole line.
* `TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq`: if the weak derivative is integrable,
  the function has a representative continuous on the closed interval.
* `TauCeti.HasWeakLineDerivOn.eq_of_ae_eq_const_Ioo`: a weakly differentiable function has no
  jump; if it is almost everywhere constant on each side of a point, the two constants agree.
  `TauCeti.HasWeakLineDerivOn.eq_of_ae_eq_const_of_mem` is the same on any open set.
* `TauCeti.HasWeakLineDerivOn.integral_eq_sub`: the fundamental theorem of calculus for such a
  continuous representative.
* `TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_integral`: the change in `‖v‖²` between
  the endpoints is the integral of `2 * ⟪v, u'⟫_ℝ`.
* `TauCeti.HasWeakLineDerivOn.continuousOn_of_monotoneOn` and
  `TauCeti.HasWeakLineDerivOn.continuousOn_of_antitoneOn`: a monotone or antitone real function
  with a weak derivative on an open interval is continuous there, so it is its own continuous
  representative.
* `TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval` and
  `TauCeti.HasWeakLineDerivOn.ae_hasDerivAt`: absolute continuity and identification of the
  classical derivative of a continuous representative;
  `TauCeti.HasWeakLineDerivOn.ae_hasDerivAt_top` is the identification on the whole line.
* `TauCeti.HasWeakLineDerivOn.integral_eq_zero_iff_exists_absolutelyContinuousOnInterval`:
  zero integral of the weak derivative characterizes matching endpoint traces.
* `TauCeti.HasWeakLineDerivOn.integral_deriv_smul_eq_sub`: integration by parts against a `C¹`
  function for such a continuous representative.
* `TauCeti.HasWeakLineDerivOn.norm_sub_le_integral_norm`: the oscillation bound
  `‖v t - v s‖ ≤ ∫ r in (a, b), ‖u' r‖` of a continuous representative `v`.
* `TauCeti.HasWeakLineDerivOn.norm_sub_le_rpow_mul_eLpNorm`: if `u' ∈ Lʳ(a, b)`, `1 ≤ r ≤ ∞`, a
  continuous representative is Hölder continuous with exponent `1 - 1 / r`:
  `‖v t - v s‖ ≤ |t - s| ^ (1 - 1 / r) ‖u'‖_{Lʳ(a, b)}`.
* `TauCeti.HasWeakLineDerivOn.norm_le_setAverage_add_integral`: for `a < b`, the pointwise bound
  `‖v t‖ ≤ ⨍ s in (a, b), ‖u s‖ + ∫ s in (a, b), ‖u' s‖` of a continuous representative `v`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_sub_setAverage_le`: the Poincaré–Wirtinger inequality
  `‖u - ⨍ s in (a, b), u s‖_{Lᵖ(a, b)} ≤ (b - a) ‖u'‖_{Lᵖ(a, b)}` for `1 ≤ p ≤ ∞`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.9.2, Theorem 2.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §8.2,
  Theorem 8.2 and Lemmas 8.1 and 8.2 (the scalar case).
-/

public section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped Interval Distributions ENNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b t₀ : ℝ} {u u' v : ℝ → F}

/-! ### The primitive is weakly differentiable -/

section Primitive

variable [CompleteSpace F]

/-- **The primitive is weakly differentiable.** If the Banach-valued `u'` is locally integrable
on `Ioo a b` and `t₀ ∈ Ioo a b`, then `u'` is the weak derivative of its primitive
`t ↦ ∫ s in t₀..t, u' s` on `Ioo a b`. -/
theorem hasWeakLineDerivOn_intervalIntegral (hu' : LocallyIntegrableOn u' (Ioo a b))
    (ht₀ : t₀ ∈ Ioo a b) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ s in t₀..t, u' s) u' 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨‹_›,
    (hu'.continuousOn_primitive_of_ordConnected ordConnected_Ioo t₀).locallyIntegrableOn
      measurableSet_Ioo, hu', fun φ ↦ ?_⟩
  -- Choose `[α, β] ⊆ Ioo a b` whose interior contains `t₀` and the support of `φ`.
  obtain ⟨α, β, hsub, hαβ⟩ := IsCompact.exists_Icc_between (φ.hasCompactSupport.insert t₀)
    (insert_nonempty _ _) (insert_subset ht₀ φ.tsupport_subset)
  have ht₀αβ : t₀ ∈ Ioo α β := hsub (mem_insert _ _)
  have hle : α ≤ β := (ht₀αβ.1.trans ht₀αβ.2).le
  have hint : IntervalIntegrable u' volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2
      (hu'.integrableOn_compact_subset hαβ isCompact_Icc)
  have hφ : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφd : Continuous (deriv (φ : ℝ → ℝ)) := hφ.continuous_deriv le_rfl
  have hφ0 : ∀ t ∉ Ioo α β, (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsub (mem_insert_of_mem _ h))
  have hφ'0 : ∀ t ∉ Ioo α β, deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    Function.notMem_support.1 fun h ↦ ht (hsub (mem_insert_of_mem _ (support_deriv_subset h)))
  -- Both pairings only see `[α, β]`.
  have hαβ0 : ∀ g : ℝ → F, (∀ t ∉ Ioo α β, g t = 0) → ∫ t in α..β, g t = ∫ t, g t :=
    fun g hg ↦ integral_eq_integral_of_support_subset fun t ht ↦
      Ioo_subset_Ioc_self (not_not.1 fun h ↦ ht (hg t h))
  have hL : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • ∫ s in t₀..t, u' s =
      ∫ t in α..β, deriv (φ : ℝ → ℝ) t • ∫ s in t₀..t, u' s := by
    rw [hαβ0 _ (fun t ht ↦ by rw [hφ'0 t ht, zero_smul])]
    simp
  have hR : ∫ t, (φ : ℝ → ℝ) t • u' t = ∫ t in α..β, (φ : ℝ → ℝ) t • u' t :=
    (hαβ0 _ fun t ht ↦ by rw [hφ0 t ht, zero_smul]).symm
  -- Rebase the primitive at `α`; the constant `∫ s in α..t₀, u' s` pairs to zero with `φ'`.
  have hsplit : EqOn (fun t ↦ deriv (φ : ℝ → ℝ) t • ∫ s in t₀..t, u' s)
      (fun t ↦ deriv (φ : ℝ → ℝ) t • (∫ s in α..t, u' s) -
        deriv (φ : ℝ → ℝ) t • ∫ s in α..t₀, u' s) (uIcc α β) := fun t ht ↦ by
    dsimp only
    rw [← smul_sub, integral_interval_sub_left (hint.mono_set (uIcc_subset_uIcc_left ht))
      (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self ht₀αβ))))]
  -- The constant part pairs to zero with `φ'`, since `φ` vanishes at `α` and `β`.
  have hconst : ∫ t in α..β, deriv (φ : ℝ → ℝ) t • ∫ s in α..t₀, u' s = 0 := by
    rw [intervalIntegral.integral_smul_const,
      integral_deriv_eq_sub (fun x _ ↦ (hφ.differentiable one_ne_zero) x)
        (hφd.intervalIntegrable _ _)]
    simp [hφ0 α (by simp), hφ0 β (by simp)]
  rw [hL, hR, integral_congr hsplit, intervalIntegral.integral_sub ?_ ?_]
  · rw [hconst, sub_zero, TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      hle hφ hint, hφ0 β (by simp), zero_smul, zero_sub]
  · exact (hφd.continuousOn.smul
      (continuousOn_primitive_interval' hint left_mem_uIcc)).intervalIntegrable
  · exact (hφd.smul continuous_const).intervalIntegrable _ _

/-- **The primitive from an endpoint is weakly differentiable.** If `u'` is integrable on
`Ioo a b`, then `u'` is the weak derivative of its primitive `t ↦ ∫ s in a..t, u' s` on
`Ioo a b`. -/
theorem hasWeakLineDerivOn_intervalIntegral_left (hu' : IntegrableOn u' (Ioo a b)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ s in a..t, u' s) u' 1 := by
  rcases le_or_gt b a with hba | hab
  · -- On an empty interval every pair of functions is a weak derivative pair.
    have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    exact (hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
      (by simp [h0, EventuallyEq])
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hint : IntervalIntegrable u' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hu'
  have hsub : Ioo a b ⊆ uIcc a b := Ioo_subset_Icc_self.trans Icc_subset_uIcc
  -- Rebase the primitive at the midpoint, where `TauCeti.hasWeakLineDerivOn_intervalIntegral`
  -- applies.
  refine (((hasWeakLineDerivOn_const (∫ s in a..(a + b) / 2, u' s)).add
    (hasWeakLineDerivOn_intervalIntegral hu'.locallyIntegrableOn ht₀)).congr_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))).congr_ae_deriv
    (EventuallyEq.of_eq (zero_add u'))
  exact integral_add_adjacent_intervals (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (hsub ht₀))) (hint.mono_set (uIcc_subset_uIcc (hsub ht₀) (hsub ht)))

end Primitive

section Tests

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Interval integration against all compactly supported smooth tests gives the native weak
line derivative on the open interval. -/
theorem hasWeakLineDerivOn_of_intervalIntegral_test {a b : ℝ} (hab : a ≤ b)
    (P Q : ℝ → E) (hP : IntervalIntegrable P volume a b)
    (hQ : IntervalIntegrable Q volume a b)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • P s) =
        -(∫ s in a..b, φ s • Q s)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ P Q 1 := by
  apply hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance,
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hP).locallyIntegrableOn,
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hQ).locallyIntegrableOn, ?_⟩
  intro φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ,
    ← setIntegral_smul_eq_integral_smul φ]
  have ht := hweak φ φ.contDiff φ.tsupport_subset
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at ht
  simpa only [lineDeriv_one, TopologicalSpace.Opens.coe_mk] using ht

end Tests

/-! ### The fundamental theorem of calculus -/

/-- **The du Bois-Reymond lemma for weak derivatives.** A function whose weak derivative on
`Ioo a b` is `0` is almost everywhere equal to a constant on `Ioo a b`. -/
theorem HasWeakLineDerivOn.exists_ae_eq_const
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u 0 1) :
    ∃ c, u =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := by
  have := h.completeSpace
  refine h.locallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    fun ψ hψ hψs ↦ ?_
  have hψc : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
  simpa using h.integral_lineDeriv_smul_eq_neg_integral_smul ⟨ψ, hψ, hψc, hψs⟩

/-- **The fundamental theorem of calculus for weak derivatives.** If `u'` is the weak derivative
of `u` on `Ioo a b` and `t₀ ∈ Ioo a b`, then `u` is almost everywhere on `Ioo a b` equal to a
constant plus the primitive `t ↦ ∫ s in t₀..t, u' s`. -/
theorem HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) (ht₀ : t₀ ∈ Ioo a b) :
    ∃ c, u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in t₀..t, u' s := by
  have := h.completeSpace
  have hd := (h.sub (hasWeakLineDerivOn_intervalIntegral h.locallyIntegrableOn_deriv
    ht₀)).congr_ae_deriv (EventuallyEq.of_eq (sub_self u'))
  obtain ⟨c, hc⟩ := hd.exists_ae_eq_const
  refine ⟨c, ?_⟩
  filter_upwards [hc] with t ht
  rw [← ht, Pi.sub_apply, sub_add_cancel]

/-- **The fundamental theorem of calculus for weak derivatives, from the left endpoint.** If `u'`
is the weak derivative of `u` on `Ioo a b` and `u'` is integrable on `Ioo a b`, then `u` is almost
everywhere on `Ioo a b` equal to a constant plus the primitive `t ↦ ∫ s in a..t, u' s`. -/
theorem HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_left
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) (hu' : IntegrableOn u' (Ioo a b)) :
    ∃ c, u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in a..t, u' s := by
  have := h.completeSpace
  obtain ⟨c, hc⟩ := ((h.sub (hasWeakLineDerivOn_intervalIntegral_left hu')).congr_ae_deriv
    (EventuallyEq.of_eq (sub_self u'))).exists_ae_eq_const
  refine ⟨c, ?_⟩
  filter_upwards [hc] with t ht
  rw [← ht, Pi.sub_apply, sub_add_cancel]

/-- **Weak derivatives on an interval.** For `u'` locally integrable on `Ioo a b` and
`t₀ ∈ Ioo a b`, `u'` is the weak derivative of `u` on `Ioo a b` exactly when `u` is almost
everywhere on `Ioo a b` a constant plus the primitive `t ↦ ∫ s in t₀..t, u' s`. -/
theorem hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral [CompleteSpace F]
    (hu' : LocallyIntegrableOn u' (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 ↔
      ∃ c, u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in t₀..t, u' s := by
  refine ⟨fun h ↦ h.exists_ae_eq_add_intervalIntegral ht₀, fun ⟨c, hc⟩ ↦ ?_⟩
  have h := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) c).add
    (hasWeakLineDerivOn_intervalIntegral hu' ht₀)
  exact (h.congr_ae hc.symm).congr_ae_deriv (EventuallyEq.of_eq (zero_add u'))

/-- **The fundamental theorem of calculus for weak derivatives on the line.** If `u'` is the weak
derivative of `u` on all of `ℝ`, then `u` is almost everywhere equal to a constant plus the
primitive `t ↦ ∫ s in t₀..t, u' s`, for any base point `t₀`. -/
theorem HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_top
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (t₀ : ℝ) :
    ∃ c, u =ᵐ[volume] fun t ↦ c + ∫ s in t₀..t, u' s := by
  let I (n : ℕ) : Set ℝ := Ioo (t₀ - (n + 1)) (t₀ + (n + 1))
  have hI (n : ℕ) := (h.mono (Ω' := ⟨I n, isOpen_Ioo⟩) le_top).exists_ae_eq_add_intervalIntegral
    (t₀ := t₀) ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩
  choose c hc using hI
  refine ⟨c 0, ?_⟩
  -- The constants agree, since every interval contains `I 0`, which has positive measure.
  have hc0 (n : ℕ) : c n = c 0 := by
    have hsub : I 0 ⊆ I n := Ioo_subset_Ioo (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
      (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
    have : (ae (volume.restrict (I 0))).NeBot := ae_restrict_neBot.2 (by simp [I])
    obtain ⟨t, htn, ht0⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub (hc n)).and (hc 0)).exists
    exact add_right_cancel (htn.symm.trans ht0)
  have hU : (⋃ n, I n) = univ := eq_univ_of_forall fun t ↦ mem_iUnion.2 <| by
    obtain ⟨n, hn⟩ := exists_nat_gt |t - t₀|
    have := abs_lt.1 (hn.trans (lt_add_one _))
    exact ⟨n, by simp only [I, mem_Ioo]; constructor <;> linarith⟩
  have hae := (ae_restrict_iUnion_iff I fun t ↦ u t = c 0 + ∫ s in t₀..t, u' s).2 fun n ↦ by
    have h := hc n
    rw [hc0 n] at h
    exact h
  rwa [hU, Measure.restrict_univ] at hae

/-- If `u` is continuous on `Ioo a b` with an integrable weak derivative `u'` there, then `u` is, at
every point of `Ioo a b`, a constant plus the primitive `t ↦ ∫ s in a..t, u' s`. -/
theorem HasWeakLineDerivOn.exists_eqOn_add_intervalIntegral_left
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) (hu' : IntegrableOn u' (Ioo a b))
    (hu : ContinuousOn u (Ioo a b)) :
    ∃ c, EqOn u (fun t ↦ c + ∫ s in a..t, u' s) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, by simp [Ioo_eq_empty_of_le hba]⟩
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral_left hu'
  exact ⟨c, Measure.eqOn_open_of_ae_eq hc isOpen_Ioo hu (continuousOn_const.add
    ((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu'
      (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self))⟩

/-- **A continuous representative.** If `u'` is the weak derivative of `u` on `Ioo a b` and `u'`
is integrable on `Ioo a b`, then `u` agrees almost everywhere on `Ioo a b` with a function
continuous on `Icc a b`. -/
theorem HasWeakLineDerivOn.exists_continuousOn_ae_eq
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) :
    ∃ v, ContinuousOn v (Icc a b) ∧ u =ᵐ[volume.restrict (Ioo a b)] v := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨u, (subsingleton_Icc_of_ge hba).continuousOn _, EventuallyEq.rfl⟩
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral ht₀
  exact ⟨_, continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu'
      (Ioo_subset_Icc_self ht₀)), hc⟩

/-- **A weakly differentiable function has no jump.** Let `u` have a weak derivative on `(a, b)`
and let `a < c < b`. If `u` is almost everywhere equal to `y₀` on `(a, c)` and to `y₁` on
`(c, b)`, then `y₀ = y₁`. In particular the indicator function of a subinterval `(a, c)` is not
weakly differentiable on `(a, b)`. -/
theorem HasWeakLineDerivOn.eq_of_ae_eq_const_Ioo
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) {c : ℝ} (hac : a < c)
    (hcb : c < b) {y₀ y₁ : F} (h₀ : ∀ᵐ t ∂volume.restrict (Ioo a c), u t = y₀)
    (h₁ : ∀ᵐ t ∂volume.restrict (Ioo c b), u t = y₁) : y₀ = y₁ := by
  -- On a compact subinterval `[a', b']` around `c` the weak derivative is integrable, so `u` has
  -- a representative `v` continuous there.
  have ha' : a < (a + c) / 2 := by linarith
  have hc' : (a + c) / 2 < c := by linarith
  have hc'' : c < (c + b) / 2 := by linarith
  have hb' : (c + b) / 2 < b := by linarith
  have hu' : IntegrableOn u' (Ioo ((a + c) / 2) ((c + b) / 2)) :=
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset (Icc_subset_Ioo ha' hb')
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨v, hv, huv⟩ := (h.mono (Ω' := ⟨Ioo ((a + c) / 2) ((c + b) / 2), isOpen_Ioo⟩)
    (Ioo_subset_Ioo ha'.le hb'.le)).exists_continuousOn_ae_eq hu'
  -- `v` is constant on each open side of `c`, hence, by continuity, on its closure, so `v c` is
  -- both `y₀` and `y₁`.
  have side : ∀ {s t : ℝ} {y : F}, s < t → Icc s t ⊆ Icc ((a + c) / 2) ((c + b) / 2) →
      (∀ᵐ r ∂volume.restrict (Ioo s t), v r = y) → c ∈ Icc s t → v c = y := by
    intro s t y hst hsub hy hc
    have hIoo : Ioo s t ⊆ Icc ((a + c) / 2) ((c + b) / 2) := Ioo_subset_Icc_self.trans hsub
    have hEq : EqOn v (fun _ ↦ y) (Ioo s t) :=
      Measure.eqOn_open_of_ae_eq hy isOpen_Ioo (hv.mono hIoo) continuousOn_const
    exact hEq.of_subset_closure (hv.mono hsub) continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hst.ne]) hc
  have hv₀ : ∀ᵐ r ∂volume.restrict (Ioo ((a + c) / 2) c), v r = y₀ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hc''.le) huv,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ha'.le) h₀] with r h1 h2
    rw [← h1, h2]
  have hv₁ : ∀ᵐ r ∂volume.restrict (Ioo c ((c + b) / 2)), v r = y₁ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hc'.le) huv,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb'.le) h₁] with r h1 h2
    rw [← h1, h2]
  rw [← side hc' (Icc_subset_Icc_right hc''.le) hv₀ (right_mem_Icc.2 hc'.le),
    side hc'' (Icc_subset_Icc_left hc'.le) hv₁ (left_mem_Icc.2 hc''.le)]

/-- **A weakly differentiable function has no jump, on any open set.** Let `u` have a weak
derivative on an open set `Ω ⊆ ℝ` containing `c`, and let `δ > 0`. If `u` is almost everywhere
equal to `y₀` on `(c - δ, c)` and to `y₁` on `(c, c + δ)`, then `y₀ = y₁`. -/
theorem HasWeakLineDerivOn.eq_of_ae_eq_const_of_mem {Ω : Opens ℝ}
    (h : HasWeakLineDerivOn volume Ω u u' 1) {c : ℝ} (hc : c ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    {y₀ y₁ : F} (h₀ : ∀ᵐ t ∂volume.restrict (Ioo (c - δ) c), u t = y₀)
    (h₁ : ∀ᵐ t ∂volume.restrict (Ioo c (c + δ)), u t = y₁) : y₀ = y₁ := by
  -- Shrink to an interval `(c - r, c + r) ⊆ Ω` with `r ≤ δ` and apply the interval version.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen c hc
  have hr : 0 < min ε δ := lt_min hε hδ
  have hrε : min ε δ ≤ ε := min_le_left ε δ
  have hl : c - δ ≤ c - min ε δ := by linarith [min_le_right ε δ]
  have hr' : c + min ε δ ≤ c + δ := by linarith [min_le_right ε δ]
  have hsub : (⟨Ioo (c - min ε δ) (c + min ε δ), isOpen_Ioo⟩ : Opens ℝ) ≤ Ω := fun x hx =>
    hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine (h.mono hsub).eq_of_ae_eq_const_Ioo (by linarith) (by linarith) ?_ ?_
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hl) h₀
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr') h₁

/-- **The fundamental theorem of calculus for a continuous representative.** Let `u'` be the weak
derivative of `u` on `Ioo a b`, integrable on `Ioo a b`, and let `v` be continuous on `Icc a b`
and equal to `u` almost everywhere on `Ioo a b`. Then `∫ r in s..t, u' r = v t - v s` for all
`s, t ∈ Icc a b`. -/
theorem HasWeakLineDerivOn.integral_eq_sub
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ r in s..t, u' r = v t - v s := by
  rcases le_or_gt b a with hba | hab
  · rw [subsingleton_Icc_of_ge hba hs ht, integral_same, sub_self]
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral ht₀
  have hint : IntervalIntegrable u' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hu'
  set w : ℝ → _ := fun t ↦ c + ∫ r in (a + b) / 2..t, u' r with hw_def
  have hw : ContinuousOn w (Icc a b) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu'
      (Ioo_subset_Icc_self ht₀))
  -- Two functions continuous on `Icc a b` and almost everywhere equal on `Ioo a b` agree on
  -- `Icc a b`.
  have heq : EqOn v w (Icc a b) :=
    (Measure.eqOn_open_of_ae_eq (hae.symm.trans hc) isOpen_Ioo (hv.mono Ioo_subset_Icc_self)
      (hw.mono Ioo_subset_Icc_self)).of_subset_closure hv hw Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  have hsub : ∀ r ∈ Icc a b, IntervalIntegrable u' volume ((a + b) / 2) r := fun r hr ↦
    hint.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self ht₀)
      (uIcc_of_le hab.le ▸ hr))
  rw [heq ht, heq hs, hw_def, add_sub_add_left_eq_sub,
    integral_interval_sub_left (hsub t ht) (hsub s hs)]

/-- A continuous representative of a function with integrable weak derivative on an interval
is absolutely continuous on the closed interval. -/
theorem HasWeakLineDerivOn.absolutelyContinuousOnInterval
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval v a b := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hu'
  have hconst := (LipschitzWith.const (v a)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := b)
  refine (hconst.add (hint.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).congr fun t ht ↦ ?_
  simp only [Pi.add_apply]
  rw [h.integral_eq_sub hu' hv hae (left_mem_Icc.2 hab) (uIcc_of_le hab ▸ ht)]
  exact add_sub_cancel _ _

/-- The case of `HasWeakLineDerivOn.ae_hasDerivAt` where the weak derivative is integrable. -/
private theorem HasWeakLineDerivOn.ae_hasDerivAt_of_integrableOn
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt v (u' t) t := by
  have := h.completeSpace
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hu'
  filter_upwards [hint.ae_hasDerivAt_integral, volume.ae_ne b] with t ht htb hmem
  have htIoc : t ∈ Ioc a b := uIoc_of_le hab ▸ hmem
  have htI : t ∈ Ioo a b := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htb⟩
  refine ((ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add (v a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
  rw [h.integral_eq_sub hu' hv hae (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hs)]
  exact (add_sub_cancel _ _).symm

open scoped InnerProductSpace in
/-- The energy identity on an interval: the increment of the squared norm of a continuous
representative is the integral of twice its inner product with its weak derivative. -/
theorem HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_integral {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {u u' v : ℝ → G}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) (hab : a ≤ b) :
    ‖v b‖ ^ 2 - ‖v a‖ ^ 2 = ∫ t in a..b, 2 * ⟪v t, u' t⟫_ℝ := by
  have hac := h.absolutelyContinuousOnInterval hu' hv hae hab
  simpa [fderiv_norm_sq_apply] using (hac.integral_fderiv_apply_eq_sub
    (h.ae_hasDerivAt_of_integrableOn hu' hv hae hab) (contDiff_norm_sq ℝ)).symm

/-- The classical derivative of a Sobolev representative continuous on the open interval agrees
almost everywhere in the interval with its weak derivative. -/
theorem HasWeakLineDerivOn.ae_hasDerivAt
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hv : ContinuousOn v (Ioo a b)) (hae : u =ᵐ[volume.restrict (Ioo a b)] v) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt v (u' t) t := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  -- Cover `Ioc a b` up to `b` by the compact subintervals `Icc (c n) (d n)` of `Ioo a b`, on
  -- which `u'` is integrable.
  obtain ⟨c, d, -, -, hc, hd, hcd, hca, hdb⟩ := exists_seq_strictAnti_strictMono_tendsto hab
  have hn (n : ℕ) : ∀ᵐ t, t ∈ uIoc (c n) (d n) → HasDerivAt v (u' t) t := by
    have hsub : Icc (c n) (d n) ⊆ Ioo a b := Icc_subset_Ioo (hc n).1 (hd n).2
    exact (h.mono (Ω' := ⟨Ioo (c n) (d n), isOpen_Ioo⟩)
      (Ioo_subset_Ioo (hc n).1.le (hd n).2.le)).ae_hasDerivAt_of_integrableOn
      ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_Icc).mono_set
        Ioo_subset_Icc_self) (hv.mono hsub)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (hc n).1.le (hd n).2.le) hae)
      (hcd n n).le
  filter_upwards [ae_all_iff.2 hn, volume.ae_ne b] with t ht htb hmem
  have htIoc : t ∈ Ioc a b := uIoc_of_le hab.le ▸ hmem
  have htlt : t < b := lt_of_le_of_ne htIoc.2 htb
  obtain ⟨n, hn1, hn2⟩ := ((hca.eventually_lt_const htIoc.1).and
    (hdb.eventually_const_lt htlt)).exists
  exact ht n (by rw [uIoc_of_le (hcd n n).le]; exact ⟨hn1, hn2.le⟩)

/-- The classical derivative of a continuous representative of a function with a weak derivative
on the whole line agrees almost everywhere with the weak derivative. -/
theorem HasWeakLineDerivOn.ae_hasDerivAt_top (h : HasWeakLineDerivOn volume ⊤ u u' 1)
    (hv : Continuous v) (hae : u =ᵐ[volume] v) : ∀ᵐ t, HasDerivAt v (u' t) t := by
  have hn (n : ℕ) : ∀ᵐ t, t ∈ uIoc (-(n : ℝ)) n → HasDerivAt v (u' t) t :=
    (h.mono (Ω' := ⟨Ioo (-(n : ℝ)) n, isOpen_Ioo⟩) le_top).ae_hasDerivAt hv.continuousOn
      (ae_restrict_of_ae hae) (neg_le_self n.cast_nonneg)
  filter_upwards [ae_all_iff.2 hn] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  refine ht n ?_
  rw [uIoc_of_le (neg_le_self n.cast_nonneg)]
  exact ⟨neg_lt_of_abs_lt hn, (le_abs_self t).trans hn.le⟩

/-- **A monotone weakly differentiable function is continuous.** A real function that is monotone
on an open interval and has a weak derivative there is continuous on that interval. -/
theorem HasWeakLineDerivOn.continuousOn_of_monotoneOn {w w' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1) (hw : MonotoneOn w (Ioo a b)) :
    ContinuousOn w (Ioo a b) := by
  intro r hr
  -- Around `r`, `w` agrees almost everywhere with a continuous representative, hence everywhere,
  -- since a monotone function has no removable discontinuities.
  obtain ⟨c, hac, hcr⟩ := exists_between hr.1
  obtain ⟨d, hrd, hdb⟩ := exists_between hr.2
  have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  obtain ⟨v, hv, hwv⟩ := (h.mono (Ω' := ⟨Ioo c d, isOpen_Ioo⟩) hsub).exists_continuousOn_ae_eq
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset (Icc_subset_Ioo hac hdb)
      isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have heq : EqOn w v (Ioo c d) :=
    (hw.mono hsub).eqOn_of_ae_eq (hv.mono Ioo_subset_Icc_self) hwv
  exact ((hv.continuousAt (Icc_mem_nhds hcr hrd)).congr
    (eventuallyEq_of_mem (Ioo_mem_nhds hcr hrd) heq).symm).continuousWithinAt

/-- **An antitone weakly differentiable function is continuous.** A real function that is
antitone on an open interval and has a weak derivative there is continuous on that interval. -/
theorem HasWeakLineDerivOn.continuousOn_of_antitoneOn {w w' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1) (hw : AntitoneOn w (Ioo a b)) :
    ContinuousOn w (Ioo a b) := by
  simpa using (h.neg.continuousOn_of_monotoneOn hw.neg).neg

/-- The integral of an integrable weak derivative is zero exactly when the Sobolev function
has an absolutely continuous representative whose endpoint values agree. -/
theorem HasWeakLineDerivOn.integral_eq_zero_iff_exists_absolutelyContinuousOnInterval
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hab : a ≤ b) :
    (∫ t in a..b, u' t) = 0 ↔ ∃ v, AbsolutelyContinuousOnInterval v a b ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v b := by
  constructor
  · intro hz
    obtain ⟨v, hv, hae⟩ := h.exists_continuousOn_ae_eq hu'
    refine ⟨v, h.absolutelyContinuousOnInterval hu' hv hae hab, hae, ?_⟩
    have hftc := h.integral_eq_sub hu' hv hae (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    exact (sub_eq_zero.mp (hftc.symm.trans hz)).symm
  · rintro ⟨v, hv, hae, hvab⟩
    rw [h.integral_eq_sub hu' (uIcc_of_le hab ▸ hv.continuousOn) hae
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab), hvab, sub_self]

/-- **Integration by parts for a continuous representative.** Let `u'` be the weak derivative of
`u` on `Ioo a b`, `a ≤ b`, integrable on `Ioo a b`, and let `v` be continuous on `Icc a b` and
equal to `u` almost everywhere on `Ioo a b`. Then for every `C¹` function `φ : ℝ → ℝ`,
`∫ t in a..b, φ' t • v t = φ b • v b - φ a • v a - ∫ t in a..b, φ t • u' t`. -/
theorem HasWeakLineDerivOn.integral_deriv_smul_eq_sub
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ t in a..b, deriv φ t • v t = φ b • v b - φ a • v a - ∫ t in a..b, φ t • u' t := by
  have := h.completeSpace
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hint : IntervalIntegrable u' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hu'
  -- On `[a, b]`, `v` is `v a` plus the primitive of `u'` from `a`.
  have hftc : ∀ t ∈ uIcc a b, v t = v a + ∫ r in a..t, u' r := fun t ht ↦ by
    rw [h.integral_eq_sub hu' hv hae (left_mem_Icc.2 hab) (uIcc_of_le hab ▸ ht),
      add_sub_cancel]
  have hP : ContinuousOn (fun t ↦ ∫ r in a..t, u' r) (uIcc a b) :=
    continuousOn_primitive_interval' hint left_mem_uIcc
  rw [integral_congr (g := fun t ↦ deriv φ t • v a + deriv φ t • ∫ r in a..t, u' r)
      fun t ht ↦ by simp only [hftc t ht, smul_add],
    integral_add (f := fun t ↦ deriv φ t • v a) (g := fun t ↦ deriv φ t • ∫ r in a..t, u' r)
      ((hφd.smul continuous_const).intervalIntegrable _ _)
      ((hφd.continuousOn.smul hP).intervalIntegrable),
    intervalIntegral.integral_smul_const,
    TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab hφ
      hint, integral_deriv_eq_sub (fun x _ ↦ (hφ.differentiable one_ne_zero) x)
      (hφd.intervalIntegrable _ _), hftc b right_mem_uIcc]
  simp only [sub_smul, smul_add]
  abel

/-- **The oscillation bound.** Let `u'` be the weak derivative of `u` on `Ioo a b`, integrable on
`Ioo a b`, and let `v` be continuous on `Icc a b` and equal to `u` almost everywhere on `Ioo a b`.
Then `‖v t - v s‖ ≤ ∫ r in Ioo a b, ‖u' r‖` for all `s, t ∈ Icc a b`. -/
theorem HasWeakLineDerivOn.norm_sub_le_integral_norm
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖v t - v s‖ ≤ ∫ r in Ioo a b, ‖u' r‖ := by
  rw [← h.integral_eq_sub hu' hv hae hs ht, ← integral_Icc_eq_integral_Ioo]
  refine norm_integral_le_integral_norm_uIoc.trans (setIntegral_mono_set
    ((integrableOn_Icc_iff_integrableOn_Ioo (f := u') (a := a) (b := b)).2 hu').norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall ?_))
  exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)

/-- **Hölder continuity of a continuous representative.** Let `u'` be the weak derivative of `u`
on `Ioo a b`, with `u' ∈ Lʳ(a, b)` for some `1 ≤ r ≤ ∞`, and let `v` be continuous on `Icc a b`
and equal to `u` almost everywhere on `Ioo a b`. Then `v` is Hölder continuous with exponent
`1 - 1 / r`: `‖v t - v s‖ ≤ |t - s| ^ (1 - 1 / r) ‖u'‖_{Lʳ(a, b)}` for all `s, t ∈ Icc a b`. -/
theorem HasWeakLineDerivOn.norm_sub_le_rpow_mul_eLpNorm {r : ℝ≥0∞} (hr : 1 ≤ r)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : MemLp u' r (volume.restrict (Ioo a b))) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖v t - v s‖ ≤
      |t - s| ^ (1 - 1 / r.toReal) * (eLpNorm u' r (volume.restrict (Ioo a b))).toReal := by
  have hsub : Ι s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have hrestr : volume.restrict (Ι s t) ≤ volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.restrict_mono hsub le_rfl
  have : IsFiniteMeasure (volume.restrict (Ι s t)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_uIoc])
  -- Hölder's inequality on `Ι s t`, then monotonicity of the `Lʳ` norm in the measure.
  rw [← h.integral_eq_sub (hu'.integrable hr) hv hae hs ht]
  refine norm_integral_le_integral_norm_uIoc.trans
    (((hu'.mono_measure hrestr).integral_norm_le_mul_eLpNorm hr).trans ?_)
  rw [Measure.restrict_apply_univ, Real.volume_uIoc, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hu'.eLpNorm_ne_top
    (eLpNorm_mono_measure _ hrestr)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- **The `W^{1,1}` bound.** Let the weak derivative `u'` of `u` on `Ioo a b`, `a < b`, be
integrable on `Ioo a b`, and let `v` be continuous on `Icc a b` and equal to `u` almost everywhere
on `Ioo a b`. Then at every `t ∈ Icc a b`,
`‖v t‖ ≤ ⨍ s in Ioo a b, ‖u s‖ + ∫ s in Ioo a b, ‖u' s‖`. -/
theorem HasWeakLineDerivOn.norm_le_setAverage_add_integral
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) (hab : a < b)
    (hu' : IntegrableOn u' (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hae : u =ᵐ[volume.restrict (Ioo a b)] v) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t‖ ≤ (⨍ s in Ioo a b, ‖u s‖) + ∫ s in Ioo a b, ‖u' s‖ := by
  set M := ∫ s in Ioo a b, ‖u' s‖
  -- `‖v t‖ ≤ ‖v s‖ + M` for every `s ∈ Icc a b`, by the fundamental theorem of calculus.
  have hpt : ∀ s ∈ Icc a b, ‖v t‖ ≤ ‖v s‖ + M := fun s hs ↦ by
    have hM : ‖v t - v s‖ ≤ M := h.norm_sub_le_integral_norm hu' hv hae hs ht
    calc ‖v t‖ = ‖v s + (v t - v s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v s‖ + ‖v t - v s‖ := norm_add_le _ _
      _ ≤ ‖v s‖ + M := by gcongr
  -- Averaging over `s ∈ Ioo a b` gives the bound.
  have hlen : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab.le]
  have hpos : 0 < b - a := sub_pos.2 hab
  have hnorm : (fun s ↦ ‖u s‖) =ᵐ[volume.restrict (Ioo a b)] fun s ↦ ‖v s‖ :=
    hae.fun_comp norm
  have hvi : IntegrableOn (fun s ↦ ‖v s‖) (Ioo a b) :=
    (hv.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have key : (b - a) * ‖v t‖ ≤ (∫ s in Ioo a b, ‖u s‖) + (b - a) * M := by
    calc (b - a) * ‖v t‖ = ∫ _ in Ioo a b, ‖v t‖ := by
          rw [setIntegral_const, hlen, smul_eq_mul]
      _ ≤ ∫ s in Ioo a b, (‖v s‖ + M) :=
          setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
            (hvi.add (integrableOn_const measure_Ioo_lt_top.ne)) measurableSet_Ioo
            fun s hs ↦ hpt s (Ioo_subset_Icc_self hs)
      _ = (∫ s in Ioo a b, ‖u s‖) + (b - a) * M := by
          rw [integral_add hvi (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const, hlen,
            smul_eq_mul,
            integral_congr_ae hnorm]
  rw [setAverage_eq, hlen, smul_eq_mul]
  have : (b - a) * ((b - a)⁻¹ * (∫ s in Ioo a b, ‖u s‖) + M) =
      (∫ s in Ioo a b, ‖u s‖) + (b - a) * M := by
    field_simp
  exact le_of_mul_le_mul_left (by rw [this]; exact key) hpos

/-- **The Poincaré–Wirtinger inequality on an interval.** Let `u'` be the weak derivative of `u`
on `Ioo a b` and let `1 ≤ p ≤ ∞`. Then the deviation of `u` from its mean
over `(a, b)` is bounded in `Lᵖ(a, b)` by the length of the interval times the `Lᵖ` norm of `u'`:
`‖u - ⨍ s in (a, b), u s‖_{Lᵖ(a, b)} ≤ (b - a) ‖u'‖_{Lᵖ(a, b)}`. For `a < b` the right-hand side is
`∞` when `u' ∉ Lᵖ(a, b)`. -/
theorem HasWeakLineDerivOn.eLpNorm_sub_setAverage_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    eLpNorm (fun t ↦ u t - ⨍ s in Ioo a b, u s) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm u' p (volume.restrict (Ioo a b)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have := h.completeSpace
  set μ := volume.restrict (Ioo a b)
  have hμ : μ univ = ENNReal.ofReal (b - a) := by simp [μ]
  rcases eq_or_ne (eLpNorm u' p μ) ∞ with htop | htop
  · simp [htop, ENNReal.mul_top, hab]
  have hu' : MemLp u' p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 htop.lt_top
  have hint : IntegrableOn u' (Ioo a b) := hu'.integrable hp
  obtain ⟨v, hv, hae⟩ := h.exists_continuousOn_ae_eq hint
  set M := ∫ r in Ioo a b, ‖u' r‖
  have hvi : IntegrableOn v (Ioo a b) :=
    (hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- Pointwise, `v t` is within `M` of every value of `v`, hence of their mean.
  have hpt : ∀ t ∈ Icc a b, ‖v t - ⨍ s in Ioo a b, v s‖ ≤ M := fun t ht ↦ by
    have hmem := (convex_closedBall (v t) M).set_average_mem Metric.isClosed_closedBall
      (by simp [hab]) measure_Ioo_lt_top.ne
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ Metric.mem_closedBall.2 <| by
        rw [dist_eq_norm, norm_sub_rev]
        exact h.norm_sub_le_integral_norm hint hv hae (Ioo_subset_Icc_self hs) ht) hvi
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
  have hbound : ∀ᵐ t ∂μ, ‖u t - ⨍ s in Ioo a b, u s‖ ≤ M := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, average_congr hae]
    exact hpt t (Ioo_subset_Icc_self hmem)
  have hmeas : AEStronglyMeasurable (fun t ↦ u t - ⨍ s in Ioo a b, u s) μ :=
    (hvi.aestronglyMeasurable.congr hae.symm).sub aestronglyMeasurable_const
  -- The `L¹` norm of `u'` is at most `(b - a) ^ (1 - 1 / p)` times its `Lᵖ` norm.
  have hM : ENNReal.ofReal M ≤ eLpNorm u' p μ * μ univ ^ (1 - 1 / p.toReal) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    simpa [μ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hint.aestronglyMeasurable
  have hμ0 : μ univ ≠ 0 := by simp [hμ, hab]
  have hμtop : μ univ ≠ ∞ := by simp [hμ]
  calc eLpNorm (fun t ↦ u t - ⨍ s in Ioo a b, u s) p μ
      ≤ μ univ ^ p.toReal⁻¹ * ENNReal.ofReal M := eLpNorm_le_of_ae_bound hmeas hbound
    _ ≤ μ univ ^ p.toReal⁻¹ * (eLpNorm u' p μ * μ univ ^ (1 - 1 / p.toReal)) := by gcongr
    _ = μ univ ^ (p.toReal⁻¹ + (1 - 1 / p.toReal)) * eLpNorm u' p μ := by
        rw [ENNReal.rpow_add _ _ hμ0 hμtop]
        ring
    _ = ENNReal.ofReal (b - a) * eLpNorm u' p μ := by
        rw [one_div, add_sub_cancel, ENNReal.rpow_one, hμ]

end TauCeti
