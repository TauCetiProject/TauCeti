/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Substitutions and integration by parts in interval integrals

On an interval of nonnegative reals the map `x ↦ x²` is monotone with derivative `2 x ≥ 0`, so
Mathlib's change of variables `intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg` applies
to any integrand `g` with values in a real normed space, with no continuity or integrability
hypothesis on `g`: `∫ x in a..b, (2 x) • g (x²) = ∫ u in a²..b², g u`.

In an iterated interval integral whose outer variable `s` enters the integrand only through a
monotone `C¹` change of variables `β s` and its derivative, exchanging the two integrals (Fubini)
and substituting `σ = β s` in the new inner integral moves the substitution inside:
`∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ`.

Integrating by parts against the primitive `x ↦ ∫ y in a..x, f y` turns a uniform bound `B` on
the initial integrals of `f` into a bound for the integral of `f` against a `C¹` weight `ψ`:
`‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`. This is how oscillatory-integral
estimates such as van der Corput's lemma pass from the bare oscillatory factor to an amplitude.

## Main declarations

* `TauCeti.intervalIntegral.integral_mul_iteratedDeriv`: iterated integration by parts with
  vanishing boundary terms.
* `TauCeti.intervalIntegral.integral_two_mul_smul_comp_sq`
* `TauCeti.intervalIntegral.integral_integral_deriv_smul_comp_of_deriv_nonneg`
* `TauCeti.intervalIntegral.norm_integral_smul_le_of_forall_norm_integral_le`
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

namespace intervalIntegral

/-- **Iterated integration by parts.** If `f` and `g`, with values in a complete normed
`ℝ`-algebra, are of class `Cᵏ` on all of `ℝ` and the derivatives of `g` of order `< k` vanish at
both endpoints, then `∫ₐᵇ f · g⁽ᵏ⁾ = (-1)ᵏ ∫ₐᵇ f⁽ᵏ⁾ · g`. -/
theorem integral_mul_iteratedDeriv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {a b : ℝ} {f g : ℝ → A} {k : ℕ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (ha : ∀ j < k, iteratedDeriv j g a = 0) (hb : ∀ j < k, iteratedDeriv j g b = 0) :
    ∫ x in a..b, f x * iteratedDeriv k g x =
      (-1) ^ k * ∫ x in a..b, iteratedDeriv k f x * g x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hgd := hg.differentiable_iteratedDeriv' k
    have hibp := _root_.intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hgd x).hasDerivAt)
      ((hf.continuous_deriv (by norm_cast; omega)).intervalIntegrable _ _)
      (by simpa only [← iteratedDeriv_succ] using
        (hg.continuous_iteratedDeriv' (k + 1)).intervalIntegrable a b)
    rw [iteratedDeriv_succ, hibp, ha k k.lt_succ_self, hb k k.lt_succ_self,
      ih hf.deriv' (hg.of_le (by exact_mod_cast k.le_succ))
        (fun j hj => ha j (hj.trans k.lt_succ_self))
        (fun j hj => hb j (hj.trans k.lt_succ_self)), ← iteratedDeriv_succ', pow_succ]
    simp

/-- **Substituting `u = x²`.** For `0 ≤ a` and `0 ≤ b`,
`∫ x in a..b, (2 x) • g (x²) = ∫ u in a²..b², g u` for every `g` with values in a real normed
space. -/
theorem integral_two_mul_smul_comp_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ → E) :
    ∫ x in a..b, (2 * x) • g (x ^ 2) = ∫ u in a ^ 2..b ^ 2, g u :=
  _root_.intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (f := fun x => x ^ 2)
    (f' := fun x => 2 * x) (by fun_prop) (fun x _ => by simpa using hasDerivAt_pow 2 x)
    fun x hx => by linarith [(le_min ha hb).trans_lt hx.1]

/-- **Substituting in an iterated interval integral.** If `β` has a derivative `β'` at every point
of `[a, b]`, with `β'` continuous on `[a, b]` and nonnegative on `(a, b)`, then for every `K`
continuous on `[c, d] × [β a, β b]`, exchanging the two integrals and substituting `σ = β s` gives
`∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ`. -/
theorem integral_integral_deriv_smul_comp_of_deriv_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β β' : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hβ : ∀ x ∈ Icc a b, HasDerivAt β (β' x) x) (hβ' : ContinuousOn β' (Icc a b))
    (hβ'₀ : ∀ x ∈ Ioo a b, 0 ≤ β' x) {K : ℝ → ℝ → E}
    (hK : ContinuousOn (Function.uncurry K) ([[c, d]] ×ˢ Icc (β a) (β b))) :
    ∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ := by
  have hcβ : ContinuousOn β (Icc a b) := fun x hx ↦ (hβ x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn β (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcβ
      (fun x hx ↦ (hβ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hβ x (Ioo_subset_Icc_self hx)).deriv]
    exact hβ'₀ x hx
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.2, β p.1)) (Icc a b ×ˢ [[c, d]])
      ([[c, d]] ×ˢ Icc (β a) (β b)) := fun p hp ↦
    ⟨hp.2, hmono ⟨le_rfl, hab⟩ hp.1 hp.1.1, hmono hp.1 ⟨hab, le_rfl⟩ hp.1.2⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ β' p.1 • K p.2 (β p.1)) (Icc a b ×ˢ [[c, d]]) :=
    (hβ'.comp continuousOn_fst mapsTo_fst_prod).smul (hK.comp
      (continuousOn_snd.prodMk (hcβ.comp continuousOn_fst mapsTo_fst_prod)) hmaps)
  rw [intervalIntegral_intervalIntegral_swap (F := fun s r ↦ β' s • K r (β s))
    ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_uIcc)).mono_set
      (prod_mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self) uIoc_subset_uIcc))]
  -- Substitute `σ = β s` in the new inner integral.
  have hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt β (β' x) x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx ↦ hβ x (Ioo_subset_Icc_self hx)
  have hd₀ : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ β' x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact hβ'₀
  exact _root_.intervalIntegral.integral_congr fun r _ ↦
    _root_.intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := K r)
      (by rwa [uIcc_of_le hab]) hd hd₀

/-- **Integration by parts against the primitive.** If every initial integral
`∫ y in a..x, f y`, `x ∈ [a, b]`, has norm at most `B`, then for a weight `ψ` continuous on
`[a, b]` with an integrable derivative `ψ'` on `(a, b)`,
`‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`. -/
theorem norm_integral_smul_le_of_forall_norm_integral_le {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b B : ℝ} {f : ℝ → E} {ψ ψ' : ℝ → 𝕜} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x) (hψ'i : IntervalIntegrable ψ' volume a b)
    (hB : ∀ x ∈ Icc a b, ‖∫ y in a..x, f y‖ ≤ B) :
    ‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hV : ContinuousOn (fun x ↦ ∫ y in a..x, f y) (Icc a b) := by
    simpa [uIcc_of_le hab] using
      _root_.intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
  have hVd : ∀ x ∈ Ioo a b, HasDerivAt (fun x ↦ ∫ y in a..x, f y) (f x) x := fun x hx ↦
    _root_.intervalIntegral.integral_hasDerivAt_right
      (hfi.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le))
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  rw [_root_.intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    (by rwa [min_eq_left hab, max_eq_right hab]) (by rwa [min_eq_left hab, max_eq_right hab])
    hψ'i hfi, _root_.intervalIntegral.integral_same, smul_zero, sub_zero]
  have hint : ‖∫ x in a..b, ψ' x • ∫ y in a..x, f y‖ ≤ (∫ x in a..b, ‖ψ' x‖) * B := by
    rw [← _root_.intervalIntegral.integral_mul_const]
    refine (_root_.intervalIntegral.norm_integral_le_integral_norm hab).trans
      (_root_.intervalIntegral.integral_mono_on hab
        (hψ'i.smul_continuousOn (by rwa [uIcc_of_le hab])).norm (hψ'i.norm.mul_const B)
        fun x hx ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)
  calc
    _ ≤ ‖ψ b • ∫ y in a..b, f y‖ + ‖∫ x in a..b, ψ' x • ∫ y in a..x, f y‖ := norm_sub_le _ _
    _ ≤ ‖ψ b‖ * B + (∫ x in a..b, ‖ψ' x‖) * B := by
      rw [norm_smul]
      gcongr
      exact hB b (right_mem_Icc.2 hab)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by ring

end intervalIntegral

end TauCeti
