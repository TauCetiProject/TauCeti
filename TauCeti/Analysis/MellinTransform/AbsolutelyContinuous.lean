/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mellin transforms of derivatives and primitives

For a function `f` which is absolutely continuous on every compact subinterval of `(0, ∞)`, and for
which the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`,
`𝓜(x f')(s) = -s 𝓜f(s)`. No condition on `f` at `0` or at `∞` is needed: the function
`g(x) = x ^ s f(x)` has the integrable derivative `g'(x) = x ^ (s - 1) (s f(x) + x f'(x))`, hence a
limit at `0` and at `∞`, and both limits vanish because `g(x) / x` is integrable. So the integral of
`g'` over `(0, ∞)` is `0` (`TauCeti.integral_Ioi_eq_zero_of_integrableOn_inv_smul`).

Iteration gives the transform of the derivative of order `n`, and Fubini's theorem gives the
transform of the primitive `∫₀ˣ f` for `Re s < 0`. The case of `C¹` functions with compact support
in `(0, ∞)` is in `TauCeti.Analysis.MellinTransform.Deriv`.

## Main results

* `TauCeti.mellin_smul_of_ae_hasDerivAt`: the rule for `x f'(x)` in a complex normed space, for a
  derivative supplied almost everywhere.
* `TauCeti.mellin_smul_deriv_of_absolutelyContinuous`: the rule for `x f'(x)` in finite dimension,
  where `f` is differentiable almost everywhere;
  `TauCeti.mellin_mul_deriv_of_absolutelyContinuous` is the case of complex values.
* `TauCeti.mellin_of_ae_hasDerivAt`: `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)` in a complex normed space,
  for a derivative supplied almost everywhere, and `TauCeti.mellin_deriv_of_absolutelyContinuous`
  in finite dimension.
* `TauCeti.mellin_iteratedDeriv_smul_of_ae_differentiableAt`:
  `𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)` in a complex normed space, for `f⁽ⁿ⁻¹⁾`
  differentiable almost everywhere; `TauCeti.mellin_iteratedDeriv_smul` in finite dimension, and
  `TauCeti.mellin_iteratedDeriv` for complex values.
* `TauCeti.hasMellin_integral_zero_left_smul`: for `Re s < 0`,
  `𝓜(∫₀ˣ f)(s) = -𝓜f(s + 1) / s`, with absolute convergence, and
  `TauCeti.hasMellin_integral_zero_left` for complex values.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (3.1.7)–(3.1.9), p. 81.
* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Proposition 6.8, pp. 129–130, and Theorem 6.10, p. 130.

Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
`SFIT/Mellin/Operational.lean`, where the limits of `x ^ s f(x)` are hypotheses.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Derivatives -/

/-- **Mellin transform of `x f'(x)`**, for a derivative supplied almost everywhere. Let `f` be
absolutely continuous on every compact subinterval of `(0, ∞)`, with derivative `f' x` at almost
every `x > 0`. If the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`, then
`𝓜(x f')(s) = -s 𝓜f(s)`. -/
theorem mellin_smul_of_ae_hasDerivAt {f f' : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) • f' x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, 0 < x → HasDerivAt f (f' x) x) :
    mellin (fun x => (x : ℂ) • f' x) s = -s • mellin f s := by
  have hpow {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.2 hx)).comp_ofReal
  have hzero := integral_Ioi_eq_zero_of_integrableOn_inv_smul
    (g := fun x => (x : ℂ) ^ s • f x)
    (g' := fun x => s • (x : ℂ) ^ (s - 1) • f x + (x : ℂ) ^ (s - 1) • (x : ℂ) • f' x) ?_ ?_ ?_
  · rw [integral_add (by exact hf.smul s) hf', integral_smul] at hzero
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hzero
  · intro a b ha hab
    refine AbsolutelyContinuousOnInterval.smul
      (ContDiffOn.absolutelyContinuousOnInterval fun x hx => ?_) (hac a b ha hab)
    rw [uIcc_of_le hab] at hx
    have hx₀ : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (ha.trans_le hx.1)
    exact (((analyticAt_id.cpow analyticAt_const hx₀).contDiffAt.restrict_scalars ℝ).comp x
      ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
  · filter_upwards [hd] with x hx hx₀
    convert (hpow hx₀).smul (hx hx₀) using 1
    rw [← mul_cpow_sub_one (ofReal_ne_zero.2 hx₀.ne') s, mul_comm (x : ℂ), smul_smul, smul_smul,
      add_comm]
  · exact integrable_multHaar_iff.mp (integrable_multHaar_cpow_smul_iff.mpr hf)

/-- A curve in a finite-dimensional space which is absolutely continuous on every compact
subinterval of `(0, ∞)` is differentiable at almost every `x > 0`: it has locally bounded variation
there. -/
private theorem ae_differentiableAt_of_absolutelyContinuous [FiniteDimensional ℂ E] {f : ℝ → E}
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x, 0 < x → DifferentiableAt ℝ f x := by
  have := FiniteDimensional.trans ℝ ℂ E
  have hbv : LocallyBoundedVariationOn f (Ioi 0) := fun a b ha hb =>
    (hac _ _ (lt_min ha hb) min_le_max).boundedVariationOn.mono fun x hx => by
      rw [uIcc_of_le min_le_max]
      exact Icc_subset_uIcc hx.2
  exact hbv.ae_differentiableAt_of_mem isOpen_Ioi

/-- **Mellin transform of `x f'(x)`** in finite dimension. If `f` is absolutely continuous on every
compact subinterval of `(0, ∞)`, and the Mellin transforms of `f` and of `x f'(x)` converge
absolutely at `s`, then `𝓜(x f')(s) = -s 𝓜f(s)`. -/
theorem mellin_smul_deriv_of_absolutelyContinuous [FiniteDimensional ℂ E] {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) • deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (fun x => (x : ℂ) • deriv f x) s = -s • mellin f s :=
  mellin_smul_of_ae_hasDerivAt hf hf' hac <|
    (ae_differentiableAt_of_absolutelyContinuous hac).mono fun _ hx hx₀ => (hx hx₀).hasDerivAt

/-- **Mellin transform of `x f'(x)`.** If `f` is absolutely continuous on every compact subinterval
of `(0, ∞)`, and the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`, then
`𝓜(x f')(s) = -s 𝓜f(s)`. The boundary terms vanish without a further hypothesis. -/
theorem mellin_mul_deriv_of_absolutelyContinuous {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) * deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s := by
  simpa only [smul_eq_mul] using
    mellin_smul_deriv_of_absolutelyContinuous hf (by simpa only [smul_eq_mul] using hf') hac

/-- **Mellin transform of a derivative** supplied almost everywhere. Let `f` be absolutely
continuous on every compact subinterval of `(0, ∞)`, with derivative `f' x` at almost every `x > 0`.
If the Mellin transforms of `f` at `s - 1` and of `f'` at `s` converge absolutely, then
`𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`. -/
theorem mellin_of_ae_hasDerivAt {f f' : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f (s - 1)) (hf' : MellinConvergent f' s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, 0 < x → HasDerivAt f (f' x) x) :
    mellin f' s = -(s - 1) • mellin f (s - 1) := by
  have hc := MellinConvergent.cpow_smul (f := f') (s := s - 1) (a := 1)
  have hm := mellin_cpow_smul f' (s - 1) 1
  simp only [cpow_one, sub_add_cancel] at hc hm
  rw [← hm, mellin_smul_of_ae_hasDerivAt hf (hc.2 hf') hac hd]

/-- **Mellin transform of a derivative** in finite dimension. If `f` is absolutely continuous on
every compact subinterval of `(0, ∞)`, and the Mellin transforms of `f` at `s - 1` and of `f'` at
`s` converge absolutely, then `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`. -/
theorem mellin_deriv_of_absolutelyContinuous [FiniteDimensional ℂ E] {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f (s - 1)) (hf' : MellinConvergent (deriv f) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (deriv f) s = -(s - 1) • mellin f (s - 1) :=
  mellin_of_ae_hasDerivAt hf hf' hac <|
    (ae_differentiableAt_of_absolutelyContinuous hac).mono fun _ hx hx₀ => (hx hx₀).hasDerivAt

/-- **Mellin transform of the derivative of order `n`** in a complex normed space. Let `f` be
`C^(n - 1)` on `(0, ∞)`, with `f⁽ⁿ⁻¹⁾` absolutely continuous on every compact subinterval of
`(0, ∞)` and differentiable at almost every `x > 0`. If the Mellin transform of `f⁽ᵏ⁾` converges
absolutely at `s - n + k` for every `k ≤ n`, then
`𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`. -/
theorem mellin_iteratedDeriv_smul_of_ae_differentiableAt {f : ℝ → E} {n : ℕ} {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hd : ∀ᵐ x, 0 < x → DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k)) :
    mellin (iteratedDeriv n f) s =
      ((-1) ^ n * ∏ j ∈ Finset.range n, (s - (j + 1))) • mellin f (s - n) := by
  have hac' {k : ℕ} (hk : k < n) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (iteratedDeriv k f) a b := by
    obtain rfl | hk := (Nat.le_sub_one_of_lt hk).eq_or_lt
    · exact hac a b ha hab
    · have hk' : ((1 + k : ℕ) : WithTop ℕ∞) ≤ (n - 1 : ℕ) := by
        exact_mod_cast (by omega : 1 + k ≤ n - 1)
      refine ContDiffOn.absolutelyContinuousOnInterval
        (((hf.of_le hk').iteratedDeriv_of_isOpen (m := 1) isOpen_Ioi).mono ?_)
      rw [uIcc_of_le hab]
      exact fun x hx => ha.trans_le hx.1
  have hd' {k : ℕ} (hk : k < n) : ∀ᵐ x, 0 < x → DifferentiableAt ℝ (iteratedDeriv k f) x := by
    obtain rfl | hk := (Nat.le_sub_one_of_lt hk).eq_or_lt
    · exact hd
    · have hk' : ((1 + k : ℕ) : WithTop ℕ∞) ≤ (n - 1 : ℕ) := by
        exact_mod_cast (by omega : 1 + k ≤ n - 1)
      exact .of_forall fun x hx =>
        (((hf.of_le hk').iteratedDeriv_of_isOpen (m := 1) isOpen_Ioi).contDiffAt
          (Ioi_mem_nhds hx)).differentiableAt one_ne_zero
  have key (k : ℕ) (hk : k ≤ n) : mellin (iteratedDeriv k f) (s - n + k) =
      (∏ j ∈ Finset.range k, -(s - n + j)) • mellin f (s - n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : s - n + (k + 1 : ℕ) - 1 = s - n + k := by
        push_cast
        ring
      have hk' := hconv (k + 1) hk
      rw [iteratedDeriv_succ] at hk' ⊢
      rw [mellin_of_ae_hasDerivAt (hsub ▸ hconv k (by omega)) hk' (hac' hk)
          ((hd' hk).mono fun _ hx hx₀ => (hx hx₀).hasDerivAt), hsub,
        ih (by omega), smul_smul, Finset.prod_range_succ, mul_comm]
  have h := key n le_rfl
  rw [sub_add_cancel] at h
  rw [h, ← Finset.prod_range_reflect, Finset.prod_neg, Finset.card_range]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Mellin transform of the derivative of order `n`** in finite dimension. Let `f` be `C^(n - 1)`
on `(0, ∞)` with `f⁽ⁿ⁻¹⁾` absolutely continuous on every compact subinterval of `(0, ∞)`. If the
Mellin transform of `f⁽ᵏ⁾` converges absolutely at `s - n + k` for every `k ≤ n`, then
`𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`. -/
theorem mellin_iteratedDeriv_smul [FiniteDimensional ℂ E] {f : ℝ → E} {n : ℕ} {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k)) :
    mellin (iteratedDeriv n f) s =
      ((-1) ^ n * ∏ j ∈ Finset.range n, (s - (j + 1))) • mellin f (s - n) :=
  mellin_iteratedDeriv_smul_of_ae_differentiableAt hf hac
    (ae_differentiableAt_of_absolutelyContinuous hac) hconv

/-- **Mellin transform of the derivative of order `n`.** Let `f` be `C^(n - 1)` on `(0, ∞)` with
`f⁽ⁿ⁻¹⁾` absolutely continuous on every compact subinterval of `(0, ∞)`. If the Mellin transform of
`f⁽ᵏ⁾` converges absolutely at `s - n + k` for every `k ≤ n`, then
`𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k)) :
    mellin (iteratedDeriv n f) s =
      (-1) ^ n * (∏ j ∈ Finset.range n, (s - (j + 1))) * mellin f (s - n) := by
  simpa only [smul_eq_mul] using mellin_iteratedDeriv_smul hf hac hconv

/-! ### Primitives -/

/-- The kernel `x ^ (s - 1) f(t)` on the triangle `t < x`. -/
private noncomputable def primitiveKernel (f : ℝ → E) (s : ℂ) (x t : ℝ) : E :=
  (Ioi t).indicator (fun y : ℝ => (y : ℂ) ^ (s - 1)) x • f t

/-- For `Re s < 0` and `f` with absolutely convergent Mellin transform at `s + 1`, the kernel
`x ^ (s - 1) f(t)` on the triangle `0 < t < x` is integrable. -/
private theorem integrable_primitiveKernel {f : ℝ → E} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    Integrable (Function.uncurry (primitiveKernel f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs' : (s - 1).re < -1 := by rw [sub_re, one_re]; linarith
  have hmeas : AEStronglyMeasurable (Function.uncurry (primitiveKernel f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hpow : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) := by fun_prop
    exact (hpow.indicator hset).aestronglyMeasurable.smul
      (hf.locallyIntegrableOn.aestronglyMeasurable (s := Ioi 0)).comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((integrableOn_Ioi_cpow_of_lt hs' ht).integrable_indicator
      measurableSet_Ioi).integrableOn.smul_const (f t)
  · refine (hf.norm.const_mul (-s.re)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm (x : ℝ) : ‖Function.uncurry (primitiveKernel f s) (x, t)‖ =
        (Ioi t).indicator (fun y => ‖(y : ℂ) ^ (s - 1)‖) x * ‖f t‖ := by
      rw [Function.uncurry_apply_pair, primitiveKernel, norm_smul, norm_indicator_eq_indicator_norm]
    have hpow : ∫ x in Ioi t, ‖(x : ℂ) ^ (s - 1)‖ = (-s.re)⁻¹ * t ^ s.re := by
      rw [setIntegral_congr_fun (g := fun x : ℝ => x ^ (s.re - 1)) measurableSet_Ioi fun x hx => by
        simpa using norm_cpow_eq_rpow_re_of_pos (ht.trans hx) (s - 1),
        integral_Ioi_rpow_of_lt (by linarith) ht, sub_add_cancel]
      ring
    simp only [hnorm]
    rw [integral_mul_const, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (mem_Ioi.1 ht).le), hpow]
    rw [add_sub_cancel_right, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, mul_assoc]

/-- **Mellin transform of a primitive.** If `Re s < 0` and the Mellin transform of `f` converges
absolutely at `s + 1`, then that of `x ↦ ∫₀ˣ f` converges absolutely at `s`, and
`𝓜(∫₀ˣ f)(s) = -s⁻¹ 𝓜f(s + 1)`. -/
theorem hasMellin_integral_zero_left_smul {f : ℝ → E} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-s⁻¹ • mellin f (s + 1)) := by
  have hint := integrable_primitiveKernel hs hf
  have hs' : (s - 1).re < -1 := by rw [sub_re, one_re]; linarith
  have hleft : (fun x => ∫ t in Ioi 0, primitiveKernel f s x t) =ᵐ[volume.restrict (Ioi 0)]
      fun x => (x : ℂ) ^ (s - 1) • ∫ t in (0 : ℝ)..x, f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hK (t : ℝ) : primitiveKernel f s x t =
        (Iio x).indicator (fun t => (x : ℂ) ^ (s - 1) • f t) t := by
      by_cases h : t < x <;> simp [primitiveKernel, h]
    simp only [hK]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mem_Ioi.1 hx).le]
  refine ⟨hint.integral_prod_left.congr hleft, ?_⟩
  by_cases hE : CompleteSpace E
  swap
  · simp [mellin, integral_of_not_completeSpace hE]
  have hright : (fun t => ∫ x in Ioi 0, primitiveKernel f s x t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => -s⁻¹ • (t : ℂ) ^ (s + 1 - 1) • f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [primitiveKernel]
    rw [integral_smul_const, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (mem_Ioi.1 ht).le), integral_Ioi_cpow_of_lt hs' ht,
      smul_smul, sub_add_cancel, add_sub_cancel_right]
    congr 1
    ring
  rw [mellin, ← integral_congr_ae hleft, integral_integral_swap hint, integral_congr_ae hright,
    integral_smul, mellin]

/-- **Mellin transform of a primitive**, for complex values: if `Re s < 0` and the Mellin transform
of `f` converges absolutely at `s + 1`, then that of `x ↦ ∫₀ˣ f` converges absolutely at `s`, and
`𝓜(∫₀ˣ f)(s) = -𝓜f(s + 1) / s`. -/
theorem hasMellin_integral_zero_left {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-mellin f (s + 1) / s) := by
  convert hasMellin_integral_zero_left_smul hs hf using 1
  rw [smul_eq_mul, neg_div, div_eq_inv_mul, neg_mul]

end TauCeti
