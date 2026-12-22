/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Langer variable of a simple turning point

Let `I` be an open interval of `ℝ`, `x₀ ∈ I`, and `f(x) = (x - x₀) p(x)` with `p` positive and
continuous on `I`, so that `f` has a simple zero at `x₀`: a simple *turning point* of the equation
`w'' = (u² f + g) w`. The *Langer variable* `ζ = langerZeta f x₀` is defined by

* `(2/3) ζ^{3/2} = ∫_{x₀}^x f^{1/2}` for `x ≥ x₀`, and
* `(2/3) (-ζ)^{3/2} = ∫_x^{x₀} (-f)^{1/2}` for `x < x₀`.

It is the change of independent variable that carries `w'' = (u² f + g) w` to an equation of
Airy type `d²W/dζ² = (u² ζ + ψ(ζ)) W`, whose solutions are approximated uniformly through the
turning point by the Airy functions `Ai(u^{2/3} ζ)` and `Bi(u^{2/3} ζ)`.

## Main results

* `TauCeti.langerZeta_of_le`, `TauCeti.langerZeta_of_lt`, and their inverse forms
  `TauCeti.integral_sqrt_eq_langerZeta_rpow` and `TauCeti.integral_sqrt_neg_eq_neg_langerZeta_rpow`:
  the defining equations, which relate `ζ` to `∫_{x₀}^x f^{1/2}` and `∫_x^{x₀} (-f)^{1/2}`;
* `TauCeti.langerZeta_mul_deriv_sq`: `ζ (dζ/dx)² = f` on `I`;
* `TauCeti.deriv_langerZeta_pos` and `TauCeti.strictMonoOn_langerZeta`: `dζ/dx > 0` on `I`, and
  `ζ` is strictly increasing there, with `ζ(x₀) = 0` (`TauCeti.langerZeta_self`);
* `TauCeti.exists_langerZeta_eq_mul`: Olver's Lemma 3.1, `ζ(x) = (x - x₀) h(x)` with `h` positive
  on `I`, and `Cⁿ` there when `p` is;
* `TauCeti.contDiffOn_langerZeta`: `ζ` is `C^{n+1}` on `I` when `p` is `Cⁿ`; in particular `ζ` is
  `C³` when `p` is `C²`, as in Olver's lemma;
* `TauCeti.isOpen_image_langerZeta` and `TauCeti.contDiffOn_invFunOn_langerZeta`: the image is
  open and the inverse is `C^{n+1}` there;
* `TauCeti.langerZeta_const_mul_sub`: for a linear `f(x) = c (x - x₀)`, `ζ(x) = c^{1/3} (x - x₀)`.

The interval is given as an open, order-connected set `I`, as in
`TauCeti.exists_liouvilleGreen_right`; infinite endpoints are allowed.

## Proof

The substitution `t = x₀ + v² (x - x₀)` writes both defining integrals as
`2 |x - x₀|^{3/2} q(x)` with `q(x) = ∫₀¹ v² p(x₀ + v² (x - x₀))^{1/2} dv`. The quadratic
substitution, unlike the linear one, leaves an integrand that is jointly as smooth as `p`, so `q`
is a positive `Cⁿ` function by differentiation under the integral sign, and
`ζ = (x - x₀) h` with `h = (3 q)^{2/3}`. Off `x₀` the fundamental theorem of calculus gives
`ζ (dζ/dx)² = f`, hence `dζ/dx = (p/h)^{1/2}`; at `x₀` the same value comes from
`ζ = (x - x₀) h` and `h(x₀)³ = p(x₀)`. Since `(p/h)^{1/2}` is `Cⁿ`, `ζ` is `C^{n+1}`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 11, §3.1, (3.02)–(3.03), p. 398, and Lemma 3.1, p. 399.
-/

public section

open Set Filter Topology intervalIntegral
open scoped Interval

namespace TauCeti

/-- The Langer variable `ζ(x)` of a function `f` with a simple zero at `x₀`:
`(2/3) ζ^{3/2} = ∫_{x₀}^x f^{1/2}` for `x ≥ x₀` and `(2/3) (-ζ)^{3/2} = ∫_x^{x₀} (-f)^{1/2}` for
`x < x₀` (Olver, *Asymptotics and Special Functions*, Ch. 11, (3.03)). -/
noncomputable def langerZeta (f : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  if x₀ ≤ x then (3 / 2 * ∫ t in x₀..x, √(f t)) ^ (2 / 3 : ℝ)
  else -((3 / 2 * ∫ t in x..x₀, √(-f t)) ^ (2 / 3 : ℝ))

/-- The Langer variable vanishes at the turning point. -/
@[simp]
theorem langerZeta_self (f : ℝ → ℝ) (x₀ : ℝ) : langerZeta f x₀ x₀ = 0 := by
  simp [langerZeta]

variable {I : Set ℝ} {f p : ℝ → ℝ} {x₀ x : ℝ}

/-- The defining equation of the Langer variable at or to the right of the turning point. -/
theorem langerZeta_of_le (h : x₀ ≤ x) :
    langerZeta f x₀ x = (3 / 2 * ∫ t in x₀..x, √(f t)) ^ (2 / 3 : ℝ) := by
  simp [langerZeta, h]

/-- The defining equation of the Langer variable to the left of the turning point. -/
theorem langerZeta_of_lt (h : x < x₀) :
    langerZeta f x₀ x = -((3 / 2 * ∫ t in x..x₀, √(-f t)) ^ (2 / 3 : ℝ)) := by
  simp [langerZeta, not_le.2 h]

/-- To the right of the turning point, `∫_{x₀}^x f^{1/2} = (2/3) ζ^{3/2}` (Olver, *Asymptotics and
Special Functions*, Ch. 11, (3.03)). -/
theorem integral_sqrt_eq_langerZeta_rpow (h : x₀ ≤ x) :
    ∫ t in x₀..x, √(f t) = 2 / 3 * langerZeta f x₀ x ^ (3 / 2 : ℝ) := by
  have h0 : 0 ≤ ∫ t in x₀..x, √(f t) := integral_nonneg h fun _ _ ↦ Real.sqrt_nonneg _
  rw [langerZeta_of_le h, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- To the left of the turning point, `∫_x^{x₀} (-f)^{1/2} = (2/3) (-ζ)^{3/2}` (Olver,
*Asymptotics and Special Functions*, Ch. 11, (3.03)). -/
theorem integral_sqrt_neg_eq_neg_langerZeta_rpow (h : x ≤ x₀) :
    ∫ t in x..x₀, √(-f t) = 2 / 3 * (-langerZeta f x₀ x) ^ (3 / 2 : ℝ) := by
  rcases h.lt_or_eq with hlt | rfl
  · have h0 : 0 ≤ ∫ t in x..x₀, √(-f t) := integral_nonneg h fun _ _ ↦ Real.sqrt_nonneg _
    rw [langerZeta_of_lt hlt, neg_neg, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  · simp

/-! ### The amplitude `q` and the quotient `h = ζ / (x - x₀)` -/

/-- The amplitude `q(x) = ∫₀¹ v² p(x₀ + v² (x - x₀))^{1/2} dv`, for which both defining
integrals of the Langer variable equal `2 |x - x₀|^{3/2} q(x)`. -/
private noncomputable def langerAmp (p : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ 2 * √(p (x₀ + v ^ 2 * (x - x₀)))

/-- The quotient `h(x) = (3 q(x))^{2/3}`, equal to `ζ(x) / (x - x₀)` off the turning point. -/
private noncomputable def langerQuot (p : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  (3 * langerAmp p x₀ x) ^ (2 / 3 : ℝ)

private lemma add_sq_mul_sub_mem (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (hx : x ∈ I) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : x₀ + v ^ 2 * (x - x₀) ∈ I := by
  simpa [smul_eq_mul] using
    hI.convex.add_smul_sub_mem hx₀ hx (t := v ^ 2) ⟨sq_nonneg v, pow_le_one₀ hv.1 hv.2⟩

private lemma contDiffOn_langerAmp {n : ℕ∞} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hx₀ : x₀ ∈ I) (hp : ContDiffOn ℝ n p I) (hp0 : ∀ x ∈ I, 0 < p x) :
    ContDiffOn ℝ n (langerAmp p x₀) I := by
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ x₀ + z.2 ^ 2 * (z.1 - x₀)) (I ×ˢ [[(0 : ℝ), 1]]) I := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [uIcc_of_le zero_le_one] at hv
    exact add_sq_mul_sub_mem hI' hx₀ hx hv
  refine ContDiffOn.parametric_intervalIntegral hI ?_
  refine (contDiff_snd.pow 2).contDiffOn.mul
    ((hp.comp (by fun_prop) hmaps).sqrt fun z hz ↦ (hp0 _ (hmaps hz)).ne')

private lemma langerAmp_pos (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (hp : ContinuousOn p I)
    (hp0 : ∀ x ∈ I, 0 < p x) (hx : x ∈ I) : 0 < langerAmp p x₀ x := by
  have hc : ContinuousOn (fun v ↦ v ^ 2 * √(p (x₀ + v ^ 2 * (x - x₀)))) (Icc 0 1) :=
    (continuous_pow 2).continuousOn.mul
      ((hp.comp (by fun_prop) fun v hv ↦ add_sq_mul_sub_mem hI hx₀ hx hv).sqrt)
  refine intervalIntegral_pos_of_pos_on (hc.intervalIntegrable_of_Icc zero_le_one)
    (fun v hv ↦ ?_) zero_lt_one
  exact mul_pos (pow_pos hv.1 2)
    (Real.sqrt_pos.2 (hp0 _ (add_sq_mul_sub_mem hI hx₀ hx (Ioo_subset_Icc_self hv))))

/-- The amplitude is `c^{1/2}/3` when `p` is constant, equal to `c`, along the segment. -/
private lemma langerAmp_eq_of_forall {c : ℝ} (h : ∀ v, p (x₀ + v ^ 2 * (x - x₀)) = c) :
    langerAmp p x₀ x = √c / 3 := by
  simp [langerAmp, h, integral_mul_const]
  ring

private lemma langerAmp_self (p : ℝ → ℝ) (x₀ : ℝ) : langerAmp p x₀ x₀ = √(p x₀) / 3 :=
  langerAmp_eq_of_forall fun v ↦ by simp

private lemma langerQuot_pos (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (hp : ContinuousOn p I)
    (hp0 : ∀ x ∈ I, 0 < p x) (hx : x ∈ I) : 0 < langerQuot p x₀ x := by
  have := langerAmp_pos hI hx₀ hp hp0 hx
  unfold langerQuot
  positivity

private lemma contDiffOn_langerQuot {n : ℕ∞} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hx₀ : x₀ ∈ I) (hp : ContDiffOn ℝ n p I) (hp0 : ∀ x ∈ I, 0 < p x) :
    ContDiffOn ℝ n (langerQuot p x₀) I :=
  (contDiffOn_const.mul (contDiffOn_langerAmp hI hI' hx₀ hp hp0)).rpow_const_of_ne fun _ hx ↦
    (mul_pos three_pos (langerAmp_pos hI' hx₀ hp.continuousOn hp0 hx)).ne'

/-- At the turning point, `h(x₀) = (p/h)^{1/2}(x₀)`, since `h(x₀)³ = p(x₀)`. -/
private lemma sqrt_div_langerQuot_self (hp : 0 < p x₀) :
    √(p x₀ / langerQuot p x₀ x₀) = langerQuot p x₀ x₀ := by
  have h3 : langerQuot p x₀ x₀ ^ 3 = p x₀ := by
    rw [langerQuot, langerAmp_self, mul_div_cancel₀ _ three_ne_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul (Real.sqrt_nonneg _)]
    norm_num [Real.sq_sqrt hp.le]
  have hq : 0 < langerQuot p x₀ x₀ := by
    rw [langerQuot, langerAmp_self, mul_div_cancel₀ _ three_ne_zero]
    positivity
  rw [← h3, show langerQuot p x₀ x₀ ^ 3 / langerQuot p x₀ x₀ = langerQuot p x₀ x₀ ^ 2 by
    field_simp, Real.sqrt_sq hq.le]

/-! ### The defining integrals -/

/-- The substitution `t = x₀ + v² (x - x₀)`. -/
private lemma integral_eq_integral_sq {g : ℝ → ℝ} (hI : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hx : x ∈ I) (hg : ContinuousOn g I) :
    ∫ t in x₀..x, g t = ∫ v in (0 : ℝ)..1, g (x₀ + v ^ 2 * (x - x₀)) * (2 * v * (x - x₀)) := by
  have key := integral_comp_mul_deriv' (a := 0) (b := 1) (f := fun v ↦ x₀ + v ^ 2 * (x - x₀))
    (f' := fun v ↦ 2 * v * (x - x₀)) (g := g)
    (fun v _ ↦ by simpa using ((hasDerivAt_pow 2 v).mul_const (x - x₀)).const_add x₀)
    (by fun_prop) (hg.mono ?_)
  · simpa using key.symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [uIcc_of_le zero_le_one] at hv
    exact add_sq_mul_sub_mem hI hx₀ hx hv

private lemma continuousOn_of_eq_mul (hp : ContinuousOn p I)
    (hf : ∀ x ∈ I, f x = (x - x₀) * p x) : ContinuousOn f I :=
  ((continuousOn_id.sub continuousOn_const).mul hp).congr hf

/-- To the right of the turning point, `∫_{x₀}^x f^{1/2} = 2 (x - x₀)^{3/2} q(x)`. -/
private lemma integral_sqrt_right (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (hp : ContinuousOn p I)
    (hf : ∀ x ∈ I, f x = (x - x₀) * p x) (hx : x ∈ I) (hxx : x₀ ≤ x) :
    ∫ t in x₀..x, √(f t) = 2 * (x - x₀) * √(x - x₀) * langerAmp p x₀ x := by
  rw [integral_eq_integral_sq hI hx₀ hx (continuousOn_of_eq_mul hp hf).sqrt, langerAmp,
    ← integral_const_mul]
  refine integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le zero_le_one] at hv
  rw [hf _ (add_sq_mul_sub_mem hI hx₀ hx hv), add_sub_cancel_left,
    Real.sqrt_mul (mul_nonneg (sq_nonneg v) (sub_nonneg.2 hxx)), Real.sqrt_mul (sq_nonneg v),
    Real.sqrt_sq hv.1]
  ring

/-- To the left of the turning point, `∫_x^{x₀} (-f)^{1/2} = 2 (x₀ - x)^{3/2} q(x)`. -/
private lemma integral_sqrt_left (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (hp : ContinuousOn p I)
    (hf : ∀ x ∈ I, f x = (x - x₀) * p x) (hx : x ∈ I) (hxx : x ≤ x₀) :
    ∫ t in x..x₀, √(-f t) = 2 * (x₀ - x) * √(x₀ - x) * langerAmp p x₀ x := by
  rw [integral_symm,
    integral_eq_integral_sq (g := fun t ↦ √(-f t)) hI hx₀ hx
      (continuousOn_of_eq_mul hp hf).neg.sqrt, langerAmp,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le zero_le_one] at hv
  rw [hf _ (add_sq_mul_sub_mem hI hx₀ hx hv), add_sub_cancel_left,
    show -(v ^ 2 * (x - x₀) * p (x₀ + v ^ 2 * (x - x₀))) =
      v ^ 2 * (x₀ - x) * p (x₀ + v ^ 2 * (x - x₀)) by ring,
    Real.sqrt_mul (mul_nonneg (sq_nonneg v) (sub_nonneg.2 hxx)), Real.sqrt_mul (sq_nonneg v),
    Real.sqrt_sq hv.1]
  ring

private lemma three_halves_rpow {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (3 / 2 * (2 * d * √d * c)) ^ (2 / 3 : ℝ) = d * (3 * c) ^ (2 / 3 : ℝ) := by
  have h3 : 3 / 2 * (2 * d * √d * c) = √d ^ ((3 : ℕ) : ℝ) * (3 * c) := by
    rw [Real.rpow_natCast, pow_succ, Real.sq_sqrt hd]
    ring
  rw [h3, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Real.sqrt_nonneg d)]
  norm_num [Real.sq_sqrt hd]

private lemma langerZeta_eq_mul_langerQuot (hI : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) : langerZeta f x₀ x = (x - x₀) * langerQuot p x₀ x := by
  have hq := (langerAmp_pos hI hx₀ hp hp0 hx).le
  rw [langerZeta, langerQuot]
  split_ifs with h
  · rw [integral_sqrt_right hI hx₀ hp hf hx h, three_halves_rpow (sub_nonneg.2 h) hq]
  · rw [integral_sqrt_left hI hx₀ hp hf hx (not_le.1 h).le,
      three_halves_rpow (sub_nonneg.2 (not_le.1 h).le) hq]
    ring

/-! ### The derivative -/

private lemma rpow_two_thirds_mul_sq {A : ℝ} (hA : 0 < A) (s : ℝ) :
    A ^ (2 / 3 : ℝ) * (s * A ^ (2 / 3 - 1 : ℝ)) ^ 2 = s ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hA.le, mul_left_comm,
    ← Real.rpow_add hA]
  norm_num

/-- Off the turning point, `dζ/dx = (p/h)^{1/2}`: it is the nonnegative square root of `f/ζ`. -/
private lemma sqrt_div_eq_of_mul_sq {q v : ℝ} (hx : x ≠ x₀) (hq : 0 < q) (hv : 0 ≤ v)
    (h : (x - x₀) * q * v ^ 2 = (x - x₀) * p x) : √(p x / q) = v := by
  rw [mul_assoc] at h
  have h' := mul_left_cancel₀ (sub_ne_zero.2 hx) h
  rw [← h', mul_div_cancel_left₀ _ hq.ne', Real.sqrt_sq hv]

private lemma exists_hasDerivAt_right (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) (hxx : x₀ < x) :
    ∃ v, HasDerivAt (langerZeta f x₀) v x ∧ 0 ≤ v ∧ langerZeta f x₀ x * v ^ 2 = f x := by
  have hfc := (continuousOn_of_eq_mul hp hf).sqrt
  set A := 3 / 2 * ∫ t in x₀..x, √(f t) with hA_def
  have hA : 0 < A := by
    have := langerAmp_pos hI' hx₀ hp hp0 hx
    have : 0 < √(x - x₀) := Real.sqrt_pos.2 (sub_pos.2 hxx)
    rw [hA_def, integral_sqrt_right hI' hx₀ hp hf hx hxx.le]
    have : 0 < x - x₀ := sub_pos.2 hxx
    positivity
  have hF : HasDerivAt (fun y ↦ ∫ t in x₀..y, √(f t)) (√(f x)) x :=
    integral_hasDerivAt_right ((hfc.mono (hI'.uIcc_subset hx₀ hx)).intervalIntegrable)
      (hfc.stronglyMeasurableAtFilter hI x hx) (hfc.continuousAt (hI.mem_nhds hx))
  refine ⟨√(f x) * A ^ (2 / 3 - 1 : ℝ),
    (((hF.const_mul (3 / 2)).rpow_const (p := 2 / 3) (Or.inl hA.ne')).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_, by positivity, ?_⟩
  · filter_upwards [lt_mem_nhds hxx] with y hy
    simp [langerZeta, hy.le]
  · have hfx : 0 ≤ f x := by
      rw [hf x hx]
      exact mul_nonneg (sub_nonneg.2 hxx.le) (hp0 x hx).le
    simp only [langerZeta, hxx.le, ↓reduceIte]
    rw [← hA_def, rpow_two_thirds_mul_sq hA, Real.sq_sqrt hfx]

private lemma exists_hasDerivAt_left (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) (hxx : x < x₀) :
    ∃ v, HasDerivAt (langerZeta f x₀) v x ∧ 0 ≤ v ∧ langerZeta f x₀ x * v ^ 2 = f x := by
  have hfc := (continuousOn_of_eq_mul hp hf).neg.sqrt
  set B := 3 / 2 * ∫ t in x..x₀, √(-f t) with hB_def
  have hB : 0 < B := by
    have := langerAmp_pos hI' hx₀ hp hp0 hx
    have : 0 < √(x₀ - x) := Real.sqrt_pos.2 (sub_pos.2 hxx)
    rw [hB_def, integral_sqrt_left hI' hx₀ hp hf hx hxx.le]
    have : 0 < x₀ - x := sub_pos.2 hxx
    positivity
  have hF : HasDerivAt (fun y ↦ ∫ t in y..x₀, √(-f t)) (-√(-f x)) x :=
    integral_hasDerivAt_left ((hfc.mono (hI'.uIcc_subset hx hx₀)).intervalIntegrable)
      (hfc.stronglyMeasurableAtFilter hI x hx) (hfc.continuousAt (hI.mem_nhds hx))
  refine ⟨√(-f x) * B ^ (2 / 3 - 1 : ℝ),
    (((hF.const_mul (3 / 2)).rpow_const (p := 2 / 3) (Or.inl hB.ne')).neg.congr_deriv
      (by ring)).congr_of_eventuallyEq ?_, by positivity, ?_⟩
  · filter_upwards [gt_mem_nhds hxx] with y hy
    simp [langerZeta, not_le.2 hy]
  · have hfx : 0 ≤ -f x := by
      rw [hf x hx, ← neg_mul]
      exact mul_nonneg (by linarith) (hp0 x hx).le
    simp only [langerZeta, not_le.2 hxx, ↓reduceIte]
    rw [← hB_def, neg_mul, rpow_two_thirds_mul_sq hB,
      Real.sq_sqrt hfx, neg_neg]

/-- The derivative of the Langer variable is `(p/h)^{1/2}`, with `h = ζ / (x - x₀)`. -/
private lemma hasDerivAt_langerZeta (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) : HasDerivAt (langerZeta f x₀) (√(p x / langerQuot p x₀ x)) x := by
  have hq := langerQuot_pos hI' hx₀ hp hp0 hx
  have hval : x ≠ x₀ → ∀ v, langerZeta f x₀ x * v ^ 2 = f x → 0 ≤ v →
      √(p x / langerQuot p x₀ x) = v := by
    intro hne v hv hv0
    refine sqrt_div_eq_of_mul_sq hne hq hv0 ?_
    rwa [langerZeta_eq_mul_langerQuot hI' hx₀ hp hp0 hf hx, hf x hx] at hv
  rcases lt_trichotomy x x₀ with h | rfl | h
  · obtain ⟨v, hd, hv0, hv⟩ := exists_hasDerivAt_left hI hI' hx₀ hp hp0 hf hx h
    rwa [hval h.ne v hv hv0]
  · -- at the turning point, the slope of `ζ = (y - x) h(y)` is `h(y)`, which tends to `h(x)`
    rw [hasDerivAt_iff_tendsto_slope, sqrt_div_langerQuot_self (hp0 x hx)]
    have hcont : ContinuousAt (langerQuot p x) x :=
      ((contDiffOn_langerQuot (n := 0) hI hI' hx (contDiffOn_zero.2 hp) hp0).continuousOn
        ).continuousAt (hI.mem_nhds hx)
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hI.mem_nhds hx)] with y hy hyI
    rw [slope_def_field, langerZeta_eq_mul_langerQuot hI' hx hp hp0 hf hyI, langerZeta_self,
      sub_zero, mul_div_cancel_left₀ _ (sub_ne_zero.2 hy)]
  · obtain ⟨v, hd, hv0, hv⟩ := exists_hasDerivAt_right hI hI' hx₀ hp hp0 hf hx h
    rwa [hval h.ne' v hv hv0]

/-! ### Main results -/

/-- **Olver's Lemma 3.1.** The Langer variable is `ζ(x) = (x - x₀) h(x)` with `h` positive on `I`,
and `Cⁿ` there when `p` is (Olver, *Asymptotics and Special Functions*, Ch. 11, Lemma 3.1). -/
theorem exists_langerZeta_eq_mul {n : ℕ∞} (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ n p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x) :
    ∃ h : ℝ → ℝ, ContDiffOn ℝ n h I ∧ (∀ x ∈ I, 0 < h x) ∧
      ∀ x ∈ I, langerZeta f x₀ x = (x - x₀) * h x :=
  ⟨langerQuot p x₀, contDiffOn_langerQuot hI hI' hx₀ hp hp0,
    fun _ hx ↦ langerQuot_pos hI' hx₀ hp.continuousOn hp0 hx,
    fun _ hx ↦ langerZeta_eq_mul_langerQuot hI' hx₀ hp.continuousOn hp0 hf hx⟩

/-- The derivative of the Langer variable is positive on `I`. -/
theorem deriv_langerZeta_pos (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) : 0 < deriv (langerZeta f x₀) x := by
  rw [(hasDerivAt_langerZeta hI hI' hx₀ hp hp0 hf hx).deriv]
  exact Real.sqrt_pos.2 (div_pos (hp0 x hx) (langerQuot_pos hI' hx₀ hp hp0 hx))

/-- The Langer variable solves `ζ (dζ/dx)² = f` on `I` (Olver, *Asymptotics and Special
Functions*, Ch. 11, (3.02)). -/
theorem langerZeta_mul_deriv_sq (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) : langerZeta f x₀ x * deriv (langerZeta f x₀) x ^ 2 = f x := by
  have hq := langerQuot_pos hI' hx₀ hp hp0 hx
  rw [(hasDerivAt_langerZeta hI hI' hx₀ hp hp0 hf hx).deriv,
    Real.sq_sqrt (div_pos (hp0 x hx) hq).le, langerZeta_eq_mul_langerQuot hI' hx₀ hp hp0 hf hx,
    hf x hx]
  field_simp

/-- The Langer variable is strictly increasing on `I`. -/
theorem strictMonoOn_langerZeta (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContinuousOn p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x) :
    StrictMonoOn (langerZeta f x₀) I :=
  strictMonoOn_of_deriv_pos hI'.convex
    (fun _ hx ↦ (hasDerivAt_langerZeta hI hI' hx₀ hp hp0 hf hx).continuousAt.continuousWithinAt)
    fun _ hx ↦ deriv_langerZeta_pos hI hI' hx₀ hp hp0 hf (interior_subset hx)

/-- The Langer variable is `C^{n+1}` on `I` when `p` is `Cⁿ`; in particular it is `C³` when `p`
is `C²` (Olver, *Asymptotics and Special Functions*, Ch. 11, Lemma 3.1). -/
theorem contDiffOn_langerZeta {n : ℕ∞} (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ n p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x) :
    ContDiffOn ℝ (n + 1) (langerZeta f x₀) I := by
  have hd := fun x (hx : x ∈ I) ↦ hasDerivAt_langerZeta hI hI' hx₀ hp.continuousOn hp0 hf hx
  have hq := contDiffOn_langerQuot hI hI' hx₀ hp hp0
  have hq0 := fun x (hx : x ∈ I) ↦ langerQuot_pos hI' hx₀ hp.continuousOn hp0 hx
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ((hp.div hq fun x hx ↦ (hq0 x hx).ne').sqrt fun x hx ↦
    (div_pos (hp0 x hx) (hq0 x hx)).ne').congr fun x hx ↦ (hd x hx).deriv

section

variable (hI : IsOpen I) (hc : I.OrdConnected) (hx₀ : x₀ ∈ I)
  (hpos : ∀ t ∈ I, 0 < p t) (hf : ∀ t ∈ I, f t = (t - x₀) * p t)

include hI hc hx₀ hpos hf

private theorem isInvertible_fderiv_langerZeta (hp' : ContinuousOn p I) (t : ℝ) (ht : t ∈ I) :
    (fderiv ℝ (langerZeta f x₀) t).IsInvertible := by
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
  exact (deriv_langerZeta_pos hI hc hx₀ hp' hpos hf ht).ne'

/-- The Langer coordinate has open image even for a merely continuous factor. -/
theorem isOpen_image_langerZeta (hp' : ContinuousOn p I) : IsOpen (langerZeta f x₀ '' I) := by
  have hz := contDiffOn_langerZeta (n := 0) hI hc hx₀ (contDiffOn_zero.mpr hp') hpos hf
  exact hz.isOpen_image_of_isInvertible
    (by simp) hI (isInvertible_fderiv_langerZeta hI hc hx₀ hpos hf hp')

/-- The inverse Langer coordinate has the same smoothness as the forward coordinate. -/
theorem contDiffOn_invFunOn_langerZeta {n : ℕ∞} (hp' : ContDiffOn ℝ n p I) :
    ContDiffOn ℝ (n + 1) (Function.invFunOn (langerZeta f x₀) I) (langerZeta f x₀ '' I) :=
  (contDiffOn_langerZeta hI hc hx₀ hp' hpos hf).contDiffOn_invFunOn (by simp) hI
    (strictMonoOn_langerZeta hI hc hx₀ hp'.continuousOn hpos hf).injOn
    (isInvertible_fderiv_langerZeta hI hc hx₀ hpos hf hp'.continuousOn)

end

/-- For a linear `f(x) = c (x - x₀)` with `c ≥ 0` the Langer variable is `ζ(x) = c^{1/3} (x - x₀)`;
for `c = 1` it is `x - x₀` itself. -/
theorem langerZeta_const_mul_sub {c : ℝ} (hc : 0 ≤ c) (x₀ x : ℝ) :
    langerZeta (fun t ↦ c * (t - x₀)) x₀ x = c ^ (1 / 3 : ℝ) * (x - x₀) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [langerZeta]
  have hamp : langerAmp (fun _ ↦ c) x₀ x = √c / 3 := langerAmp_eq_of_forall fun _ ↦ rfl
  rw [langerZeta_eq_mul_langerQuot (I := univ) (p := fun _ ↦ c) ordConnected_univ (mem_univ x₀)
      continuousOn_const (fun _ _ ↦ hc) (fun t _ ↦ mul_comm _ _) (mem_univ x), langerQuot, hamp,
    mul_div_cancel₀ _ three_ne_zero, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le, mul_comm]
  norm_num

end TauCeti
