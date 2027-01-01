/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Tychonoff
public import TauCeti.Analysis.PDE.Parabolic.ComplexGaussian
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# The heat equation with Gaussian initial values

Functions `u : ℝ → ℝ → ℝ` take the time first, as in Tychonoff's comparison principle
(`TauCeti.PDE.eq_of_deriv_sub_iteratedDeriv_two_eq_of_abs_sub_le_mul_exp`): `u t` is the spatial
slice at time `t`, and the heat equation `∂ₜu = ∂ₓ²u` on the line reads
`HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t`.

For a real `a`, the Cauchy problem `∂ₜu = ∂ₓ²u`, `u(0, x) = exp (a x²)` has the explicit solution

`G(t, x) = (1 - 4 a t)^(-1/2) exp (a x² / (1 - 4 a t))`, `4 a t < 1`

(`TauCeti.PDE.gaussianHeatSolution`, `TauCeti.PDE.hasDerivAt_gaussianHeatSolution`). It is the
real part of the complex Gaussian solution `TauCeti.PDE.complexGaussianHeatSolution` with `z = a`
at every time, and equal to it for `4 a t ≤ 1`
(`TauCeti.PDE.re_complexGaussianHeatSolution_ofReal`,
`TauCeti.PDE.complexGaussianHeatSolution_ofReal`); its calculus is obtained from the complex one by
taking real parts. This file proves that it is the only solution in Tychonoff's class, and draws two
consequences.

* **Uniqueness.** On `[0, T) × ℝ`, every continuous solution, `C²` in space, with
  `|u(t, x)| ≤ C exp (b x²)` for some `C` and `b` is `G`
  (`TauCeti.PDE.eq_gaussianHeatSolution_of_abs_le_mul_exp`). The proof compares `u` with `G` by
  Tychonoff's comparison principle on `[0, T')` for `T' < T` with `4 a T' < 1`, where `G` lies in
  Tychonoff's class; for `4 a T ≥ 1` the lifespan argument below shows there is no such `u`.
* **Lifespan.** For `a > 0`, `G(t, 0) = (1 - 4 a t)^(-1/2)` tends to `∞` as `t → 1 / (4 a)`
  (`TauCeti.PDE.tendsto_gaussianHeatSolution_nhdsLT_atTop`). So the Cauchy problem has a solution in
  Tychonoff's class on `[0, T) × ℝ` exactly when `4 a T < 1`: `G` is one, with the bound
  `TauCeti.PDE.abs_gaussianHeatSolution_le`, and conversely the existence of one forces
  `4 a T < 1` (`TauCeti.PDE.four_mul_mul_lt_one_of_abs_le_mul_exp`).
* **No solution grows like its datum.** For `a ≠ 0` and every `T > 0`, no solution on
  `[0, T) × ℝ` satisfies `|u(t, x)| ≤ C exp (a x²)`
  (`TauCeti.PDE.not_exists_forall_abs_le_mul_exp`).
  Indeed `G(t, x) / exp (a x²) = (1 - 4 a t)^(-1/2) exp (4 a² t x² / (1 - 4 a t))` is unbounded
  in `x` for every `t > 0`: the Gaussian spreads, whatever the sign of `a`.

The last statement shows that the weighted theory of the Cauchy problem does not extend to the
weight `w(x) = exp (a x²)`, whose logarithm has the unbounded derivative `2 a x`. Every element
`u` of a weighted class `w C_b^{2+α,1+α/2}` satisfies `|u| ≤ C w`, and for the heat equation with
the datum `w` itself no classical solution does, on any time interval. For weights whose logarithm
has bounded derivatives, such as `exp x` or `1 + exp x`, the weighted problem is uniquely solvable
(`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_mul`).

## References

* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
* D. V. Widder, *The Heat Equation*, Academic Press, 1975.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Filter Topology Real

variable {u : ℝ → ℝ → ℝ} {a b C T t m : ℝ}

/-- The solution `G(t, x) = (1 - 4 a t)^(-1/2) exp (a x² / (1 - 4 a t))` of the heat equation
`∂ₜu = ∂ₓ²u` on the line with initial values `exp (a x²)`, on the region `4 a t < 1`. For `a > 0`
it blows up at `t = 1 / (4 a)`; outside the region `4 a t < 1` its values carry no meaning. -/
def gaussianHeatSolution (a t x : ℝ) : ℝ :=
  (1 - 4 * a * t) ^ (-(1 / 2 : ℝ)) * exp (a * x ^ 2 / (1 - 4 * a * t))

theorem gaussianHeatSolution_def (a t x : ℝ) :
    gaussianHeatSolution a t x =
      (1 - 4 * a * t) ^ (-(1 / 2 : ℝ)) * exp (a * x ^ 2 / (1 - 4 * a * t)) := (rfl)

/-- At time `0` the solution is the datum `exp (a x²)`. -/
@[simp] theorem gaussianHeatSolution_zero (a x : ℝ) :
    gaussianHeatSolution a 0 x = exp (a * x ^ 2) := by
  simp [gaussianHeatSolution_def]

/-- For real `a`, the complex Gaussian solution is a complex power of the real number `1 - 4 a t`
times a real exponential. -/
private theorem complexGaussianHeatSolution_ofReal_eq (a t x : ℝ) :
    complexGaussianHeatSolution a t x =
      ((1 - 4 * a * t : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        (exp (a * x ^ 2 / (1 - 4 * a * t)) : ℂ) := by
  simp only [complexGaussianHeatSolution_def, Complex.ofReal_exp, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow]

/-- The real part of the complex Gaussian solution with `z = a` real is the real Gaussian solution
at every time, including `4 a t ≥ 1`. -/
theorem re_complexGaussianHeatSolution_ofReal (a t x : ℝ) :
    (complexGaussianHeatSolution a t x).re = gaussianHeatSolution a t x := by
  rw [complexGaussianHeatSolution_ofReal_eq, Complex.re_mul_ofReal, ← rpow_def,
    gaussianHeatSolution_def]

/-- For `4 a t ≤ 1` the complex Gaussian solution with `z = a` real is the real Gaussian solution.
For `4 a t > 1` the complex one is purely imaginary, and only its real part
(`TauCeti.PDE.re_complexGaussianHeatSolution_ofReal`) agrees with the real one. -/
theorem complexGaussianHeatSolution_ofReal (h : 4 * a * t ≤ 1) (x : ℝ) :
    complexGaussianHeatSolution a t x = gaussianHeatSolution a t x := by
  rw [complexGaussianHeatSolution_ofReal_eq, ← Complex.ofReal_cpow (by linarith),
    ← Complex.ofReal_mul, gaussianHeatSolution_def]

/-- For `4 a t < 1` the number `1 - 4 a t` lies in the slit plane. -/
private theorem one_sub_mul_mem_slitPlane (h : 4 * a * t < 1) :
    1 - 4 * (a : ℂ) * t ∈ Complex.slitPlane := by
  rw [show 1 - 4 * (a : ℂ) * t = ((1 - 4 * a * t : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_mem_slitPlane.2 (by linarith)

/-- The real Gaussian solution as the real part of the complex one, as functions of space. -/
private theorem gaussianHeatSolution_eq_re_comp (a t : ℝ) :
    gaussianHeatSolution a t = Complex.reCLM ∘ complexGaussianHeatSolution a t :=
  funext fun x ↦ (re_complexGaussianHeatSolution_ofReal a t x).symm

/-- A real multiple of the complex Gaussian solution with `z = a` has the corresponding real
multiple of the real solution as its real part. -/
private theorem re_ofReal_mul_complexGaussianHeatSolution (r a t x : ℝ) :
    ((r : ℂ) * complexGaussianHeatSolution a t x).re = r * gaussianHeatSolution a t x := by
  rw [Complex.re_ofReal_mul, re_complexGaussianHeatSolution_ofReal]

/-- The solution is positive on the region `4 a t < 1`. -/
theorem gaussianHeatSolution_pos (h : 4 * a * t < 1) (x : ℝ) :
    0 < gaussianHeatSolution a t x := by
  rw [gaussianHeatSolution_def]
  exact mul_pos (rpow_pos_of_pos (by linarith) _) (exp_pos _)

/-- Each time slice of the solution is smooth in space. -/
theorem contDiff_gaussianHeatSolution (a t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianHeatSolution a t) := by
  rw [gaussianHeatSolution_eq_re_comp]
  exact Complex.reCLM.contDiff.comp (contDiff_complexGaussianHeatSolution a t)

/-- The solution is jointly continuous on the region `4 a t < 1`. -/
theorem continuousOn_gaussianHeatSolution (a : ℝ) :
    ContinuousOn (Function.uncurry (gaussianHeatSolution a)) {p : ℝ × ℝ | 4 * a * p.1 < 1} := by
  refine (Complex.reCLM.continuous.comp_continuousOn
    ((continuousOn_complexGaussianHeatSolution a).mono fun p hp ↦ ?_)).congr fun p _ ↦ ?_
  · exact one_sub_mul_mem_slitPlane hp
  · exact (re_complexGaussianHeatSolution_ofReal a p.1 p.2).symm

/-- **The Gaussian bound.** If `0 < m ≤ 1 - 4 a t`, then
`|G(t, x)| ≤ m^(-1/2) exp (|a| x² / m)`. On a time interval `[0, T']` with `4 a T' < 1`, the
choice `m = min 1 (1 - 4 a T')` puts `G` in Tychonoff's class. -/
theorem abs_gaussianHeatSolution_le (hm : 0 < m) (hmt : m ≤ 1 - 4 * a * t) (x : ℝ) :
    |gaussianHeatSolution a t x| ≤ m ^ (-(1 / 2 : ℝ)) * exp (|a| / m * x ^ 2) := by
  have hs : 0 < 1 - 4 * a * t := hm.trans_le hmt
  rw [abs_of_pos (gaussianHeatSolution_pos (by linarith) x), gaussianHeatSolution_def]
  refine mul_le_mul (rpow_le_rpow_of_nonpos hm hmt (by norm_num)) (exp_le_exp.2 ?_)
    (exp_pos _).le (rpow_pos_of_pos hm _).le
  calc a * x ^ 2 / (1 - 4 * a * t) ≤ |a| * x ^ 2 / (1 - 4 * a * t) := by
        gcongr
        exact le_abs_self a
    _ ≤ |a| * x ^ 2 / m := by gcongr
    _ = |a| / m * x ^ 2 := by ring

/-- The spatial derivative `∂ₓG(t, x) = 2 a x / (1 - 4 a t) · G(t, x)`. -/
theorem hasDerivAt_gaussianHeatSolution_space (a t x : ℝ) :
    HasDerivAt (gaussianHeatSolution a t)
      (2 * a * x / (1 - 4 * a * t) * gaussianHeatSolution a t x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_complexGaussianHeatSolution_space a t x)
  rw [← gaussianHeatSolution_eq_re_comp] at h
  convert h using 1
  rw [← re_ofReal_mul_complexGaussianHeatSolution, Complex.reCLM_apply]
  push_cast
  ring

/-- The spatial second derivative
`∂ₓ²G(t, x) = (2 a / (1 - 4 a t) + (2 a x / (1 - 4 a t))²) G(t, x)`. -/
theorem iteratedDeriv_two_gaussianHeatSolution (a t x : ℝ) :
    iteratedDeriv 2 (gaussianHeatSolution a t) x =
      (2 * a / (1 - 4 * a * t) + (2 * a * x / (1 - 4 * a * t)) ^ 2) *
        gaussianHeatSolution a t x := by
  rw [← re_ofReal_mul_complexGaussianHeatSolution, gaussianHeatSolution_eq_re_comp,
    Complex.reCLM.iteratedDeriv_comp_left
      (contDiff_complexGaussianHeatSolution a t (n := 2)).contDiffAt le_rfl,
    Complex.reCLM_apply, iteratedDeriv_two_complexGaussianHeatSolution]
  push_cast
  ring

/-- **The heat equation.** On the region `4 a t < 1`, `∂ₜG(t, x) = ∂ₓ²G(t, x)`. -/
theorem hasDerivAt_gaussianHeatSolution (h : 4 * a * t < 1) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianHeatSolution a s x)
      (iteratedDeriv 2 (gaussianHeatSolution a t) x) t := by
  simpa only [re_complexGaussianHeatSolution_ofReal] using
    hasDerivAt_re_complexGaussianHeatSolution (one_sub_mul_mem_slitPlane h) x

/-- **Blow-up.** For `a > 0`, `G(t, 0) = (1 - 4 a t)^(-1/2)` tends to `∞` as `t` increases to
`1 / (4 a)`. -/
theorem tendsto_gaussianHeatSolution_nhdsLT_atTop (ha : 0 < a) :
    Tendsto (fun t ↦ gaussianHeatSolution a t 0) (𝓝[<] (1 / (4 * a))) atTop := by
  have hlim : Tendsto (fun t ↦ 1 - 4 * a * t) (𝓝[<] (1 / (4 * a))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩
    · have hc : Continuous fun t : ℝ ↦ 1 - 4 * a * t := by fun_prop
      have h0 : 1 - 4 * a * (1 / (4 * a)) = 0 := by field_simp; ring
      exact (h0 ▸ hc.tendsto (1 / (4 * a))).mono_left nhdsWithin_le_nhds
    · rw [mem_Iio, lt_div_iff₀ (by positivity)] at ht
      simp only [mem_Ioi]
      linarith
  refine ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp hlim).congr
    fun t ↦ ?_
  simp [gaussianHeatSolution_def]

/-- Uniqueness in Tychonoff's class on `[0, T) × ℝ` when `4 a T ≤ 1`, so that `G` is defined on
`[0, T) × ℝ`. The hypothesis is removed in `TauCeti.PDE.eq_gaussianHeatSolution_of_abs_le_mul_exp`
once the lifespan theorem shows that it always holds. -/
private theorem eq_gaussianHeatSolution_of_four_mul_mul_le_one (hT : 4 * a * T ≤ 1)
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |u t x| ≤ C * exp (b * x ^ 2))
    (hinit : ∀ x, u 0 x = exp (a * x ^ 2)) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x = gaussianHeatSolution a t x := by
  intro t ht x
  -- Compare `u` with `G` on `[0, T')`, where `t < T' < T`, so that `4 a T' < 1` and `G` lies in
  -- Tychonoff's class there.
  set T' := (t + T) / 2
  have htT' : t < T' := by simp only [T']; linarith [ht.2]
  have hT'T : T' < T := by simp only [T']; linarith [ht.2]
  set m := min 1 (1 - 4 * a * T')
  have hm : 0 < m := lt_min one_pos (by
    rcases le_or_gt a 0 with h | h <;> nlinarith [ht.1, h])
  have hmt : ∀ ⦃s⦄, s ∈ Ico 0 T' → m ≤ 1 - 4 * a * s := fun s hs ↦ by
    rcases le_or_gt a 0 with h | h
    · exact (min_le_left _ _).trans (by nlinarith [hs.1, h])
    · exact (min_le_right _ _).trans (by nlinarith [hs.2, h])
  have hlt : ∀ ⦃s⦄, s ∈ Ico 0 T' → 4 * a * s < 1 := fun s hs ↦ by linarith [hmt hs]
  have hsub : ∀ ⦃s⦄, s ∈ Ioo 0 T' → s ∈ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hT'T⟩
  have hG : ∀ ⦃s⦄, s ∈ Ioo 0 T' → ∀ y, HasDerivAt (fun r ↦ gaussianHeatSolution a r y)
      (iteratedDeriv 2 (gaussianHeatSolution a s) y) s :=
    fun s hs y ↦ hasDerivAt_gaussianHeatSolution (hlt (Ioo_subset_Ico_self hs)) y
  refine eq_of_deriv_sub_iteratedDeriv_two_eq_of_abs_sub_le_mul_exp
    (C := |C| + m ^ (-(1 / 2 : ℝ))) (a := max b (|a| / m))
    (hcont.mono (prod_mono (Ico_subset_Ico_right hT'T.le) subset_rfl))
    ((continuousOn_gaussianHeatSolution a).mono fun p hp ↦ hlt hp.1)
    (fun s hs y ↦ hcd (hsub hs) y) (fun s _ y ↦ (contDiff_gaussianHeatSolution a s).contDiffAt)
    (fun s hs y ↦ (hheat (hsub hs) y).differentiableAt) (fun s hs y ↦ (hG hs y).differentiableAt)
    (fun s hs y ↦ by rw [(hheat (hsub hs) y).deriv, (hG hs y).deriv, sub_self, sub_self])
    (fun s hs y ↦ ?_) (fun y ↦ by rw [hinit, gaussianHeatSolution_zero]) ⟨ht.1, htT'⟩ x
  have e1 : exp (b * y ^ 2) ≤ exp (max b (|a| / m) * y ^ 2) :=
    exp_le_exp.2 (by gcongr; exact le_max_left _ _)
  have e2 : exp (|a| / m * y ^ 2) ≤ exp (max b (|a| / m) * y ^ 2) :=
    exp_le_exp.2 (by gcongr; exact le_max_right _ _)
  have hu : |u s y| ≤ |C| * exp (max b (|a| / m) * y ^ 2) :=
    (hgrowth (hsub hs) y).trans <| (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left e1 (abs_nonneg C))
  have hv : |gaussianHeatSolution a s y| ≤ m ^ (-(1 / 2 : ℝ)) * exp (max b (|a| / m) * y ^ 2) :=
    (abs_gaussianHeatSolution_le hm (hmt (Ioo_subset_Ico_self hs)) y).trans
      (mul_le_mul_of_nonneg_left e2 (rpow_pos_of_pos hm _).le)
  calc |u s y - gaussianHeatSolution a s y| ≤ |u s y| + |gaussianHeatSolution a s y| :=
        abs_sub _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hu hv

/-- **The lifespan of Gaussian data.** If the heat equation on `[0, T) × ℝ`, `T ≥ 0`, has a
solution with initial values `exp (a x²)` in Tychonoff's class (continuous on `[0, T) × ℝ`, `C²` in
space, with `|u(t, x)| ≤ C exp (b x²)` on `(0, T) × ℝ`), then `4 a T < 1`. Conversely, for
`4 a T < 1` the solution `G` is one (`TauCeti.PDE.hasDerivAt_gaussianHeatSolution`,
`TauCeti.PDE.abs_gaussianHeatSolution_le`). -/
theorem four_mul_mul_lt_one_of_abs_le_mul_exp (hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |u t x| ≤ C * exp (b * x ^ 2))
    (hinit : ∀ x, u 0 x = exp (a * x ^ 2)) :
    4 * a * T < 1 := by
  by_contra! hT1
  have ha : 0 < a := by
    by_contra! ha
    nlinarith
  -- On `[0, 1 / (4 a))` the solution is `G`, which is unbounded at `x = 0` near `1 / (4 a)`.
  set T₀ := 1 / (4 * a)
  have hT₀ : 0 < T₀ := by positivity
  have h4T₀ : 4 * a * T₀ = 1 := by simp only [T₀]; field_simp
  have hT₀T : T₀ ≤ T := by nlinarith
  have hsub : ∀ ⦃s⦄, s ∈ Ioo 0 T₀ → s ∈ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le hT₀T⟩
  have heq := eq_gaussianHeatSolution_of_four_mul_mul_le_one h4T₀.le
    (hcont.mono (prod_mono (Ico_subset_Ico_right hT₀T) subset_rfl))
    (fun s hs ↦ hcd (hsub hs)) (fun s hs ↦ hheat (hsub hs)) (fun s hs ↦ hgrowth (hsub hs)) hinit
  have hev : ∀ᶠ s in 𝓝[<] T₀, s ∈ Ioo 0 T₀ := Ioo_mem_nhdsLT hT₀
  obtain ⟨s, hs, hCs⟩ := (hev.and
    ((tendsto_gaussianHeatSolution_nhdsLT_atTop ha).eventually_gt_atTop C)).exists
  have hbound := hgrowth (hsub hs) 0
  rw [heq (Ioo_subset_Ico_self hs) 0] at hbound
  norm_num at hbound
  linarith [le_abs_self (gaussianHeatSolution a s 0)]

/-- **Uniqueness in Tychonoff's class.** Let `u` be continuous on `[0, T) × ℝ`, `C²` in space and
a solution of the heat equation `∂ₜu = ∂ₓ²u` at every point of `(0, T) × ℝ`, with
`|u(t, x)| ≤ C exp (b x²)` there and `u(0, x) = exp (a x²)`. Then `u = G` on `[0, T) × ℝ`. In
particular `4 a T < 1` whenever `T > 0` (`TauCeti.PDE.four_mul_mul_lt_one_of_abs_le_mul_exp`), so
`G` is defined there. -/
theorem eq_gaussianHeatSolution_of_abs_le_mul_exp
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |u t x| ≤ C * exp (b * x ^ 2))
    (hinit : ∀ x, u 0 x = exp (a * x ^ 2)) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x = gaussianHeatSolution a t x := fun _ ht ↦
  eq_gaussianHeatSolution_of_four_mul_mul_le_one
    (four_mul_mul_lt_one_of_abs_le_mul_exp (ht.1.trans ht.2.le) hcont hcd hheat hgrowth hinit).le
    hcont hcd hheat hgrowth hinit ht

/-- **No solution grows like its datum.** For `a ≠ 0` and `T > 0`, let `u` be continuous on
`[0, T) × ℝ`, `C²` in space and a solution of the heat equation `∂ₜu = ∂ₓ²u` at every point of
`(0, T) × ℝ`, with `u(0, x) = exp (a x²)`. Then no constant `C` bounds `|u(t, x)|` by
`C exp (a x²)` on `(0, T) × ℝ`: in the class of solutions with `u / exp (a x²)` bounded, the
Cauchy problem with the datum `exp (a x²)` has no solution. For `a = 0` the solution `1` is such
a bound. -/
theorem not_exists_forall_abs_le_mul_exp (ha : a ≠ 0) (hT : 0 < T)
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t)
    (hinit : ∀ x, u 0 x = exp (a * x ^ 2)) :
    ¬∃ C, ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |u t x| ≤ C * exp (a * x ^ 2) := by
  rintro ⟨C, hC⟩
  -- The solution is `G`, and `4 a T < 1`.
  have heq := eq_gaussianHeatSolution_of_abs_le_mul_exp hcont hcd hheat hC hinit
  have h4T := four_mul_mul_lt_one_of_abs_le_mul_exp hT.le hcont hcd hheat hC hinit
  -- At `t = T / 2`, `G(t, x) = P exp (k x²) exp (a x²)` with `P > 0` and `k = 4 a² t / s > 0`,
  -- where `s = 1 - 4 a t`; at `x` with `k x² = |C| / P` this exceeds `C exp (a x²)`.
  set t := T / 2
  have ht : t ∈ Ioo 0 T := ⟨by positivity, by simp only [t]; linarith⟩
  set s := 1 - 4 * a * t
  have hs : 0 < s := by
    simp only [s, t]
    rcases le_or_gt a 0 with h | h <;> nlinarith [h]
  set P := s ^ (-(1 / 2 : ℝ))
  have hP : 0 < P := rpow_pos_of_pos hs _
  set k := 4 * a ^ 2 * t / s
  have hk : 0 < k := by
    have : 0 < a ^ 2 := by positivity
    have : 0 < t := ht.1
    positivity
  set x := √(|C| / (P * k))
  have hx : k * x ^ 2 = |C| / P := by
    rw [sq_sqrt (by positivity)]
    field_simp
  have hbound := hC ht x
  rw [heq (Ioo_subset_Ico_self ht) x, abs_of_pos (gaussianHeatSolution_pos (by linarith) x),
    gaussianHeatSolution_def] at hbound
  have hsplit : exp (a * x ^ 2 / s) = exp (k * x ^ 2) * exp (a * x ^ 2) := by
    rw [← exp_add]
    congr 1
    simp only [k]
    field_simp
    simp only [s]
    ring
  rw [hsplit, ← mul_assoc] at hbound
  have hPk : P * exp (k * x ^ 2) ≤ C := le_of_mul_le_mul_right hbound (exp_pos _)
  have h1 : 1 + k * x ^ 2 ≤ exp (k * x ^ 2) := by linarith [add_one_le_exp (k * x ^ 2)]
  have h2 : P * (1 + k * x ^ 2) = P + |C| := by rw [hx]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hP.le, le_abs_self C]

end PDE

end TauCeti
