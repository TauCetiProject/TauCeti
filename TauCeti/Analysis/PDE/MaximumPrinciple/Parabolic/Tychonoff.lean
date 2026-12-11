/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Tychonoff's comparison principle for the heat equation on the line

Functions `u : ℝ → ℝ → ℝ` take the time first, so `u t` is the spatial slice at time `t`; the
heat operator is `∂ₜu - ∂ₓ²u`, with `∂ₜu = deriv (fun s ↦ u s x) t` and
`∂ₓ²u = iteratedDeriv 2 (u t) x`.

On the whole line the Cauchy problem for the heat equation has many solutions with the same
initial values, so a comparison principle needs a growth condition at spatial infinity. Tychonoff's
class is that of functions bounded by `C exp (a x²)`. A subsolution `∂ₜu ≤ ∂ₓ²u` on `(0, T) × ℝ`
which is continuous on `[0, T) × ℝ`, satisfies the one-sided bound `u ≤ C exp (a x²)` there and is
`≤ 0` at time `0` is `≤ 0` on `[0, T) × ℝ`. Consequently a solution in Tychonoff's class is
determined by its initial values. The whole-line comparison principle of
`TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine` needs a bounded difference; here
the difference may grow like `exp (a x²)`. Some growth condition is necessary: Tychonoff's series
is a nonzero solution with zero initial values.

## The argument

Put `b = |a| + 1`. The function `ψ(t, x) = exp ((b + 16 b² t) x² + 4 b t)` is a supersolution,
`∂ₓ²ψ ≤ ∂ₜψ`, for `0 ≤ t ≤ 1 / (16 b)`, and `exp (b x²) ≤ ψ(t, x)` for `t ≥ 0`. For `ε > 0` the
function `u - ε ψ` is a subsolution which is `≤ 0` at time `0` and, since `b > a`, at every point
`(t, x)` with `|x|` large. The weak maximum principle on a bounded cylinder
(`TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary`) gives `u ≤ ε ψ` on the strip of
duration `1 / (16 b)`, and `ε → 0` gives `u ≤ 0` there. Restarting at the top of that strip,
finitely many steps of the same length cover `[0, T)`.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `nonpos_of_deriv_le_iteratedDeriv_two_of_le_mul_exp`: **Tychonoff's comparison principle**,
  in the form `u ≤ 0`.
* `le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp`: the comparison principle `u ≤ v` for
  `∂ₜu - ∂ₓ²u ≤ ∂ₜv - ∂ₓ²v` when `u - v ≤ C exp (a x²)`.
* `eq_of_deriv_sub_iteratedDeriv_two_eq_of_abs_sub_le_mul_exp`: uniqueness for the Cauchy problem
  in Tychonoff's class.

## References

* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
* S. Angenent, *The heat equation — existence and uniqueness*, lecture notes for Math 819,
  University of Wisconsin, 2016, maximum principle theorem.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set InnerProductSpace Laplacian

variable {u v : ℝ → ℝ → ℝ} {T C a b : ℝ}

/-- The barrier `ψ(t, x) = exp ((b + 16 b² t) x² + 4 b t)`, a supersolution of the heat equation
for `0 ≤ t ≤ 1 / (16 b)`. -/
private def gaussianBarrier (b t x : ℝ) : ℝ :=
  Real.exp ((b + 16 * b ^ 2 * t) * x ^ 2 + 4 * b * t)

private theorem gaussianBarrier_pos (b t x : ℝ) : 0 < gaussianBarrier b t x :=
  Real.exp_pos _

private theorem continuous_gaussianBarrier (b : ℝ) :
    Continuous (Function.uncurry (gaussianBarrier b)) := by
  unfold gaussianBarrier
  fun_prop

private theorem contDiff_gaussianBarrier (b t : ℝ) : ContDiff ℝ 2 (gaussianBarrier b t) := by
  unfold gaussianBarrier
  fun_prop

private theorem hasDerivAt_gaussianBarrier_time (b t x : ℝ) :
    HasDerivAt (fun s ↦ gaussianBarrier b s x)
      ((16 * b ^ 2 * x ^ 2 + 4 * b) * gaussianBarrier b t x) t := by
  have h : HasDerivAt (fun s ↦ (b + 16 * b ^ 2 * s) * x ^ 2 + 4 * b * s)
      (16 * b ^ 2 * x ^ 2 + 4 * b) t := by
    convert ((((hasDerivAt_id' t).const_mul (16 * b ^ 2)).const_add b).mul_const (x ^ 2)).add
      ((hasDerivAt_id' t).const_mul (4 * b)) using 1
    ring
  unfold gaussianBarrier
  convert h.exp using 1
  ring

/-- The spatial second derivative of the barrier. -/
private theorem iteratedDeriv_two_gaussianBarrier (b t x : ℝ) :
    iteratedDeriv 2 (gaussianBarrier b t) x =
      (2 * (b + 16 * b ^ 2 * t) + 4 * (b + 16 * b ^ 2 * t) ^ 2 * x ^ 2) *
        gaussianBarrier b t x := by
  set k := b + 16 * b ^ 2 * t
  have h1 (y : ℝ) : HasDerivAt (gaussianBarrier b t) (2 * k * y * gaussianBarrier b t y) y := by
    have h : HasDerivAt (fun y ↦ k * y ^ 2 + 4 * b * t) (2 * k * y) y := by
      convert ((hasDerivAt_pow 2 y).const_mul k).add_const (4 * b * t) using 1
      ring
    unfold gaussianBarrier
    convert h.exp using 1
    ring
  have hd : deriv (gaussianBarrier b t) = fun y ↦ 2 * k * y * gaussianBarrier b t y :=
    funext fun y ↦ (h1 y).deriv
  have h2 : HasDerivAt (fun y ↦ 2 * k * y * gaussianBarrier b t y)
      ((2 * k + 4 * k ^ 2 * x ^ 2) * gaussianBarrier b t x) x := by
    convert ((hasDerivAt_id' x).const_mul (2 * k)).mul (h1 x) using 1
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, h2.deriv]

/-- The barrier is a supersolution of the heat equation for `0 ≤ t ≤ 1 / (16 b)`. -/
private theorem iteratedDeriv_two_gaussianBarrier_le (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    (htb : t ≤ 1 / (16 * b)) (x : ℝ) :
    iteratedDeriv 2 (gaussianBarrier b t) x ≤
      (16 * b ^ 2 * x ^ 2 + 4 * b) * gaussianBarrier b t x := by
  rw [iteratedDeriv_two_gaussianBarrier]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianBarrier_pos b t x).le
  -- On this time interval `b ≤ b + 16 b² t ≤ 2 b`.
  have h16 : 16 * b ^ 2 * t ≤ b := by
    rw [le_div_iff₀ (by positivity)] at htb
    nlinarith
  have hk0 : 0 ≤ b + 16 * b ^ 2 * t := by positivity
  have hk : (b + 16 * b ^ 2 * t) ^ 2 ≤ 4 * b ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg x)]

private theorem exp_mul_sq_le_gaussianBarrier (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Real.exp (b * x ^ 2) ≤ gaussianBarrier b t x :=
  Real.exp_le_exp.2 <| by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) ht) (sq_nonneg x), mul_nonneg hb ht]

/-- Far out, `C exp (a y²)` lies below `η exp (b y²)` when `a < b` and `η > 0`: explicitly, for
`|C| / (η (b - a)) ≤ y²`. -/
private theorem mul_exp_le_mul_exp_of_div_le_sq (hab : a < b) {η : ℝ} (hη : 0 < η) {y : ℝ}
    (hy : |C| / (η * (b - a)) ≤ y ^ 2) :
    C * Real.exp (a * y ^ 2) ≤ η * Real.exp (b * y ^ 2) := by
  rw [div_le_iff₀ (by nlinarith)] at hy
  have h : C ≤ η * Real.exp ((b - a) * y ^ 2) := by
    nlinarith [Real.add_one_le_exp ((b - a) * y ^ 2), le_abs_self C]
  calc C * Real.exp (a * y ^ 2) ≤ η * Real.exp ((b - a) * y ^ 2) * Real.exp (a * y ^ 2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = η * Real.exp (b * y ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- One step of Tychonoff's argument: the comparison holds on `[0, τ] × ℝ` when `τ < T` and the
step `τ` is at most `1 / (16 b)` for some `b > max a 0`. -/
private theorem nonpos_of_le_one_div {τ : ℝ} (hb : 0 < b) (hab : a < b) (hτT : τ < T)
    (hτb : τ ≤ 1 / (16 * b))
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤ iteratedDeriv 2 (u t) x)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, u t x ≤ C * Real.exp (a * x ^ 2))
    (hinit : ∀ x, u 0 x ≤ 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, u t x ≤ 0 := by
  intro t ht x
  -- It suffices to show `u ≤ ε` at `(t, x)` for every `ε > 0`; write `ε = η ψ(t, x)`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η := ε / gaussianBarrier b t x
  have hη : 0 < η := div_pos hε (gaussianBarrier_pos b t x)
  have hηε : η * gaussianBarrier b t x = ε := div_mul_cancel₀ ε (gaussianBarrier_pos b t x).ne'
  -- Outside `[-R, R]` the barrier `η ψ` dominates `C exp (a y²)`.
  set R := |x| + 1 + |C| / (η * (b - a)) with hR
  have hq : 0 ≤ |C| / (η * (b - a)) := div_nonneg (abs_nonneg C) (by nlinarith)
  have hCR : |C| / (η * (b - a)) ≤ R := by linarith [hR, abs_nonneg x]
  have hR1 : 1 ≤ R := by linarith [hR, abs_nonneg x]
  have hxR : x ∈ Icc (-R) R := abs_le.mp (by linarith [hR])
  have hfar {s y : ℝ} (hs : s ∈ Icc 0 τ) (hy : R ≤ |y|) :
      u s y - η * gaussianBarrier b s y ≤ 0 := by
    have hψ := mul_pos hη (gaussianBarrier_pos b s y)
    rcases hs.1.eq_or_lt with rfl | hs0
    · linarith [hinit y]
    have hy2 : |C| / (η * (b - a)) ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    linarith [hgrowth ⟨hs0, hs.2.trans_lt hτT⟩ y, mul_exp_le_mul_exp_of_div_le_sq hab hη hy2,
      mul_le_mul_of_nonneg_left (exp_mul_sq_le_gaussianBarrier hb.le hs.1 y) hη.le]
  -- The weak maximum principle for the subsolution `u - η ψ` on `[0, τ] × [-R, R]`.
  have hτ : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτT.le
  have key := le_of_deriv_le_laplacian_le_parabolicBoundary (m := 0)
    (u := fun s y ↦ u s y - η * gaussianBarrier b s y) (isCompact_Icc (a := -R) (b := R))
    ((hcont.mono (prod_mono (Icc_subset_Ico_right hτT) (subset_univ _))).sub
      (continuousOn_const.mul (continuous_gaussianBarrier b).continuousOn))
    (fun s hs y _ ↦
      (hcd (hτ hs) y).sub (contDiffAt_const.mul (contDiff_gaussianBarrier b s).contDiffAt))
    (fun s hs y _ ↦ (hdiff (hτ hs) y).sub
      ((hasDerivAt_gaussianBarrier_time b s y).differentiableAt.const_mul η))
    (fun s hs y _ ↦ by
      have hd : HasDerivAt (fun r ↦ u r y - η * gaussianBarrier b r y)
          (deriv (fun r ↦ u r y) s - η * ((16 * b ^ 2 * y ^ 2 + 4 * b) * gaussianBarrier b s y))
          s :=
        (hdiff (hτ hs) y).hasDerivAt.sub ((hasDerivAt_gaussianBarrier_time b s y).const_mul η)
      rw [hd.deriv, laplacian_eq_iteratedDeriv_real, iteratedDeriv_fun_sub (hcd (hτ hs) y)
          (contDiffAt_const.mul (contDiff_gaussianBarrier b s).contDiffAt),
        iteratedDeriv_const_mul_field]
      have hψ := iteratedDeriv_two_gaussianBarrier_le hb hs.1.le (hs.2.le.trans hτb) y
      nlinarith [hsub (hτ hs) y])
    (fun y _ ↦ by linarith [hinit y, mul_pos hη (gaussianBarrier_pos b 0 y)])
    (fun s hs y hy ↦ by
      rw [frontier_Icc (by linarith)] at hy
      rcases hy with rfl | rfl
      · exact hfar hs (by rw [abs_neg, abs_of_pos (by linarith)])
      · exact hfar hs (by rw [abs_of_pos (by linarith)]))
    ht hxR
  linarith

/-- **Tychonoff's comparison principle for the heat equation on the line.** Let `u` be continuous
on `[0, T) × ℝ`, differentiable in time and `C²` in space at every point of `(0, T) × ℝ`, and a
subsolution there, `∂ₜu ≤ ∂ₓ²u`. If `u ≤ C exp (a x²)` on `(0, T) × ℝ` and `u(0, ·) ≤ 0`, then
`u ≤ 0` on `[0, T) × ℝ`. -/
theorem nonpos_of_deriv_le_iteratedDeriv_two_of_le_mul_exp
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤ iteratedDeriv 2 (u t) x)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, u t x ≤ C * Real.exp (a * x ^ 2))
    (hinit : ∀ x, u 0 x ≤ 0) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x ≤ 0 := by
  have hb : 0 < |a| + 1 := by positivity
  have hab : a < |a| + 1 := by linarith [le_abs_self a]
  set δ := 1 / (16 * (|a| + 1))
  have hδ : 0 < δ := by positivity
  -- By induction on `n`, the claim holds on `[0, T) ∩ [0, n δ]`.
  have key (n : ℕ) : ∀ ⦃t⦄, t ∈ Ico 0 T → t ≤ n * δ → ∀ x, u t x ≤ 0 := by
    induction n with
    | zero =>
      intro t ht htn x
      obtain rfl : t = 0 := le_antisymm (by simpa using htn) ht.1
      exact hinit x
    | succ n ih =>
      intro t ht htn x
      by_cases hle : t ≤ n * δ
      · exact ih ht hle x
      -- Restart the one-step argument at time `s = n δ`.
      rw [not_le] at hle
      set s := (n : ℝ) * δ
      have hs0 : 0 ≤ s := by positivity
      have hshift (r : ℝ) (hr : r ∈ Ioo 0 (T - s)) : s + r ∈ Ioo 0 T :=
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hstep := nonpos_of_le_one_div (u := fun r y ↦ u (s + r) y) (T := T - s) (τ := t - s)
        hb hab (by linarith [ht.2]) (by push_cast at htn; linarith)
        (hcont.comp (f := fun p : ℝ × ℝ ↦ (s + p.1, p.2)) (by fun_prop) fun p hp ↦ by
          simp only [mem_prod, mem_Ico, mem_univ, and_true] at hp ⊢
          constructor <;> linarith [hp.1, hp.2])
        (fun r hr y ↦ hcd (hshift r hr) y)
        (fun r hr y ↦
          (hdiff (hshift r hr) y).comp r ((hasDerivAt_id' r).const_add s).differentiableAt)
        (fun r hr y ↦ by
          rw [deriv_comp_const_add (fun q ↦ u q y) s r]
          exact hsub (hshift r hr) y)
        (fun r hr y ↦ hgrowth (hshift r hr) y)
        (fun y ↦ by simpa using ih ⟨hs0, hle.trans ht.2⟩ le_rfl y)
      simpa using hstep ⟨by linarith, le_rfl⟩ x
  intro t ht x
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  exact key n ht (by rwa [div_le_iff₀ hδ] at hn) x

/-- **The comparison principle in Tychonoff's class.** Let `u` and `v` be continuous on
`[0, T) × ℝ`, differentiable in time and `C²` in space at every point of `(0, T) × ℝ`, with
`∂ₜu - ∂ₓ²u ≤ ∂ₜv - ∂ₓ²v` there. If `u - v ≤ C exp (a x²)` on `(0, T) × ℝ` and
`u(0, ·) ≤ v(0, ·)`, then `u ≤ v` on `[0, T) × ℝ`. -/
theorem le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp
    (hucont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t - iteratedDeriv 2 (u t) x ≤
      deriv (fun s ↦ v s x) t - iteratedDeriv 2 (v t) x)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, u t x - v t x ≤ C * Real.exp (a * x ^ 2))
    (hinit : ∀ x, u 0 x ≤ v 0 x) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x ≤ v t x := by
  intro t ht x
  refine sub_nonpos.mp <| nonpos_of_deriv_le_iteratedDeriv_two_of_le_mul_exp
    (u := fun s y ↦ u s y - v s y) (hucont.sub hvcont)
    (fun s hs y ↦ (hucd hs y).sub (hvcd hs y)) (fun s hs y ↦ (hudiff hs y).sub (hvdiff hs y))
    (fun s hs y ↦ ?_) hgrowth (fun y ↦ sub_nonpos.mpr (hinit y)) ht x
  rw [deriv_fun_sub (hudiff hs y) (hvdiff hs y), iteratedDeriv_fun_sub (hucd hs y) (hvcd hs y)]
  linarith [hP hs y]

/-- **Uniqueness for the Cauchy problem in Tychonoff's class.** Let `u` and `v` be continuous on
`[0, T) × ℝ`, differentiable in time and `C²` in space at every point of `(0, T) × ℝ`, with
`∂ₜu - ∂ₓ²u = ∂ₜv - ∂ₓ²v` there (for instance two solutions of the heat equation). If
`|u - v| ≤ C exp (a x²)` on `(0, T) × ℝ` and `u(0, ·) = v(0, ·)`, then `u = v` on `[0, T) × ℝ`. -/
theorem eq_of_deriv_sub_iteratedDeriv_two_eq_of_abs_sub_le_mul_exp
    (hucont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t - iteratedDeriv 2 (u t) x =
      deriv (fun s ↦ v s x) t - iteratedDeriv 2 (v t) x)
    (hgrowth : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |u t x - v t x| ≤ C * Real.exp (a * x ^ 2))
    (hinit : ∀ x, u 0 x = v 0 x) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x = v t x := by
  intro t ht x
  exact le_antisymm
    (le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp hucont hvcont hucd hvcd hudiff hvdiff
      (fun s hs y ↦ (hP hs y).le)
      (fun s hs y ↦ (le_abs_self _).trans (hgrowth hs y))
      (fun y ↦ (hinit y).le) ht x)
    (le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp hvcont hucont hvcd hucd hvdiff hudiff
      (fun s hs y ↦ (hP hs y).ge)
      (fun s hs y ↦ (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hgrowth hs y)))
      (fun y ↦ (hinit y).ge) ht x)

end PDE

end TauCeti
