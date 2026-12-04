/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Pow.GoldenRatio

/-!
# The secant method

The secant method finds a zero of `f : ℝ → ℝ` by replacing `f` with its secant line through the
last two iterates: `secantStep f (x_{n-1}, x_n) = (x_n, x_{n+1})` with
`x_{n+1} = x_n - f (x_n) (x_n - x_{n-1}) / (f (x_n) - f (x_{n-1}))`, and `secantSeq f x₀ x₁ n` is
`x_n`.

Throughout, `α` is a simple zero of `f`, `f` is twice continuously differentiable on
`I_ε = [α - ε, α + ε]`, and `M` bounds `|f'' (s) / (2 f' (t))|` for all `s, t ∈ I_ε`, the
derivatives taken within `I_ε`. The quotient is Lean's, `0` where `f' (t) = 0`; the bound still
forces `f' ≠ 0` on `I_ε` (`TauCeti.derivWithin_ne_zero_of_abs_div_le`). Under `ε M < 1` and from
distinct starting points of `I_ε`, the iterates stay in `I_ε`, satisfy
`|x_{n+1} - α| ≤ M |x_n - α| |x_{n-1} - α|` and converge to `α` with (R-)order at least the
golden ratio `φ`: `M |x_n - α| ≤ E ^ (φ ^ n)` for some `E < 1`.

The error of one step (`TauCeti.abs_secantStep_snd_sub_le`) comes from the error formula of
linear interpolation, `TauCeti.exists_sub_linear_interpolation_eq`.

## Main results

* `TauCeti.derivWithin_ne_zero_of_abs_div_le`: the curvature bound keeps `f'` away from `0`.
* `TauCeti.abs_secantStep_snd_sub_le`: the error of one secant step.
* `TauCeti.secant_eq_of_mem_of_eq_zero`: `α` is the only zero of `f` in `I_ε`.
* `TauCeti.secantSeq_mem_and_tendsto`: the iterates stay in `I_ε`, stop moving exactly when they
  reach `α`, and converge to `α`.
* `TauCeti.abs_secantSeq_sub_le`: the error recursion `|x_{n+1} - α| ≤ M |x_n - α| |x_{n-1} - α|`.
* `TauCeti.secantSeq_error_le_rpow`: with `E = max (M |x₀ - α|) ((M |x₁ - α|) ^ (1 / φ))`,
  `E < 1` and `M |x_n - α| ≤ E ^ (φ ^ n)`.

## References

* W. Gautschi, *Numerical Analysis*, 2nd ed., Birkhäuser, 2012: Theorems 4.5.1 and 4.5.2 and
  (4.49)–(4.54), pp. 270–272.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002:
  (5.9.8)–(5.9.12), p. 341.

The one-step error estimate and the convergence argument are adapted from the Lean project
`lean-NASC` (https://github.com/bjbraams/lean-NASC), file `NASC/NonlinearEquations/Scalar.lean`
(`abs_secantCorrection_sub_le`, `secant_error_le_rpow`).
-/

public section

open Filter Set
open scoped Topology goldenRatio

namespace TauCeti

/-- **A curvature bound keeps the derivative away from zero.** Let `f` be twice continuously
differentiable on `[l, r]` with derivative `f'` and second derivative `f''` within `[l, r]`, let
`f' (c) ≠ 0` at some `c` (so `c ∈ [l, r]`), and let `|f'' (s) / (2 f' (t))| ≤ M` for all
`s, t ∈ [l, r]`, with Lean's convention that the quotient is `0` where `f' (t) = 0`. Then `f'`
vanishes nowhere on `[l, r]`. -/
theorem derivWithin_ne_zero_of_abs_div_le {f : ℝ → ℝ} {l r c M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (hc' : derivWithin f (Icc l r) c ≠ 0)
    (hM : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      |iteratedDerivWithin 2 f (Icc l r) s / (2 * derivWithin f (Icc l r) t)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc l r) : derivWithin f (Icc l r) t ≠ 0 := by
  -- The derivative within `[l, r]` vanishes outside its closure `[l, r]`.
  have hc : c ∈ Icc l r := closure_Icc l r ▸ not_not.mp (mt derivWithin_zero_of_notMem_closure hc')
  set D := derivWithin f (Icc l r)
  have hlr : l < r := by
    rcases (hc.1.trans hc.2).eq_or_lt with rfl | h
    · obtain rfl : c = l := le_antisymm hc.2 hc.1
      refine absurd (derivWithin_zero_of_not_accPt ?_) hc'
      rw [Icc_self, accPt_principal_iff_nhdsWithin]
      simp
    · exact h
  have hD : ContDiffOn ℝ 1 D (Icc l r) := hf.derivWithin (uniqueDiffOn_Icc hlr) (by norm_num)
  have hD2 (s : ℝ) : iteratedDerivWithin 2 f (Icc l r) s = derivWithin D (Icc l r) s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  -- If `f' (t) = 0`, then `f'` takes the values `f' (c) / (n + 1)` on `[l, r]`, which forces
  -- `|f''| ≤ 2 M |f' (c)| / (n + 1)` for all `n`, so `f'' = 0`, `f'` is constant and `f' (c) = 0`.
  intro h0
  have hzero (s : ℝ) (hs : s ∈ Icc l r) : iteratedDerivWithin 2 f (Icc l r) s = 0 := by
    have hbound (n : ℕ) : |iteratedDerivWithin 2 f (Icc l r) s| ≤ 2 * M * |D c| / (n + 1) := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hmem : D c / (n + 1) ∈ uIcc (D t) (D c) := by
        rw [h0, mem_uIcc]
        rcases le_total 0 (D c) with h | h
        · exact Or.inl ⟨by positivity, div_le_self h (by linarith)⟩
        · exact Or.inr ⟨(le_div_iff₀ hn).mpr (by nlinarith),
            div_nonpos_of_nonpos_of_nonneg h hn.le⟩
      obtain ⟨u, hu, hDu⟩ := intermediate_value_uIcc (hD.continuousOn.mono (uIcc_subset_Icc ht hc))
        hmem
      have h2 : 2 * D u ≠ 0 := by
        rw [hDu]
        exact mul_ne_zero two_ne_zero (div_ne_zero hc' hn.ne')
      calc |iteratedDerivWithin 2 f (Icc l r) s|
          = |iteratedDerivWithin 2 f (Icc l r) s / (2 * D u)| * |2 * D u| := by
            rw [← abs_mul, div_mul_cancel₀ _ h2]
        _ ≤ M * |2 * D u| := by gcongr; exact hM s hs u (uIcc_subset_Icc ht hc hu)
        _ = 2 * M * |D c| / (n + 1) := by
            simp only [hDu, abs_mul, abs_div, abs_of_pos hn, abs_two]
            ring
    have hlim : Tendsto (fun n : ℕ ↦ 2 * M * |D c| / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound)
  rcases eq_or_ne t c with rfl | htc
  · exact hc' h0
  obtain ⟨u, hu, hu'⟩ := exists_derivWithin_Icc_eq_slope (hD.differentiableOn one_ne_zero) ht hc htc
  rw [← hD2, hzero u hu, h0, sub_zero, eq_comm, div_eq_zero_iff] at hu'
  exact hu'.elim hc' (sub_ne_zero.mpr htc.symm)

/-- One step of the *secant method* on the pair `(x_{n-1}, x_n)`: the new pair is `(x_n, x_{n+1})`
with `x_{n+1} = x_n - f (x_n) (x_n - x_{n-1}) / (f (x_n) - f (x_{n-1}))`, the zero of the secant
line of `f` through `x_{n-1}` and `x_n`. The quotient is Lean's, `0` when
`f (x_n) = f (x_{n-1})`. -/
noncomputable def secantStep (f : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, x.2 - f x.2 * (x.2 - x.1) / (f x.2 - f x.1))

/-- The first component of a secant step is the last iterate `x_n`. -/
@[simp]
theorem secantStep_fst (f : ℝ → ℝ) (x : ℝ × ℝ) : (secantStep f x).1 = x.2 := by
  rw [secantStep]

/-- The second component of a secant step is the new iterate
`x_{n+1} = x_n - f (x_n) (x_n - x_{n-1}) / (f (x_n) - f (x_{n-1}))`. -/
@[simp]
theorem secantStep_snd (f : ℝ → ℝ) (x : ℝ × ℝ) :
    (secantStep f x).2 = x.2 - f x.2 * (x.2 - x.1) / (f x.2 - f x.1) := by
  rw [secantStep]

/-- The iterates `x_n` of the secant method from the starting points `x₀` and `x₁`: the first
component of the `n`-th iterate of `secantStep f` on `(x₀, x₁)`. -/
noncomputable def secantSeq (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  ((secantStep f)^[n] (x₀, x₁)).1

/-- The `n`-th iterate of `secantStep f` on `(x₀, x₁)` is the pair `(x_n, x_{n+1})`. -/
theorem secantStep_iterate (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    (secantStep f)^[n] (x₀, x₁) = (secantSeq f x₀ x₁ n, secantSeq f x₀ x₁ (n + 1)) := by
  simp only [secantSeq, Function.iterate_succ_apply', secantStep_fst, Prod.mk.eta]

/-- The secant iterates start with `x₀`. -/
@[simp]
theorem secantSeq_zero (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantSeq f x₀ x₁ 0 = x₀ := by
  rw [secantSeq, Function.iterate_zero_apply]

/-- The secant iterates continue with `x₁`. -/
@[simp]
theorem secantSeq_one (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantSeq f x₀ x₁ 1 = x₁ := by
  rw [secantSeq, Function.iterate_one, secantStep_fst]

/-- The recursion of the secant method:
`x_{n+2} = x_{n+1} - f (x_{n+1}) (x_{n+1} - x_n) / (f (x_{n+1}) - f (x_n))`. -/
theorem secantSeq_add_two (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    secantSeq f x₀ x₁ (n + 2) = secantSeq f x₀ x₁ (n + 1) -
      f (secantSeq f x₀ x₁ (n + 1)) * (secantSeq f x₀ x₁ (n + 1) - secantSeq f x₀ x₁ n) /
        (f (secantSeq f x₀ x₁ (n + 1)) - f (secantSeq f x₀ x₁ n)) := by
  have h := congrArg Prod.snd (secantStep_iterate f x₀ x₁ (n + 1))
  rw [Function.iterate_succ_apply', secantStep_iterate, secantStep_snd] at h
  exact h.symm

/-- **Uniqueness of a simple zero under a curvature bound.** Let `f` be twice continuously
differentiable on `I_ε = [α - ε, α + ε]` with `f (α) = 0` and `f' (α) ≠ 0`, the derivatives taken
within `I_ε`, and let `|f'' (s) / (2 f' (t))| ≤ M` for all `s, t ∈ I_ε`. Then `α` is the only zero
of `f` in `I_ε`: the curvature bound keeps `f'` away from `0` on `I_ε`. -/
theorem secant_eq_of_mem_of_eq_zero {f : ℝ → ℝ} {α ε M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (α - ε) (α + ε)) (hfx : f x = 0) : x = α := by
  have hαI : α ∈ Icc (α - ε) (α + ε) :=
    mem_Icc_iff_abs_le.mp (by rw [sub_self, abs_zero]; linarith [hx.1, hx.2])
  by_contra hxα
  obtain ⟨t, ht, h⟩ := exists_derivWithin_Icc_eq_slope (hf.differentiableOn two_ne_zero) hαI hx
    (Ne.symm hxα)
  rw [hfx, hα, sub_self, zero_div] at h
  exact derivWithin_ne_zero_of_abs_div_le hf hα' hM ht h

/-- **The error of one secant step.** Let `f` be twice continuously differentiable on `[l, r]`
with a zero `α` such that `f' (α) ≠ 0` (so `α ∈ [l, r]`), and `|f'' (s) / (2 f' (t))| ≤ M` for
all `s, t ∈ [l, r]`, the derivatives taken within `[l, r]`. For distinct `a, b ∈ [l, r]`,
`f (a) ≠ f (b)` and the secant step from `(a, b)` lands at distance at most `M |a - α| |b - α|`
from `α`. -/
theorem abs_secantStep_snd_sub_le {f : ℝ → ℝ} {l r α M a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (hα : f α = 0) (hα' : derivWithin f (Icc l r) α ≠ 0)
    (hM : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      |iteratedDerivWithin 2 f (Icc l r) s / (2 * derivWithin f (Icc l r) t)| ≤ M)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    f a ≠ f b ∧ |(secantStep f (a, b)).2 - α| ≤ M * |a - α| * |b - α| := by
  obtain ⟨t, ht, hte⟩ := exists_derivWithin_Icc_eq_slope (hf.differentiableOn two_ne_zero) ha hb
    hab
  have hne := derivWithin_ne_zero_of_abs_div_le hf hα' hM ht
  -- The derivative within `[l, r]` vanishes outside its closure `[l, r]`.
  have hαI : α ∈ Icc l r := closure_Icc l r ▸ not_not.mp (mt derivWithin_zero_of_notMem_closure hα')
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have htd : derivWithin f (Icc l r) t * (b - a) = f b - f a := by rw [hte, div_mul_cancel₀ _ hba]
  have hfab : f a ≠ f b := fun h ↦ mul_ne_zero hne hba (by rw [htd, h, sub_self])
  refine ⟨hfab, ?_⟩
  rw [secantStep_snd]
  -- The error of linear interpolation at the nodes `a` and `b`, evaluated at `α`.
  obtain ⟨u, hu, he⟩ := exists_sub_linear_interpolation_eq hf ha hb hab hαI
  rw [hα, ← hte] at he
  have hform : b - f b * (b - a) / (f b - f a) - α =
      iteratedDerivWithin 2 f (Icc l r) u / (2 * derivWithin f (Icc l r) t) *
        ((α - a) * (α - b)) := by
    rw [← htd, mul_div_mul_right _ _ hba]
    field_simp
    linear_combination 2 * he
  rw [hform, abs_mul, abs_mul, abs_sub_comm α a, abs_sub_comm α b, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM u hu t ht) (abs_nonneg _))
    (abs_nonneg _)

/-- The invariant of the secant iteration under the hypotheses of local convergence: `α ∈ I_ε`,
`0 ≤ M`, and for every `n`, consecutive iterates lie in `I_ε = [α - ε, α + ε]` and are distinct
unless the later one is `α`, and the error recursion `|x_{n+2} - α| ≤ M |x_{n+1} - α| |x_n - α|`
holds. -/
private theorem secantSeq_invariant {f : ℝ → ℝ} {α ε M x₀ x₁ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    (hεM : ε * M < 1) (hx₀ : x₀ ∈ Icc (α - ε) (α + ε)) (hx₁ : x₁ ∈ Icc (α - ε) (α + ε))
    (h01 : x₀ ≠ x₁) :
    α ∈ Icc (α - ε) (α + ε) ∧ 0 ≤ M ∧ ∀ n : ℕ,
      (secantSeq f x₀ x₁ n ∈ Icc (α - ε) (α + ε) ∧
        secantSeq f x₀ x₁ (n + 1) ∈ Icc (α - ε) (α + ε) ∧
        (secantSeq f x₀ x₁ n ≠ secantSeq f x₀ x₁ (n + 1) ∨ secantSeq f x₀ x₁ (n + 1) = α)) ∧
      |secantSeq f x₀ x₁ (n + 2) - α| ≤
        M * |secantSeq f x₀ x₁ (n + 1) - α| * |secantSeq f x₀ x₁ n - α| := by
  set x := secantSeq f x₀ x₁ with hx
  set I := Icc (α - ε) (α + ε)
  have hαI : α ∈ I := mem_Icc_iff_abs_le.mp (by rw [sub_self, abs_zero]; linarith [hx₀.1, hx₀.2])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α hαI α hαI)
  have habs {y : ℝ} (hy : y ∈ I) : |y - α| ≤ ε :=
    (abs_sub_comm y α).trans_le (mem_Icc_iff_abs_le.mpr hy)
  have step (n : ℕ) (h : x n ∈ I ∧ x (n + 1) ∈ I ∧ (x n ≠ x (n + 1) ∨ x (n + 1) = α)) :
      (x (n + 1) ∈ I ∧ x (n + 2) ∈ I ∧ (x (n + 1) ≠ x (n + 2) ∨ x (n + 2) = α)) ∧
        |x (n + 2) - α| ≤ M * |x (n + 1) - α| * |x n - α| := by
    obtain ⟨ha, hb, hab⟩ := h
    have hrec : x (n + 2) =
        x (n + 1) - f (x (n + 1)) * (x (n + 1) - x n) / (f (x (n + 1)) - f (x n)) :=
      secantSeq_add_two f x₀ x₁ n
    by_cases hbα : x (n + 1) = α
    · have h2 : x (n + 2) = α := by rw [hrec, hbα, hα, zero_mul, zero_div, sub_zero]
      refine ⟨⟨hb, h2 ▸ hαI, Or.inr h2⟩, ?_⟩
      rw [h2, sub_self, abs_zero]
      positivity
    have hab' := hab.resolve_right hbα
    obtain ⟨hfab, herr⟩ := abs_secantStep_snd_sub_le hf hα hα' hM ha hb hab'
    rw [secantStep_snd, ← hrec] at herr
    have h2 : |x (n + 2) - α| ≤ ε := calc
      _ ≤ M * |x n - α| * |x (n + 1) - α| := herr
      _ ≤ M * ε * |x (n + 1) - α| := by gcongr; exact habs ha
      _ ≤ 1 * |x (n + 1) - α| := by gcongr; linarith
      _ ≤ ε := by rw [one_mul]; exact habs hb
    refine ⟨⟨hb, mem_Icc_iff_abs_le.mp ((abs_sub_comm α _).trans_le h2), ?_⟩,
      by rwa [mul_right_comm]⟩
    by_cases h21 : x (n + 1) = x (n + 2)
    · have hc : f (x (n + 1)) * (x (n + 1) - x n) / (f (x (n + 1)) - f (x n)) = 0 := by
        linarith
      rw [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hc
      have hfb : f (x (n + 1)) = 0 :=
        (hc.resolve_right fun h ↦ hfab h.symm).resolve_right fun h ↦ hab' h.symm
      exact Or.inr (h21 ▸ secant_eq_of_mem_of_eq_zero hf hα hα' hM hb hfb)
    · exact Or.inl h21
  have hP (n : ℕ) : x n ∈ I ∧ x (n + 1) ∈ I ∧ (x n ≠ x (n + 1) ∨ x (n + 1) = α) := by
    induction n with
    | zero => simpa [hx] using ⟨hx₀, hx₁, Or.inl h01⟩
    | succ n ih => exact (step n ih).1
  exact ⟨hαI, hM0, fun n ↦ ⟨hP n, (step n (hP n)).2⟩⟩

/-- **Local convergence of the secant method.** Let `f` be twice continuously differentiable on
`I_ε = [α - ε, α + ε]` with a simple zero `α` (`f (α) = 0`, `f' (α) ≠ 0`, the derivatives taken
within `I_ε`), and let `|f'' (s) / (2 f' (t))| ≤ M` for all `s, t ∈ I_ε`, with `ε M < 1`. From
distinct starting points `x₀, x₁ ∈ I_ε`, all secant iterates stay in `I_ε`, consecutive iterates
from `x₁` on coincide exactly when the iteration has reached `α`, and the iterates converge
to `α`. -/
theorem secantSeq_mem_and_tendsto {f : ℝ → ℝ} {α ε M x₀ x₁ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    (hεM : ε * M < 1) (hx₀ : x₀ ∈ Icc (α - ε) (α + ε)) (hx₁ : x₁ ∈ Icc (α - ε) (α + ε))
    (h01 : x₀ ≠ x₁) :
    (∀ n, secantSeq f x₀ x₁ n ∈ Icc (α - ε) (α + ε)) ∧
      (∀ n, 1 ≤ n → (secantSeq f x₀ x₁ (n + 1) = secantSeq f x₀ x₁ n ↔
        secantSeq f x₀ x₁ n = α)) ∧
      Tendsto (secantSeq f x₀ x₁) atTop (𝓝 α) := by
  obtain ⟨hαI, hM0, inv⟩ := secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01
  refine ⟨fun n ↦ (inv n).1.1, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact ((inv (k + 1)).1.2.2.resolve_left fun h' ↦ h' h.symm) ▸ h.symm
    · rw [secantSeq_add_two, h, hα, zero_mul, zero_div, sub_zero]
  have hε : 0 ≤ ε := by linarith [hαI.1]
  -- Linear convergence with rate `ε M` from the error recursion and `|x_n - α| ≤ ε`.
  have hgeo (n : ℕ) :
      |secantSeq f x₀ x₁ (n + 1) - α| ≤ (ε * M) ^ n * |secantSeq f x₀ x₁ 1 - α| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : |secantSeq f x₀ x₁ n - α| ≤ ε :=
        (abs_sub_comm _ α).trans_le (mem_Icc_iff_abs_le.mpr (inv n).1.1)
      calc |secantSeq f x₀ x₁ (n + 2) - α|
          ≤ M * |secantSeq f x₀ x₁ (n + 1) - α| * |secantSeq f x₀ x₁ n - α| := (inv n).2
        _ ≤ M * |secantSeq f x₀ x₁ (n + 1) - α| * ε := by gcongr
        _ = ε * M * |secantSeq f x₀ x₁ (n + 1) - α| := by ring
        _ ≤ ε * M * ((ε * M) ^ n * |secantSeq f x₀ x₁ 1 - α|) := by gcongr
        _ = _ := by ring
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hgeo ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hεM).mul_const
    |secantSeq f x₀ x₁ 1 - α|

/-- **The error recursion of the secant method.** Under the hypotheses of local convergence
(`secantSeq_mem_and_tendsto`), `|x_{n+1} - α| ≤ M |x_n - α| |x_{n-1} - α|` for `n ≥ 1`. -/
theorem abs_secantSeq_sub_le {f : ℝ → ℝ} {α ε M x₀ x₁ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    (hεM : ε * M < 1) (hx₀ : x₀ ∈ Icc (α - ε) (α + ε)) (hx₁ : x₁ ∈ Icc (α - ε) (α + ε))
    (h01 : x₀ ≠ x₁) (n : ℕ) (hn : 1 ≤ n) :
    |secantSeq f x₀ x₁ (n + 1) - α| ≤
      M * |secantSeq f x₀ x₁ n - α| * |secantSeq f x₀ x₁ (n - 1) - α| := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ((secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01).2.2 k).2

/-- **The golden-ratio order of the secant method.** Under the hypotheses of local convergence
(`secantSeq_mem_and_tendsto`), with `φ = (1 + √5) / 2` the golden ratio and
`E = max (M |x₀ - α|) ((M |x₁ - α|) ^ (1 / φ))`, `E < 1` and every iterate satisfies
`M |x_n - α| ≤ E ^ (φ ^ n)`. -/
theorem secantSeq_error_le_rpow {f : ℝ → ℝ} {α ε M x₀ x₁ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    (hεM : ε * M < 1) (hx₀ : x₀ ∈ Icc (α - ε) (α + ε)) (hx₁ : x₁ ∈ Icc (α - ε) (α + ε))
    (h01 : x₀ ≠ x₁) :
    max (M * |x₀ - α|) ((M * |x₁ - α|) ^ (1 / φ)) < 1 ∧
    ∀ n : ℕ, M * |secantSeq f x₀ x₁ n - α| ≤
      max (M * |x₀ - α|) ((M * |x₁ - α|) ^ (1 / φ)) ^ (φ ^ n) := by
  obtain ⟨-, hM0, inv⟩ := secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01
  have hlt {y : ℝ} (hy : y ∈ Icc (α - ε) (α + ε)) : M * |y - α| < 1 := by
    have : |y - α| ≤ ε := (abs_sub_comm y α).trans_le (mem_Icc_iff_abs_le.mpr hy)
    nlinarith
  refine ⟨max_lt (hlt hx₀) (Real.rpow_lt_one (by positivity) (hlt hx₁) (by positivity)),
    fun n ↦ ?_⟩
  have h := le_rpow_goldenRatio_pow_of_le_mul (u := fun k ↦ M * |secantSeq f x₀ x₁ k - α|)
    (fun _ ↦ by positivity) (fun k ↦ ?_) n
  · simpa only [secantSeq_zero, secantSeq_one] using h
  calc M * |secantSeq f x₀ x₁ (k + 2) - α|
      ≤ M * (M * |secantSeq f x₀ x₁ (k + 1) - α| * |secantSeq f x₀ x₁ k - α|) := by
        gcongr
        exact (inv k).2
    _ = _ := by ring

end TauCeti
