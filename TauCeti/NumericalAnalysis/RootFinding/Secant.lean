/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.HermiteInterpolation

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
`|x_{n+1} - α| ≤ M |x_n - α| |x_{n-1} - α|` and converge to `α` with order the golden ratio `φ`.

The error of one step (`TauCeti.abs_secantStep_snd_sub_le`) comes from the error formula of
linear interpolation, the case of two simple nodes of `TauCeti.exists_sub_eval_eq_hermite`.

## Main results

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

The one-step error estimate, the golden-ratio recursion and the convergence argument are adapted
from the Lean project `lean-NASC` (https://github.com/bjbraams/lean-NASC), file
`NASC/NonlinearEquations/Scalar.lean` (`abs_secantCorrection_sub_le`,
`le_rpow_pow_goldenRatio_of_mul_rec`, `secant_error_le_rpow`).
-/

public section

open Filter Set
open scoped Topology goldenRatio

namespace TauCeti

/-- **Mean value theorem inside an interval.** If `f` is differentiable on `[l, r]` and `a ≠ b`
lie in `[l, r]`, the slope of `f` between `a` and `b` is the derivative of `f` within `[l, r]` at
some point of `[l, r]`. -/
theorem exists_derivWithin_Icc_eq_slope {f : ℝ → ℝ} {l r a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
  have key {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hlt : a < b) :
      ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    refine ⟨t, hsub (Ioo_subset_Icc_self ht), ?_⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))]
  rcases hab.lt_or_gt with hab | hba
  · exact key ha hb hab
  · obtain ⟨t, ht, h⟩ := key hb ha hba
    exact ⟨t, ht, h.trans (by rw [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq])⟩

/-- **A curvature bound keeps the derivative away from zero.** Let `f` be twice continuously
differentiable on `[l, r]` with derivative `f'` and second derivative `f''` within `[l, r]`, let
`f' (c) ≠ 0` at some `c` (so `c ∈ [l, r]`), and let `|f'' (s) / (2 f' (t))| ≤ M` for all
`s, t ∈ [l, r]`, with Lean's convention that the quotient is `0` where `f' (t) = 0`. Then `f'`
vanishes nowhere on `[l, r]`: otherwise `f'` takes arbitrarily small nonzero values, so
`f'' = 0`, `f'` is constant and `f' (c) = 0`. -/
theorem derivWithin_ne_zero_of_abs_div_le {f : ℝ → ℝ} {l r c M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (hc' : derivWithin f (Icc l r) c ≠ 0)
    (hM : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      |iteratedDerivWithin 2 f (Icc l r) s / (2 * derivWithin f (Icc l r) t)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc l r) : derivWithin f (Icc l r) t ≠ 0 := by
  have hc : c ∈ Icc l r := by
    by_contra h
    exact hc' (derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]))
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
      have h2 : 0 < |2 * D u| := by
        rw [hDu]
        exact abs_pos.mpr (mul_ne_zero two_ne_zero (div_ne_zero hc' hn.ne'))
      have := hM s hs u (uIcc_subset_Icc ht hc hu)
      rw [abs_div, div_le_iff₀ h2, hDu, abs_mul, abs_div, abs_of_pos hn, abs_two] at this
      calc _ ≤ M * (2 * (|D c| / (n + 1))) := this
        _ = 2 * M * |D c| / (n + 1) := by ring
    have hlim : Tendsto (fun n : ℕ ↦ 2 * M * |D c| / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound)
  rcases eq_or_ne t c with rfl | htc
  · exact hc' h0
  obtain ⟨u, hu, hu'⟩ := exists_derivWithin_Icc_eq_slope (hD.differentiableOn one_ne_zero) ht hc htc
  rw [← hD2, hzero u hu, h0, sub_zero, eq_comm, div_eq_zero_iff] at hu'
  exact hu'.elim hc' (sub_ne_zero.mpr htc.symm)

/-- **Golden-ratio growth of a two-step product recursion.** If `0 ≤ u k` and
`u (k + 2) ≤ u k * u (k + 1)` for every `k`, then `u k ≤ E ^ (φ ^ k)` for every `k`, where `φ` is
the golden ratio and `E = max (u 0) (u 1 ^ (1 / φ))`. The proof is induction with `φ² = φ + 1`. -/
theorem le_rpow_goldenRatio_pow_of_le_mul {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hrec : ∀ k, u (k + 2) ≤ u k * u (k + 1)) (k : ℕ) :
    u k ≤ max (u 0) (u 1 ^ (1 / φ)) ^ (φ ^ k) := by
  have hE : 0 ≤ max (u 0) (u 1 ^ (1 / φ)) := (hu 0).trans (le_max_left _ _)
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hu 1) (1 / φ)) (le_max_right (u 0) _)
      Real.goldenRatio_pos.le
    rw [← Real.rpow_mul (hu 1), one_div_mul_cancel Real.goldenRatio_ne_zero, Real.rpow_one] at h
    rwa [pow_one]
  | more k h₀ h₁ =>
    calc u (k + 2) ≤ u k * u (k + 1) := hrec k
      _ ≤ _ * _ := mul_le_mul h₀ h₁ (hu _) (Real.rpow_nonneg hE _)
      _ = max (u 0) (u 1 ^ (1 / φ)) ^ (φ ^ k + φ ^ (k + 1)) := (Real.rpow_add' hE (by
        positivity)).symm
      _ = _ := by rw [pow_add φ k 2, Real.goldenRatio_sq, pow_succ]; ring_nf

/-- One step of the *secant method* on the pair `(x_{n-1}, x_n)`: the new pair is `(x_n, x_{n+1})`
with `x_{n+1} = x_n - f (x_n) (x_n - x_{n-1}) / (f (x_n) - f (x_{n-1}))`, the zero of the secant
line of `f` through `x_{n-1}` and `x_n`. The quotient is Lean's, `0` when
`f (x_n) = f (x_{n-1})`. -/
noncomputable def secantStep (f : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, x.2 - f x.2 * (x.2 - x.1) / (f x.2 - f x.1))

/-- The iterates `x_n` of the secant method from the starting points `x₀` and `x₁`: the first
component of the `n`-th iterate of `secantStep f` on `(x₀, x₁)`. -/
noncomputable def secantSeq (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  ((secantStep f)^[n] (x₀, x₁)).1

/-- The `n`-th iterate of `secantStep f` on `(x₀, x₁)` is the pair `(x_n, x_{n+1})`. -/
theorem secantStep_iterate (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    (secantStep f)^[n] (x₀, x₁) = (secantSeq f x₀ x₁ n, secantSeq f x₀ x₁ (n + 1)) := by
  refine Prod.ext (by rw [secantSeq]) ?_
  change _ = ((secantStep f)^[n + 1] (x₀, x₁)).1
  rw [Function.iterate_succ_apply', secantStep]

/-- The secant iterates start with `x₀`. -/
@[simp]
theorem secantSeq_zero (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantSeq f x₀ x₁ 0 = x₀ := by
  rw [secantSeq, Function.iterate_zero_apply]

/-- The secant iterates continue with `x₁`. -/
@[simp]
theorem secantSeq_one (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantSeq f x₀ x₁ 1 = x₁ := by
  rw [secantSeq, Function.iterate_one, secantStep]

/-- The recursion of the secant method:
`x_{n+2} = x_{n+1} - f (x_{n+1}) (x_{n+1} - x_n) / (f (x_{n+1}) - f (x_n))`. -/
theorem secantSeq_add_two (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    secantSeq f x₀ x₁ (n + 2) = secantSeq f x₀ x₁ (n + 1) -
      f (secantSeq f x₀ x₁ (n + 1)) * (secantSeq f x₀ x₁ (n + 1) - secantSeq f x₀ x₁ n) /
        (f (secantSeq f x₀ x₁ (n + 1)) - f (secantSeq f x₀ x₁ n)) := by
  rw [show secantSeq f x₀ x₁ (n + 2) = ((secantStep f)^[n + 1] (x₀, x₁)).2 by
    rw [secantStep_iterate], Function.iterate_succ_apply', secantStep_iterate, secantStep]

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
  have hαI : α ∈ Icc (α - ε) (α + ε) := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  by_contra hxα
  obtain ⟨t, ht, h⟩ := exists_derivWithin_Icc_eq_slope (hf.differentiableOn two_ne_zero) hαI hx
    (Ne.symm hxα)
  rw [hfx, hα, sub_self, zero_div] at h
  exact derivWithin_ne_zero_of_abs_div_le hf hα' hM ht h

open Polynomial in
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
  have hαI : α ∈ Icc l r := by
    by_contra h
    exact hα' (derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]))
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have htd : derivWithin f (Icc l r) t * (b - a) = f b - f a := by rw [hte, div_mul_cancel₀ _ hba]
  have hfab : f a ≠ f b := fun h ↦ mul_ne_zero hne hba (by rw [htd, h, sub_self])
  refine ⟨hfab, ?_⟩
  rw [secantStep]
  dsimp only
  -- The error of linear interpolation at the nodes `a` and `b`, evaluated at `α`.
  obtain ⟨u, hu, he⟩ := exists_sub_eval_eq_hermite (s := Finset.univ) (v := ![a, b])
    (by intro i _ j _ h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]) (fun _ ↦ 1)
    (by intro i _; fin_cases i <;> assumption) (by simpa using hf)
    (p := C (f b) + C ((f b - f a) / (b - a)) * (X - C b)) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      compute_degree!)
    (by
      intro i _ k hk
      obtain rfl : k = 0 := by omega
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, iteratedDerivWithin_zero, iterate_map_add,
          Function.iterate_zero, id_eq, iterate_derivative_C_mul, iterate_map_sub, eval_add, eval_C,
          eval_mul, eval_sub, eval_X]
        field_simp
        ring
      · simp) hαI
  replace he : f α - (f b + (f b - f a) / (b - a) * (α - b)) =
      iteratedDerivWithin 2 f (Icc l r) u / 2 * ((α - a) * (α - b)) := by
    simpa [mul_comm] using he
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

/-- The invariant of the secant iteration under the hypotheses of local convergence: consecutive
iterates lie in `I_ε = [α - ε, α + ε]` and are distinct unless the later one is `α`, and the error
recursion `|x_{n+2} - α| ≤ M |x_{n+1} - α| |x_n - α|` holds. -/
private theorem secantSeq_invariant {f : ℝ → ℝ} {α ε M x₀ x₁ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (α - ε) (α + ε))) (hα : f α = 0)
    (hα' : derivWithin f (Icc (α - ε) (α + ε)) α ≠ 0)
    (hM : ∀ s ∈ Icc (α - ε) (α + ε), ∀ t ∈ Icc (α - ε) (α + ε),
      |iteratedDerivWithin 2 f (Icc (α - ε) (α + ε)) s /
        (2 * derivWithin f (Icc (α - ε) (α + ε)) t)| ≤ M)
    (hεM : ε * M < 1) (hx₀ : x₀ ∈ Icc (α - ε) (α + ε)) (hx₁ : x₁ ∈ Icc (α - ε) (α + ε))
    (h01 : x₀ ≠ x₁) (n : ℕ) :
    (secantSeq f x₀ x₁ n ∈ Icc (α - ε) (α + ε) ∧
      secantSeq f x₀ x₁ (n + 1) ∈ Icc (α - ε) (α + ε) ∧
      (secantSeq f x₀ x₁ n ≠ secantSeq f x₀ x₁ (n + 1) ∨ secantSeq f x₀ x₁ (n + 1) = α)) ∧
    |secantSeq f x₀ x₁ (n + 2) - α| ≤
      M * |secantSeq f x₀ x₁ (n + 1) - α| * |secantSeq f x₀ x₁ n - α| := by
  set x := secantSeq f x₀ x₁ with hx
  set I := Icc (α - ε) (α + ε)
  have hαI : α ∈ I := ⟨by linarith [hx₀.1, hx₀.2], by linarith [hx₀.1, hx₀.2]⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α hαI α hαI)
  have habs {y : ℝ} (hy : y ∈ I) : |y - α| ≤ ε :=
    abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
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
    rw [secantStep] at herr
    dsimp only at herr
    rw [← hrec] at herr
    have h2I : x (n + 2) ∈ I := by
      have h2 : |x (n + 2) - α| ≤ ε := calc
        _ ≤ M * |x n - α| * |x (n + 1) - α| := herr
        _ ≤ M * ε * |x (n + 1) - α| := by gcongr; exact habs ha
        _ ≤ 1 * |x (n + 1) - α| := by gcongr; linarith
        _ ≤ ε := by rw [one_mul]; exact habs hb
      exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩
    refine ⟨⟨hb, h2I, ?_⟩, by rwa [mul_right_comm]⟩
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
  exact ⟨hP n, (step n (hP n)).2⟩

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
  have inv := secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01
  refine ⟨fun n ↦ (inv n).1.1, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact ((inv (k + 1)).1.2.2.resolve_left fun h' ↦ h' h.symm) ▸ h.symm
    · rw [secantSeq_add_two, h, hα, zero_mul, zero_div, sub_zero]
  have hαI : α ∈ Icc (α - ε) (α + ε) := ⟨by linarith [hx₀.1, hx₀.2], by linarith [hx₀.1, hx₀.2]⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α hαI α hαI)
  have hε : 0 ≤ ε := by linarith [hx₀.1, hx₀.2]
  have hgeo (n : ℕ) :
      |secantSeq f x₀ x₁ (n + 1) - α| ≤ (ε * M) ^ n * |secantSeq f x₀ x₁ 1 - α| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : |secantSeq f x₀ x₁ n - α| ≤ ε :=
        abs_le.mpr ⟨by linarith [(inv n).1.1.1], by linarith [(inv n).1.1.2]⟩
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
  exact (secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01 k).2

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
  have inv := secantSeq_invariant hf hα hα' hM hεM hx₀ hx₁ h01
  have hαI : α ∈ Icc (α - ε) (α + ε) := ⟨by linarith [hx₀.1, hx₀.2], by linarith [hx₀.1, hx₀.2]⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α hαI α hαI)
  have hlt {y : ℝ} (hy : y ∈ Icc (α - ε) (α + ε)) : M * |y - α| < 1 := by
    have : |y - α| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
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
