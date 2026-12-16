/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Spline.Cubic.Holladay
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Existence and uniqueness of interpolating cubic splines

On breakpoints `x 0 < ⋯ < x n` with `n ≥ 1` there is, for prescribed values at the breakpoints and
each of the natural, periodic and complete end conditions, exactly one cubic spline on `[x 0, x n]`.

Uniqueness follows from the minimum curvature property
(`TauCeti.bendingEnergy_cubicSpline_le`): each of two such splines has at most the bending energy of
the other, and equality of the energies forces them to agree. Existence follows from uniqueness by
a dimension count. The functions `p(y) + ∑ i, c i * max (y - k i) 0 ^ 3`, with `p` a cubic
polynomial and `k i` the `n - 1` interior breakpoints, are cubic splines and form a space of
dimension `n + 3`. The map that sends such a function to its `n + 1` values at the breakpoints and
its two end data is injective, hence surjective.

The periodic end condition used here compares only the first two derivatives at the end points. The
interpolant is the restriction of a periodic `C²` function if in addition the first and the last
prescribed value are equal.

## Main statements

* `TauCeti.IsCubicSpline.eqOn_of_holds`: uniqueness.
* `TauCeti.exists_isCubicSpline`: existence.
* `TauCeti.existsUnique_cubicSpline`: both together.
* `TauCeti.isCubicSpline_eval_add_sum_max_zero_pow`: a cubic polynomial plus truncated cubes at the
  interior breakpoints is a cubic spline.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.1–2.4.2, (2.4.1.5), p. 100, and (2.4.2.13), p. 105.
-/

public section

open Polynomial Set

namespace TauCeti

/-! ### Uniqueness -/

section Uniqueness

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {s₁ s₂ : ℝ → ℝ}

/-- **Uniqueness of interpolating cubic splines.** Two cubic splines that agree at the breakpoints
and satisfy the same end condition agree on `[x 0, x n]`. -/
theorem IsCubicSpline.eqOn_of_holds (hx : StrictMono x) (h₁ : IsCubicSpline x s₁)
    (h₂ : IsCubicSpline x s₂) (hs : ∀ i, s₁ (x i) = s₂ (x i)) (e : EndCondition)
    (he₁ : e.Holds (x 0) (x (Fin.last n)) s₁) (he₂ : e.Holds (x 0) (x (Fin.last n)) s₂) :
    EqOn s₁ s₂ (Icc (x 0) (x (Fin.last n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact hs _
  have hab : x 0 < x (Fin.last n) := hx.zero_lt_last hn
  have key {f s : ℝ → ℝ} (hf : IsCubicSpline x f) (hs' : IsCubicSpline x s)
      (hfs : ∀ i, f (x i) = s (x i)) (hef : e.Holds (x 0) (x (Fin.last n)) f)
      (hes : e.Holds (x 0) (x (Fin.last n)) s) :=
    bendingEnergy_cubicSpline_le hx (hf.contDiffOn.isK2 hab) hs' hfs <| by
      cases e with
      | natural => exact .inl hes
      | periodic => exact .inr (.inl ⟨hes, (EndCondition.holds_periodic.1 hef).1⟩)
      | complete α β =>
        obtain ⟨rfl, rfl⟩ := EndCondition.holds_complete.1 hef
        exact .inr (.inr hes)
  obtain ⟨-, hle, hiff⟩ := key h₁ h₂ hs he₁ he₂
  exact hiff.1 (le_antisymm hle (key h₂ h₁ (fun i ↦ (hs i).symm) he₂ he₁).2.1)

end Uniqueness

/-! ### Truncated powers -/

section TruncatedPower

variable {K : ℕ} {x : Fin (K + 2) → ℝ}

/-- A truncated cube vanishes to the left of its knot. -/
private theorem mul_max_zero_pow_three_eq_zero (c : ℝ) {y k : ℝ} (h : y ≤ k) :
    c * max (y - k) 0 ^ 3 = 0 := by
  rw [max_eq_right (sub_nonpos.2 h), zero_pow three_ne_zero, mul_zero]

/-- A polynomial of degree at most `3` plus a linear combination of the truncated cubes
`max (y - k) 0 ^ 3` at the interior breakpoints `k` is a cubic spline. -/
theorem isCubicSpline_eval_add_sum_max_zero_pow (hx : Monotone x) {p : ℝ[X]}
    (hp : p.natDegree ≤ 3) (c : Fin K → ℝ) :
    IsCubicSpline x fun y ↦ p.eval y + ∑ i, c i * max (y - x i.succ.castSucc) 0 ^ 3 := by
  refine isCubicSpline_iff.2 ⟨ContDiff.contDiffOn ?_, fun j ↦
    ⟨p + ∑ i with i.castSucc < j, C (c i) * (X - C (x i.succ.castSucc)) ^ 3, ?_, fun y hy ↦ ?_⟩⟩
  · have h3 : ContDiff ℝ 2 fun y : ℝ ↦ max y 0 ^ 3 := contDiff_max_zero_pow (by norm_num)
    have hpc : ContDiff ℝ 2 fun y ↦ p.eval y := by
      simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 2
    exact hpc.add (ContDiff.sum fun i _ ↦
      contDiff_const.mul (h3.comp (contDiff_id.sub contDiff_const)))
  · refine natDegree_add_le_of_degree_le hp (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
    compute_degree
  · simp only [eval_add, eval_finsetSum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hij
    · have hle : x i.succ.castSucc ≤ y :=
        (hx (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_lt_iff_succ_le.1 hij))).trans hy.1
      rw [max_eq_left (sub_nonneg.2 hle)]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    · have hle : y ≤ x i.succ.castSucc := hy.2.trans <| hx <| by
        rw [← Fin.succ_castSucc]
        exact Fin.succ_le_succ_iff.2 (not_lt.1 hij)
      rw [mul_max_zero_pow_three_eq_zero _ hle, eval_zero]

/-- The representation of a cubic spline by a cubic polynomial and truncated cubes at the interior
breakpoints is unique: if it vanishes on `[x 0, x (K + 1)]`, all its coefficients vanish. -/
private theorem eq_zero_of_eval_add_sum_max_zero_pow_eq_zero (hx : StrictMono x) {p : ℝ[X]}
    {c : Fin K → ℝ} (h : ∀ y ∈ Icc (x 0) (x (Fin.last (K + 1))),
      p.eval y + ∑ i, c i * max (y - x i.succ.castSucc) 0 ^ 3 = 0) : p = 0 ∧ c = 0 := by
  have hp : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot ((Icc_infinite (hx Fin.zero_lt_one)).mono fun y hy ↦ ?_)
    have hy' := h y ⟨hy.1, hy.2.trans (hx.monotone (Fin.le_last _))⟩
    rwa [Finset.sum_eq_zero fun i _ ↦ ?_, add_zero] at hy'
    have hle : y ≤ x i.succ.castSucc := hy.2.trans <| hx.monotone <| by
      simp [Fin.le_def]
    exact mul_max_zero_pow_three_eq_zero _ hle
  refine ⟨hp, funext fun i ↦ ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    -- At the breakpoint after the `i`-th knot only the first `i + 1` truncated powers contribute.
    have hi := h (x i.succ.succ) ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩
    rw [hp, eval_zero, zero_add, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ ?_]
      at hi
    · have hlt : x i.succ.castSucc < x i.succ.succ := hx Fin.castSucc_lt_succ
      have hne : max (x i.succ.succ - x i.succ.castSucc) 0 ^ 3 ≠ 0 :=
        pow_ne_zero _ (lt_max_of_lt_left (sub_pos.2 hlt)).ne'
      exact (mul_eq_zero.1 hi).resolve_right hne
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [ih j hj, Pi.zero_apply, zero_mul]
      · have hle : x i.succ.succ ≤ x j.succ.castSucc := hx.monotone <| by
          simpa [Fin.le_def] using hj
        exact mul_max_zero_pow_three_eq_zero _ hle

end TruncatedPower

/-! ### Existence -/

/-- The functions of class `C²` on `[a, b]`. -/
private def contDiffOnTwo (a b : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {s | ContDiffOn ℝ 2 s (Icc a b)}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := contDiffOn_const
  smul_mem' c _ h := h.const_smul c

/-- The `k`-th derivative within `[a, b]` at `t`, as a linear functional on the functions of class
`C²` on `[a, b]`, for `k ≤ 2`. -/
private noncomputable def iteratedDerivWithinₗ {a b : ℝ} (hab : a < b) {k : ℕ} (hk : k ≤ 2) {t : ℝ}
    (ht : t ∈ Icc a b) : contDiffOnTwo a b →ₗ[ℝ] ℝ where
  toFun s := iteratedDerivWithin k s (Icc a b) t
  map_add' s₁ s₂ := iteratedDerivWithin_add ht (uniqueDiffOn_Icc hab)
    ((s₁.property t ht).of_le (by exact_mod_cast hk))
    ((s₂.property t ht).of_le (by exact_mod_cast hk))
  map_smul' c s := iteratedDerivWithin_const_smul_field c _

/-- The value of `iteratedDerivWithinₗ`. -/
private theorem iteratedDerivWithinₗ_apply {a b : ℝ} (hab : a < b) {k : ℕ} (hk : k ≤ 2) {t : ℝ}
    (ht : t ∈ Icc a b) (s : contDiffOnTwo a b) :
    iteratedDerivWithinₗ hab hk ht s = iteratedDerivWithin k s (Icc a b) t :=
  rfl

/-- The dimension count. Let `ℓ` be a pair of linear functionals such that a cubic spline vanishing
at the breakpoints and under `ℓ` is `0`. Then the values at the `n + 1` breakpoints and the two
values of `ℓ` can be prescribed, because the cubic splines form a space of dimension `n + 3`. -/
private theorem exists_isCubicSpline_of_linearMap {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hn : 0 < n) (ℓ : contDiffOnTwo (x 0) (x (Fin.last n)) →ₗ[ℝ] ℝ × ℝ)
    (hℓ : ∀ s : contDiffOnTwo (x 0) (x (Fin.last n)), IsCubicSpline x s →
      (∀ i, (s : ℝ → ℝ) (x i) = 0) → ℓ s = 0 → EqOn (s : ℝ → ℝ) 0 (Icc (x 0) (x (Fin.last n))))
    (y : Fin (n + 1) → ℝ) (d : ℝ × ℝ) :
    ∃ s : contDiffOnTwo (x 0) (x (Fin.last n)),
      IsCubicSpline x s ∧ (∀ i, (s : ℝ → ℝ) (x i) = y i) ∧ ℓ s = d := by
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by lia⟩
  have hmem (v : degreeLT ℝ 4 × (Fin K → ℝ)) : IsCubicSpline x fun y ↦
      (v.1 : ℝ[X]).eval y + ∑ i, v.2 i * max (y - x i.succ.castSucc) 0 ^ 3 :=
    isCubicSpline_eval_add_sum_max_zero_pow hx.monotone
      (mem_degreeLT_succ_iff_natDegree_le.1 v.1.property) v.2
  let Φ : degreeLT ℝ 4 × (Fin K → ℝ) →ₗ[ℝ] contDiffOnTwo (x 0) (x (Fin.last (K + 1))) :=
    { toFun v := ⟨_, (hmem v).contDiffOn⟩
      map_add' v w := Subtype.ext <| funext fun y ↦ by
        simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
      map_smul' c v := Subtype.ext <| funext fun y ↦ by
        simp [mul_add, Finset.mul_sum, mul_assoc] }
  let T : degreeLT ℝ 4 × (Fin K → ℝ) →ₗ[ℝ] (Fin (K + 2) → ℝ) × ℝ × ℝ :=
    ((LinearMap.funLeft ℝ ℝ x ∘ₗ Submodule.subtype _).prod ℓ) ∘ₗ Φ
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' := Prod.ext_iff.1 hv
    have h0 := eq_zero_of_eval_add_sum_max_zero_pow_eq_zero hx
      (hℓ (Φ v) (hmem v) (fun i ↦ congrFun hv'.1 i) hv'.2)
    exact Prod.ext (Subtype.ext h0.1) h0.2
  have hdim : Module.finrank ℝ (degreeLT ℝ 4 × (Fin K → ℝ)) =
      Module.finrank ℝ ((Fin (K + 2) → ℝ) × ℝ × ℝ) := by
    simp only [Module.finrank_prod, finrank_degreeLT, Module.finrank_fin_fun, Module.finrank_self]
    lia
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj (y, d)
  have hv' := Prod.ext_iff.1 hv
  exact ⟨Φ v, hmem v, fun i ↦ congrFun hv'.1 i, hv'.2⟩

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

/-- **Existence of interpolating cubic splines.** On `n + 1` increasing breakpoints, `n ≥ 1`, there
is a cubic spline with prescribed values at the breakpoints and a given natural, periodic or
complete end condition. The periodic condition concerns only the first two derivatives, so it does
not ask that the first and the last value are equal. -/
theorem exists_isCubicSpline (hx : StrictMono x) (hn : 0 < n) (y : Fin (n + 1) → ℝ)
    (e : EndCondition) :
    ∃ s, IsCubicSpline x s ∧ (∀ i, s (x i) = y i) ∧ e.Holds (x 0) (x (Fin.last n)) s := by
  have hab : x 0 < x (Fin.last n) := hx.zero_lt_last hn
  have ha : x 0 ∈ Icc (x 0) (x (Fin.last n)) := left_mem_Icc.2 hab.le
  have hb : x (Fin.last n) ∈ Icc (x 0) (x (Fin.last n)) := right_mem_Icc.2 hab.le
  have h0 : IsCubicSpline x 0 := isCubicSpline_iff.2 ⟨contDiffOn_const, fun _ ↦ ⟨0, by simp⟩⟩
  -- A spline that vanishes at the breakpoints and has the end data of `0` is `0`.
  have hker (e' : EndCondition) (he' : e'.Holds (x 0) (x (Fin.last n)) 0) {s : ℝ → ℝ}
      (hs : IsCubicSpline x s) (hsx : ∀ i, s (x i) = 0)
      (hes : e'.Holds (x 0) (x (Fin.last n)) s) : EqOn s 0 (Icc (x 0) (x (Fin.last n))) :=
    hs.eqOn_of_holds hx h0 hsx e' hes he'
  let D₁ {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) := iteratedDerivWithinₗ hab one_le_two ht
  let D₂ {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) := iteratedDerivWithinₗ hab le_rfl ht
  cases e with
  | natural =>
    obtain ⟨s, hs, hsy, hsd⟩ := exists_isCubicSpline_of_linearMap hx hn ((D₂ ha).prod (D₂ hb))
      (fun s hs hsx hsd ↦ hker .natural (by simp) hs hsx
        (EndCondition.holds_natural.2 (Prod.ext_iff.1 hsd))) y 0
    exact ⟨s, hs, hsy, EndCondition.holds_natural.2 (Prod.ext_iff.1 hsd)⟩
  | periodic =>
    have hiff (s : contDiffOnTwo (x 0) (x (Fin.last n))) :
        ((D₁ ha - D₁ hb).prod (D₂ ha - D₂ hb)) s = 0 ↔
          EndCondition.periodic.Holds (x 0) (x (Fin.last n)) s := by
      simp [D₁, D₂, Prod.ext_iff, sub_eq_zero, iteratedDerivWithinₗ_apply, iteratedDerivWithin_one]
    obtain ⟨s, hs, hsy, hsd⟩ := exists_isCubicSpline_of_linearMap hx hn _
      (fun s hs hsx hsd ↦ hker .periodic (by simp) hs hsx ((hiff s).1 hsd)) y 0
    exact ⟨s, hs, hsy, (hiff s).1 hsd⟩
  | complete α β =>
    have hiff (s : contDiffOnTwo (x 0) (x (Fin.last n))) (d : ℝ × ℝ) :
        ((D₁ ha).prod (D₁ hb)) s = d ↔
          (EndCondition.complete d.1 d.2).Holds (x 0) (x (Fin.last n)) s := by
      simp [D₁, Prod.ext_iff, iteratedDerivWithinₗ_apply, iteratedDerivWithin_one]
    obtain ⟨s, hs, hsy, hsd⟩ := exists_isCubicSpline_of_linearMap hx hn _
      (fun s hs hsx hsd ↦ hker (.complete 0 0) (by simp) hs hsx ((hiff s 0).1 hsd)) y (α, β)
    exact ⟨s, hs, hsy, (hiff s _).1 hsd⟩

/-- **Existence and uniqueness of interpolating cubic splines** (Stoer–Bulirsch, (2.4.2.13) and
(2.4.1.5)). On `n + 1` increasing breakpoints, `n ≥ 1`, for prescribed values at the breakpoints
and each of the natural, periodic and complete end conditions, there is an interpolating cubic
spline, and any two agree on `[x 0, x n]`. -/
theorem existsUnique_cubicSpline (hx : StrictMono x) (hn : 0 < n) (y : Fin (n + 1) → ℝ)
    (e : EndCondition) :
    (∃ s, IsCubicSpline x s ∧ (∀ i, s (x i) = y i) ∧ e.Holds (x 0) (x (Fin.last n)) s) ∧
      ∀ s₁ s₂, IsCubicSpline x s₁ → IsCubicSpline x s₂ → (∀ i, s₁ (x i) = y i) →
        (∀ i, s₂ (x i) = y i) → e.Holds (x 0) (x (Fin.last n)) s₁ →
        e.Holds (x 0) (x (Fin.last n)) s₂ → EqOn s₁ s₂ (Icc (x 0) (x (Fin.last n))) :=
  ⟨exists_isCubicSpline hx hn y e, fun _ _ h₁ h₂ hy₁ hy₂ he₁ he₂ ↦
    h₁.eqOn_of_holds hx h₂ (fun i ↦ (hy₁ i).trans (hy₂ i).symm) e he₁ he₂⟩

end TauCeti
