/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral

/-!
# Joint holomorphy of the generalized hypergeometric series

With fixed numbers of upper and lower parameters, the regularized series is holomorphic
jointly in the ordered parameters and the argument throughout its open convergence domain.
This includes lower parameters at poles of the Gamma function, since reciprocal Gamma is
entire. On a compact neighbourhood, Mathlib's coefficient recurrence
`Complex.regularizedHGFunCoeff_add_one` gives a majorant of the same series type with positive
real parameters and the argument replaced by a bound on its norm.

The same holomorphy statement applies to the principal branch on the domain where its
defining series converges locally uniformly.
-/

public section

open Filter Metric Set Topology

namespace Complex

private theorem differentiable_regularizedHGFun_term {p q : ℕ} (n : ℕ) :
    Differentiable ℂ (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedHGFunCoeff (Finset.univ.val.map x.1) (Finset.univ.val.map x.2.1) n *
        x.2.2 ^ n) := by
  have hcoord (i : Fin p) : Differentiable ℂ
      (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ => x.1 i) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
      (ContinuousLinearMap.fst ℂ (Fin p → ℂ) ((Fin q → ℂ) × ℂ))).differentiable
  have htop (i : Fin p) : Differentiable ℂ
      (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ => (ascPochhammer ℂ n).eval (x.1 i)) :=
    (ascPochhammer ℂ n).differentiable.comp (hcoord i)
  have hbottom (i : Fin q) : Differentiable ℂ
      (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ => (Gamma (x.2.1 i + n))⁻¹) := by
    have hi : Differentiable ℂ (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ => x.2.1 i) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q => ℂ) i).comp
        ((ContinuousLinearMap.fst ℂ (Fin q → ℂ) ℂ).comp
          (ContinuousLinearMap.snd ℂ (Fin p → ℂ) ((Fin q → ℂ) × ℂ)))).differentiable
    exact differentiable_one_div_Gamma.comp (hi.add (differentiable_const (n : ℂ)))
  simp only [regularizedHGFunCoeff, div_eq_mul_inv, mul_inv, Multiset.map_map, Function.comp_apply,
    Finset.prod_map_val, ← Finset.prod_inv_distrib]
  refine Differentiable.mul (Differentiable.mul ?_ ?_) (by fun_prop)
  · exact fun x => (HasFDerivAt.finsetProd fun i _ => (htop i x).hasFDerivAt).differentiableAt
  · refine (differentiable_const _).mul fun x => ?_
    exact (HasFDerivAt.finsetProd fun i _ => (hbottom i x).hasFDerivAt).differentiableAt

/-- One step of the ratio bound on the tail starting at index M + 1. -/
private theorem norm_regularizedHGFun_ratio_le {M k : ℕ} {a b : Multiset ℂ}
    (ha : ∀ x ∈ a, ‖x‖ ≤ M) (hb : ∀ x ∈ b, ‖x‖ ≤ M) :
    ‖(a.map (· + ((M + 1 + k : ℕ) : ℂ))).prod /
        ((b.map (· + ((M + 1 + k : ℕ) : ℂ))).prod * (((M + 1 + k : ℕ) : ℂ) + 1))‖ ≤
      (((M + 1 + k + M : ℕ) : ℝ) ^ a.card) / (((k : ℝ) + 1) ^ b.card * (k + 1)) := by
  have htop : (a.map fun x => ‖x + ((M + 1 + k : ℕ) : ℂ)‖).prod ≤
      ((M + 1 + k + M : ℕ) : ℝ) ^ a.card := by
    simpa only [Multiset.map_const', Multiset.prod_replicate] using
      (Multiset.prod_map_le_prod_map₀ (s := a)
        (fun x => ‖x + ((M + 1 + k : ℕ) : ℂ)‖) (fun _ => ((M + 1 + k + M : ℕ) : ℝ))
        (fun _ _ => norm_nonneg _) fun x hx => by
        have h := norm_add_le x ((M + 1 + k : ℕ) : ℂ)
        rw [norm_natCast] at h
        rw [Nat.cast_add (R := ℝ) (M + 1 + k) M]
        linarith [ha x hx])
  have hbottom : ((k : ℝ) + 1) ^ b.card ≤
      (b.map fun x => ‖x + ((M + 1 + k : ℕ) : ℂ)‖).prod := by
    simpa only [Multiset.map_const', Multiset.prod_replicate] using
      (Multiset.prod_map_le_prod_map₀ (s := b) (fun _ => (k : ℝ) + 1)
        (fun x => ‖x + ((M + 1 + k : ℕ) : ℂ)‖) (fun _ _ => by positivity) fun x hx => by
        have h := norm_sub_le (x + ((M + 1 + k : ℕ) : ℂ)) x
        rw [add_sub_cancel_left, norm_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
        linarith [hb x hx])
  have hindex : (k : ℝ) + 1 ≤ ‖(((M + 1 + k : ℕ) : ℂ) + 1)‖ := by
    rw [← Nat.cast_succ (R := ℂ) (M + 1 + k), norm_natCast]
    exact_mod_cast (show k + 1 ≤ M + 1 + k + 1 by omega)
  simp only [norm_div, norm_mul, Multiset.norm_prod, Multiset.map_map, Function.comp_apply]
  exact div_le_div₀ (by positivity) htop (by positivity)
    (mul_le_mul hbottom hindex (by positivity)
      (Multiset.prod_map_nonneg fun _ _ => norm_nonneg _))

/-- The positive-parameter series majorizes the shifted tail on a bounded parameter set. -/
private theorem norm_regularizedHGFun_term_tail_le {M : ℕ} {a b : Multiset ℂ} {z r : ℂ}
    {C : ℝ} (ha : ∀ x ∈ a, ‖x‖ ≤ M) (hb : ∀ x ∈ b, ‖x‖ ≤ M) (hz : ‖z‖ ≤ ‖r‖)
    (hC : ‖regularizedHGFunCoeff a b (M + 1) * z ^ (M + 1)‖ ≤ C) (k : ℕ) :
    ‖regularizedHGFunCoeff a b (M + 1 + k) * z ^ (M + 1 + k)‖ ≤ C *
      ‖regularizedHGFunCoeff (Multiset.replicate a.card ((M + 1 + M : ℕ) : ℂ))
        (Multiset.replicate b.card 1) k * r ^ k‖ := by
  induction k with
  | zero =>
    simpa [regularizedHGFunCoeff, Multiset.map_replicate, Multiset.prod_replicate] using hC
  | succ k ih =>
    have hne : ∀ x ∈ b, x ≠ -((M + 1 + k : ℕ) : ℂ) := by
      intro x hx h
      have hbound := hb x hx
      rw [h, norm_neg, norm_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hbound
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hone : ∀ x ∈ (Multiset.replicate b.card (1 : ℂ)), x ≠ -(k : ℂ) := by
      intro x hx
      obtain rfl := Multiset.eq_of_mem_replicate hx
      exact ne_neg_natCast_of_re_pos (by simp) k
    let numerator := Multiset.replicate a.card ((M + 1 + M : ℕ) : ℂ)
    let denominator := Multiset.replicate b.card (1 : ℂ)
    have hratio :
        ‖(a.map (· + ((M + 1 + k : ℕ) : ℂ))).prod /
            ((b.map (· + ((M + 1 + k : ℕ) : ℂ))).prod * (((M + 1 + k : ℕ) : ℂ) + 1))‖ ≤
          ‖(numerator.map (· + (k : ℂ))).prod /
            ((denominator.map (· + (k : ℂ))).prod * ((k : ℂ) + 1))‖ := by
      have hnum : ‖(((M + 1 + M : ℕ) : ℂ) + k)‖ = ((M + 1 + k + M : ℕ) : ℝ) := by
        rw [← Nat.cast_add, norm_natCast, add_right_comm (M + 1) M k]
      have hden : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [← Nat.cast_succ (R := ℂ) k, norm_natCast, Nat.cast_succ]
      simpa only [numerator, denominator, Multiset.map_replicate, Multiset.prod_replicate,
        norm_div, norm_mul, norm_pow, hnum, add_comm (1 : ℂ) (k : ℂ), hden] using
        norm_regularizedHGFun_ratio_le (k := k) ha hb
    have hstep := mul_le_mul hratio hz (norm_nonneg _) (norm_nonneg _)
    rw [← Nat.add_assoc, regularizedHGFunCoeff_add_one hne, regularizedHGFunCoeff_add_one hone,
      pow_succ, pow_succ]
    simp only [norm_mul] at ih ⊢
    have hC₀ := (norm_nonneg _).trans hC
    convert mul_le_mul ih hstep (by positivity) (by positivity) using 1 <;> ring

/-- On a compact parameter set inside the open convergence domain, the norms of the terms
are eventually bounded by a single summable sequence. -/
private theorem exists_summable_eventually_bound_regularizedHGFun_term {p q : ℕ}
    {K : Set ((Fin p → ℂ) × (Fin q → ℂ) × ℂ)} (hK : IsCompact K)
    (h : p ≤ q + 1) {r : ℂ} (hr : p = q + 1 → ‖r‖ < 1)
    (hz : ∀ y ∈ K, ‖y.2.2‖ ≤ ‖r‖) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in cofinite, ∀ y ∈ K,
      ‖regularizedHGFunCoeff (Finset.univ.val.map y.1) (Finset.univ.val.map y.2.1) n *
        y.2.2 ^ n‖ ≤ u n := by
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_gt D
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (differentiable_regularizedHGFun_term (M + 1)).continuous.continuousOn
  let A : Multiset ℂ := Multiset.replicate p ((M + 1 + M : ℕ) : ℂ)
  let B : Multiset ℂ := Multiset.replicate q 1
  have hsum : Summable fun k => ‖regularizedHGFunCoeff A B k * r ^ k‖ := by
    rcases h.lt_or_eq with hlt | heq
    · have hcard : A.card ≤ B.card := by simpa [A, B] using Nat.lt_succ_iff.mp hlt
      exact summable_norm_regularizedHGFun hcard r
    · exact summable_norm_regularizedHGFun_of_card_eq_add_one (by simpa [A, B]) (hr heq)
  let u (n : ℕ) := C * ‖regularizedHGFunCoeff A B (n - (M + 1)) * r ^ (n - (M + 1))‖
  refine ⟨u, (summable_nat_add_iff (M + 1)).mp ?_, ?_⟩
  · simpa [u] using hsum.mul_left C
  · rw [Nat.cofinite_eq_atTop]
    refine eventually_atTop.2 ⟨M + 1, fun n hn y hy => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hyM := (hD y hy).trans hM.le
    simpa [u, A, B] using norm_regularizedHGFun_term_tail_le (M := M)
      (a := Finset.univ.val.map y.1) (b := Finset.univ.val.map y.2.1) (z := y.2.2)
      (fun _ hi => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hi
        exact ((norm_le_pi_norm _ i).trans (norm_fst_le y)).trans hyM)
      (fun _ hi => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hi
        exact ((norm_le_pi_norm _ i).trans ((norm_fst_le y.2).trans (norm_snd_le y))).trans hyM)
      (hz y hy) (hC y hy) k

/-- The hypergeometric series is jointly holomorphic in its upper parameters, lower parameters
and argument. It is holomorphic for every argument when `p ≤ q` and on the open unit disk when
`p = q + 1`. -/
theorem analyticAt_uncurry_regularizedHGFun {p q : ℕ}
    {x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ} (h : p ≤ q + 1)
    (hx : p = q + 1 → ‖x.2.2‖ < 1) :
    AnalyticAt ℂ (fun y : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedHGFun (Finset.univ.val.map y.1) (Finset.univ.val.map y.2.1) y.2.2) x := by
  obtain ⟨r, hr, hr₁⟩ : ∃ r : ℝ, ‖x.2.2‖ < r ∧ (p = q + 1 → r < 1) := by
    by_cases heq : p = q + 1
    · obtain ⟨r, hr, hr₁⟩ := exists_between (hx heq)
      exact ⟨r, hr, fun _ => hr₁⟩
    · exact ⟨‖x.2.2‖ + 1, by linarith, fun h' => (heq h').elim⟩
  have hrnorm : ‖(r : ℂ)‖ = r := by
    rw [norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans hr.le)]
  have hδ : 0 < r - ‖x.2.2‖ := sub_pos.mpr hr
  obtain ⟨u, hu, hbound⟩ := exists_summable_eventually_bound_regularizedHGFun_term
    (isCompact_closedBall x (r - ‖x.2.2‖)) h (r := (r : ℂ))
    (fun heq => by simpa only [hrnorm] using hr₁ heq) fun y hy => by
      rw [hrnorm]
      refine (norm_le_norm_add_norm_sub' y.2.2 x.2.2).trans ?_
      have hdiff := (norm_snd_le (y - x).2).trans (norm_snd_le (y - x))
      have hle : ‖y.2.2 - x.2.2‖ ≤ r - ‖x.2.2‖ :=
        hdiff.trans (mem_closedBall_iff_norm.mp hy)
      linarith
  have hd := (tendstoUniformlyOn_tsum_of_cofinite_eventually hu
    (hbound.mono fun _ hn _ hy => hn _ (ball_subset_closedBall hy))).differentiableOn
    (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n _ =>
      (differentiable_regularizedHGFun_term n).differentiableOn) isOpen_ball
  exact (hd.analyticAt_of_finiteDimensional (ball_mem_nhds x hδ)).congr
    (Eventually.of_forall fun y => (regularizedHGFun_eq_tsum _ _ _).symm)

/-- The principal branch is jointly holomorphic at every point where its defining series
converges locally uniformly. -/
theorem analyticAt_uncurry_regularizedGeneralizedHypergeometric_of_card_le_or_norm_lt_one
    {p q : ℕ} {x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ} (h : p ≤ q + 1)
    (hx : p = q + 1 → ‖x.2.2‖ < 1) :
    AnalyticAt ℂ (fun y : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedGeneralizedHypergeometric
        (Finset.univ.val.map y.1) (Finset.univ.val.map y.2.1) y.2.2) x := by
  refine (analyticAt_uncurry_regularizedHGFun h hx).congr ?_
  by_cases heq : p = q + 1
  · have hy : ∀ᶠ y in 𝓝 x, ‖y.2.2‖ < 1 :=
      (continuous_snd.snd.norm.continuousAt.eventually_lt continuousAt_const (hx heq))
    filter_upwards [hy] with y hy
    have hcont := isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (a := Finset.univ.val.map y.1) (b := Finset.univ.val.map y.2.1) (by simpa using h)
    exact (hcont.eqOn_ball (mem_ball_zero_iff.mpr hy)).symm
  · exact Eventually.of_forall fun _ =>
      (regularizedGeneralizedHypergeometric_of_card_ne (by simpa using heq) _).symm

/-- The unregularized function is jointly holomorphic in its series domain when all lower
parameters avoid the nonpositive integers. -/
theorem analyticAt_uncurry_generalizedHypergeometric_of_card_le_or_norm_lt_one
    {p q : ℕ} {x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ} (h : p ≤ q + 1)
    (hx : p = q + 1 → ‖x.2.2‖ < 1) (hb : ∀ i (n : ℕ), x.2.1 i ≠ -(n : ℂ)) :
    AnalyticAt ℂ (fun y : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      generalizedHypergeometric (Finset.univ.val.map y.1) (Finset.univ.val.map y.2.1) y.2.2) x := by
  simp only [generalizedHypergeometric_def, Multiset.map_map, Function.comp_apply,
    Finset.prod_map_val]
  refine AnalyticAt.mul (Finset.univ.analyticAt_fun_prod fun i _ => ?_)
    (analyticAt_uncurry_regularizedGeneralizedHypergeometric_of_card_le_or_norm_lt_one h hx)
  have hi : AnalyticAt ℂ (fun y : (Fin p → ℂ) × (Fin q → ℂ) × ℂ => y.2.1 i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q => ℂ) i).comp
      ((ContinuousLinearMap.fst ℂ (Fin q → ℂ) ℂ).comp
        (ContinuousLinearMap.snd ℂ (Fin p → ℂ) ((Fin q → ℂ) × ℂ)))).analyticAt x
  exact (analyticAt_Gamma (hb i)).comp_of_eq hi rfl

end Complex
