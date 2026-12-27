/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Fluctuations of component sizes are controlled by the small components

Let `Z` be the number of vertices of `G(V, p)` on `n` vertices whose component has at least `k`
vertices. When `G(V, p)` has a giant component, the expected size of the component of a vertex is
of order `n`, and a bound on the variance of `Z` by the *large* components is too weak to show that
`Z` is concentrated. This file bounds it by the *small* components instead:

  `Var(Z) ≤ (1 + p n k) ∑ v, E[|C(v)|; |C(v)| < k] ≤ (1 + p n k) n k`,

where `C(v)` is the component of `v`. If `n p` is bounded and `k` is of order `log n`, the right
side is of order `n (log n) ^ 2`, so the probability that `Z` differs from its mean by at least
`n ^ a` tends to `0` polynomially fast, for every `a > 1 / 2`.

More generally, let `f` be a nonnegative function of the component size. Then

  `Var(∑ v, f |C(v)|) ≤ E[∑ v, |C(v)| f(|C(v)|) ^ 2] + p E[(∑ v, |C(v)| f |C(v)|) ^ 2]`.

The sum on the left is a sum over the vertex sets `A` of the components, with weight `|A| f |A|`,
so its variance is a double sum over sets `A` and `B` of vertices. The diagonal gives the first
term. Two different sets that meet are never both components, so they contribute nothing positive.
For disjoint `A` and `B` the joint probability and the product differ by the factor
`(1 - p) ^ (|A| |B|) ≥ 1 - p |A| |B|`, which gives the second term.

## Main results

* `SimpleGraph.variance_sum_componentSize_le`: the variance bound for a nonnegative function of the
  component size, summed over the vertices.
* `SimpleGraph.variance_card_le_componentSize_le_mul_sum_integral`: the bound on the variance of the
  number of vertices in components with at least `k` vertices by the components with fewer than `k`.
* `SimpleGraph.variance_card_le_componentSize_le_mul`: the explicit form of that bound.
* `SimpleGraph.binomialRandom_real_le_abs_card_le_componentSize_sub_integral_le`: the resulting
  concentration at finite `n`.
* `SimpleGraph.isBigO_binomialRandom_real_rpow_le_abs_card_le_componentSize_sub_integral`:
  concentration on the scale `n ^ a`, `a > 1 / 2`, for `n p` bounded and `k` of order `log n`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Proposition 4.10 and Corollary 4.11. The proof there compares the components of two
  vertices through random graphs on fewer vertices; here the joint law of two components is
  computed.
-/

public section

open Finset MeasureTheory Measure ProbabilityTheory unitInterval Filter Asymptotics

namespace SimpleGraph

variable {V : Type*} [Fintype V] (p : I)

/-- A sum over the vertices of a function of the component size is a sum over the vertex sets of
the components. -/
private theorem sum_componentSize_eq_sum_mul_indicator (g : ℕ → ℝ) (G : SimpleGraph V) :
    ∑ v, g (G.componentSize v) = ∑ A : Finset V, #A * g #A *
      {G : SimpleGraph V | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)}.indicator
        (1 : SimpleGraph V → ℝ) G := by
  classical
  rw [← sum_fiberwise univ (fun v ↦ (G.connectedComponentMk v).supp.toFinset)]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases hA : ∃ C : G.ConnectedComponent, C.supp = (A : Set V)
  · obtain ⟨C, hC⟩ := hA
    have hmem (v : V) : (G.connectedComponentMk v).supp.toFinset = A ↔ v ∈ A := by
      rw [← Finset.coe_inj, Set.coe_toFinset, ← hC, ConnectedComponent.supp_inj, ← mem_coe, ← hC,
        ConnectedComponent.mem_supp_iff]
    have hsize {v : V} (hv : v ∈ A) : G.componentSize v = #A := by
      rw [componentSize_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', (hmem v).2 hv]
    simp only [hmem, filter_univ_mem]
    rw [sum_congr rfl fun v hv ↦ by rw [hsize hv], Set.indicator_of_mem (by exact ⟨C, hC⟩)]
    simp
  · rw [Set.indicator_of_notMem (by exact hA), mul_zero]
    refine sum_eq_zero fun v hv ↦ (hA ⟨G.connectedComponentMk v, ?_⟩).elim
    simp [← (mem_filter_univ _).1 hv]

omit [Fintype V] in
/-- The covariance of the events that `A` and that `B` is the vertex set of a component is at most
`p |A| |B|` times the probability that both are, plus the probability of the event if `A = B`. -/
private theorem binomialRandom_real_exists_supp_eq_inter_sub_mul_le [Finite V]
    [DecidableEq V] (A B : Finset V) :
    G(V, p).real ({G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} ∩
        {G | ∃ C : G.ConnectedComponent, C.supp = (B : Set V)}) -
      G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} *
        G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (B : Set V)} ≤
      (if A = B then G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} else 0) +
        p * (#A * #B * G(V, p).real ({G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} ∩
          {G | ∃ C : G.ConnectedComponent, C.supp = (B : Set V)})) := by
  have hp := nonneg p
  by_cases hAB : Disjoint A B
  · have hbern : 1 - #A * #B * (p : ℝ) ≤ (1 - p : ℝ) ^ (#A * #B) := by
      have := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith [le_one p]) (#A * #B)
      push_cast [← sub_eq_add_neg] at this
      linarith
    rw [← binomialRandom_real_setOf_exists_supp_eq_and_mul p hAB, ← Set.ofPred_and]
    have hif : 0 ≤ if A = B then
        G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} else 0 := by positivity
    have := mul_le_mul_of_nonneg_left hbern (measureReal_nonneg (μ := G(V, p))
      (s := {G | (∃ C : G.ConnectedComponent, C.supp = (A : Set V)) ∧
        ∃ C : G.ConnectedComponent, C.supp = (B : Set V)}))
    linarith
  rcases eq_or_ne A B with rfl | hne
  · rw [Set.inter_self, ite_eq_left rfl]
    have : 0 ≤ (p : ℝ) * (#A * #A *
      G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)}) := by positivity
    nlinarith [measureReal_nonneg (μ := G(V, p))
      (s := {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)})]
  · -- Two different components are disjoint.
    have h : {G : SimpleGraph V | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} ∩
        {G | ∃ C : G.ConnectedComponent, C.supp = (B : Set V)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro G ⟨⟨C, hC⟩, C', hC'⟩
      refine hAB (Finset.disjoint_coe.1 (hC ▸ hC' ▸
        G.pairwise_disjoint_supp_connectedComponent fun h ↦ hne ?_))
      rw [← Finset.coe_inj, ← hC, ← hC', h]
    rw [h, ite_eq_right hne]
    simp only [measureReal_empty, zero_sub, mul_zero, add_zero, Left.neg_nonpos_iff]
    positivity

/-- **The variance of a statistic of the component sizes.** For a nonnegative function `f`, the sum
over the vertices `v` of `G(V, p)` of `f |C(v)|`, where `|C(v)|` is the size of the component of
`v`, has variance at most `E[∑ v, |C(v)| f(|C(v)|) ^ 2] + p E[(∑ v, |C(v)| f |C(v)|) ^ 2]`. -/
theorem variance_sum_componentSize_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    Var[fun G ↦ ∑ v, f (G.componentSize v); G(V, p)] ≤
      ∫ G, ∑ v, G.componentSize v * f (G.componentSize v) ^ 2 ∂G(V, p) +
        p * ∫ G, (∑ v, G.componentSize v * f (G.componentSize v)) ^ 2 ∂G(V, p) := by
  classical
  let D (A : Finset V) : Set (SimpleGraph V) :=
    {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)}
  have hfirst : ∫ G, ∑ v, G.componentSize v * f (G.componentSize v) ^ 2 ∂G(V, p) =
      ∑ A : Finset V, (#A * f #A) ^ 2 * G(V, p).real (D A) := by
    simp_rw [sum_componentSize_eq_sum_mul_indicator (fun m ↦ m * f m ^ 2)]
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one .of_discrete]
    ring
  have hsecond : ∫ G, (∑ v, G.componentSize v * f (G.componentSize v)) ^ 2 ∂G(V, p) =
      ∑ A : Finset V, ∑ B : Finset V,
        #A * f #A * (#B * f #B) * (#A * #B * G(V, p).real (D A ∩ D B)) := by
    simp_rw [sum_componentSize_eq_sum_mul_indicator (fun m ↦ m * f m), sq, sum_mul_sum]
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [← integral_indicator_one .of_discrete, Set.inter_indicator_one, ← integral_const_mul,
      ← integral_const_mul]
    congr 1 with G
    simp only [D, Pi.mul_apply]
    ring
  simp_rw [sum_componentSize_eq_sum_mul_indicator f]
  rw [variance_fun_sum fun _ ↦ .of_discrete, hfirst, hsecond, mul_sum, ← sum_add_distrib]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    TauCeti.covariance_indicator_one MeasurableSet.of_discrete.nullMeasurableSet
      MeasurableSet.of_discrete.nullMeasurableSet]
  refine sum_le_sum fun A _ ↦ ?_
  calc _ ≤ ∑ B : Finset V, #A * f #A * (#B * f #B) *
        ((if A = B then G(V, p).real (D A) else 0) +
          p * (#A * #B * G(V, p).real (D A ∩ D B))) := by
        refine sum_le_sum fun B _ ↦ ?_
        rw [← mul_assoc]
        have hA := hf #A
        have hB := hf #B
        gcongr
        exact binomialRandom_real_exists_supp_eq_inter_sub_mul_le p A B
    _ = _ := by
        simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, sq,
          mul_sum]
        congr 1
        exact sum_congr rfl fun B _ ↦ by ring

/-- **The variance of the number of vertices in large components, by the small components.** On `n`
vertices, the number of vertices of `G(V, p)` in components with at least `k` vertices has variance
at most `(1 + p n k) ∑ v, E[|C(v)|; |C(v)| < k]`, where `|C(v)|` is the size of the component
of `v`. -/
theorem variance_card_le_componentSize_le_mul_sum_integral (k : ℕ) :
    Var[fun G ↦ (#{w | k ≤ G.componentSize w} : ℝ); G(V, p)] ≤
      (1 + p * (Fintype.card V * k)) *
        ∑ v, ∫ G, (if G.componentSize v < k then (G.componentSize v : ℝ) else 0) ∂G(V, p) := by
  classical
  have hp := nonneg p
  let f (m : ℕ) : ℝ := if m < k then 1 else 0
  let S (G : SimpleGraph V) : ℝ := ∑ v, if G.componentSize v < k then (G.componentSize v : ℝ) else 0
  have hcompl : (fun G : SimpleGraph V ↦ (#{w | k ≤ G.componentSize w} : ℝ)) =
      fun G ↦ (Fintype.card V : ℝ) - ∑ v, f (G.componentSize v) := by
    funext G
    have := card_filter_add_card_filter_not (s := univ) (fun w ↦ G.componentSize w < k)
    simp only [not_lt, card_univ] at this
    simp only [f, sum_boole, ← this]
    push_cast
    ring
  have hS (G : SimpleGraph V) : S G ≤ Fintype.card V * k := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v _ ↦ ?_
    split_ifs with h
    · exact_mod_cast h.le
    · positivity
  have hS₀ (G : SimpleGraph V) : 0 ≤ S G := by positivity
  have h₁ (G : SimpleGraph V) :
      ∑ v, (G.componentSize v : ℝ) * f (G.componentSize v) ^ 2 = S G := by simp [S, f]
  have h₂ (G : SimpleGraph V) :
      ∑ v, (G.componentSize v : ℝ) * f (G.componentSize v) = S G := by simp [S, f]
  rw [hcompl, variance_const_sub .of_discrete, ← integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine (variance_sum_componentSize_le p (f := f) fun m ↦ by positivity).trans ?_
  simp_rw [h₁, h₂]
  have h₃ : ∫ G, S G ^ 2 ∂G(V, p) ≤ Fintype.card V * k * ∫ G, S G ∂G(V, p) := by
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun G ↦ ?_
    simpa only [sq] using mul_le_mul_of_nonneg_right (hS G) (hS₀ G)
  grw [h₃]
  exact le_of_eq (by ring)

/-- On `n` vertices, the number of vertices of `G(V, p)` in components with at least `k` vertices
has variance at most `(1 + p n k) n k`. -/
theorem variance_card_le_componentSize_le_mul (k : ℕ) :
    Var[fun G ↦ (#{w | k ≤ G.componentSize w} : ℝ); G(V, p)] ≤
      (1 + p * (Fintype.card V * k)) * (Fintype.card V * k) := by
  have hp := nonneg p
  refine (variance_card_le_componentSize_le_mul_sum_integral p k).trans ?_
  gcongr
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v _ ↦ ?_
  refine (integral_mono .of_finite (integrable_const (k : ℝ)) fun G ↦ ?_).trans (by simp)
  dsimp only
  split_ifs with h
  · exact_mod_cast h.le
  · positivity

/-- **Concentration of the number of vertices in large components.** On `n` vertices, the number of
vertices of `G(V, p)` in components with at least `k` vertices differs from its mean by at least
`t > 0` with probability at most `(1 + p n k) n k / t ^ 2`. -/
theorem binomialRandom_real_le_abs_card_le_componentSize_sub_integral_le (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    G(V, p).real {G | t ≤ |(#{w | k ≤ G.componentSize w} : ℝ) -
        ∫ H, (#{w | k ≤ H.componentSize w} : ℝ) ∂G(V, p)|} ≤
      (1 + p * (Fintype.card V * k)) * (Fintype.card V * k) / t ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq (μ := G(V, p))
    (X := fun G ↦ (#{w | k ≤ G.componentSize w} : ℝ)) .of_discrete ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t))] at h
  refine h.trans ?_
  gcongr
  exact variance_card_le_componentSize_le_mul p k

/-- **Concentration on the scale `n ^ a`.** Let `n p_n` be bounded and let `k_n = O(log n)`. For
every `δ < 2 a - 1`, the number of vertices of `G(n, p_n)` in components with at least `k_n`
vertices differs from its mean by at least `n ^ a` with probability `O(n ^ (-δ))`. In particular
this probability decays polynomially for every `a > 1 / 2`. -/
theorem isBigO_binomialRandom_real_rpow_le_abs_card_le_componentSize_sub_integral {p : ℕ → I}
    {k : ℕ → ℕ} (hp : (fun n : ℕ ↦ (n * p n : ℝ)) =O[atTop] fun _ ↦ (1 : ℝ))
    (hk : (fun n ↦ (k n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log n) {a δ : ℝ} (hδ : δ < 2 * a - 1) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | (n : ℝ) ^ a ≤ |(#{w | k n ≤ G.componentSize w} : ℝ) -
        ∫ H, (#{w | k n ≤ H.componentSize w} : ℝ) ∂G(Fin n, p n)|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log n :=
    (Real.isLittleO_const_log_atTop.comp_tendsto hcast).isBigO
  have hlog : (fun n : ℕ ↦ Real.log n ^ (2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 * a - 1 - δ) :=
    ((isLittleO_log_rpow_rpow_atTop 2 (by linarith)).comp_tendsto hcast).isBigO
  have hvar : (fun n : ℕ ↦ (1 + (n * p n) * k n : ℝ) * k n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 * a - 1 - δ) := by
    refine IsBigO.trans ?_ hlog
    simp_rw [Real.rpow_two, sq]
    exact (hone.add (by simpa using hp.mul hk)).mul hk
  refine IsBigO.trans (.of_norm_eventuallyLE ?_)
    ((hvar.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * a)) atTop)).trans_eventuallyEq ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (binomialRandom_real_le_abs_card_le_componentSize_sub_integral_le (p n) (k n)
      (Real.rpow_pos_of_pos hn' a)).trans_eq ?_
    rw [Real.rpow_sub hn', Real.rpow_one, mul_comm 2 a, Real.rpow_mul hn'.le, Real.rpow_two,
      Fintype.card_fin]
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.rpow_add (by exact_mod_cast hn)]
    congr 1
    ring

end SimpleGraph
