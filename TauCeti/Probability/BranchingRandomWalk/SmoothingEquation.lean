/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.AdditiveMartingale
public import TauCeti.Probability.BranchingRandomWalk.Extinction

/-!
# The smoothing equation for the limit of the additive martingale

Fix a family law `L` and a real parameter `t`. The total weight `Zₙ = ∑_{|u| = n} wₙ(V(u))` of a
branching random walk splits over the members `u` of generation `m`: each of them contributes its
own weight times the total weight `Zₙ` of the field rooted at `u`,

`Z_{m+n} = ∑_{|u| = m} w_m(V(u)) Zₙ⁽ᵘ⁾`.

We pass to the limit `n → ∞` and obtain, almost surely, the *smoothing equation* for the limit `W∞`
of the additive martingale,

`W∞ = ∑_{|u| = m} w_m(V(u)) W∞⁽ᵘ⁾`,

in which the `W∞⁽ᵘ⁾` are the limits read in the fields rooted at the members of generation `m`;
these fields are independent copies of the whole field, independent of the weights. For `m = 1` the
sum runs over the children of the root. The generation may be infinite, so exchanging the limit and
the sum is not automatic: Fatou's lemma gives one inequality, and the two sides have the same finite
mean. No assumption is made on `t`, and the mean of `W∞` may be less than one.

As a consequence, `W∞ = 0` is inherited by the field rooted at every child of the root. When the
mean number of children exceeds one, a limit `W∞` that is not almost surely zero therefore vanishes
exactly on extinction, up to a null set.

## Main statements

* `TauCeti.BranchingRandomWalk.totalWeight_add`: the total weight of generation `m + n`, split over
  generation `m`.
* `TauCeti.BranchingRandomWalk.ae_additiveMartingaleLimit_eq_tsum_generation`: the smoothing
  equation over generation `m`.
* `TauCeti.BranchingRandomWalk.ae_additiveMartingaleLimit_eq_tsum`: the smoothing equation over the
  children of the root.
* `TauCeti.BranchingRandomWalk.setOf_additiveMartingaleLimit_eq_zero_ae_eq_extinction`: when the
  mean number of children exceeds one, a limit that is not almost surely zero vanishes exactly on
  extinction, up to a null set.

## References

* G. Alsmeyer, A. Iksanov, *A log-type moment result for perpetuities and its application to
  martingales in supercritical branching random walks*,
  [arXiv:0804.0961v1](https://arxiv.org/abs/0804.0961v1) (2008), equation (1.14).
* J. D. Biggins, *Martingale convergence in the branching random walk*, J. Appl. Probab. 14
  (1977), 25–37.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable {L : Measure Family}

/-! ### Splitting the total weight -/

/-- The total weight of generation `m + n` is the sum over the members `u` of generation `m` of the
weight of `u` times the total weight of generation `n` of the field rooted at `u`. -/
theorem totalWeight_add (t : ℝ) (m n : ℕ) (ω : Environment) :
    totalWeight L t (m + n) ω =
      ∑' u, (generation m ω).indicator
        (fun u ↦ weight L t m (position ω u) * totalWeight L t n (subtree ω u)) u := by
  rw [totalWeight_eq_tsum, tsum_indicator_generation_add]
  refine tsum_congr fun _ ↦ ?_
  congr 1 with u
  rw [totalWeight_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ generation n (subtree ω u) <;>
    simp [-mem_generation, hv, position_append, weight_add]

/-! ### The smoothing equation -/

/-- Outside the admissible parameters, the limit of the additive martingale vanishes almost
surely. -/
theorem ae_additiveMartingaleLimit_eq_zero_of_not_admissible {t : ℝ} (ht : ¬ Admissible L t) :
    ∀ᵐ ω ∂fieldLaw L, additiveMartingaleLimit L t ω = 0 := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    ae_totalWeight_eq_zero_of_not_admissible ht n.add_one_ne_zero] with ω hω
  simp only [additiveMartingaleLimit_def]
  rw [← liminf_nat_add _ 1]
  simp [hω]

/-- At an admissible parameter, the sum over generation `m` in the smoothing equation has the mean
of `W∞`: the fields rooted at the members of generation `m` are independent copies of the field,
and the weights of the members have mean one. -/
private theorem lintegral_tsum_generation_additiveMartingaleLimit {t : ℝ} (ht : Admissible L t)
    (m : ℕ) :
    ∫⁻ ω, ∑' u, (generation m ω).indicator (fun u ↦ weight L t m (position ω u) *
        ENNReal.ofReal (additiveMartingaleLimit L t (subtree ω u))) u ∂fieldLaw L =
      ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit L t ω) ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  set M : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit L t ω) ∂fieldLaw L
  -- The position of a member of generation `m` is the endpoint of its ancestral path.
  have hpos (ω : Environment) (g : ℝ → Address → ℝ≥0∞) (u : Address) :
      (generation m ω).indicator (fun u ↦ g (position ω u) u) u =
        (generation m ω).indicator (fun u ↦ g (path m ω u (Fin.last m)) u) u :=
    congrFun (indicator_congr fun v hv ↦ by rw [path_apply_last ω (mem_generation.1 hv).1]) u
  have hF : Measurable (Function.uncurry fun (x : Fin (m + 1) → ℝ) (ω : Environment) ↦
      weight L t m (x (Fin.last m)) * ENNReal.ofReal (additiveMartingaleLimit L t ω)) := by
    fun_prop
  have h := setLIntegral_tsum_generation_subtree L (n := m) MeasurableSet.univ hF
  simp only [Measure.restrict_univ] at h
  calc
    _ = ∫⁻ ω, ∑' u, (generation m ω).indicator
          (fun u ↦ ∫⁻ ω', weight L t m (path m ω u (Fin.last m)) *
            ENNReal.ofReal (additiveMartingaleLimit L t ω') ∂fieldLaw L) u ∂fieldLaw L := by
        rw [← h]
        exact lintegral_congr fun ω ↦ tsum_congr fun u ↦ hpos ω
          (fun x u ↦ weight L t m x * ENNReal.ofReal (additiveMartingaleLimit L t (subtree ω u))) u
    _ = ∫⁻ ω, totalWeight L t m ω * M ∂fieldLaw L := by
        refine lintegral_congr fun ω ↦ ?_
        rw [totalWeight_eq_tsum, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun u ↦ ?_
        rw [← hpos ω fun x _ ↦ ∫⁻ ω', weight L t m x *
          ENNReal.ofReal (additiveMartingaleLimit L t ω') ∂fieldLaw L]
        by_cases hu : u ∈ generation m ω
        · rw [indicator_of_mem hu, indicator_of_mem hu, lintegral_const_mul _ (by fun_prop)]
        · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
    _ = M := by rw [lintegral_mul_const _ (by fun_prop), lintegral_totalWeight ht, one_mul]

/-- **The smoothing equation over a generation.** For every parameter `t` and every `m`, almost
surely the limit `W∞` of the additive martingale is the sum, over the members `u` of generation `m`,
of the weight of `u` times the limit `W∞` read in the field rooted at `u`. Generation `m` may be
infinite. -/
theorem ae_additiveMartingaleLimit_eq_tsum_generation (t : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂fieldLaw L, ENNReal.ofReal (additiveMartingaleLimit L t ω) =
      ∑' u, (generation m ω).indicator (fun u ↦ weight L t m (position ω u) *
        ENNReal.ofReal (additiveMartingaleLimit L t (subtree ω u))) u := by
  by_cases ht : Admissible L t
  swap
  · -- The limit vanishes in the field rooted at every address.
    have h0 := ae_additiveMartingaleLimit_eq_zero_of_not_admissible ht
    filter_upwards [h0, ae_forall_subtree h0] with ω hω hsub
    simp [hω, hsub]
  refine (ae_eq_of_ae_le_of_lintegral_le ?_ ?_ (by fun_prop)
    (lintegral_tsum_generation_additiveMartingaleLimit ht m).ge).symm
  · -- Fatou's lemma for the sum over generation `m`.
    filter_upwards [ae_tendsto_totalWeight t, ae_forall_subtree (ae_tendsto_totalWeight t)]
      with ω hω hsub
    have hterm (u : Address) : Tendsto (fun n ↦ (generation m ω).indicator
        (fun u ↦ weight L t m (position ω u) * totalWeight L t n (subtree ω u)) u) atTop
        (𝓝 ((generation m ω).indicator (fun u ↦ weight L t m (position ω u) *
          ENNReal.ofReal (additiveMartingaleLimit L t (subtree ω u))) u)) := by
      by_cases hu : u ∈ generation m ω
      · simp only [indicator_of_mem hu]
        exact ENNReal.Tendsto.const_mul (hsub u) (.inr (weight_ne_top ht.laplace_ne_zero _ _))
      · simp only [indicator_of_notMem hu, tendsto_const_nhds]
    have hlim := (tendsto_add_atTop_iff_nat m).2 hω
    simp_rw [add_comm _ m, totalWeight_add] at hlim
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun u _ ↦ hterm u) hlim
      fun n ↦ sum_le_tsum s
  · rw [lintegral_tsum_generation_additiveMartingaleLimit ht m]
    exact (integrable_additiveMartingaleLimit t).lintegral_lt_top.ne

/-- **The smoothing equation.** For every parameter `t`, almost surely the limit `W∞` of the
additive martingale is the sum, over the children of the root, of their weights times the limits
`W∞` read in the fields rooted at them. The root may have infinitely many children, and the mean of
`W∞` may be less than one. -/
theorem ae_additiveMartingaleLimit_eq_tsum (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw L, ENNReal.ofReal (additiveMartingaleLimit L t ω) =
      ∑' i, (ω [] i).elim 0 (weight L t 1) *
        ENNReal.ofReal (additiveMartingaleLimit L t (subtree ω [i + 1])) := by
  filter_upwards [ae_additiveMartingaleLimit_eq_tsum_generation t 1] with ω hω
  rw [hω, tsum_indicator_generation_one]
  refine tsum_congr fun i ↦ ?_
  cases h : ω [] i <;> simp [h]

/-! ### The zero event of the limit -/

/-- On extinction the limit of the additive martingale vanishes. -/
theorem additiveMartingaleLimit_eq_zero_of_mem_extinction (t : ℝ) {ω : Environment}
    (hω : ω ∈ extinction) : additiveMartingaleLimit L t ω = 0 := by
  obtain ⟨m, hm⟩ := mem_extinction.1 hω
  have h : (fun n ↦ totalWeight L t n ω) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    simp [totalWeight_eq_tsum, generation_eq_empty_of_le hm hn]
  rw [additiveMartingaleLimit_def]
  simp [liminf_congr h]

/-- Almost surely, if the limit of the additive martingale vanishes, then so does the limit read in
the field rooted at every child of the root. -/
theorem ae_additiveMartingaleLimit_subtree_eq_zero (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw L, additiveMartingaleLimit L t ω = 0 →
      ∀ i, ω [] i ≠ none → additiveMartingaleLimit L t (subtree ω [i + 1]) = 0 := by
  by_cases ht : Admissible L t
  swap
  · filter_upwards [ae_forall_subtree (ae_additiveMartingaleLimit_eq_zero_of_not_admissible ht)]
      with ω hω _ i _ using hω [i + 1]
  filter_upwards [ae_additiveMartingaleLimit_eq_tsum t] with ω hω h0 i hi
  rw [h0, ENNReal.ofReal_zero, eq_comm, tsum_eq_zero_iff] at hω
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hi
  have h := hω i
  rw [hx, Option.elim_some, mul_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact (h.resolve_left (weight_pos ht.laplace_ne_top 1 x).ne').antisymm
    (additiveMartingaleLimit_nonneg t _)

/-- **The zero event of the limit.** Suppose that the mean number of children exceeds one. If the
limit `W∞` of the additive martingale is not almost surely zero, then up to a null set it vanishes
exactly on extinction. -/
theorem setOf_additiveMartingaleLimit_eq_zero_ae_eq_extinction {t : ℝ}
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L)
    (hW : ¬ additiveMartingaleLimit L t =ᵐ[fieldLaw L] 0) :
    {ω | additiveMartingaleLimit L t ω = 0} =ᵐ[fieldLaw L] extinction := by
  have hL : IsProbabilityMeasure L := by
    by_contra hL
    rw [fieldLaw_eq_zero hL, ae_zero] at hW
    exact hW eventually_bot
  have hA : MeasurableSet {ω | additiveMartingaleLimit L t ω = 0} :=
    measurable_additiveMartingaleLimit t (measurableSet_singleton 0)
  refine ae_eq_extinction_of_ae_forall_subtree_mem hN hA
    (prob_le_one.lt_of_ne fun h ↦ hW ((mem_ae_iff_prob_eq_one hA).2 h))
    (ae_additiveMartingaleLimit_subtree_eq_zero t)
    (ae_of_all _ fun ω ↦ additiveMartingaleLimit_eq_zero_of_mem_extinction t)

end TauCeti.BranchingRandomWalk
