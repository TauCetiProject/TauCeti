/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.Growth
public import TauCeti.Probability.Percolation.TimeConstant
import TauCeti.MeasureTheory.Integral.LayerCake.Threshold
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the moment condition

Let the edges of the lattice `ι → ℤ`, for a finite type `ι` (the lattice `ℤ^d` for `ι = Fin d`),
carry i.i.d. weights of law `ν` on `ℝ≥0`, and let `Y` be the minimum of `2 |ι|` independent copies
of a weight, so that `E Y = ∫⁻ ω, ⨅ s, ω s ∂ν^{⊗(ι × Bool)}`. The mean passage time across an
edge is comparable with `E Y`:

`E Y ≤ E T(0, eᵢ) ≤ 9 ^ (2 |ι| + 1) E Y`,

where the upper bound needs a second axis, that is `|ι| ≥ 2`. The lower bound holds because every
path from `0` to a site `x ≠ 0` reaches `x` along one of the `2 |ι|` edges at `x`, and the upper
bound because there are `2 |ι|` edge-disjoint paths of at most nine steps from `0` to `eᵢ`. So for
`|ι| ≥ 2` and every `x ≠ 0` the hypothesis `E T(0, x) < ∞` of the time constant along `x`
(`TauCeti.FirstPassage.tendsto_passageTime_nsmul_div`) holds exactly when `E Y < ∞`.

Conversely, in every dimension, if `E Y = ∞` then almost surely `limsup T(0, n z) / n = ∞` for every
site `z ≠ 0`. The edges at the sites `2 (n + 1) z` are distinct, so the minima of their weights are
i.i.d. copies of `Y`, and they bound the passage times `T(0, 2 (n + 1) z)` from below. An i.i.d.
sequence of infinite mean exceeds every multiple of `n` infinitely often
(`ProbabilityTheory.iIndepFun.ae_frequently_lt_div_of_lintegral_ofReal_eq_top`).

On the line (`ι` with one element) the upper bound fails: there `T(0, e₀)` is the weight of the
edge from `0` to `e₀`, which may have infinite mean while the minimum of two copies has finite mean.

## Main results

* `TauCeti.FirstPassage.lintegral_iInf_le_meanPassageTime`: `E Y ≤ E T(0, x)` for every `x ≠ 0`.
* `TauCeti.FirstPassage.meanPassageTime_single_le_mul_lintegral_iInf`: if `|ι| ≥ 2`, then
  `E T(0, eᵢ) ≤ 9 ^ (2 |ι| + 1) E Y`.
* `TauCeti.FirstPassage.meanPassageTime_lt_top_iff`: if `|ι| ≥ 2` and `x ≠ 0`, then
  `E T(0, x) < ∞` if and only if `E Y < ∞`.
* `TauCeti.FirstPassage.ae_limsup_passageTime_nsmul_div_eq_top`: if `E Y = ∞` and `z ≠ 0`, then
  almost surely `limsup T(0, n z) / n = ∞`.

## Implementation notes

For a second axis `j ≠ i`, the edge-disjoint paths from `0` to `eᵢ` are the edge from `0` to
`eᵢ`, the detours `0 → ±eₖ → eᵢ ± eₖ → eᵢ` for `k ≠ i`, and the path
`0 → -eᵢ → -eᵢ + 2eⱼ → 2eᵢ + 2eⱼ → 2eᵢ → eᵢ` of nine steps. They are indexed by `ι × Bool`, and
a function on edges recovers the index of the path through each of its edges, which proves them
edge-disjoint. If `T(0, eᵢ) > 9 t`, each of these paths has an edge of weight above `t`; by
independence across the disjoint edge sets this has probability at most
`(9 P(τ > t)) ^ (2 |ι|) = 9 ^ (2 |ι|) P(Y > t)`, and the layer cake formula integrates this bound.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Example 6.5.4, pp. 302–303.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

variable {ι : Type*} [DecidableEq ι] (ν : Measure ℝ≥0)

/-- The minimum of finitely many weights is a measurable function of them. -/
private theorem measurable_iInf_coe {κ : Type*} [Countable κ] :
    Measurable fun ω : κ → ℝ≥0 ↦ ⨅ s, (ω s : ℝ≥0∞) :=
  Measurable.iInf fun s ↦ (measurable_pi_apply s).coe_nnreal_ennreal

/-! ### The lower bound -/

/-- **The lower bound of the moment condition.** The minimum of `2 |ι|` independent copies of a
weight has mean at most the mean passage time `E T(0, x)` to any site `x ≠ 0`, since every path to
`x` reaches `x` along one of the `2 |ι|` edges at `x`. -/
theorem lintegral_iInf_le_meanPassageTime [Fintype ι] [IsProbabilityMeasure ν] {x : ι → ℤ}
    (hx : x ≠ 0) :
    ∫⁻ ω, ⨅ s, (ω s : ℝ≥0∞) ∂(Measure.pi fun _ : ι × Bool ↦ ν) ≤ meanPassageTime ν x := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (Subsingleton.elim _ _)
  rw [← (measurePreserving_infinitePi_pi_comp_of_injective (fun _ ↦ ν)
    (stepEdge_injective x)).lintegral_comp measurable_iInf_coe, meanPassageTime_def]
  refine lintegral_mono fun τ ↦ ?_
  rw [← ENNReal.coe_iInf, ENNReal.coe_le_coe]
  exact iInf_stepEdge_le_passageTime τ (exists_pathEnd_eq 0 x) (Ne.symm hx)

/-! ### Edge-disjoint paths -/

section DisjointPaths

variable (i j : ι)

/-- The path of nine steps `0 → -eᵢ → -eᵢ + 2eⱼ → 2eᵢ + 2eⱼ → 2eᵢ → eᵢ`. -/
private def longPath : List (ι × Bool) :=
  [(i, false), (j, true), (j, true), (i, true), (i, true), (i, true), (j, false), (j, false),
    (i, false)]

/-- The `2 |ι|` paths from `0` to `eᵢ`: the edge `0 → eᵢ` for `(i, true)`, the long path for
`(i, false)`, and the detour `0 → ±eₖ → eᵢ ± eₖ → eᵢ` for `(k, ±)` with `k ≠ i`. -/
private def disjointPath (k : ι × Bool) : List (ι × Bool) :=
  if k.1 = i then (if k.2 then [(i, true)] else longPath i j) else [k, (i, true), (k.1, !k.2)]

open scoped Classical in
/-- The index of the path through a given edge: every edge of `disjointPath i j k` is sent
to `k`, which makes the paths edge-disjoint. -/
private noncomputable def pathIndex (e : ι × (ι → ℤ)) : ι × Bool :=
  if e.1 = i then
    if e.2 = 0 then (i, true)
    else if h : ∃ q : ι × Bool, q.1 ≠ i ∧ e.2 = stepVec q.1 q.2 then h.choose else (i, false)
  else if e.2 i = 0 ∨ e.2 i = 1 then (e.1, decide (e.2 e.1 = 0)) else (i, false)

variable {i j}

private theorem pathEnd_disjointPath (k : ι × Bool) :
    pathEnd 0 (disjointPath i j k) = Pi.single i 1 := by
  obtain ⟨k, b⟩ := k
  by_cases hk : k = i
  · subst k
    cases b
    · simp only [disjointPath, longPath, ↓reduceIte, Bool.false_eq_true, pathEnd_def,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepVec_true, stepVec_false]
      abel
    · simp [disjointPath]
  · simp only [disjointPath, hk, ↓reduceIte, pathEnd_def, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, stepVec_not, stepVec_true]
    abel

private theorem length_disjointPath_le (k : ι × Bool) : (disjointPath i j k).length ≤ 9 := by
  unfold disjointPath longPath
  split_ifs <;> simp

private theorem pathIndex_self_zero : pathIndex i (i, 0) = (i, true) := by
  simp [pathIndex]

private theorem pathIndex_self_stepVec {k : ι} (hk : k ≠ i) (b : Bool) :
    pathIndex i (i, stepVec k b) = (k, b) := by
  have h : ∃ q : ι × Bool, q.1 ≠ i ∧ stepVec k b = stepVec q.1 q.2 := ⟨(k, b), hk, rfl⟩
  simp only [pathIndex, stepVec_ne_zero, ↓reduceIte, h, ↓reduceDIte]
  obtain ⟨-, hq⟩ := h.choose_spec
  obtain ⟨h1, h2⟩ := stepVec_inj.1 hq.symm
  exact Prod.ext h1 h2

private theorem pathIndex_self_of_forall {z : ι → ℤ} (hz : z ≠ 0)
    (h : ∀ k b, k ≠ i → z ≠ stepVec k b) : pathIndex i (i, z) = (i, false) := by
  have h' : ¬∃ q : ι × Bool, q.1 ≠ i ∧ z = stepVec q.1 q.2 := fun ⟨q, hq, hz⟩ ↦ h _ _ hq hz
  simp only [pathIndex, hz, ↓reduceIte, h', ↓reduceDIte]

/-- A site with a nonzero `i`-th coordinate is neither `0` nor a unit step off the `i`-th axis. -/
private theorem pathIndex_self_of_apply_ne_zero {z : ι → ℤ} (hz : z i ≠ 0) :
    pathIndex i (i, z) = (i, false) := by
  refine pathIndex_self_of_forall (fun h ↦ hz (by simp [h])) fun k b hk h ↦ hz ?_
  cases b <;> simp [h, Ne.symm hk]

private theorem pathIndex_of_ne {a : ι} (ha : a ≠ i) (z : ι → ℤ) :
    pathIndex i (a, z) = if z i = 0 ∨ z i = 1 then (a, decide (z a = 0)) else (i, false) := by
  simp [pathIndex, ha]

/-- Every edge of `disjointPath i j k` has path index `k`. -/
private theorem pathIndex_of_mem (hij : i ≠ j) {k : ι × Bool} {e : ι × (ι → ℤ)}
    (he : e ∈ pathEdges 0 (disjointPath i j k)) : pathIndex i e = k := by
  obtain ⟨k, b⟩ := k
  by_cases hk : k = i
  · subst k
    cases b
    · simp only [disjointPath, longPath, ↓reduceIte, Bool.false_eq_true, pathEdges_cons,
        pathEdges_nil, List.mem_cons, List.not_mem_nil, or_false, stepEdge_mk_true,
        stepEdge_mk_false, stepVec_true, stepVec_false, zero_add] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact pathIndex_self_of_apply_ne_zero (by simp)
      · rw [pathIndex_of_ne hij.symm]
        simp
      · rw [pathIndex_of_ne hij.symm]
        simp [hij]
      · exact pathIndex_self_of_apply_ne_zero (by simp [hij])
      · -- The edge from `2eⱼ` to `eᵢ + 2eⱼ`: its site has `j`-th coordinate `2`.
        refine pathIndex_self_of_forall (fun h ↦ ?_) fun k b _ h ↦ ?_
        · simpa [hij.symm] using congrFun h j
        · have := congrFun h j
          by_cases hkj : k = j
          · subst hkj
            cases b <;> simp [hij.symm] at this
          · cases b <;> simp [hij.symm, Ne.symm hkj] at this
      · exact pathIndex_self_of_apply_ne_zero (by simp [hij])
      · rw [pathIndex_of_ne hij.symm]
        simp [hij]
      · rw [pathIndex_of_ne hij.symm]
        simp [hij]
      · exact pathIndex_self_of_apply_ne_zero (by simp [hij])
    · simp only [disjointPath, ↓reduceIte, pathEdges_cons, pathEdges_nil, List.mem_cons,
        List.not_mem_nil, or_false, stepEdge_mk_true] at he
      subst he
      exact pathIndex_self_zero
  · simp only [disjointPath, hk, ↓reduceIte, pathEdges_cons, pathEdges_nil, List.mem_cons,
      List.not_mem_nil, or_false, zero_add] at he
    rcases he with rfl | rfl | rfl
    · rw [show stepEdge 0 (k, b) = (k, if b then 0 else -Pi.single k 1) by cases b <;> simp,
        pathIndex_of_ne hk]
      cases b <;> simp [Ne.symm hk]
    · rw [stepEdge_mk_true]
      exact pathIndex_self_stepVec hk b
    · rw [show stepEdge (stepVec k b + stepVec i true) (k, !b) =
          (k, Pi.single i 1 + if b then 0 else -Pi.single k 1) by cases b <;> simp [add_comm],
        pathIndex_of_ne hk]
      cases b <;> simp [hk, Ne.symm hk]

end DisjointPaths

/-! ### The upper bound -/

/-- **A tail bound for the passage time across an edge.** If `|ι| ≥ 2`, the probability that
`T(0, eᵢ)` exceeds `9 t` is at most `9 ^ (2 |ι|)` times the probability that each of `2 |ι|`
independent copies of a weight exceeds `t`. -/
private theorem measure_lt_passageTime_single_le [Fintype ι] [Nontrivial ι]
    [IsProbabilityMeasure ν] (i : ι) (t : ℝ≥0) :
    Measure.infinitePi (fun _ ↦ ν) {τ | 9 * t < passageTime τ 0 (Pi.single i 1)} ≤
      9 ^ (2 * Fintype.card ι) * Measure.pi (fun _ : ι × Bool ↦ ν) {ω | ∀ s, t < ω s} := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  let E (k : ι × Bool) := (pathEdges 0 (disjointPath i j k)).toFinset
  have hE : Pairwise (Function.onFun Disjoint E) := fun k k' hk ↦
    Finset.disjoint_left.2 fun e he he' ↦ hk <|
      (pathIndex_of_mem hji.symm (List.mem_toFinset.1 he)).symm.trans
        (pathIndex_of_mem hji.symm (List.mem_toFinset.1 he'))
  have hcard (k : ι × Bool) : ((E k).card : ℝ≥0∞) ≤ 9 := by
    have := (List.toFinset_card_le (pathEdges 0 (disjointPath i j k))).trans
      ((length_pathEdges _ _).trans_le (length_disjointPath_le k))
    exact_mod_cast this
  -- If `T(0, eᵢ) > 9 t`, every one of the paths has an edge of weight above `t`.
  have hsub : {τ : ι × (ι → ℤ) → ℝ≥0 | 9 * t < passageTime τ 0 (Pi.single i 1)} ⊆
      {τ | ∀ k, ∃ e ∈ E k, t < τ e} := by
    intro τ hτ k
    by_contra! h
    have hw := pathWeight_le_length_mul (x := 0) (p := disjointPath i j k) (t := t)
      fun e he ↦ h e (List.mem_toFinset.2 he)
    have h9 : ((disjointPath i j k).length : ℝ≥0) ≤ 9 := by
      exact_mod_cast length_disjointPath_le k
    have := (passageTime_le_pathWeight (pathEnd_disjointPath k)).trans
      (hw.trans (mul_le_mul_of_nonneg_right h9 zero_le))
    exact (lt_irrefl _ (hτ.trans_le this))
  have hpi : Measure.pi (fun _ : ι × Bool ↦ ν) {ω | ∀ s, t < ω s} =
      ν (Set.Ioi t) ^ (2 * Fintype.card ι) := by
    rw [show {ω : ι × Bool → ℝ≥0 | ∀ s, t < ω s} = Set.univ.pi fun _ ↦ Set.Ioi t by ext; simp,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      mul_comm]
  calc _ ≤ Measure.infinitePi (fun _ ↦ ν) {τ | ∀ k, ∃ e ∈ E k, t < τ e} := measure_mono hsub
    _ ≤ ∏ k, ∑ _e ∈ E k, ν (Set.Ioi t) :=
        infinitePi_setOf_forall_exists_mem_le (fun _ ↦ ν) hE fun _ ↦ Set.Ioi t
    _ ≤ ∏ _k : ι × Bool, (9 * ν (Set.Ioi t)) := Finset.prod_le_prod fun k _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (hcard k) _
    _ = _ := by
        rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          mul_pow, mul_comm (Fintype.card ι)]

/-- **The upper bound of the moment condition.** On a lattice with at least two axes, the mean
passage time across an edge is at most `9 ^ (2 |ι| + 1)` times the mean of the minimum of `2 |ι|`
independent copies of a weight. -/
theorem meanPassageTime_single_le_mul_lintegral_iInf [Fintype ι] [Nontrivial ι]
    [IsProbabilityMeasure ν] (i : ι) :
    meanPassageTime ν (Pi.single i 1) ≤
      9 ^ (2 * Fintype.card ι + 1) *
        ∫⁻ ω, ⨅ s, (ω s : ℝ≥0∞) ∂(Measure.pi fun _ : ι × Bool ↦ ν) := by
  have htail (t : ℝ≥0) :
      Measure.infinitePi (fun _ ↦ ν) {τ | (t : ℝ≥0∞) < passageTime τ 0 (Pi.single i 1)} ≤
        9 ^ (2 * Fintype.card ι) * (t : ℝ≥0∞) ^ (0 : ℝ) *
          Measure.pi (fun _ : ι × Bool ↦ ν) {ω | 9⁻¹ * (t : ℝ≥0∞) < ⨅ s, (ω s : ℝ≥0∞)} := by
    have h9 : (9⁻¹ : ℝ≥0∞) * t = ((9⁻¹ * t : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    have h := measure_lt_passageTime_single_le ν i (9⁻¹ * t)
    rw [mul_inv_cancel_left₀ (by norm_num)] at h
    simpa only [h9, ← ENNReal.coe_iInf, ENNReal.coe_lt_coe, Finite.lt_ciInf_iff, ENNReal.rpow_zero,
      mul_one] using h
  -- The layer cake formula integrates the tail bound.
  have h := lintegral_rpow_le_add_of_measure_lt_le_rpow_mul (t₀ := 0) (δ := 1)
    measurable_iInf_coe.aemeasurable zero_le_one (by norm_num) fun t _ _ ↦ htail t
  simpa [meanPassageTime_def, div_eq_mul_inv, lintegral_mul_const' _ _ ENNReal.ofNat_ne_top,
    pow_succ, mul_assoc, mul_comm (9 : ℝ≥0∞)] using h

/-- **The moment condition.** On a lattice with at least two axes, the mean passage time to a site
`x ≠ 0` is finite if and only if the minimum of `2 |ι|` independent copies of a weight has finite
mean. -/
theorem meanPassageTime_lt_top_iff [Fintype ι] [Nontrivial ι] [IsProbabilityMeasure ν]
    {x : ι → ℤ} (hx : x ≠ 0) :
    meanPassageTime ν x < ∞ ↔
      ∫⁻ ω, ⨅ s, (ω s : ℝ≥0∞) ∂(Measure.pi fun _ : ι × Bool ↦ ν) < ∞ := by
  refine ⟨(lintegral_iInf_le_meanPassageTime ν hx).trans_lt, fun h ↦ ?_⟩
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  exact meanPassageTime_lt_top ν ((meanPassageTime_single_le_mul_lintegral_iInf ν i).trans_lt
    (ENNReal.mul_lt_top (by simp) h)) x

/-! ### Infinite mean -/

/-- The edges at the sites `2 (n + 1) z` are pairwise distinct, for `z ≠ 0`. -/
private theorem injective_stepEdge_nsmul {z : ι → ℤ} (hz : z ≠ 0) :
    Function.Injective fun q : ℕ × (ι × Bool) ↦ stepEdge ((2 * q.1 + 2) • z) q.2 := by
  rintro ⟨n, k, b⟩ ⟨m, k', b'⟩ h
  simp only [stepEdge_def, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  -- The `k`-th coordinates of the sites `2 (n + 1) z` are even, so their parity determines `b`.
  obtain rfl : b = b' := by
    have hk := congrFun h k
    cases b <;> cases b' <;> simp [add_mul, mul_assoc] at hk ⊢ <;> omega
  have h' : (2 * n + 2) • z = (2 * m + 2) • z := by
    cases b <;> simpa using h
  have := IsAddTorsionFree.nsmul_left_injective hz h'
  simp only [Prod.mk.injEq, and_true]
  omega

/-- The minima of independent blocks of weights form an i.i.d. sequence; if their mean is infinite,
then almost surely the `n`-th minimum exceeds `C n` infinitely often, for every `C`. -/
private theorem ae_frequently_lt_iInf_div {κ : Type*} [Fintype κ] [Nonempty κ]
    [IsProbabilityMeasure ν] (hν : ∫⁻ ω, ⨅ s, (ω s : ℝ≥0∞) ∂(Measure.pi fun _ : κ ↦ ν) = ∞) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : κ ↦ ν),
      ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < ((⨅ s, ω n s : ℝ≥0) : ℝ) / n := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : κ ↦ ν
  set Y : ℕ → (ℕ → κ → ℝ≥0) → ℝ := fun n ω ↦ ((⨅ s, ω n s : ℝ≥0) : ℝ)
  have hYm : Measurable fun ω : κ → ℝ≥0 ↦ ((⨅ s, ω s : ℝ≥0) : ℝ) :=
    (Measurable.iInf fun s ↦ measurable_pi_apply s).coe_nnreal_real
  have hind : iIndepFun Y Q :=
    iIndepFun_infinitePi (P := fun _ ↦ Measure.infinitePi fun _ : κ ↦ ν)
      (X := fun _ ω ↦ ((⨅ s, ω s : ℝ≥0) : ℝ)) fun _ ↦ hYm
  have hid (n : ℕ) : IdentDistrib (Y n) (Y 0) Q Q :=
    (Measure.identDistrib_eval_infinitePi (Measure.infinitePi fun _ : κ ↦ ν) n 0).comp hYm
  have htop : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂Q = ∞ := by
    rw [← hν, ← Measure.infinitePi_eq_pi, ← (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ Measure.infinitePi fun _ : κ ↦ ν) 0).lintegral_comp measurable_iInf_coe]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_iInf]
  exact hind.ae_frequently_lt_div_of_lintegral_ofReal_eq_top hid htop

/-- The weights of the edges at the sites `2 (n + 1) z`, for `z ≠ 0`, grouped by site, are
independent blocks of `2 |ι|` independent copies of a weight. -/
private theorem map_stepEdge_nsmul [IsProbabilityMeasure ν] {z : ι → ℤ} (hz : z ≠ 0) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).map
        (fun τ n s ↦ τ (stepEdge ((2 * n + 2) • z) s)) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ι × Bool ↦ ν := by
  have : (fun (τ : ι × (ι → ℤ) → ℝ≥0) (n : ℕ) (s : ι × Bool) ↦
      τ (stepEdge ((2 * n + 2) • z) s)) =
      (MeasurableEquiv.curry ℕ (ι × Bool) ℝ≥0) ∘
        fun τ q ↦ τ (stepEdge ((2 * q.1 + 2) • z) q.2) := by
    funext τ n s
    simp only [MeasurableEquiv.coe_curry, Function.comp_apply, Function.curry_apply]
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_infinitePi_infinitePi_of_inj (injective_stepEdge_nsmul hz),
    Measure.infinitePi_map_curry (fun _ _ ↦ ν)]

/-- **Infinite mean of the minimum.** If the minimum of `2 |ι|` independent copies of a weight
has infinite mean, then almost surely `limsup T(0, n z) / n = ∞`, for every site `z ≠ 0`. -/
theorem ae_limsup_passageTime_nsmul_div_eq_top [Fintype ι] [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : z ≠ 0)
    (hν : ∫⁻ ω, ⨅ s, (ω s : ℝ≥0∞) ∂(Measure.pi fun _ : ι × Bool ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      limsup (fun n : ℕ ↦ (passageTime τ 0 (n • z) : ℝ≥0∞) / n) atTop = ∞ := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 hz
  have : Nonempty (ι × Bool) := ⟨(i, true)⟩
  have hΦm : Measurable fun (τ : ι × (ι → ℤ) → ℝ≥0) (n : ℕ) (s : ι × Bool) ↦
      τ (stepEdge ((2 * n + 2) • z) s) := by fun_prop
  filter_upwards [ae_of_ae_map hΦm.aemeasurable
    ((map_stepEdge_nsmul ν hz).symm ▸ ae_frequently_lt_iInf_div ν hν)] with τ hτ
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ le_limsup_of_frequently_le ?_
  -- The minimum `Y n` of the weights at `2 (n + 1) z` exceeds `4 r n` infinitely often, and
  -- bounds `T(0, 2 (n + 1) z)` from below.
  have h4 := (hτ (4 * (r : ℝ))).and_eventually (eventually_gt_atTop 0)
  refine (tendsto_atTop_atTop.2 fun m ↦ ⟨m, fun n hn ↦ by omega⟩ :
    Tendsto (fun n : ℕ ↦ 2 * n + 2) atTop atTop).frequently (h4.mono fun n ⟨hn, hn0⟩ ↦ ?_)
  have hY : ⨅ s, τ (stepEdge ((2 * n + 2) • z) s) ≤ passageTime τ 0 ((2 * n + 2) • z) :=
    iInf_stepEdge_le_passageTime τ (exists_pathEnd_eq 0 _) (smul_ne_zero (by omega) hz).symm
  rw [lt_div_iff₀ (Nat.cast_pos.2 hn0)] at hn
  have hle : r * (2 * n + 2 : ℕ) ≤ passageTime τ 0 ((2 * n + 2) • z) := by
    rw [← NNReal.coe_le_coe]
    refine le_trans ?_ (hn.le.trans (NNReal.coe_le_coe.2 hY))
    push_cast
    nlinarith [mul_nonneg r.coe_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hn0 : (1 : ℝ) ≤ n))]
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hle

end TauCeti.FirstPassage
