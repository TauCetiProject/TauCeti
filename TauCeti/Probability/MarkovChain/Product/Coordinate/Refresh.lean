/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.CoverTime
public import TauCeti.Probability.MarkovChain.Product.Coordinate.Kernel
public import TauCeti.Probability.MarkovChain.Simulation
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.MarkovChain.HaltingState
import TauCeti.Probability.MarkovChain.StrongStationaryTime.Duality

/-!
# Refreshing the coordinates of a product space one at a time

Let `π i` be a probability measure on a measurable space `T i` for each `i` in a finite set, and let
`w` be a probability vector. A *coordinate refresh* of a point of `∀ i, T i` picks a coordinate `i`
with probability `w i` and replaces it by an independent draw from `π i`. At the first time when
every coordinate has been picked, all coordinates have been replaced by independent draws, whatever
the starting point was. This is a strong stationary time for the product measure `Measure.pi π`.

If the spaces `T i` are countable, independent refreshes drive the Markov chain whose kernel is the
weighted coordinate kernel of the constant kernels. If moreover every `π i` charges every point of
`T i`, the separation distance of this chain after `t` steps is at most the probability that some
coordinate has not been picked in `t` steps, and a union bound gives

```text
s_x(t) ≤ ∑ i, (1 - w i) ^ t.
```

If, in addition to these two hypotheses, some state differs from the starting point in every
coordinate, then being there certifies that every coordinate has been picked, and the separation
distance is equal to that probability.

## Main definitions

* `TauCeti.Probability.refreshLaw w π`: the law on `Σ i, T i` of a coordinate together with its
  new value.

## Main statements

* `TauCeti.Probability.refreshLaw_sigmaMk_image`: the coordinate `i` is picked with a new value in
  `s` with probability `w i * π i s`.
* `TauCeti.Probability.isStrongStationaryTime_coordinateRefresh`: one plus the cover time of the
  coordinates by the picks is a strong stationary time.
* `TauCeti.Probability.measureReal_lt_coverTime_add_one_coordinateRefresh_le`: the union bound for
  its tail.
* `TauCeti.Probability.sepDist_coordinateKernel_const_le`: the bound displayed above.
* `TauCeti.Probability.sepDist_coordinateKernel_const_eq`: the exact separation distance.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Example 6.10 and Section 6.4.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  {w : ι → ℝ≥0} {π : ∀ i, Measure (T i)}

/-- The law of one refresh: a coordinate `i`, picked with probability `w i`, together with a new
value for it drawn from `π i`. -/
noncomputable def refreshLaw (w : ι → ℝ≥0) (π : ∀ i, Measure (T i)) : Measure (Σ i, T i) :=
  ∑ i, (w i : ℝ≥0∞) • (π i).map (Sigma.mk i)

/-- The refresh law is the weighted sum of the laws of its values. -/
theorem refreshLaw_def (w : ι → ℝ≥0) (π : ∀ i, Measure (T i)) :
    refreshLaw w π = ∑ i, (w i : ℝ≥0∞) • (π i).map (Sigma.mk i) := (rfl)

/-- A set of picked coordinates has the sum of their weights as its probability. -/
theorem _root_.Set.refreshLaw_preimage_fst [∀ i, IsProbabilityMeasure (π i)] (s : Set ι)
    [DecidablePred (· ∈ s)] :
    refreshLaw w π (Sigma.fst ⁻¹' s) = ∑ i, if i ∈ s then (w i : ℝ≥0∞) else 0 := by
  simp only [refreshLaw_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigmaMk _) measurableSet_preimage_sigmaFst]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [Set.preimage_preimage, hi]

/-- The refresh law gives the event that the coordinate `i` is picked and its new value is in `s`
the mass `w i * π i s`. The set `s` need not be measurable. -/
@[simp]
theorem refreshLaw_sigmaMk_image (i : ι) (s : Set (T i)) :
    refreshLaw w π (Sigma.mk i '' s) = w i * π i s := by
  simp only [refreshLaw_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    (measurableEmbedding_sigmaMk _).map_apply]
  rw [Finset.sum_eq_single i]
  · rw [Set.preimage_image_eq _ sigma_mk_injective]
  · intro j _ hj
    rw [Set.preimage_image_sigmaMk_of_ne hj, measure_empty, mul_zero]
  · simp

/-- The refresh law gives the coordinate `i` with new value `a` the mass `w i * π i {a}`. -/
@[simp]
theorem refreshLaw_singleton (i : ι) (a : T i) : refreshLaw w π {⟨i, a⟩} = w i * π i {a} := by
  rw [← refreshLaw_sigmaMk_image, Set.image_singleton]

/-- The refresh law is a probability measure exactly when the weights sum to one. -/
theorem isProbabilityMeasure_refreshLaw_iff [∀ i, IsProbabilityMeasure (π i)] :
    IsProbabilityMeasure (refreshLaw w π) ↔ ∑ i, w i = 1 := by
  classical
  have h : refreshLaw w π Set.univ = (∑ i, w i : ℝ≥0) := by
    rw [← Set.preimage_univ (f := Sigma.fst), Set.refreshLaw_preimage_fst]
    simp
  rw [isProbabilityMeasure_iff, h, ENNReal.coe_eq_one]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {U : ℕ → Ω → Σ i, T i} {P : Measure Ω}

omit [Fintype ι] [∀ i, MeasurableSpace (T i)] in
/-- There is a coordinate if there are random refreshes. -/
private theorem nonempty_of_refreshes [IsProbabilityMeasure P] (U : ℕ → Ω → Σ i, T i) :
    Nonempty ι :=
  (nonempty_of_isProbabilityMeasure P).map fun ω ↦ (U 0 ω).1

/-- **The union bound for the refresh time.** Some coordinate has not been picked during the first
`t` refreshes with probability at most `∑ i, (1 - w i) ^ t`. -/
theorem measureReal_lt_coverTime_add_one_coordinateRefresh_le [∀ i, IsProbabilityMeasure (π i)]
    (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) (t : ℕ) :
    P.real {ω | (t : WithTop ℕ) < Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1} ≤
      ∑ i, (1 - w i : ℝ) ^ t := by
  classical
  have := hindep.isProbabilityMeasure
  have := nonempty_of_refreshes (P := P) U
  let _ : MeasurableSpace ι := ⊤
  have hfst : Measurable (Sigma.fst : (Σ i, T i) → ι) := measurable_sigmaFst
  refine Finset.measureReal_lt_coverTime_add_one_le (J := fun n ω ↦ (U (n + 1) ω).1)
    Finset.univ_nonempty (fun _ _ ↦ .of_discrete)
    (fun n ↦ hfst.comp_aemeasurable (hlaw n).aemeasurable)
    ((hindep.precomp (add_left_injective 1)).comp (fun _ ↦ Sigma.fst) fun _ ↦ hfst)
    (fun n i _ ↦ le_of_eq ?_) t
  -- A refresh picks the coordinate `i` with probability `w i`.
  have hpick : P (U (n + 1) ⁻¹' (Sigma.fst ⁻¹' {i})) = w i := by
    rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable measurableSet_preimage_sigmaFst,
      (hlaw n).map_eq, Set.refreshLaw_preimage_fst]
    simp
  simpa only [measureReal_def, ENNReal.coe_toReal, Set.preimage_preimage] using
    (congrArg ENNReal.toReal hpick).symm

variable [DecidableEq ι]

omit [Fintype ι] [∀ i, MeasurableSpace (T i)] in
/-- If a coordinate is never picked during the first `t` refreshes, it keeps its initial value. -/
theorem randomizedChain_update_apply_of_forall_ne {x : ∀ i, T i} {u : ℕ → Σ i, T i} {i : ι} {t : ℕ}
    (h : ∀ s < t, (u (s + 1)).1 ≠ i) :
    randomizedChain (fun _ ↦ x) (fun y p ↦ update y p.1 p.2) u t i = x i := by
  induction t with
  | zero => rw [randomizedChain_zero]
  | succ t ih =>
    rw [randomizedChain_succ, update_of_ne (h t t.lt_succ_self).symm,
      ih fun s hs ↦ h s (hs.trans t.lt_succ_self)]

/-- The law of the state once the coordinates in `D` have been picked, for the starting point
`x`. -/
private noncomputable def refreshLink (π : ∀ i, Measure (T i)) (x : ∀ i, T i) :
    Kernel (Finset ι) (∀ i, T i) where
  toFun D := Measure.pi fun i ↦ if i ∈ D then π i else Measure.dirac (x i)
  measurable' := .of_discrete

private theorem refreshLink_apply (π : ∀ i, Measure (T i)) (x : ∀ i, T i) (D : Finset ι) :
    refreshLink π x D = Measure.pi fun i ↦ if i ∈ D then π i else Measure.dirac (x i) := rfl

private instance (x : ∀ i, T i) (D : Finset ι) [∀ i, IsProbabilityMeasure (π i)] (i : ι) :
    IsProbabilityMeasure (if i ∈ D then π i else Measure.dirac (x i)) := by
  split_ifs <;> infer_instance

private instance (x : ∀ i, T i) [∀ i, IsProbabilityMeasure (π i)] :
    IsMarkovKernel (refreshLink π x) :=
  ⟨fun D ↦ by rw [refreshLink_apply]; infer_instance⟩

omit [Fintype ι] in
/-- Adding the picked coordinate to a finite set is measurable. -/
private theorem measurable_insert_fst (D : Finset ι) :
    Measurable fun p : Σ i, T i ↦ insert p.1 D :=
  fun B _ ↦ measurableSet_preimage_sigmaFst (s := (insert · D) ⁻¹' B)

/-- Refreshing a state of law `refreshLink π x D` adds the picked coordinate to `D`. -/
private theorem map_prod_refreshLaw_eq [∀ i, IsProbabilityMeasure (π i)] (x : ∀ i, T i)
    (D : Finset ι) :
    ((refreshLink π x D).prod (refreshLaw w π)).map
        (fun p ↦ (insert p.2.1 D, update p.1 p.2.1 p.2.2)) =
      (refreshLaw w π).map (fun p ↦ insert p.1 D) ⊗ₘ refreshLink π x := by
  refine Measure.map_prod_eq_map_compProd_of_eq_sum (ν := refreshLink π x D)
    (f := fun p ↦ update p.1 p.2.1 p.2.2) (κ := refreshLink π x) (e := fun i ↦ insert i D)
    (fun _ _ ↦ inferInstance) (measurable_insert_fst D) measurable_update_sigma
    (refreshLaw_def w π) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact Measure.ae_smul_measure ((ae_map_iff (measurable_sigmaMk i).aemeasurable
      (measurable_insert_fst D (measurableSet_singleton _))).2 (.of_forall fun _ ↦ rfl)) _
  · have hprod : (refreshLink π x D).prod ((π i).map (Sigma.mk i)) =
        ((refreshLink π x D).prod (π i)).map (Prod.map id (Sigma.mk i)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_sigmaMk i), Measure.map_id]
    have hmass : ((w i : ℝ≥0∞) • (π i).map (Sigma.mk i)) Set.univ = w i := by
      rw [smul_apply, Measure.map_apply (measurable_sigmaMk i) .univ, Set.preimage_univ,
        measure_univ, smul_eq_mul, mul_one]
    -- The link at `insert i D` is the link at `D` with the factor `i` replaced by `π i`.
    have hlink : refreshLink π x (insert i D) = Measure.pi
        (update (fun j ↦ if j ∈ D then π j else Measure.dirac (x j)) i (π i)) := by
      rw [refreshLink_apply]
      congr 1 with j : 1
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    calc ((refreshLink π x D).prod ((w i : ℝ≥0∞) • (π i).map (Sigma.mk i))).map
          (fun p ↦ update p.1 p.2.1 p.2.2)
        = (w i : ℝ≥0∞) • ((refreshLink π x D).prod (π i)).map (fun p ↦ update p.1 i p.2) := by
          rw [Measure.prod_smul_right, Measure.map_smul _ measurable_update_sigma.aemeasurable,
            hprod, Measure.map_map measurable_update_sigma
              (measurable_id.prodMap (measurable_sigmaMk i))]
          rfl
      _ = (w i : ℝ≥0∞) • refreshLink π x (insert i D) := by
          rw [refreshLink_apply π x D, hlink,
            (measurePreserving_update_prod_pi_update _ i (π i)).map_eq]
      _ = _ := by rw [hmass]

omit [∀ i, MeasurableSpace (T i)] in
/-- The first time when the set of picked coordinates is complete is one plus the index of the last
new pick, where the picks `(u 1).1, (u 2).1, …` are indexed from `0`. -/
private theorem hittingAfter_picked_eq [Nonempty ι] (u : ℕ → Σ i, T i) :
    hittingAfter (randomizedChain (fun _ ↦ (∅ : Finset ι)) (fun D p ↦ insert p.1 D) u)
      {Finset.univ} 0 = Finset.univ.coverTime (fun n ↦ (u (n + 1)).1) + 1 := by
  have hrec (t : ℕ) : randomizedChain (fun _ ↦ (∅ : Finset ι)) (fun D p ↦ insert p.1 D) u t =
      (Finset.range t).image fun s ↦ (u (s + 1)).1 := by
    induction t with
    | zero => rw [randomizedChain_zero, Finset.range_zero, Finset.image_empty]
    | succ t ih => rw [randomizedChain_succ, ih, Finset.range_add_one, Finset.image_insert]
  refine eq_of_forall_lt_iff fun c ↦ ?_
  cases c with
  | top => simp
  | coe t =>
    rw [← not_le, Function.hittingAfter_le_iff, ← Nat.cast_withTop,
      Finset.natCast_lt_coverTime_add_one_iff Finset.univ_nonempty]
    simp only [hrec, Set.mem_singleton_iff, Finset.eq_univ_iff_forall, Finset.mem_image,
      Finset.mem_range, Set.mem_Icc, zero_le, true_and, Finset.mem_univ]
    push Not
    refine ⟨fun h ↦ h t le_rfl, fun ⟨i, hi⟩ s hs ↦ ⟨i, fun r hr ↦ hi r (hr.trans_le hs)⟩⟩

/-- **The refresh time is a strong stationary time.** Drive the coordinate refresh chain, started
at `x`, by independent refreshes `U 1, U 2, …`. The first time when every coordinate has been
picked, one plus the cover time of the coordinates by the picks `(U 1).1, (U 2).1, …`, is a strong
stationary time for the product measure. -/
theorem isStrongStationaryTime_coordinateRefresh [∀ i, IsProbabilityMeasure (π i)]
    (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) (x : ∀ i, T i) :
    IsStrongStationaryTime (Filtration.naturalOfMeasurable U hU)
      (fun n ω ↦ randomizedChain (fun _ ↦ x) (fun y p ↦ update y p.1 p.2) (fun i ↦ U i ω) n)
      (Measure.pi π) (fun ω ↦ Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1) P := by
  have := hindep.isProbabilityMeasure
  have := nonempty_of_refreshes (P := P) U
  have h := isStrongStationaryTime_hittingAfter_randomizedChain
    (h := fun D (p : Σ i, T i) ↦ insert p.1 D) (f := fun y p ↦ update y p.1 p.2)
    (Λ := refreshLink π x) (x := x) (d₀ := ∅) (A := {Finset.univ}) (π := Measure.pi π) hU hindep
    hlaw (measurable_from_prod_countable_right measurable_insert_fst) measurable_update_sigma
    (map_prod_refreshLaw_eq x)
    (by simp [refreshLink_apply]) .of_discrete (by rintro _ rfl; simp [refreshLink_apply])
  simpa only [hittingAfter_picked_eq] using h

variable [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)]

/-- Writing the drawn value into the picked coordinate is one step of the coordinate refresh
chain. -/
theorem map_update_refreshLaw (x : ∀ i, T i) :
    (refreshLaw w π).map (fun p ↦ update x p.1 p.2) =
      Kernel.coordinateKernel w (fun i ↦ Kernel.const (T i) (π i)) x := by
  rw [refreshLaw_def, Measure.map_finset_sum' .of_discrete, Kernel.coordinateKernel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ .of_discrete, Measure.map_map .of_discrete (measurable_sigmaMk i),
    Kernel.const_apply]
  rfl

/-- Driven by independent refreshes, the coordinate refresh chain is a Markov chain relative to the
filtration that the refreshes generate. -/
theorem isMarkovChain_coordinateRefresh
    [IsMarkovKernel (Kernel.coordinateKernel w fun i ↦ Kernel.const (T i) (π i))]
    (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) (x : ∀ i, T i) :
    IsMarkovChain (Filtration.naturalOfMeasurable U hU)
      (fun n ω ↦ randomizedChain (fun _ ↦ x) (fun y p ↦ update y p.1 p.2) (fun i ↦ U i ω) n)
      (Kernel.coordinateKernel w fun i ↦ Kernel.const (T i) (π i)) P :=
  isMarkovChain_randomizedChain measurable_const .of_discrete hU hindep hlaw map_update_refreshLaw

variable [∀ i, IsProbabilityMeasure (π i)]

/-- **Exact separation distance of the coordinate refresh chain.** Suppose that the laws `π i`
charge every point and that some state `y` differs from the starting point `x` in every coordinate.
Then the separation distance after `t` steps is the probability that some coordinate has not been
picked during the first `t` refreshes. -/
theorem sepDist_coordinateKernel_const_eq (hπ : ∀ i y, π i {y} ≠ 0)
    (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) {x y : ∀ i, T i} (hxy : ∀ i, y i ≠ x i)
    (t : ℕ) :
    (Kernel.coordinateKernel w fun i ↦ Kernel.const (T i) (π i)).sepDist (Measure.pi π) x t =
      P.real {ω | (t : WithTop ℕ) < Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1} := by
  have := hindep.isProbabilityMeasure
  have := nonempty_of_refreshes (P := P) U
  have hw : ∑ i, w i = 1 :=
    isProbabilityMeasure_refreshLaw_iff.1 ((hlaw 0).isProbabilityMeasure_iff.1 inferInstance)
  have := Kernel.isMarkovKernel_coordinateKernel w (fun i ↦ Kernel.const (T i) (π i)) hw
  refine (isStrongStationaryTime_coordinateRefresh hU hindep hlaw x).sepDist_eq_of_haltingState
    (isMarkovChain_coordinateRefresh hU hindep hlaw x)
    (Kernel.invariant_coordinateKernel (fun _ ↦ Kernel.invariant_const _) hw)
    (fun z ↦ by simp [Measure.pi_singleton, Finset.prod_ne_zero_iff, hπ])
    (.of_forall fun ω ↦ by rw [randomizedChain_zero]) (y := y) (.of_forall fun ω hω ↦ ?_)
  -- A coordinate that has not been picked still has its initial value, which `y` avoids.
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨i, -, hi⟩ := (Finset.natCast_lt_coverTime_add_one_iff Finset.univ_nonempty).1 hlt
  exact hxy i (hω ▸ randomizedChain_update_apply_of_forall_ne hi)

/-- **Separation distance of the coordinate refresh chain.** If the laws `π i` charge every point,
the separation distance to the product measure after `t` steps is at most `∑ i, (1 - w i) ^ t`, for
every starting point. -/
theorem sepDist_coordinateKernel_const_le (hw : ∑ i, w i = 1) (hπ : ∀ i y, π i {y} ≠ 0)
    (x : ∀ i, T i) (t : ℕ) :
    (Kernel.coordinateKernel w fun i ↦ Kernel.const (T i) (π i)).sepDist (Measure.pi π) x t ≤
      ∑ i, (1 - w i : ℝ) ^ t := by
  have := (isProbabilityMeasure_refreshLaw_iff (π := π)).2 hw
  have := Kernel.isMarkovKernel_coordinateKernel w (fun i ↦ Kernel.const (T i) (π i)) hw
  -- Realize the chain on the space of sequences of independent refreshes.
  have hU := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) (refreshLaw w π)
  have hlaw (n : ℕ) := hU.hasLaw (n + 1)
  exact ((isStrongStationaryTime_coordinateRefresh hU.measurable hU.iIndepFun hlaw x).sepDist_le
    (isMarkovChain_coordinateRefresh hU.measurable hU.iIndepFun hlaw x)
    (Kernel.invariant_coordinateKernel (fun _ ↦ Kernel.invariant_const _) hw)
    (fun y ↦ by simp [Measure.pi_singleton, Finset.prod_ne_zero_iff, hπ])
    (.of_forall fun ω ↦ by rw [randomizedChain_zero]) t).trans
    (measureReal_lt_coverTime_add_one_coordinateRefresh_le hU.iIndepFun hlaw t)

end TauCeti.Probability
