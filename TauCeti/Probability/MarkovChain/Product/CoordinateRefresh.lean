/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.CoverTime
public import TauCeti.Probability.MarkovChain.Product.CoordinateKernel
public import TauCeti.Probability.MarkovChain.Separation
public import TauCeti.Probability.MarkovChain.Simulation
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Update
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.Probability.MarkovChain.Filtered.Randomized
import TauCeti.Probability.MarkovChain.HaltingState
import TauCeti.Probability.MarkovChain.StrongStationaryTime.Duality

/-!
# Refreshing the coordinates of a product space one at a time

Let `π i` be a probability measure on a countable space `T i` for each `i` in a finite set, and let
`w` be a probability vector. The *coordinate refresh chain* on `∀ i, T i` picks a coordinate `i`
with probability `w i` and replaces it by an independent draw from `π i`. It is the weighted
coordinate kernel of the constant kernels, and the product measure `Measure.pi π` is invariant.

At the first time when every coordinate has been picked, all coordinates have been replaced by
independent draws, whatever the starting point was. This is a strong stationary time, so the
separation distance after `t` steps is at most the probability that some coordinate has not been
picked in `t` steps, and a union bound gives

```text
s_x(t) ≤ ∑ i, (1 - w i) ^ t.
```

If some state differs from the starting point in every coordinate, then being there certifies that
every coordinate has been picked, and the separation distance is equal to that probability.

## Main definitions

* `TauCeti.Probability.refreshLaw w π`: the law on `Σ i, T i` of a coordinate together with its
  new value.

## Main statements

* `ProbabilityTheory.Kernel.invariant_coordinateKernel_const`: the product measure is invariant.
* `TauCeti.Probability.isStrongStationaryTime_coordinateRefresh`: one plus the cover time of the
  coordinates by the picks is a strong stationary time.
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

omit [Fintype ι] in
private theorem measurableSet_preimage_fst (s : Set ι) :
    MeasurableSet (Sigma.fst ⁻¹' s : Set (Σ i, T i)) :=
  measurableSet_sigma_iff.2 fun i ↦ by by_cases hi : i ∈ s <;> simp [Set.preimage_preimage, hi]

/-- A set of picked coordinates has the sum of their weights as its probability. -/
theorem refreshLaw_preimage_fst [∀ i, IsProbabilityMeasure (π i)] (s : Set ι)
    [DecidablePred (· ∈ s)] :
    refreshLaw w π (Sigma.fst ⁻¹' s) = ∑ i, if i ∈ s then (w i : ℝ≥0∞) else 0 := by
  simp only [refreshLaw_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigmaMk _) (measurableSet_preimage_fst s)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [Set.preimage_preimage, hi]

/-- The refresh law gives the coordinate `i` with new value `a` the mass `w i * π i {a}`. -/
theorem refreshLaw_singleton [∀ i, MeasurableSingletonClass (T i)] (i : ι) (a : T i) :
    refreshLaw w π {⟨i, a⟩} = w i * π i {a} := by
  classical
  have hs : MeasurableSet ({⟨i, a⟩} : Set (Σ i, T i)) :=
    measurableSet_sigma_iff.2 fun j ↦
      (Set.subsingleton_singleton.preimage sigma_mk_injective).measurableSet
  simp only [refreshLaw_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigmaMk _) hs]
  rw [Finset.sum_eq_single i]
  · rw [← Set.image_singleton, Set.preimage_image_eq _ sigma_mk_injective]
  · intro j _ hj
    have : Sigma.mk j ⁻¹' {⟨i, a⟩} = (∅ : Set (T j)) := by
      ext b
      simp [Sigma.mk.injEq, hj]
    rw [this, measure_empty, mul_zero]
  · simp

/-- For a probability vector `w`, the refresh law is a probability measure. -/
theorem isProbabilityMeasure_refreshLaw [∀ i, IsProbabilityMeasure (π i)] (hw : ∑ i, w i = 1) :
    IsProbabilityMeasure (refreshLaw w π) := by
  classical
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Sigma.fst), refreshLaw_preimage_fst]
  simp only [Set.mem_univ, ite_true, ← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]

omit [∀ i, MeasurableSpace (T i)] in
private theorem nonempty_of_sum_eq_one (hw : ∑ i, w i = 1) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {U : ℕ → Ω → Σ i, T i} {P : Measure Ω}

/-- **The union bound for the refresh time.** Some coordinate has not been picked during the first
`t` refreshes with probability at most `∑ i, (1 - w i) ^ t`. -/
theorem measureReal_lt_coverTime_add_one_le [∀ i, IsProbabilityMeasure (π i)]
    (hw : ∑ i, w i = 1) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) (t : ℕ) :
    P.real {ω | (t : WithTop ℕ) < Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1} ≤
      ∑ i, (1 - w i : ℝ) ^ t := by
  classical
  have := hindep.isProbabilityMeasure
  have := nonempty_of_sum_eq_one hw
  -- One refresh misses the coordinate `i` with probability `1 - w i`.
  have hmiss (i : ι) (n : ℕ) :
      P (U (n + 1) ⁻¹' (Sigma.fst ⁻¹' {i}ᶜ)) = ENNReal.ofReal (1 - w i) := by
    have := isProbabilityMeasure_refreshLaw (π := π) hw
    rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable (measurableSet_preimage_fst _),
      (hlaw n).map_eq, Set.preimage_compl, prob_compl_eq_one_sub (measurableSet_preimage_fst _),
      refreshLaw_preimage_fst, ENNReal.ofReal_sub _ (w i).coe_nonneg]
    simp
  have hset : {ω | (t : WithTop ℕ) < Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1} =
      ⋃ i, ⋂ s ∈ Finset.range t, U (s + 1) ⁻¹' (Sigma.fst ⁻¹' {i}ᶜ) := by
    ext ω
    simp [Finset.natCast_lt_coverTime_add_one_iff Finset.univ_nonempty]
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_)
  have hwi : (w i : ℝ) ≤ 1 := by
    exact_mod_cast hw ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  rw [measureReal_def, (hindep.precomp (add_left_injective 1)).meas_biInter fun s _ ↦
    ⟨_, measurableSet_preimage_fst _, rfl⟩, Finset.prod_congr rfl fun s _ ↦ hmiss i s,
    Finset.prod_const, Finset.card_range,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 hwi)]

variable [DecidableEq ι] [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)]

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

omit [Fintype ι] [∀ i, MeasurableSpace (T i)] [∀ i, Countable (T i)]
  [∀ i, MeasurableSingletonClass (T i)] in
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

omit [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)] in
private theorem refreshLink_apply (π : ∀ i, Measure (T i)) (x : ∀ i, T i) (D : Finset ι) :
    refreshLink π x D = Measure.pi fun i ↦ if i ∈ D then π i else Measure.dirac (x i) := rfl

private instance (x : ∀ i, T i) (D : Finset ι) [∀ i, IsProbabilityMeasure (π i)] (i : ι) :
    IsProbabilityMeasure (if i ∈ D then π i else Measure.dirac (x i)) := by
  split_ifs <;> infer_instance

private instance (x : ∀ i, T i) [∀ i, IsProbabilityMeasure (π i)] :
    IsMarkovKernel (refreshLink π x) :=
  ⟨fun D ↦ by rw [refreshLink_apply]; infer_instance⟩

/-- Refreshing a state of law `refreshLink π x D` adds the picked coordinate to `D`. -/
private theorem map_prod_refreshLaw_eq [∀ i, IsProbabilityMeasure (π i)] (x : ∀ i, T i)
    (D : Finset ι) :
    ((refreshLink π x D).prod (refreshLaw w π)).map
        (fun p ↦ (insert p.2.1 D, update p.1 p.2.1 p.2.2)) =
      (refreshLaw w π).map (fun p ↦ insert p.1 D) ⊗ₘ refreshLink π x := by
  have : SFinite (refreshLaw w π) := by
    rw [refreshLaw_def]
    exact Finset.sum_induction _ SFinite (fun _ _ _ _ ↦ inferInstance) inferInstance
      fun _ _ ↦ inferInstance
  refine map_prod_eq_map_compProd_of_eq_sum (h := fun D (p : Σ i, T i) ↦ insert p.1 D)
    (f := fun y p ↦ update y p.1 p.2) (e := fun i ↦ insert i D) .of_discrete .of_discrete
    (refreshLaw_def w π) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact Measure.ae_smul_measure ((ae_map_iff (measurable_sigmaMk i).aemeasurable .of_discrete).2
      (.of_forall fun _ ↦ rfl)) _
  · -- The link at `insert i D` is the link at `D` with the factor `i` replaced by `π i`.
    have hlink : refreshLink π x (insert i D) = Measure.pi
        (update (fun j ↦ if j ∈ D then π j else Measure.dirac (x j)) i (π i)) := by
      rw [refreshLink_apply]
      congr 1 with j : 1
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have hprod : (refreshLink π x D).prod ((π i).map (Sigma.mk i)) =
        ((refreshLink π x D).prod (π i)).map (Prod.map id (Sigma.mk i)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_sigmaMk i), Measure.map_id]
    rw [Measure.prod_smul_right, hprod, Measure.map_smul _ .of_discrete,
      Measure.map_map .of_discrete .of_discrete, hlink, smul_apply,
      Measure.map_apply (measurable_sigmaMk i) .univ, Set.preimage_univ, measure_univ, smul_eq_mul,
      mul_one, ← (measurePreserving_update_prod_pi_update _ i (π i)).map_eq]
    rfl

omit [∀ i, MeasurableSpace (T i)] [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)] in
/-- The set of picked coordinates is complete one step after the last new coordinate is picked. -/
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
    (hw : ∑ i, w i = 1) (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) (x : ∀ i, T i) :
    IsStrongStationaryTime (Filtration.naturalOfMeasurable U hU)
      (fun n ω ↦ randomizedChain (fun _ ↦ x) (fun y p ↦ update y p.1 p.2) (fun i ↦ U i ω) n)
      (Measure.pi π) (fun ω ↦ Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1) P := by
  have := nonempty_of_sum_eq_one hw
  have h := isStrongStationaryTime_hittingAfter_randomizedChain
    (h := fun D (p : Σ i, T i) ↦ insert p.1 D) (f := fun y p ↦ update y p.1 p.2)
    (Λ := refreshLink π x) (x := x) (d₀ := ∅) (A := {Finset.univ}) (π := Measure.pi π) hU hindep
    hlaw .of_discrete .of_discrete (map_prod_refreshLaw_eq x) (by simp [refreshLink_apply])
    .of_discrete
    (by rintro _ rfl; simp [refreshLink_apply])
  simpa only [hittingAfter_picked_eq] using h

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

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)] {w : ι → ℝ≥0}
  {π : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (π i)]

/-- The product measure is invariant under refreshing its coordinates one at a time. -/
theorem invariant_coordinateKernel_const (hw : ∑ i, w i = 1) :
    (coordinateKernel w fun i ↦ Kernel.const (T i) (π i)).Invariant (Measure.pi π) := by
  refine Measure.ext fun B hB ↦ ?_
  have hstep (i : ι) : ∫⁻ x, (π i).map (update x i) B ∂Measure.pi π = Measure.pi π B := by
    rw [← (TauCeti.measurePreserving_update_prod_pi π i).measure_preimage hB.nullMeasurableSet,
      Measure.prod_apply .of_discrete]
    exact lintegral_congr fun x ↦ Measure.map_apply (measurable_update x) hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp only [coordinateKernel_apply, Kernel.const_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum _ fun _ _ ↦ .of_discrete]
  simp_rw [lintegral_const_mul _ (Measurable.of_discrete), hstep]
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one, one_mul]

end ProbabilityTheory.Kernel

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)] {w : ι → ℝ≥0}
  {π : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (π i)]

omit [DecidableEq ι] [∀ i, Countable (T i)] [∀ i, MeasurableSingletonClass (T i)] in
private theorem pi_singleton_ne_zero (hπ : ∀ i y, π i {y} ≠ 0) (y : ∀ i, T i) :
    Measure.pi π {y} ≠ 0 := by
  rw [Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hπ i (y i)

/-- **Exact separation distance of the coordinate refresh chain.** Suppose that the laws `π i`
charge every point and that some state `y` differs from the starting point `x` in every coordinate.
Then the separation distance after `t` steps is the probability that some coordinate has not been
picked during the first `t` refreshes. -/
theorem sepDist_coordinateKernel_const_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {U : ℕ → Ω → Σ i, T i} {P : Measure Ω} (hw : ∑ i, w i = 1) (hπ : ∀ i y, π i {y} ≠ 0)
    (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U (n + 1)) (refreshLaw w π) P) {x y : ∀ i, T i} (hxy : ∀ i, y i ≠ x i)
    (t : ℕ) :
    (Kernel.coordinateKernel w fun i ↦ Kernel.const (T i) (π i)).sepDist (Measure.pi π) x t =
      P.real {ω | (t : WithTop ℕ) < Finset.univ.coverTime (fun n ↦ (U (n + 1) ω).1) + 1} := by
  have := hindep.isProbabilityMeasure
  have := nonempty_of_sum_eq_one hw
  have := Kernel.isMarkovKernel_coordinateKernel w (fun i ↦ Kernel.const (T i) (π i)) hw
  refine (isStrongStationaryTime_coordinateRefresh hw hU hindep hlaw x).sepDist_eq_of_haltingState
    (isMarkovChain_coordinateRefresh hU hindep hlaw x)
    (Kernel.invariant_coordinateKernel_const hw) (pi_singleton_ne_zero hπ)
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
  have := isProbabilityMeasure_refreshLaw (π := π) hw
  have := Kernel.isMarkovKernel_coordinateKernel w (fun i ↦ Kernel.const (T i) (π i)) hw
  -- Realize the chain on the space of sequences of independent refreshes.
  have hU (n : ℕ) : Measurable fun ω : ℕ → Σ i, T i ↦ ω n := measurable_pi_apply n
  have hindep : iIndepFun (fun n (ω : ℕ → Σ i, T i) ↦ ω n)
      (Measure.infinitePi fun _ ↦ refreshLaw w π) :=
    iIndepFun_infinitePi (X := fun _ p ↦ p) fun _ ↦ measurable_id
  have hlaw (n : ℕ) : HasLaw (fun ω : ℕ → Σ i, T i ↦ ω (n + 1)) (refreshLaw w π)
      (Measure.infinitePi fun _ ↦ refreshLaw w π) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ refreshLaw w π) (n + 1)).hasLaw
  exact ((isStrongStationaryTime_coordinateRefresh hw hU hindep hlaw x).sepDist_le
    (isMarkovChain_coordinateRefresh hU hindep hlaw x)
    (Kernel.invariant_coordinateKernel_const hw) (pi_singleton_ne_zero hπ)
    (.of_forall fun ω ↦ by rw [randomizedChain_zero]) t).trans
    (measureReal_lt_coverTime_add_one_le hw hindep hlaw t)

end TauCeti.Probability
