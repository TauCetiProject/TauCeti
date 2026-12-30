/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Dynamics.BirkhoffSum.SkewProduct
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.IncreasingSigmaAlgebras
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mismatch

/-!
# Entropy of circle extensions

A *circle extension* of a map `T : X → X` is a map `(x, z) ↦ (T x, f x + z)` of `X × AddCircle p`,
for a function `f : X → AddCircle p`: it acts on the fibres by rotations. Its entropy, for any
invariant probability `ρ`, is the entropy of `T` for the marginal of `ρ` on `X`
(`TauCeti.measureEntropy_circleExtension`). In particular a circle extension of `(X, T, μ)` has
entropy `h_μ(T)` for the product of `μ` with the Haar probability of the circle
(`TauCeti.measureEntropy_circleExtension_prod`). Neither ergodicity nor invertibility of `T` is
assumed, and the entropies may be infinite.

## Proof

Cut the circle into `N` arcs of equal length. For fixed `x`, the first `L` arcs visited by the orbit
of `(x, z)` are determined by the position of `z` relative to the `L * N` translated end points of
the arcs, so they take at most `L * N + 1` values. The translations `f x + ⋯ + f (T^[i - 1] x)`
depend on all of `x`, but replacing them by approximations with finitely many values changes the
visited arcs only on a set of small measure. So the visited arcs have conditional entropy at most
about `log (L * N + 1)` given a finite label of `x`. This bounds the entropy rate of the
label `(a x, arc of z)`, for a finite label `a`, by `h(T) + log (L * N + 1) / L` for every `L`.

## Main results

* `TauCeti.measurePreserving_circleExtension`: a circle extension of a map preserving `μ` preserves
  the product of `μ` with the Haar probability of the circle.
* `TauCeti.measureEntropy_circleExtension`: the entropy of a circle extension is that of the base.
* `TauCeti.measureEntropy_circleExtension_prod`: the case of a product measure.
-/

public section

open MeasureTheory Set Filter Function Topology
open scoped ENNReal

namespace TauCeti

/-! ### Arcs of the circle -/

/-- The index modulo `N` of the interval `[k / N, (k + 1) / N)` containing `y`. -/
private noncomputable def arcIndex (N : ℕ) (y : ℝ) : ZMod N := (⌊N * y⌋ : ℤ)

private theorem arcIndex_fract (N : ℕ) (y : ℝ) : arcIndex N (Int.fract y) = arcIndex N y := by
  have h : (N : ℝ) * Int.fract y = N * y - ((N * ⌊y⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [arcIndex, arcIndex, h, Int.floor_sub_intCast]
  simp

private theorem measurable_arcIndex (N : ℕ) : Measurable (arcIndex N) :=
  (measurable_of_countable fun k : ℤ ↦ (k : ZMod N)).comp
    (Int.measurable_floor.comp (measurable_const_mul _))

/-- The arc of a point does not change if the point moves slightly to the right. -/
private theorem eventually_arcIndex_eq (N : ℕ) (y : ℝ) :
    ∀ᶠ y' in 𝓝[≥] y, arcIndex N y' = arcIndex N y := by
  have h : Tendsto (fun y' : ℝ ↦ (N : ℝ) * y') (𝓝[≥] y) (𝓝[≥] (N * y)) :=
    ((continuous_const_mul _).continuousWithinAt).tendsto_nhdsWithin fun y' hy' ↦
      mul_le_mul_of_nonneg_left hy' N.cast_nonneg
  filter_upwards [(tendsto_floor_right_pure_floor ((N : ℝ) * y)).comp h |>.eventually
    (eventually_pure.2 rfl)] with y' hy'
  rw [arcIndex, arcIndex]
  exact congrArg _ hy'.symm

/-- The arcs containing the translates of a point of `[0, 1)` by `L` fixed numbers take at most
`L * N + 1` values. -/
private theorem exists_finset_arcIndex (N : ℕ) {L : ℕ} (τ : Fin L → ℝ) :
    ∃ s : Finset (Fin L → ZMod N), s.card ≤ L * N + 1 ∧
      ∀ y ∈ Ico (0 : ℝ) 1, (fun i ↦ arcIndex N (y + τ i)) ∈ s := by
  classical
  -- The number of end points of arcs passed by the translates of `[0, y]`.
  let q : ℝ → ℤ := fun y ↦ ∑ i, (⌊N * (y + τ i)⌋ - ⌊N * τ i⌋)
  have hmono {y y' : ℝ} (hyy' : y ≤ y') (i : Fin L) :
      ⌊N * (y + τ i)⌋ - ⌊N * τ i⌋ ≤ ⌊N * (y' + τ i)⌋ - ⌊N * τ i⌋ :=
    sub_le_sub_right (Int.floor_le_floor (by gcongr)) _
  have hinj {y y' : ℝ} (hyy' : y ≤ y') (hq : q y = q y') (i : Fin L) :
      arcIndex N (y + τ i) = arcIndex N (y' + τ i) := by
    have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hmono hyy' i).1 hq i (Finset.mem_univ i)
    rw [arcIndex, arcIndex, sub_left_inj.1 this]
  have hmem {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : q y ∈ Finset.Icc (0 : ℤ) (L * N) := by
    refine Finset.mem_Icc.2 ⟨Finset.sum_nonneg fun i _ ↦ ?_,
      (Finset.sum_le_card_nsmul _ _ (N : ℤ) fun i _ ↦ ?_).trans (by simp)⟩
    · simpa using hmono hy.1 i
    · rw [sub_le_iff_le_add', ← Int.floor_add_natCast]
      exact Int.floor_le_floor (by nlinarith [hy.2])
  let w : ℤ → ℝ := fun k ↦ if hk : ∃ y ∈ Ico (0 : ℝ) 1, q y = k then hk.choose else 0
  refine ⟨(Finset.Icc (0 : ℤ) (L * N)).image fun k i ↦ arcIndex N (w k + τ i),
    Finset.card_image_le.trans (by simp), fun y hy ↦
      Finset.mem_image.2 ⟨q y, hmem hy, funext fun i ↦ ?_⟩⟩
  have hk : ∃ y' ∈ Ico (0 : ℝ) 1, q y' = q y := ⟨y, hy, rfl⟩
  have hw : q (w (q y)) = q y := by
    simp only [w, dite_eq_left hk]
    exact hk.choose_spec.2
  rcases le_total (w (q y)) y with h | h
  · exact hinj h hw i
  · exact (hinj h hw.symm i).symm

/-! ### Approximation of a number of `[0, 1]` from above -/

/-- The least `k ≤ M + 1` with `t ≤ k / (M + 1)`, for `t ∈ [0, 1]`. -/
private noncomputable def roundUp (M : ℕ) (t : ℝ) : Fin (M + 2) :=
  ⟨min ⌈((M : ℝ) + 1) * t⌉₊ (M + 1), by omega⟩

private theorem measurable_roundUp (M : ℕ) : Measurable (roundUp M) := by
  have h : Measurable fun t : ℝ ↦ min ⌈((M : ℝ) + 1) * t⌉₊ (M + 1) :=
    (Nat.measurable_ceil.comp (measurable_const_mul _)).min measurable_const
  refine measurable_to_countable' fun j ↦ ?_
  have hset : roundUp M ⁻¹' {j} =
      (fun t : ℝ ↦ min ⌈((M : ℝ) + 1) * t⌉₊ (M + 1)) ⁻¹' {(j : ℕ)} := by
    ext t
    simp only [roundUp, mem_preimage, mem_singleton_iff, Fin.ext_iff]
  exact hset ▸ h (measurableSet_singleton _)

private theorem tendsto_roundUp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ ((roundUp M t : ℕ) : ℝ) / ((M : ℝ) + 1)) atTop (𝓝[≥] t) := by
  have hbound (M : ℕ) : t ≤ ((roundUp M t : ℕ) : ℝ) / ((M : ℝ) + 1) ∧
      ((roundUp M t : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ t + 1 / ((M : ℝ) + 1) := by
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h1 : ⌈((M : ℝ) + 1) * t⌉₊ ≤ M + 1 := by
      rw [Nat.ceil_le]
      push_cast
      exact mul_le_of_le_one_right hM.le ht.2
    have h2 := Nat.le_ceil (((M : ℝ) + 1) * t)
    have h3 := (Nat.ceil_lt_add_one (mul_nonneg hM.le ht.1)).le
    simp only [roundUp, min_eq_left h1]
    constructor
    · rwa [le_div_iff₀' hM]
    · rwa [div_le_iff₀' hM, mul_add, mul_one_div_cancel hM.ne']
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun M ↦ (hbound M).1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun M ↦ (hbound M).1) fun M ↦ (hbound M).2
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### The position of a point of the circle -/

variable {p : ℝ} [hp : Fact (0 < p)]

/-- The position in `[0, 1)` of a point of the circle `ℝ / pℤ`. -/
private noncomputable def circlePos (z : AddCircle p) : ℝ := (AddCircle.equivIco p 0 z : ℝ) / p

private theorem circlePos_mem (z : AddCircle p) : circlePos z ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := (AddCircle.equivIco p 0 z).property
  exact ⟨div_nonneg h₁ hp.out.le, (div_lt_one hp.out).2 (h₂.trans_eq (zero_add p))⟩

private theorem circlePos_coe (x : ℝ) : circlePos (x : AddCircle p) = Int.fract (x / p) := by
  rw [circlePos, AddCircle.coe_equivIco_mk_apply, mul_div_cancel_right₀ _ hp.out.ne']

private theorem circlePos_add (z w : AddCircle p) :
    circlePos (z + w) = Int.fract (circlePos w + circlePos z) := by
  induction z using QuotientAddGroup.induction_on with | _ x
  induction w using QuotientAddGroup.induction_on with | _ y
  rw [← AddCircle.coe_add, circlePos_coe, circlePos_coe, circlePos_coe, add_div, Int.fract_eq_fract]
  refine ⟨⌊x / p⌋ + ⌊y / p⌋, ?_⟩
  rw [Int.fract, Int.fract]
  push_cast
  ring

private theorem measurable_circlePos : Measurable (circlePos : AddCircle p → ℝ) :=
  (measurable_subtypeVal.comp (AddCircle.measurableEquivIco p 0).measurable).div_const p

/-- The position generates the Borel sets of the circle. -/
private theorem le_comap_circlePos :
    (inferInstance : MeasurableSpace (AddCircle p)) ≤ .comap circlePos inferInstance := by
  intro A hA
  refine ⟨(fun x : ℝ ↦ ((x * p : ℝ) : AddCircle p)) ⁻¹' A,
    (AddCircle.measurable_mk'.comp (measurable_mul_const p)) hA, ?_⟩
  ext z
  rw [mem_preimage, mem_preimage, circlePos, div_mul_cancel₀ _ hp.out.ne', AddCircle.coe_equivIco]

/-- The position is the limit of the end points of the dyadic arcs containing the point. -/
private theorem tendsto_val_arcIndex {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ ((arcIndex (2 ^ k) y).val : ℝ) / (2 ^ k : ℕ)) atTop (𝓝 y) := by
  have hval (k : ℕ) : ((arcIndex (2 ^ k) y).val : ℝ) = ⌊(2 ^ k : ℕ) * y⌋₊ := by
    have h0 : (0 : ℝ) ≤ (2 ^ k : ℕ) * y := mul_nonneg (Nat.cast_nonneg _) hy.1
    have hlt : ⌊((2 ^ k : ℕ) : ℝ) * y⌋₊ < 2 ^ k := by
      rw [Nat.floor_lt h0]
      exact mul_lt_of_lt_one_right (by positivity) hy.2
    rw [arcIndex, ← Int.natCast_floor_eq_floor h0, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
  have h2 : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ((tendsto_nat_floor_mul_div_atTop hy.1).comp
    (tendsto_natCast_atTop_atTop.comp h2)).congr fun k ↦ ?_
  simp only [comp_apply, hval, mul_comm y]

/-- Each dyadic arc of the circle is contained in one of twice the length. -/
private theorem comap_arcIndex_le_succ (k : ℕ) :
    MeasurableSpace.comap (fun z : AddCircle p ↦ arcIndex (2 ^ k) (circlePos z)) inferInstance ≤
      .comap (fun z : AddCircle p ↦ arcIndex (2 ^ (k + 1)) (circlePos z)) inferInstance := by
  have h : (fun z : AddCircle p ↦ arcIndex (2 ^ k) (circlePos z)) =
      (fun i : ZMod (2 ^ (k + 1)) ↦ ((i.val / 2 : ℕ) : ZMod (2 ^ k))) ∘
        fun z ↦ arcIndex (2 ^ (k + 1)) (circlePos z) := by
    funext z
    have hz := circlePos_mem z
    have h0 (j : ℕ) : (0 : ℝ) ≤ (2 ^ j : ℕ) * circlePos z := mul_nonneg (Nat.cast_nonneg _) hz.1
    have hlt : ⌊((2 ^ (k + 1) : ℕ) : ℝ) * circlePos z⌋₊ < 2 ^ (k + 1) := by
      rw [Nat.floor_lt (h0 _)]
      exact mul_lt_of_lt_one_right (by positivity) hz.2
    rw [comp_apply, arcIndex, arcIndex, ← Int.natCast_floor_eq_floor (h0 _),
      ← Int.natCast_floor_eq_floor (h0 _), Int.cast_natCast, Int.cast_natCast,
      ZMod.val_natCast_of_lt hlt, ← Nat.floor_div_ofNat]
    have hhalf : ((2 ^ (k + 1) : ℕ) : ℝ) * circlePos z / 2 = (2 ^ k : ℕ) * circlePos z := by
      push_cast
      ring
    rw [hhalf]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le

/-! ### Circle extensions -/

variable {X ι : Type*} {T : X → X} {f : X → AddCircle p}

/-- The itinerary of the label `(a x, arc of z)`. -/
private theorem iteratedPartitionLabel_circleExtension (a : X → ι) (N L : ℕ) (q : X × AddCircle p) :
    iteratedPartitionLabel (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
        (fun q ↦ (a q.1, arcIndex N (circlePos q.2))) L q =
      fun i ↦ (iteratedPartitionLabel T a L q.1 i,
        arcIndex N (circlePos q.2 + circlePos (birkhoffSum T f i q.1))) := by
  funext i
  rw [iteratedPartitionLabel_apply, iterate_skewProduct, circlePos_add, arcIndex_fract,
    iteratedPartitionLabel_apply]

/-- The finite label of the base recording the itinerary of `a` and the approximations from above,
by multiples of `1 / (M + 1)`, of the first `L` translations along the orbit. -/
private noncomputable def approxLabel (T : X → X) (f : X → AddCircle p) (a : X → ι) (L M : ℕ)
    (x : X) : (Fin L → ι) × (Fin L → Fin (M + 2)) :=
  (iteratedPartitionLabel T a L x, fun i ↦ roundUp M (circlePos (birkhoffSum T f i x)))

/-- The itinerary of the label `(a x, arc of z)` computed from the approximate translations. -/
private noncomputable def approxItinerary (T : X → X) (f : X → AddCircle p) (a : X → ι)
    (N L M : ℕ) (q : X × AddCircle p) (i : Fin L) : ι × ZMod N :=
  ((approxLabel T f a L M q.1).1 i,
    arcIndex N (circlePos q.2 + (((approxLabel T f a L M q.1).2 i : ℕ) : ℝ) / ((M : ℝ) + 1)))

/-- At each point the approximate itinerary is eventually the true one. -/
private theorem eventually_iteratedPartitionLabel_eq_approxItinerary (a : X → ι) (N L : ℕ)
    (q : X × AddCircle p) :
    ∀ᶠ M in atTop, iteratedPartitionLabel (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
      (fun q ↦ (a q.1, arcIndex N (circlePos q.2))) L q = approxItinerary T f a N L M q := by
  have hi (i : Fin L) := (tendsto_nhdsWithin_iff.2
    ⟨((tendsto_roundUp (Ico_subset_Icc_self (circlePos_mem _))).mono_right
      nhdsWithin_le_nhds).const_add (circlePos q.2),
      ((tendsto_roundUp (Ico_subset_Icc_self (circlePos_mem _))).eventually
        self_mem_nhdsWithin).mono fun _ hM ↦ add_le_add_right hM _⟩).eventually
    (eventually_arcIndex_eq N (circlePos q.2 + circlePos (birkhoffSum T f i q.1)))
  filter_upwards [eventually_all.2 hi] with M hM
  rw [iteratedPartitionLabel_circleExtension]
  funext i
  rw [approxItinerary, approxLabel, hM i]

variable [MeasurableSpace X] {ρ : Measure (X × AddCircle p)}

private theorem measurable_approxLabel [MeasurableSpace ι] {a : X → ι} (hT : Measurable T)
    (hf : Measurable f) (ha : Measurable a) (L M : ℕ) : Measurable (approxLabel T f a L M) :=
  (measurable_iteratedPartitionLabel hT ha L).prodMk (.of_eval fun _ ↦
    (measurable_roundUp M).comp (measurable_circlePos.comp
      (Finset.measurable_sum _ fun j _ ↦ hf.comp (hT.iterate j))))

private theorem measurable_approxItinerary [MeasurableSpace ι] {a : X → ι} (hT : Measurable T)
    (hf : Measurable f) (ha : Measurable a) (N L M : ℕ) :
    Measurable (approxItinerary T f a N L M) := by
  have hc := (measurable_approxLabel hT hf ha L M).comp
    (measurable_fst : Measurable (Prod.fst : X × AddCircle p → X))
  exact .of_eval fun i ↦ ((measurable_pi_apply i).comp hc.fst).prodMk <|
    (measurable_arcIndex N).comp <| (measurable_circlePos.comp measurable_snd).add <|
      (measurable_of_countable fun j : Fin (M + 2) ↦ ((j : ℕ) : ℝ) / ((M : ℝ) + 1)).comp <|
        (measurable_pi_apply i).comp hc.snd

/-- The true and the approximate itineraries differ on a set whose measure tends to zero. -/
private theorem tendsto_measureReal_iteratedPartitionLabel_ne_approxItinerary [IsFiniteMeasure ρ]
    (hT : Measurable T) (hf : Measurable f) [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a) (N L : ℕ) [NeZero N] :
    Tendsto (fun M ↦ ρ.real {q | iteratedPartitionLabel
      (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
      (fun q ↦ (a q.1, arcIndex N (circlePos q.2))) L q ≠ approxItinerary T f a N L M q})
      atTop (𝓝 0) := by
  have hG : Measurable fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2) := by fun_prop
  have hξ : Measurable fun q : X × AddCircle p ↦ (a q.1, arcIndex N (circlePos q.2)) :=
    (ha.comp measurable_fst).prodMk
      ((measurable_arcIndex N).comp (measurable_circlePos.comp measurable_snd))
  have h := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ρ (A := ∅)
    (fun M ↦ (measurableSet_eq_fun (measurable_iteratedPartitionLabel hG hξ L)
      (measurable_approxItinerary hT hf ha N L M)).compl)
    (fun q ↦ (eventually_iteratedPartitionLabel_eq_approxItinerary (T := T) (f := f) a N L q).mono
      fun M hM ↦ by simp [hM])
  rw [measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- For a given label of the base, the approximate itinerary takes few values. -/
private theorem conditionalPartitionEntropy_approxItinerary_le [IsProbabilityMeasure ρ]
    (hT : Measurable T) (hf : Measurable f) [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a) (N L M : ℕ) :
    conditionalPartitionEntropy ρ (approxItinerary T f a N L M)
      (approxLabel T f a L M ∘ Prod.fst) ≤ ENNReal.ofReal (Real.log (L * N + 1 : ℕ)) := by
  classical
  refine conditionalPartitionEntropy_le_ofReal_log_card (by simp)
    (measurable_approxItinerary hT hf ha N L M)
    ((measurable_approxLabel hT hf ha L M).comp measurable_fst) _ fun j ↦ ?_
  obtain ⟨s, hs, hmem⟩ := exists_finset_arcIndex N fun i ↦ ((j.2 i : ℕ) : ℝ) / ((M : ℝ) + 1)
  refine ⟨s.image fun w i ↦ (j.1 i, w i), Finset.card_image_le.trans hs, ?_⟩
  rintro q rfl
  exact Finset.mem_image.2 ⟨_, hmem _ (circlePos_mem q.2), rfl⟩

/-- The main estimate: for a finite label `a` of the base and the partition of the circle into `N`
arcs, `L` times the entropy rate is at most `L * h(T) + log (L * N + 1)`. -/
private theorem mul_partitionEntropyRate_circleExtension_le [IsProbabilityMeasure ρ]
    (hT : Measurable T) (hf : Measurable f)
    (hG : MeasurePreserving (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2)) ρ ρ)
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a)
    (N L : ℕ) [NeZero N] :
    L * partitionEntropyRate ρ (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
        (fun q ↦ (a q.1, arcIndex N (circlePos q.2))) ≤
      L * measureEntropy (ρ.map Prod.fst) T + ENNReal.ofReal (Real.log (L * N + 1 : ℕ)) := by
  classical
  set G : X × AddCircle p → X × AddCircle p := fun q ↦ (T q.1, f q.1 + q.2)
  set ξ : X × AddCircle p → ι × ZMod N := fun q ↦ (a q.1, arcIndex N (circlePos q.2))
  have hξ : Measurable ξ := (ha.comp measurable_fst).prodMk
    ((measurable_arcIndex N).comp (measurable_circlePos.comp measurable_snd))
  have hξL := measurable_iteratedPartitionLabel hG.measurable hξ L
  have hη := measurable_approxItinerary hT hf ha N L
  have hc := measurable_approxLabel hT hf ha L
  have hfst : IsFactorMap Prod.fst G T ρ (ρ.map Prod.fst) :=
    .of_semiconj (measurable_fst.measurePreserving ρ) fun _ ↦ rfl
  have hbound (M : ℕ) : L * partitionEntropyRate ρ G ξ ≤ L * measureEntropy (ρ.map Prod.fst) T +
      (countablePartitionEntropy ρ
          (mismatchLabel (iteratedPartitionLabel G ξ L) (approxItinerary T f a N L M)) +
        ENNReal.ofReal (Real.log (L * N + 1 : ℕ))) :=
    (hfst.mul_partitionEntropyRate_le hG hT hξ (hc M) L).trans <| add_le_add le_rfl <|
      (conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel_add hξL (hη M)
        ((hc M).comp measurable_fst)).trans
          (add_le_add le_rfl (conditionalPartitionEntropy_approxItinerary_le hT hf ha N L M))
  have := (tendsto_const_nhds (x := (L : ℝ≥0∞) * measureEntropy (ρ.map Prod.fst) T)).add
    ((tendsto_countablePartitionEntropy_mismatchLabel hξL hη
      (tendsto_measureReal_iteratedPartitionLabel_ne_approxItinerary (ρ := ρ)
        hT hf ha N L)).add_const (ENNReal.ofReal (Real.log (L * N + 1 : ℕ))))
  rw [zero_add] at this
  exact ge_of_tendsto' this hbound

/-- The entropy rate of a finite label `a` of the base together with the partition of the circle
into `N` arcs is at most the entropy of the base. -/
private theorem partitionEntropyRate_circleExtension_le [IsProbabilityMeasure ρ]
    (hT : Measurable T) (hf : Measurable f)
    (hG : MeasurePreserving (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2)) ρ ρ)
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a)
    (N : ℕ) [hN : NeZero N] :
    partitionEntropyRate ρ (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
        (fun q ↦ (a q.1, arcIndex N (circlePos q.2))) ≤ measureEntropy (ρ.map Prod.fst) T := by
  have hlim : Tendsto (fun L : ℕ ↦ measureEntropy (ρ.map Prod.fst) T +
      N * (ENNReal.ofReal (Real.log ((L * N : ℕ) + 1)) / (L * N : ℕ))) atTop
        (𝓝 (measureEntropy (ρ.map Prod.fst) T + N * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal_log_add_one_div_natCast_atTop.comp
        (tendsto_id.atTop_mul_const' (NeZero.pos N))) (.inr (ENNReal.natCast_ne_top N)))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hLt := ENNReal.natCast_ne_top L
  refine (ENNReal.mul_le_mul_iff_right hL0 hLt).1
    ((mul_partitionEntropyRate_circleExtension_le hT hf hG ha N L).trans_eq ?_)
  rw [mul_add, ← mul_assoc, ← Nat.cast_mul, ENNReal.mul_div_cancel (by simp [hL.ne', hN.out])
    (ENNReal.natCast_ne_top _)]
  push_cast
  rfl

/-- The sigma-algebra generated by the base and the arcs of length `p / 2 ^ k`. -/
private noncomputable abbrev arcSigma (X : Type*) [MeasurableSpace X] (p : ℝ) [Fact (0 < p)]
    (k : ℕ) : MeasurableSpace (X × AddCircle p) :=
  .comap (fun q ↦ (q.1, arcIndex (2 ^ k) (circlePos q.2))) inferInstance

private theorem measurable_fst_arcSigma (k : ℕ) :
    Measurable[arcSigma X p k] fun q : X × AddCircle p ↦ q.1 :=
  (comap_measurable fun q : X × AddCircle p ↦ (q.1, arcIndex (2 ^ k) (circlePos q.2))).fst

private theorem measurable_arcIndex_arcSigma (k : ℕ) :
    Measurable[arcSigma X p k] fun q : X × AddCircle p ↦ arcIndex (2 ^ k) (circlePos q.2) :=
  (comap_measurable fun q : X × AddCircle p ↦ (q.1, arcIndex (2 ^ k) (circlePos q.2))).snd

private theorem arcSigma_le (k : ℕ) :
    arcSigma X p k ≤ (inferInstance : MeasurableSpace (X × AddCircle p)) :=
  (measurable_fst.prodMk ((measurable_arcIndex _).comp
    (measurable_circlePos.comp measurable_snd))).comap_le

private theorem monotone_arcSigma : Monotone (arcSigma X p) :=
  monotone_nat_of_le_succ fun k ↦ by
    have h : MeasurableSpace.comap (fun q : X × AddCircle p ↦ arcIndex (2 ^ k) (circlePos q.2))
        inferInstance ≤ arcSigma X p (k + 1) := by
      have h₁ := MeasurableSpace.comap_mono (g := (Prod.snd : X × AddCircle p → AddCircle p))
        (comap_arcIndex_le_succ (p := p) k)
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp] at h₁
      exact h₁.trans (measurable_arcIndex_arcSigma (k + 1)).comap_le
    exact ((measurable_fst_arcSigma (k + 1)).prodMk
      ((comap_measurable _).mono h le_rfl)).comap_le

/-- The base and the dyadic arcs generate the sigma-algebra of the product. -/
private theorem le_iSup_arcSigma :
    (inferInstance : MeasurableSpace (X × AddCircle p)) ≤ ⨆ k, arcSigma X p k := by
  have hle (k : ℕ) : arcSigma X p k ≤ ⨆ k, arcSigma X p k := le_iSup (arcSigma X p) k
  refine sup_le ((measurable_fst_arcSigma 0).comap_le.trans (hle 0)) ?_
  refine (MeasurableSpace.comap_mono le_comap_circlePos).trans ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine @measurable_of_tendsto_metrizable _ _ (⨆ k, arcSigma X p k) _ _ _ _
    (fun (k : ℕ) (q : X × AddCircle p) ↦
      ((arcIndex (2 ^ k) (circlePos q.2)).val : ℝ) / (2 ^ k : ℕ)) _ (fun k ↦ ?_)
    (tendsto_pi_nhds.2 fun q ↦ tendsto_val_arcIndex (circlePos_mem q.2))
  exact ((measurable_of_countable fun i : ZMod (2 ^ k) ↦ (i.val : ℝ) / (2 ^ k : ℕ)).comp
    (measurable_arcIndex_arcSigma k)).mono (hle k) le_rfl

/-- **Entropy of circle extensions.** Let the map `(x, z) ↦ (T x, f x + z)` of `X × AddCircle p`
preserve the probability measure `ρ` (or the zero measure). Its entropy is the entropy of `T` for
the marginal of `ρ` on `X`. -/
theorem measureEntropy_circleExtension [IsZeroOrProbabilityMeasure ρ]
    (hG : MeasurePreserving (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2)) ρ ρ) :
    measureEntropy ρ (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2)) =
      measureEntropy (ρ.map Prod.fst) T := by
  rcases eq_zero_or_isProbabilityMeasure ρ with rfl | _
  · simp
  have hzero : Measurable fun x : X ↦ (x, (0 : AddCircle p)) :=
    measurable_id.prodMk measurable_const
  have hT : Measurable T := measurable_fst.comp (hG.measurable.comp hzero)
  have hf : Measurable f := by
    simpa [comp_def] using measurable_snd.comp (hG.measurable.comp hzero)
  refine le_antisymm ?_ (IsFactorMap.measureEntropy_le
    (.of_semiconj (measurable_fst.measurePreserving ρ) fun _ ↦ rfl) hG.quasiMeasurePreserving hT)
  rw [measureEntropy_eq_iSup_fin hG]
  refine iSup₂_le fun n b ↦ iSup_le fun hb ↦ ?_
  -- Approximate `b` by labels measurable with respect to the base and a dyadic partition into arcs.
  refine partitionEntropyRate_le_of_monotone hG monotone_arcSigma arcSigma_le
    (fun s hs ↦ ⟨s, le_iSup_arcSigma s hs, .rfl⟩) hb fun k b' hb' ↦ ?_
  obtain ⟨q⟩ := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty (Fin n) := ⟨b' q⟩
  obtain ⟨b'', hb'', rfl⟩ := hb'.exists_eq_measurable_comp
  -- A label of `X × ZMod (2 ^ k)` is read off a finite label of `X` and the arc.
  have ha : Measurable fun (x : X) (i : ZMod (2 ^ k)) ↦ b'' (x, i) :=
    .of_eval fun i ↦ hb''.comp (measurable_id.prodMk measurable_const)
  exact (partitionEntropyRate_comp_le _ _ fun u : (ZMod (2 ^ k) → Fin n) × ZMod (2 ^ k) ↦
    u.1 u.2).trans (partitionEntropyRate_circleExtension_le hT hf hG ha (2 ^ k))

/-- A circle extension of a map preserving an s-finite measure `μ` preserves the product of `μ` with
the Haar probability of the circle. -/
theorem measurePreserving_circleExtension {μ : Measure X} [SFinite μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    MeasurePreserving (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
      (μ.prod AddCircle.haarAddCircle) (μ.prod AddCircle.haarAddCircle) :=
  hT.skew_product (g := fun x z ↦ f x + z) (by fun_prop)
    (.of_forall fun x ↦ (measurePreserving_add_left _ (f x)).map_eq)

/-- **Entropy of circle extensions, for a product measure.** If `T` preserves the probability
measure `μ`, the map `(x, z) ↦ (T x, f x + z)` of `X × AddCircle p` has entropy `h_μ(T)` for the
product of `μ` with the Haar probability of the circle. -/
theorem measureEntropy_circleExtension_prod {μ : Measure X} [IsZeroOrProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    measureEntropy (μ.prod AddCircle.haarAddCircle)
      (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2)) = measureEntropy μ T := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  rw [measureEntropy_circleExtension (measurePreserving_circleExtension hT hf),
    Measure.map_fst_prod, measure_univ, one_smul]

end TauCeti
