/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.CountAbove
import TauCeti.Data.Fin.Tuple.RelativeRank
import TauCeti.Probability.Exchangeability.PermutedPopulation
import TauCeti.Probability.HasLaw

/-!
# The secretary problem with candidates in random order

A permutation of `Fin n` lists the qualities of the candidates in order of arrival, with
larger values better. The observer sees only the number of earlier candidates better than
each new arrival. Every vector of counts with entry `i` between `0` and `i` comes from exactly one
permutation (`TauCeti.existsUnique_perm_card_filter_Iio_lt_eq`).

* `ProbabilityTheory.HasLaw.isRelativeRanks_permQuality` shows that for a uniform permutation
  the observations are independent, with observation `i < n` uniform on `{0, …, i}`.
* `TauCeti.secretaryReward_permQuality_eq_one_iff` identifies the winner for every permutation.
  At any index `i < n` the reward is one exactly when the quality is `n - 1`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, p. 2.2, for
  independence and uniformity of the relative ranks.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {Ω : Type*} {n : ℕ}

/-- The quality process on the sample space of a random permutation `σ`. At each outcome
we read the population `0, …, n - 1` in the order given by `σ`. Padding with zero gives a
process indexed by all natural numbers as required by the rank filtration. -/
def permQuality (σ : Ω → Equiv.Perm (Fin n)) (i : ℕ) : Ω → ℕ :=
  Probability.permutedPopulation Fin.val 0 i ∘ σ

/-- The value at an arbitrary time, including the padding past the horizon. -/
theorem permQuality_apply (σ : Ω → Equiv.Perm (Fin n)) (i : ℕ) (ω : Ω) :
    permQuality σ i ω = if h : i < n then (σ ω ⟨i, h⟩).val else 0 := by
  rw [permQuality, Function.comp_apply, Probability.permutedPopulation_def]

/-- Before the horizon the quality is the corresponding permutation entry. -/
@[simp]
theorem permQuality_of_lt (σ : Ω → Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) (ω : Ω) :
    permQuality σ i ω = (σ ω ⟨i, hi⟩).val := by
  rw [permQuality_apply, dite_eq_left hi]

/-- At a finite index the quality is the value of the permutation entry. -/
@[simp↓]
theorem permQuality_val (σ : Ω → Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    permQuality σ i ω = (σ ω i).val := by
  rw [permQuality_of_lt σ i.isLt, Fin.eta]

/-- The quality is zero from the horizon onwards. -/
@[simp]
theorem permQuality_of_ge (σ : Ω → Equiv.Perm (Fin n)) {i : ℕ} (hi : n ≤ i) (ω : Ω) :
    permQuality σ i ω = 0 := by
  rw [permQuality_apply, dite_eq_right hi.not_gt]

/-- The observed rank of candidate `i` counts the earlier entries of the permutation larger
than its own. -/
@[simp↓]
theorem countAbove_permQuality (σ : Ω → Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    countAbove (permQuality σ) (range i) i ω = #{j ∈ Iio i | σ ω i < σ ω j} := by
  simp [countAbove_range_eq_card, Fin.val_fin_lt]

/-- For any order of arrival the secretary reward is one exactly at the best candidate. -/
@[simp↓]
theorem secretaryReward_permQuality_eq_one_iff (σ : Ω → Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    secretaryReward n (fun j ↦ countAbove (permQuality σ) (range j) j) i ω = 1 ↔
      (σ ω i).val = n - 1 := by
  rw [secretaryReward_countAbove_eq_one_iff, permQuality_val]
  constructor
  · rintro ⟨_, hbefore, hafter⟩
    obtain ⟨j, hj⟩ := (σ ω).surjective ⟨n - 1, by omega⟩
    have hmax : permQuality σ j ω ≤ (σ ω i).val := by
      rcases lt_trichotomy j.val i.val with h | h | h
      · exact hbefore j h
      · rw [h, permQuality_val]
      · exact (hafter j (mem_Ioo.mpr ⟨h, j.isLt⟩)).le
    rw [permQuality_val, hj, Fin.val_mk] at hmax
    omega
  · intro h
    refine ⟨i.isLt, ?_, ?_⟩
    · intro j hj
      rw [permQuality_of_lt σ (hj.trans i.isLt)]
      omega
    · intro j hj
      obtain ⟨hij, hjn⟩ := mem_Ioo.mp hj
      rw [permQuality_of_lt σ hjn]
      have hlt : i < (⟨j, hjn⟩ : Fin n) := Fin.lt_def.mpr hij
      have hne := (σ ω).injective.ne hlt.ne
      omega

variable [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
  {σ : Ω → Equiv.Perm (Fin n)}

/-- A measurable map into the discrete permutation space gives measurable qualities at
every time, so its relative ranks can be used in the natural filtration. -/
@[fun_prop]
theorem _root_.Measurable.permQuality (hσ : Measurable σ) (i : ℕ) :
    Measurable (TauCeti.permQuality σ i) := by
  rw [TauCeti.permQuality]
  exact (Probability.measurable_permutedPopulation _ _ _).comp hσ

/-- For the uniform law on the discrete permutation space, the relative ranks before the
horizon are independent, and candidate `i < n` has rank uniform on `{0, …, i}`. This includes
the empty family. -/
theorem _root_.ProbabilityTheory.HasLaw.isRelativeRanks_permQuality
    (hσ : HasLaw σ (uniformOn Set.univ) μ) :
    IsRelativeRanks μ n fun i ↦ countAbove (permQuality σ) (range i) i := by
  -- Keep the bounds in the coordinate types so that the range is the whole product.
  let r : Equiv.Perm (Fin n) → (i : Fin n) → Fin (i.val + 1) := fun τ i ↦
    ⟨#{j ∈ Iio i | τ i < τ j}, Nat.lt_succ_of_le (card_filter_Iio_lt_le τ i)⟩
  have hr : Function.Bijective r := by
    refine (Function.bijective_iff_existsUnique _).2 fun a ↦ ?_
    simpa only [r, funext_iff, Fin.ext_iff] using
      existsUnique_perm_card_filter_Iio_lt_eq (r := fun i ↦ (a i).val)
        (fun i ↦ Nat.le_of_lt_succ (a i).isLt)
  have hlaw := hσ.fun_comp_uniformOn r
  rw [hr.bijOn_univ.map_uniformOn, Probability.uniformOn_univ_pi] at hlaw
  obtain ⟨hind, hmarg⟩ := Probability.hasLaw_pi_iff.mp hlaw
  constructor
  · simp_rw [fun i : Fin n ↦ funext (countAbove_permQuality σ i)]
    simpa only [Function.comp_def, r] using
      hind.comp (fun i ↦ Fin.val) (fun _ ↦ measurable_of_countable _)
  · intro i hi k hk
    let a : Fin (i + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hm := (hmarg ⟨i, hi⟩).measure_eq (p := fun b ↦ b = a) (measurableSet_singleton a)
    rw [uniformOn_univ, Set.ofPred_eq_eq_singleton, Measure.count_singleton, one_div] at hm
    simpa only [countAbove_permQuality σ ⟨i, hi⟩, Fin.ext_iff, a, r, Fin.val_mk,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hm

end TauCeti
