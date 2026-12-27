/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Filter.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Dynamics.Ergodic.Action.Mixing

import TauCeti.Data.Fin.PartialProd

/-!
# Mixing of higher order for a map

Let `T` preserve a probability measure `μ`. For `k : ℕ`, `T` is *mixing of order `k`*
(`TauCeti.IsMixingOfOrder T μ k`) when for all measurable `A₀, …, A_k`,

`μ.real (⋂ i, T^[n_i] ⁻¹' A_i) → ∏ i, μ.real A_i`

as `n_0 = 0` and the gaps `n_(i+1) - n_i` all tend to infinity. The times are the partial sums
`n_i = Fin.partialSum g i` of a gap vector `g : Fin k → ℕ`, and the limit is taken along the
product `Filter.pi (fun _ ↦ atTop)` of the `atTop` filters on the gaps. Order `1` is strong
mixing, `TauCeti.MixingAlong` for the iterates of `T` along `atTop`
(`TauCeti.isMixingOfOrder_one_iff`), and order `0` holds for every measure-preserving map.
Mixing of order `k + 1` implies mixing of order `k` (`TauCeti.IsMixingOfOrder.of_succ`), so the
orders form a decreasing chain of conditions (`TauCeti.IsMixingOfOrder.mono`).

## Main definitions

* `TauCeti.IsMixingOfOrder T μ k`: `T` preserves `μ` and is mixing of order `k`.

## Main results

* `TauCeti.isMixingOfOrder_zero_iff`: order `0` is measure preservation.
* `TauCeti.IsMixingOfOrder.zero_measure`: every measurable map is mixing of every order for the zero
  measure.
* `TauCeti.isMixingOfOrder_one_iff`: order `1` is strong mixing.
* `TauCeti.IsMixingOfOrder.of_succ`, `TauCeti.IsMixingOfOrder.mono`: for a probability measure,
  mixing of order `m` implies mixing of every order `k ≤ m`.
* `TauCeti.IsMixingOfOrder.measure_univ_eq_zero_or_one`, `TauCeti.IsMixingOfOrder.ergodic`: on a
  finite measure space, mixing of any positive order forces total mass `0` or `1` and implies
  ergodicity.
* `TauCeti.IsMixingOfOrder.iterate`: every positive iterate of a map mixing of order `k` is mixing
  of order `k`.
* `TauCeti.isMixingOfOrder_one_of_isPiSystem`, `TauCeti.isMixingOfOrder_one_of_monotone_iSup`:
  π-system and directed monotone-σ-algebra criteria for strong mixing.
-/

public section

namespace TauCeti

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {k : ℕ}

/-- A measure-preserving map `T` is *mixing of order `k`* if for all measurable sets
`A₀, …, A_k`, the measure of `⋂ i, T^[n_i] ⁻¹' A_i` tends to `∏ i, μ.real A_i` as `n_0 = 0` and
the gaps `n_(i+1) - n_i` tend to infinity. The times are the partial sums
`n_i = Fin.partialSum g i` of the gap vector `g : Fin k → ℕ`, along the product of the `atTop`
filters on the gaps. -/
structure IsMixingOfOrder (T : X → X) (μ : Measure X) (k : ℕ) : Prop
    extends MeasurePreserving T μ μ where
  /-- The correlations of `k + 1` measurable sets at times with gaps tending to infinity tend to
  the product of their measures. -/
  tendsto_measureReal_iInter : ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, MeasurableSet (A i)) →
    Tendsto (fun g : Fin k → ℕ ↦ μ.real (⋂ i, T^[Fin.partialSum g i] ⁻¹' A i))
      (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, μ.real (A i)))

/-- Every measure-preserving map is mixing of order `0`. -/
@[simp]
theorem isMixingOfOrder_zero_iff : IsMixingOfOrder T μ 0 ↔ MeasurePreserving T μ μ := by
  refine ⟨fun h ↦ h.toMeasurePreserving, fun h ↦ ⟨h, fun A _ ↦ ?_⟩⟩
  have hA (g : Fin 0 → ℕ) : μ.real (⋂ i, T^[Fin.partialSum g i] ⁻¹' A i) = ∏ i, μ.real (A i) := by
    have : ⋂ i, T^[Fin.partialSum g i] ⁻¹' A i = A 0 := by
      ext x
      simp [Fin.forall_fin_one]
    rw [this, Fin.prod_univ_one]
  simp only [hA]
  exact tendsto_const_nhds

/-- Every measurable map is mixing of every order for the zero measure. -/
theorem IsMixingOfOrder.zero_measure {T : X → X} (hT : Measurable T) (k : ℕ) :
    IsMixingOfOrder T (0 : Measure X) k where
  measurable := hT
  map_eq := Measure.map_zero T
  tendsto_measureReal_iInter A _ := by simp

/-- **Order one is strong mixing.** `T` is mixing of order `1` exactly when it preserves `μ` and
the action of its iterates is mixing along `atTop`, that is,
`μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B` for all measurable `A`, `B`
(`TauCeti.mixingAlong_iterateMulAct_iff`). -/
theorem isMixingOfOrder_one_iff : IsMixingOfOrder T μ 1 ↔ MeasurePreserving T μ μ ∧
    MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop) := by
  rw [mixingAlong_iterateMulAct_iff]
  have hpi : (Filter.pi fun _ : Fin 1 ↦ (atTop : Filter ℕ)) = comap (fun g ↦ g 0) atTop := by
    simp only [Filter.pi, iInf_unique, Fin.default_eq_zero]
  have hset (A : Fin 2 → Set X) (g : Fin 1 → ℕ) :
      ⋂ i, T^[Fin.partialSum g i] ⁻¹' A i = A 0 ∩ T^[g 0] ⁻¹' A 1 := by
    ext x
    simp [Fin.forall_fin_two]
  have htend {F : ℕ → ℝ} {y : ℝ} :
      Tendsto (fun g : Fin 1 → ℕ ↦ F (g 0)) (Filter.pi fun _ ↦ atTop) (𝓝 y) ↔
        Tendsto F atTop (𝓝 y) := by
    rw [hpi]
    exact tendsto_comap'_iff (by
      rw [Set.range_eq_univ.2 fun n ↦ ⟨fun _ ↦ n, rfl⟩]
      exact univ_mem)
  constructor
  · rintro ⟨hT, h⟩
    refine ⟨hT, fun A B hA hB ↦ ?_⟩
    have := h (A := ![A, B]) (Fin.forall_fin_two.2 ⟨hA, hB⟩)
    rw [Fin.prod_univ_two] at this
    simp only [hset, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact htend.1 this
  · rintro ⟨hT, h⟩
    refine ⟨hT, fun A hA ↦ ?_⟩
    rw [Fin.prod_univ_two]
    simp only [hset]
    exact htend.2 (h (hA 0) (hA 1))

/-- **Order one is convergence of correlations.** `T` is mixing of order `1` exactly when it
preserves `μ` and `μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B` for all measurable `A`, `B`. -/
theorem isMixingOfOrder_one_iff_tendsto : IsMixingOfOrder T μ 1 ↔ MeasurePreserving T μ μ ∧
    ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
  rw [isMixingOfOrder_one_iff, mixingAlong_iterateMulAct_iff]

/-- **Strong mixing of one element of an action.** The map `x ↦ m • x` of an action preserving `μ`
is strongly mixing exactly when the action is mixing along the powers `m ^ n` as `n → ∞`. -/
@[to_additive isMixingOfOrder_one_vadd_iff /-- **Strong mixing of one element of an additive
action.** The map `x ↦ m +ᵥ x` of an additive action preserving `μ` is strongly mixing exactly when
the action is mixing along the multiples `n • m` as `n → ∞`. -/]
theorem isMixingOfOrder_one_smul_iff {M : Type*} [Monoid M] [MulAction M X]
    [MeasurableConstSMul M X] [SMulInvariantMeasure M X μ] (m : M) :
    IsMixingOfOrder (m • · : X → X) μ 1 ↔ MixingAlong M X μ (map (fun n : ℕ ↦ m ^ n) atTop) := by
  rw [isMixingOfOrder_one_iff_tendsto, and_iff_right (measurePreserving_smul m μ)]
  simp only [mixingAlong_iff, tendsto_map'_iff, Function.comp_def, smul_iterate]

/-- **Order `k + 1` implies order `k`.** For a probability measure, mixing of order `k + 1`
implies mixing of order `k`. -/
theorem IsMixingOfOrder.of_succ [IsProbabilityMeasure μ] (h : IsMixingOfOrder T μ (k + 1)) :
    IsMixingOfOrder T μ k := by
  rcases k with _ | k
  · exact isMixingOfOrder_zero_iff.2 h.toMeasurePreserving
  refine ⟨h.toMeasurePreserving, fun A hA ↦ ?_⟩
  -- Extend the gap vector by repeating its first gap, and the sets by the whole space.
  let φ : (Fin (k + 1) → ℕ) → Fin (k + 2) → ℕ := fun g ↦ Fin.snoc g (g 0)
  have hφ : Tendsto φ (Filter.pi fun _ ↦ atTop) (Filter.pi fun _ ↦ atTop) := by
    refine tendsto_pi.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa [φ] using tendsto_eval_pi (fun _ : Fin (k + 1) ↦ (atTop : Filter ℕ)) 0
    | cast i => simpa [φ] using tendsto_eval_pi (fun _ : Fin (k + 1) ↦ (atTop : Filter ℕ)) i
  have hA' : ∀ i, MeasurableSet ((Fin.snoc A Set.univ : Fin (k + 3) → Set X) i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hA i
  have key := (h.tendsto_measureReal_iInter hA').comp hφ
  have hset (g : Fin (k + 1) → ℕ) :
      ⋂ i, T^[Fin.partialSum (φ g) i] ⁻¹' (Fin.snoc A Set.univ : Fin (k + 3) → Set X) i =
        ⋂ i, T^[Fin.partialSum g i] ⁻¹' A i := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    rw [Fin.forall_fin_succ']
    simp [φ, ← Fin.partialSum_init, Fin.init_snoc]
  rw [Fin.prod_univ_castSucc] at key
  simp only [Function.comp_def, hset, Fin.snoc_castSucc, Fin.snoc_last, probReal_univ,
    mul_one] at key
  exact key

/-- **Lower orders.** For a probability measure, mixing of order `m` implies mixing of every
order `k ≤ m`. -/
theorem IsMixingOfOrder.mono [IsProbabilityMeasure μ] {m : ℕ} (h : IsMixingOfOrder T μ m)
    (hkm : k ≤ m) : IsMixingOfOrder T μ k := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih h.of_succ

/-- On a finite measure space, mixing of any positive order forces the total mass to be `0` or
`1`. -/
theorem IsMixingOfOrder.measure_univ_eq_zero_or_one [IsFiniteMeasure μ]
    (h : IsMixingOfOrder T μ (k + 1)) : μ Set.univ = 0 ∨ μ Set.univ = 1 := by
  have hlim := h.tendsto_measureReal_iInter (A := fun _ : Fin (k + 2) ↦ Set.univ)
    fun _ ↦ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.iInter_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hlim
  have hpow : (μ.real Set.univ) ^ (k + 2) = μ.real Set.univ :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have h01 : μ.real Set.univ = 0 ∨ μ.real Set.univ = 1 := by
    rcases eq_or_ne (μ.real Set.univ) 0 with h0 | hne
    · exact Or.inl h0
    · refine Or.inr ((pow_eq_one_iff_of_nonneg measureReal_nonneg (Nat.succ_ne_zero k)).mp ?_)
      exact mul_left_cancel₀ hne (by rw [← pow_succ', hpow, mul_one])
  exact h01.imp (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    fun h1 ↦ (ENNReal.toReal_eq_one_iff _).mp (measureReal_def (μ := μ) _ ▸ h1)

/-- **Mixing implies ergodicity.** Every map mixing of any positive order on a finite measure space
is ergodic. -/
theorem IsMixingOfOrder.ergodic [IsFiniteMeasure μ] (h : IsMixingOfOrder T μ (k + 1)) :
    Ergodic T μ := by
  rcases h.measure_univ_eq_zero_or_one with h0 | h1
  · rw [Measure.measure_univ_eq_zero.mp h0]
    exact Ergodic.of_preimage_eq (Measure.measure_univ_eq_zero.mp h0 ▸ h.toMeasurePreserving)
      fun _ _ _ ↦ by simp
  · have : IsProbabilityMeasure μ := ⟨h1⟩
    obtain ⟨hT, hmix⟩ := isMixingOfOrder_one_iff.mp (h.mono (Nat.succ_pos k))
    have : SMulInvariantMeasure (IterateMulAct T) X μ := hT.smulInvariantMeasure_iterateMulAct
    exact (ergodicSMul_iterateMulAct hT.measurable).mp hmix.ergodicSMul

/-- Every positive iterate of a map mixing of order `k` is mixing of order `k`. -/
theorem IsMixingOfOrder.iterate (h : IsMixingOfOrder T μ k) {m : ℕ} (hm : m ≠ 0) :
    IsMixingOfOrder (T^[m]) μ k := by
  refine ⟨h.toMeasurePreserving.iterate m, fun A hA ↦ ?_⟩
  have hφ : Tendsto (fun g : Fin k → ℕ ↦ fun j ↦ m * g j)
      (Filter.pi fun _ ↦ atTop) (Filter.pi fun _ ↦ atTop) :=
    tendsto_pi.mpr fun j ↦
      (tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun b hb ↦
        le_trans hb (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hm))⟩).comp
        (tendsto_eval_pi _ j)
  refine ((h.tendsto_measureReal_iInter hA).comp hφ).congr fun g ↦ ?_
  have hsum (i : Fin (k + 1)) : Fin.partialSum (fun j ↦ m * g j) i = m * Fin.partialSum g i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialSum_succ, Fin.partialSum_succ, ih, mul_add]
  simp only [Function.comp_def, hsum, ← Function.iterate_mul]

/-- **The π-system test for strong mixing.** On a zero or probability measure space, a
measure-preserving map is mixing of order `1` if correlations converge on a π-system generating
the ambient σ-algebra. -/
theorem isMixingOfOrder_one_of_isPiSystem [IsZeroOrProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {p : Set (Set X)}
    (hgen : ‹MeasurableSpace X› = .generateFrom p) (hp : IsPiSystem p)
    (h : ∀ A ∈ p, ∀ B ∈ p,
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) :
    IsMixingOfOrder T μ 1 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact IsMixingOfOrder.zero_measure hT.measurable 1
  · have := hT.measurable.measurableSMul₂_iterateMulAct
    have : SMulInvariantMeasure (IterateMulAct T) X μ := hT.smulInvariantMeasure_iterateMulAct
    refine isMixingOfOrder_one_iff.mpr ⟨hT, MixingAlong.of_isPiSystem hgen hp fun A hA B hB ↦ ?_⟩
    simpa only [tendsto_map'_iff, Function.comp_def, IterateMulAct.mk_smul] using h A hA B hB

/-- **Directed monotone σ-algebra criterion for strong mixing.** On a finite measure space, if
correlations converge on every level of a directed monotone family `ℱ` of σ-algebras whose supremum
is the ambient σ-algebra (for instance any filtration indexed by `ℕ`, `ℤ`, or `ℝ≥0`), then `T` is
mixing of order `1`. -/
theorem isMixingOfOrder_one_of_monotone_iSup [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {ℱ : ι → MeasurableSpace X} (hmono : Monotone ℱ) (hgen : ⨆ i, ℱ i = ‹MeasurableSpace X›)
    (h : ∀ i A B, MeasurableSet[ℱ i] A → MeasurableSet[ℱ i] B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) :
    IsMixingOfOrder T μ 1 := by
  have huniv : μ Set.univ = 0 ∨ μ Set.univ = 1 := by
    have hlim := h (Classical.arbitrary ι) Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_self] at hlim
    exact (eq_zero_or_one_of_sq_eq_self
      (pow_two (μ.real Set.univ) ▸ tendsto_nhds_unique hlim tendsto_const_nhds)).imp
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      fun h1 ↦ (ENNReal.toReal_eq_one_iff _).mp (measureReal_def (μ := μ) _ ▸ h1)
  have : IsZeroOrProbabilityMeasure μ := ⟨huniv⟩
  refine isMixingOfOrder_one_of_isPiSystem hT
    (hgen.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet ℱ).symm) ?_ ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, hA⟩ _ ⟨_, ⟨j, rfl⟩, hB⟩ _
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact Set.mem_iUnion.mpr ⟨k, (hmono hik _ hA).inter (hmono hjk _ hB)⟩
  · rintro A ⟨_, ⟨i, rfl⟩, hA⟩ B ⟨_, ⟨j, rfl⟩, hB⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact h k A B (hmono hik _ hA) (hmono hjk _ hB)

end TauCeti
