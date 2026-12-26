/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Copula.Basic

/-!
# Invariance of copulas under nondecreasing coordinatewise maps

If `C` is a copula of a probability law `ν` on `ι → ℝ` and each `T i : ℝ → ℝ` is monotone
(nondecreasing), then `C` is also a copula of the pushforward law `ν.map (fun y i ↦ T i (y i))`.
Neither continuity nor strict monotonicity of `T i`, nor continuity of the margins of `ν`, is
required.

The proof follows a direct approximation route:

1. For each `y : ι → ℝ`, the preimage `D i = (T i)⁻¹' (Set.Iic (y i))` is a lower set of `ℝ`,
   hence one of `∅`, `Set.univ`, `Set.Iio a`, or `Set.Iic a`.
2. Every lower set `D` of `ℝ` admits a sequence `x : ℕ → ℝ` whose symmetric differences
   `symmDiff D (Set.Iic (x n))` are antitone, measurable, and have empty intersection (taking
   `-n`, `n`, `a - 1 / (n + 1)`, and `a` in the four cases). Consequently, their measures tend to
   `0` under any finite measure on `ℝ`.
3. For any finite measure `ν` on a finite product space, the difference between the real masses of
   two product boxes is controlled by the sum of the marginal masses of the coordinatewise
   symmetric differences. For a copula `C`, this gives the global `ℓ¹` Lipschitz bound
   `|C.real (Set.Iic u) - C.real (Set.Iic v)| ≤ ∑ i, |u i - v i|`.
4. Approximating each `D i` by `Set.Iic (x n i)` passes Sklar's identity for `ν` at `x n` to the
   limit, yielding Sklar's identity for `ν.map (fun y i ↦ T i (y i))` at `y`.

## Main statements

* `IsLowerSet.eq_empty_or_univ_or_Iio_or_Iic` and
  `Monotone.preimage_Iic_eq_empty_or_univ_or_Iio_or_Iic`: classification of lower sets in a
  conditionally complete linear order and of sublevel sets of monotone functions;
* `MeasureTheory.Measure.exists_tendsto_measure_symmDiff_Iic`,
  `MeasureTheory.Measure.exists_tendsto_measureReal_symmDiff_Iic`, and
  `MeasureTheory.Measure.exists_tendsto_measureReal_Iic`: symmetric-difference approximation of
  lower sets of `ℝ` by closed rays `Set.Iic (x n)`;
* `MeasureTheory.Measure.abs_measureReal_sub_le_measureReal_symmDiff` and
  `MeasureTheory.Measure.abs_measureReal_pi_sub_le`: symmetric-difference Lipschitz bounds for
  finite measures and finite product spaces;
* `TauCeti.IsCopula.abs_measureReal_Iic_sub_le`,
  `TauCeti.IsCopula.lipschitzWith_measureReal_Iic`, and
  `TauCeti.IsCopula.continuous_measureReal_Iic`: global `ℓ¹` Lipschitz bound and continuity of the
  distribution function of a copula;
* `TauCeti.IsCopulaOf.isProbabilityMeasure`: every law admitting a copula is a probability
  measure;
* `TauCeti.IsCopulaOf.map_monotone`: invariance of `IsCopulaOf` under coordinatewise monotone
  maps;
* `TauCeti.isCopulaOf_map_orderIso_iff`, `TauCeti.IsCopulaOf.map_comp_monotone`, and
  `TauCeti.IsCopulaOf.of_hasLaw_monotone`: order-isomorphism equivalence and random-vector forms;
* `TauCeti.IsCopulaOf.map_affine`, `TauCeti.isCopulaOf_map_affine_iff`,
  `TauCeti.IsCopulaOf.map_mul_left`, `TauCeti.isCopulaOf_map_mul_left_iff`,
  `TauCeti.IsCopulaOf.map_add_right`, `TauCeti.isCopulaOf_map_add_right_iff`,
  `TauCeti.IsCopulaOf.map_exp`, `TauCeti.IsCopulaOf.map_arctan`,
  `TauCeti.IsCopulaOf.map_min_right`, `TauCeti.IsCopulaOf.map_floor`, and
  `TauCeti.IsCopulaOf.map_indicator_Ici`: invariance under common coordinatewise transformations.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf); published in *Handbook of Heavy Tailed
  Distributions in Finance*, Elsevier, 2003, pp. 329-384, doi:10.1016/B978-044450896-6.50010-8.
  Thm 2.1, p. 4, for the Lipschitz bound; Thm 2.6, p. 6, for strictly increasing maps and
  continuous margins.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf). Prop 2, p. 6, for continuous increasing maps.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Classification of lower sets -/

/-- Every lower set in a conditionally complete linear order is empty, the whole space, an open
lower ray `Set.Iio a`, or a closed lower ray `Set.Iic a`. -/
theorem IsLowerSet.eq_empty_or_univ_or_Iio_or_Iic {α : Type*}
    [ConditionallyCompleteLinearOrder α] {D : Set α} (hD : IsLowerSet D) :
    D = ∅ ∨ D = univ ∨ (∃ a, D = Iio a) ∨ ∃ a, D = Iic a := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  by_cases huniv : D = univ
  · exact Or.inr (Or.inl huniv)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ D := by
    by_contra h
    push Not at h
    exact huniv (eq_univ_of_forall h)
  have hbdd : BddAbove D := ⟨b, fun x hx ↦ le_of_not_ge fun hbx ↦ hb (hD hbx hx)⟩
  set a := sSup D
  have hIio : Iio a ⊆ D := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hbdd hne).1 hx
    exact hD hxy.le hy
  have hIic : D ⊆ Iic a := fun x hx ↦ le_csSup hbdd hx
  by_cases ha : a ∈ D
  · exact Or.inr (Or.inr (Or.inr ⟨a, Subset.antisymm hIic (hD.Iic_subset ha)⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨a, Subset.antisymm (fun x hx ↦ ?_) hIio⟩))
    exact lt_of_le_of_ne (hIic hx) fun hxa ↦ ha (hxa ▸ hx)

/-- The sublevel set `f ⁻¹' Set.Iic y` of a monotone function from a conditionally complete linear
order is empty, the whole space, an open lower ray, or a closed lower ray. -/
theorem Monotone.preimage_Iic_eq_empty_or_univ_or_Iio_or_Iic {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [Preorder β] {f : α → β} (hf : Monotone f) (y : β) :
    f ⁻¹' Iic y = ∅ ∨ f ⁻¹' Iic y = univ ∨ (∃ a, f ⁻¹' Iic y = Iio a) ∨
      ∃ a, f ⁻¹' Iic y = Iic a :=
  ((IsLowerSet.Iic y).preimage hf).eq_empty_or_univ_or_Iio_or_Iic

/-- Every lower set in a conditionally complete linear order with an order-closed topology is
Borel measurable. -/
theorem IsLowerSet.measurableSet {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {D : Set α} (hD : IsLowerSet D) : MeasurableSet D := by
  rcases hD.eq_empty_or_univ_or_Iio_or_Iic with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
  · exact measurableSet_Iic

/-! ### Symmetric-difference approximation of lower sets on `ℝ` -/

private theorem symmDiff_Iio_Iic_of_lt {a b : ℝ} (h : b < a) :
    symmDiff (Iio a) (Iic b) = Ioo b a := by
  ext t
  simp only [Set.mem_symmDiff, mem_Iio, mem_Iic, mem_Ioo, not_le, not_lt]
  constructor
  · rintro (⟨hta, hbt⟩ | ⟨htb, hat⟩)
    · exact ⟨hbt, hta⟩
    · exact absurd (hat.trans htb) h.not_ge
  · rintro ⟨hbt, hta⟩
    exact Or.inl ⟨hta, hbt⟩

private theorem exists_antitone_symmDiff_Iio_Iic (a : ℝ) :
    ∃ x : ℕ → ℝ, Antitone (fun n ↦ symmDiff (Iio a) (Iic (x n))) ∧
      (∀ n, MeasurableSet (symmDiff (Iio a) (Iic (x n)))) ∧
      (⋂ n, symmDiff (Iio a) (Iic (x n))) = ∅ := by
  have hlt (n : ℕ) : a - 1 / ((n : ℝ) + 1) < a := sub_lt_self a (by positivity)
  refine ⟨fun n ↦ a - 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [symmDiff_Iio_Iic_of_lt (hlt m), symmDiff_Iio_Iic_of_lt (hlt n)]
    refine Ioo_subset_Ioo_left (sub_le_sub_left ?_ a)
    gcongr
  · intro n
    rw [symmDiff_Iio_Iic_of_lt (hlt n)]
    exact measurableSet_Ioo
  · refine eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
    have h0 := mem_iInter.1 ht 0
    rw [symmDiff_Iio_Iic_of_lt (hlt 0)] at h0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h0.2)
    have htn := mem_iInter.1 ht n
    rw [symmDiff_Iio_Iic_of_lt (hlt n)] at htn
    linarith [htn.1]

/-- Every lower set `D` of `ℝ` admits a sequence `x : ℕ → ℝ` whose symmetric differences
`symmDiff D (Set.Iic (x n))` are antitone, measurable, and have empty intersection. -/
private theorem exists_antitone_symmDiff_Iic_iInter_empty {D : Set ℝ} (hD : IsLowerSet D) :
    ∃ x : ℕ → ℝ, Antitone (fun n ↦ symmDiff D (Iic (x n))) ∧
      (∀ n, MeasurableSet (symmDiff D (Iic (x n)))) ∧
      (⋂ n, symmDiff D (Iic (x n))) = ∅ := by
  rcases hD.eq_empty_or_univ_or_Iio_or_Iic with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨fun n ↦ -(n : ℝ), ?_, fun n ↦ ?_, ?_⟩
    · intro m n hmn t ht
      simp only [← bot_eq_empty, bot_symmDiff, mem_Iic] at ht ⊢
      exact ht.trans (neg_le_neg (Nat.cast_le.2 hmn))
    · simp only [← bot_eq_empty, bot_symmDiff]
      exact measurableSet_Iic
    · refine eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-t)
      have htn := mem_iInter.1 ht n
      simp only [← bot_eq_empty, bot_symmDiff, mem_Iic] at htn
      linarith
  · have huniv (n : ℕ) : symmDiff univ (Iic (n : ℝ)) = Ioi (n : ℝ) := by
      ext t
      simp [Set.mem_symmDiff]
    refine ⟨fun n ↦ (n : ℝ), ?_, fun n ↦ ?_, ?_⟩
    · intro m n hmn t ht
      dsimp only at ht ⊢
      rw [huniv] at ht ⊢
      exact (Nat.cast_le.2 hmn).trans_lt ht
    · rw [huniv]
      exact measurableSet_Ioi
    · refine eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt t
      have htn := mem_iInter.1 ht n
      rw [huniv] at htn
      exact htn.not_ge hn.le
  · exact exists_antitone_symmDiff_Iio_Iic a
  · exact ⟨fun _ ↦ a, fun _ _ _ ↦ by simp, fun _ ↦ by simp, by ext t; simp⟩

namespace MeasureTheory.Measure

/-- For any finite measure `μ` on `ℝ` and any lower set `D` of `ℝ`, there exists a sequence
`x : ℕ → ℝ` such that `μ (symmDiff D (Set.Iic (x n))) → 0`. -/
theorem exists_tendsto_measure_symmDiff_Iic (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : Set ℝ} (hD : IsLowerSet D) :
    ∃ x : ℕ → ℝ, Tendsto (fun n ↦ μ (symmDiff D (Iic (x n)))) atTop (𝓝 0) := by
  obtain ⟨x, hanti, hmeas, hempty⟩ := exists_antitone_symmDiff_Iic_iInter_empty hD
  refine ⟨x, ?_⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hmeas n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top μ _⟩
  simpa [Function.comp_def, hempty] using ht

/-- For any measure `μ` on `ℝ` and any lower set `D` of `ℝ`, there exists a sequence
`x : ℕ → ℝ` such that `μ.real (symmDiff D (Set.Iic (x n))) → 0`.

In `ℝ≥0∞`, finiteness of `μ` is required (`exists_tendsto_measure_symmDiff_Iic`); for the
real-valued measure, sets of infinite measure have `μ.real = 0`, so no finiteness assumption is
needed. -/
theorem exists_tendsto_measureReal_symmDiff_Iic (μ : Measure ℝ)
    {D : Set ℝ} (hD : IsLowerSet D) :
    ∃ x : ℕ → ℝ, Tendsto (fun n ↦ μ.real (symmDiff D (Iic (x n)))) atTop (𝓝 0) := by
  obtain ⟨x, hanti, hmeas, hempty⟩ := exists_antitone_symmDiff_Iic_iInter_empty hD
  refine ⟨x, ?_⟩
  by_cases hfin : ∃ N, μ (symmDiff D (Iic (x N))) ≠ ⊤
  · have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hmeas n).nullMeasurableSet)
      hanti hfin
    rw [hempty, measure_empty] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  · push Not at hfin
    simp [measureReal_def, hfin]

/-- The difference between the real masses of two arbitrary sets under a finite measure is at most
the real mass of their symmetric difference. Neither set need be measurable. -/
theorem abs_measureReal_sub_le_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) :
    |μ.real A - μ.real B| ≤ μ.real (symmDiff A B) := by
  have hstep (S T : Set α) : μ.real S - μ.real T ≤ μ.real (symmDiff S T) := by
    have hsub : S ⊆ T ∪ symmDiff S T := fun x hx ↦ by
      by_cases hxT : x ∈ T
      · exact Or.inl hxT
      · exact Or.inr (Or.inl ⟨hx, hxT⟩)
    have hle : μ.real S ≤ μ.real T + μ.real (symmDiff S T) :=
      (measureReal_mono hsub).trans (measureReal_union_le T (symmDiff S T))
    linarith
  exact abs_sub_le_iff.2 ⟨hstep A B, by rw [symmDiff_comm]; exact hstep B A⟩

/-- If the real mass of `symmDiff D (s n)` tends to `0` under a finite measure `μ`, then
`μ.real (s n)` tends to `μ.real D`. -/
theorem tendsto_measureReal_of_tendsto_measureReal_symmDiff {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {l : Filter β} {D : Set α} {s : β → Set α}
    (h : Tendsto (fun n ↦ μ.real (symmDiff D (s n))) l (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (s n)) l (𝓝 (μ.real D)) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) h)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact μ.abs_measureReal_sub_le_measureReal_symmDiff D (s n)

/-- For any finite measure `μ` on `ℝ` and any lower set `D` of `ℝ`, there exists a sequence
`x : ℕ → ℝ` whose closed rays approximate `D` in symmetric difference (`μ (D ∆ Iic (x n)) → 0`)
and in real mass (`μ.real (Iic (x n)) → μ.real D`). -/
theorem exists_tendsto_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : Set ℝ} (hD : IsLowerSet D) :
    ∃ x : ℕ → ℝ, Tendsto (fun n ↦ μ (symmDiff D (Iic (x n)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ μ.real (Iic (x n))) atTop (𝓝 (μ.real D)) := by
  obtain ⟨x, hx⟩ := μ.exists_tendsto_measure_symmDiff_Iic hD
  refine ⟨x, hx, μ.tendsto_measureReal_of_tendsto_measureReal_symmDiff ?_⟩
  simpa [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx

end MeasureTheory.Measure

/-! ### Symmetric-difference Lipschitz bounds for products and copulas -/

/-- The symmetric difference of two product boxes lies in the union of the coordinate slabs over
their coordinatewise symmetric differences. -/
theorem Set.symmDiff_univ_pi_subset {ι : Type*} {α : ι → Type*} (A B : ∀ i, Set (α i)) :
    symmDiff (univ.pi A) (univ.pi B) ⊆
      ⋃ i, (fun y : ∀ i, α i ↦ y i) ⁻¹' symmDiff (A i) (B i) := by
  rintro y (⟨hyA, hyB⟩ | ⟨hyB, hyA⟩)
  · simp only [mem_univ_pi] at hyA hyB
    push Not at hyB
    obtain ⟨i, hi⟩ := hyB
    exact mem_iUnion.2 ⟨i, Or.inl ⟨hyA i, hi⟩⟩
  · simp only [mem_univ_pi] at hyA hyB
    push Not at hyA
    obtain ⟨i, hi⟩ := hyA
    exact mem_iUnion.2 ⟨i, Or.inr ⟨hyB i, hi⟩⟩

/-- **Product-box symmetric-difference Lipschitz bound.** For any finite measure `ν` on a finite
product space `∀ i, α i` and any sets `A i, B i ⊆ α i` (not necessarily measurable), the
difference of the box masses is bounded by the sum of the marginal masses of the coordinatewise
symmetric differences. -/
theorem MeasureTheory.Measure.abs_measureReal_pi_sub_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : Measure (∀ i, α i)) [IsFiniteMeasure ν]
    (A B : ∀ i, Set (α i)) :
    |ν.real (univ.pi A) - ν.real (univ.pi B)| ≤
      ∑ i, (ν.map fun y ↦ y i).real (symmDiff (A i) (B i)) := by
  calc |ν.real (univ.pi A) - ν.real (univ.pi B)|
      ≤ ν.real (symmDiff (univ.pi A) (univ.pi B)) :=
        ν.abs_measureReal_sub_le_measureReal_symmDiff _ _
    _ ≤ ν.real (⋃ i, (fun y : ∀ i, α i ↦ y i) ⁻¹' symmDiff (A i) (B i)) :=
        measureReal_mono (Set.symmDiff_univ_pi_subset A B)
    _ ≤ ∑ i, ν.real ((fun y : ∀ i, α i ↦ y i) ⁻¹' symmDiff (A i) (B i)) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, (ν.map fun y ↦ y i).real (symmDiff (A i) (B i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have : IsFiniteMeasure (ν.map fun y : ∀ j, α j ↦ y i) :=
          Measure.isFiniteMeasure_map ν _
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (Measure.le_map_apply (measurable_pi_apply i).aemeasurable _)

namespace TauCeti

variable {ι : Type*}

private theorem symmDiff_Iic_eq_Ioc (a b : ℝ) :
    symmDiff (Iic a) (Iic b) = Ioc (min a b) (max a b) := by
  ext x
  simp only [Set.mem_symmDiff, mem_Iic, mem_Ioc, not_le, min_lt_iff, le_max_iff]
  grind

/-- **Global `ℓ¹` Lipschitz bound for copulas.** For any copula `C` on `ι → ℝ` and any two points
`u, v : ι → ℝ` (not restricted to the unit cube),
`|C.real (Iic u) - C.real (Iic v)| ≤ ∑ i, |u i - v i|`. -/
theorem IsCopula.abs_measureReal_Iic_sub_le [Fintype ι] {C : Measure (ι → ℝ)}
    (hC : IsCopula C) (u v : ι → ℝ) :
    |C.real (Iic u) - C.real (Iic v)| ≤ ∑ i, |u i - v i| := by
  have := hC.isProbabilityMeasure
  have hpi (w : ι → ℝ) : Iic w = univ.pi fun i ↦ Iic (w i) := by
    ext y
    simp [Pi.le_def]
  rw [hpi u, hpi v]
  refine (C.abs_measureReal_pi_sub_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hC.map_eval i, symmDiff_Iic_eq_Ioc]
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) (Ioc (min (u i) (v i)) (max (u i) (v i))) ≤
      ENNReal.ofReal |u i - v i| := by
    calc (volume.restrict (Icc (0 : ℝ) 1)) (Ioc (min (u i) (v i)) (max (u i) (v i)))
        ≤ volume (Ioc (min (u i) (v i)) (max (u i) (v i))) :=
          Measure.restrict_le_self _
      _ = ENNReal.ofReal (max (u i) (v i) - min (u i) (v i)) := Real.volume_Ioc
      _ = ENNReal.ofReal |u i - v i| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  calc (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc (min (u i) (v i)) (max (u i) (v i)))
      ≤ (ENNReal.ofReal |u i - v i|).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    _ = |u i - v i| := ENNReal.toReal_ofReal (abs_nonneg _)

/-- The distribution function `u ↦ C.real (Iic u)` of a copula is globally Lipschitz in the
supremum metric with constant `Fintype.card ι`. -/
theorem IsCopula.lipschitzWith_measureReal_Iic [Fintype ι] {C : Measure (ι → ℝ)}
    (hC : IsCopula C) :
    LipschitzWith (Fintype.card ι : ℝ≥0) fun u : ι → ℝ ↦ C.real (Iic u) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun u v ↦ ?_
  rw [Real.dist_eq]
  calc |C.real (Iic u) - C.real (Iic v)|
      ≤ ∑ i, |u i - v i| := hC.abs_measureReal_Iic_sub_le u v
    _ ≤ ∑ _i : ι, dist u v := Finset.sum_le_sum fun i _ ↦ by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist u v i
    _ = (Fintype.card ι : ℝ≥0) * dist u v := by simp

/-- The distribution function `u ↦ C.real (Iic u)` of a copula is globally continuous. -/
theorem IsCopula.continuous_measureReal_Iic [Finite ι] {C : Measure (ι → ℝ)}
    (hC : IsCopula C) :
    Continuous fun u : ι → ℝ ↦ C.real (Iic u) := by
  have := Fintype.ofFinite ι
  exact hC.lipschitzWith_measureReal_Iic.continuous

/-- Every measure `ν` on `ι → ℝ` that admits a copula is automatically a probability measure: as
`n → ∞`, the marginal distribution functions at `(n, …, n)` tend to `1`, so Sklar's identity and
the lower Fréchet-Hoeffding bound force `ν.real (Iic (fun _ ↦ n)) → 1`, hence `ν univ = 1`. -/
theorem IsCopulaOf.isProbabilityMeasure [Finite ι] {C ν : Measure (ι → ℝ)}
    (h : IsCopulaOf C ν) : IsProbabilityMeasure ν := by
  have := Fintype.ofFinite ι
  have := h.isCopula.isProbabilityMeasure
  let u : ℕ → ι → ℝ := fun n i ↦ cdf (ν.map fun y ↦ y i) (n : ℝ)
  have hu : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 1) :=
    fun i ↦ (tendsto_cdf_atTop _).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n ↦ ∑ i, u n i - ((Fintype.card ι : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : (∑ _i : ι, (1 : ℝ)) - ((Fintype.card ι : ℝ) - 1) = 1 := by simp
    simpa [h1] using
      (tendsto_finsetSum Finset.univ fun i _ ↦ hu i).sub_const ((Fintype.card ι : ℝ) - 1)
  have hreal : Tendsto (fun n : ℕ ↦ ν.real (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · rw [h.measureReal_Iic]
      have hlb := C.frechetLower_le_measureReal_Iic (u n)
      rw [frechetLower_def] at hlb
      have hcdf : ∀ i, cdf (C.map fun y ↦ y i) (u n i) = u n i := fun i ↦
        h.isCopula.cdf_map_eval i ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      simp_rw [hcdf] at hlb
      exact (le_max_left _ _).trans hlb
    · rw [h.measureReal_Iic]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (ν.real (Iic (fun _ : ι ↦ (n : ℝ)))) = ν (Iic (fun _ : ι ↦ (n : ℝ))) := by
    filter_upwards [hreal.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
    have hne : ν (Iic (fun _ : ι ↦ (n : ℝ))) ≠ ⊤ := fun htop ↦ by
      simp [measureReal_def, htop] at hn
    exact ENNReal.ofReal_toReal hne
  have hto1 : Tendsto (fun n : ℕ ↦ ν (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 1) := by
    simpa using ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' hev)
  have hunion : (⋃ n : ℕ, Iic (fun _ : ι ↦ (n : ℝ))) = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨Finset.univ.sup fun i ↦ ⌈y i⌉₊, fun i ↦ ?_⟩
    exact (Nat.le_ceil (y i)).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun j ↦ ⌈y j⌉₊) (Finset.mem_univ i)))
  have hmono : Monotone (fun n : ℕ ↦ Iic (fun _ : ι ↦ (n : ℝ))) :=
    fun _ _ hmn _ hy i ↦ (hy i).trans (Nat.cast_le.2 hmn)
  have htouniv : Tendsto (fun n : ℕ ↦ ν (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 (ν univ)) := by
    simpa [Function.comp_def, hunion] using tendsto_measure_iUnion_atTop (μ := ν) hmono
  exact ⟨tendsto_nhds_unique htouniv hto1⟩

/-! ### Invariance under nondecreasing maps -/

private theorem measureReal_pi_eq_copula_of_isLowerSet [Finite ι] {C ν : Measure (ι → ℝ)}
    (h : IsCopulaOf C ν) {D : ι → Set ℝ} (hD : ∀ i, IsLowerSet (D i)) :
    ν.real (univ.pi D) = C.real (Iic fun i ↦ (ν.map fun z ↦ z i).real (D i)) := by
  have := Fintype.ofFinite ι
  have := h.isProbabilityMeasure
  have hseq (i : ι) := (ν.map fun z ↦ z i).exists_tendsto_measureReal_symmDiff_Iic (hD i)
  choose x hx using hseq
  have hε : Tendsto (fun n ↦ ∑ i, (ν.map fun z ↦ z i).real (symmDiff (D i) (Iic (x i n))))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hx i
  have hL : Tendsto (fun n ↦ ν.real (Iic fun i ↦ x i n)) atTop (𝓝 (ν.real (univ.pi D))) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) hε)
    have hIic : Iic (fun i ↦ x i n) = univ.pi fun i ↦ Iic (x i n) := by ext z; simp [Pi.le_def]
    rw [Real.norm_eq_abs, hIic]
    refine (ν.abs_measureReal_pi_sub_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [symmDiff_comm]
  have hR : Tendsto (fun n ↦ ν.real (Iic fun i ↦ x i n)) atTop
      (𝓝 (C.real (Iic fun i ↦ (ν.map fun z ↦ z i).real (D i)))) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) hε)
    rw [Real.norm_eq_abs, h.measureReal_Iic]
    refine (h.isCopula.abs_measureReal_Iic_sub_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have : IsProbabilityMeasure (ν.map fun z : ι → ℝ ↦ z i) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
    rw [cdf_eq_real, abs_sub_comm]
    exact (ν.map fun z ↦ z i).abs_measureReal_sub_le_measureReal_symmDiff _ _
  exact tendsto_nhds_unique hL hR

/-- **Invariance of copulas under coordinatewise nondecreasing maps.** If `C` is a copula of `ν`
and each `T i : ℝ → ℝ` is monotone (nondecreasing), then `C` is a copula of the pushforward
`ν.map fun y i ↦ T i (y i)`. Neither continuity nor strict monotonicity of `T i`, nor continuity
of the margins of `ν`, is assumed. -/
theorem IsCopulaOf.map_monotone [Finite ι] {C ν : Measure (ι → ℝ)}
    (h : IsCopulaOf C ν) {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (ν.map fun y i ↦ T i (y i)) := by
  have := Fintype.ofFinite ι
  have := h.isProbabilityMeasure
  have hΦ : Measurable fun y : ι → ℝ ↦ fun i ↦ T i (y i) :=
    Measurable.of_eval fun i ↦ (hT i).measurable.comp (measurable_pi_apply i)
  have hmarg (i : ι) :
      (ν.map fun y i ↦ T i (y i)).map (fun z ↦ z i) = (ν.map fun z ↦ z i).map (T i) := by
    rw [Measure.map_map (measurable_pi_apply i) hΦ,
      Measure.map_map (hT i).measurable (measurable_pi_apply i)]
    rfl
  refine isCopulaOf_iff.2 ⟨h.isCopula, fun y ↦ ?_⟩
  let D : ι → Set ℝ := fun i ↦ T i ⁻¹' Iic (y i)
  have hpre : (fun y : ι → ℝ ↦ fun i ↦ T i (y i)) ⁻¹' Iic y = univ.pi D := by
    ext z
    simp [D, Pi.le_def]
  have hcdf (i : ι) :
      cdf ((ν.map fun y i ↦ T i (y i)).map fun z ↦ z i) (y i) = (ν.map fun z ↦ z i).real (D i) := by
    have : IsProbabilityMeasure (ν.map fun z : ι → ℝ ↦ z i) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
    rw [hmarg i, Measure.cdf_map _ _ (hT i).measurable.aemeasurable]
  rw [map_measureReal_apply hΦ measurableSet_Iic, hpre]
  simp_rw [hcdf]
  exact measureReal_pi_eq_copula_of_isLowerSet h fun i ↦ (IsLowerSet.Iic (y i)).preimage (hT i)

/-- Specialization of `IsCopulaOf.map_monotone` to strictly increasing coordinate maps. -/
theorem IsCopulaOf.map_strictMono [Finite ι] {C ν : Measure (ι → ℝ)}
    (h : IsCopulaOf C ν) {T : ι → ℝ → ℝ} (hT : ∀ i, StrictMono (T i)) :
    IsCopulaOf C (ν.map fun y i ↦ T i (y i)) :=
  h.map_monotone fun i ↦ (hT i).monotone

/-- Coordinatewise order isomorphisms of `ℝ` preserve the set of copulas of `ν` in both
directions. -/
theorem isCopulaOf_map_orderIso_iff [Finite ι] {C ν : Measure (ι → ℝ)} (e : ι → ℝ ≃o ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ e i (y i)) ↔ IsCopulaOf C ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_monotone fun i ↦ (e i).monotone⟩
  have h1 := h.map_monotone (T := fun i ↦ (e i).symm) fun i ↦ (e i).symm.monotone
  have hf : Measurable fun y : ι → ℝ ↦ fun i ↦ e i (y i) :=
    Measurable.of_eval fun i ↦ (e i).monotone.measurable.comp (measurable_pi_apply i)
  have hg : Measurable fun y : ι → ℝ ↦ fun i ↦ (e i).symm (y i) :=
    Measurable.of_eval fun i ↦ (e i).symm.monotone.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map hg hf] at h1
  simpa [Function.comp_def] using h1

/-- **Random-vector pushforward form of monotone invariance.** If `X` is a.e. measurable and `C`
is a copula of its law `P.map X`, then `C` is a copula of the law of `ω i ↦ T i (X ω i)` for any
monotone maps `T i`. -/
theorem IsCopulaOf.map_comp_monotone {Ω : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : AEMeasurable X P) {C : Measure (ι → ℝ)}
    (h : IsCopulaOf C (P.map X)) {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (P.map fun ω i ↦ T i (X ω i)) := by
  have hΦ : Measurable fun y : ι → ℝ ↦ fun i ↦ T i (y i) :=
    Measurable.of_eval fun i ↦ (hT i).measurable.comp (measurable_pi_apply i)
  have hcomp : P.map (fun ω i ↦ T i (X ω i)) = (P.map X).map (fun y i ↦ T i (y i)) :=
    (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hX).symm
  rw [hcomp]
  exact h.map_monotone hT

/-- **`HasLaw` form of monotone invariance.** If `X` has law `ν` under `P` and `C` is a copula
of `ν`, then `C` is a copula of the law of `ω i ↦ T i (X ω i)` for any monotone maps `T i`. -/
theorem IsCopulaOf.of_hasLaw_monotone {Ω : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {C ν : Measure (ι → ℝ)}
    (hX : HasLaw X ν P) (h : IsCopulaOf C ν) {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (P.map fun ω i ↦ T i (X ω i)) :=
  (hX.map_eq.symm ▸ h).map_comp_monotone hX.aemeasurable hT

/-! ### Componentwise transformation corollaries -/

/-- Coordinatewise nonnegative-slope affine maps `t ↦ a i * t + b i` preserve `IsCopulaOf`. -/
theorem IsCopulaOf.map_affine [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i + b i) :=
  h.map_monotone fun i _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy (ha i)) (b i)

/-- Coordinatewise positive-slope affine maps preserve `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_affine_iff [Finite ι] {C ν : Measure (ι → ℝ)}
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i + b i) ↔ IsCopulaOf C ν := by
  let e : ι → ℝ ≃o ℝ := fun i ↦
    { toFun := fun t ↦ a i * t + b i
      invFun := fun t ↦ (t - b i) / a i
      left_inv := fun t ↦ by field_simp [(ha i).ne']; ring
      right_inv := fun t ↦ by field_simp [(ha i).ne']; ring
      map_rel_iff' := fun {s t} ↦ by
        simp only [Equiv.coe_fn_mk, add_le_add_iff_right]
        exact mul_le_mul_iff_right₀ (ha i) }
  exact isCopulaOf_map_orderIso_iff e

/-- Coordinatewise nonnegative scaling `t ↦ a i * t` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_mul_left [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i) := by
  simpa using h.map_affine (b := 0) ha

/-- Coordinatewise positive scaling `t ↦ a i * t` preserves `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_mul_left_iff [Finite ι] {C ν : Measure (ι → ℝ)}
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i) ↔ IsCopulaOf C ν := by
  simpa using isCopulaOf_map_affine_iff (C := C) (ν := ν) (b := 0) ha

/-- Coordinatewise translation `t ↦ t + b i` preserves `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_add_right_iff [Finite ι] {C ν : Measure (ι → ℝ)} (b : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ y i + b i) ↔ IsCopulaOf C ν := by
  simpa using isCopulaOf_map_affine_iff (C := C) (ν := ν) (a := fun _ ↦ 1) (b := b)
    (fun _ ↦ zero_lt_one)

/-- Coordinatewise translation `t ↦ t + b i` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_add_right [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    (b : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ y i + b i) :=
  (isCopulaOf_map_add_right_iff b).2 h

/-- Coordinatewise exponentiation `Real.exp` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_exp [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν) :
    IsCopulaOf C (ν.map fun y i ↦ Real.exp (y i)) :=
  h.map_monotone fun _ ↦ Real.exp_monotone

/-- Coordinatewise `Real.arctan` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_arctan [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν) :
    IsCopulaOf C (ν.map fun y i ↦ Real.arctan (y i)) :=
  h.map_monotone fun _ ↦ Real.arctan_mono

/-- Coordinatewise upper clamping `t ↦ min t (c i)` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_min_right [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    (c : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ min (y i) (c i)) :=
  h.map_monotone fun i _ _ hxy ↦ min_le_min_right (c i) hxy

/-- Coordinatewise integer floor `t ↦ (⌊t⌋ : ℝ)` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_floor [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν) :
    IsCopulaOf C (ν.map fun y i ↦ (⌊y i⌋ : ℝ)) :=
  h.map_monotone fun _ _ _ hxy ↦ Int.cast_le.2 (Int.floor_mono hxy)

/-- Coordinatewise threshold indicators `(Ici (c i)).indicator 1` preserve `IsCopulaOf`. -/
theorem IsCopulaOf.map_indicator_Ici [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    (c : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ (Ici (c i)).indicator (1 : ℝ → ℝ) (y i)) := by
  refine h.map_monotone fun i x y hxy ↦ ?_
  by_cases hx : c i ≤ x
  · simp [hx, hx.trans hxy]
  · by_cases hy : c i ≤ y <;> simp [hx, hy]

/-! ### Concrete checks and sharpness examples -/

/-- Step, clamped, and constant nondecreasing maps (discontinuous or non-strictly-monotone) all
preserve `IsCopulaOf`. -/
example {C ν : Measure (Fin 3 → ℝ)} (h : IsCopulaOf C ν) :
    IsCopulaOf C (ν.map fun y i ↦
      (![fun t : ℝ ↦ if t < 1 then (0 : ℝ) else 5, fun t : ℝ ↦ min t 1, fun _ : ℝ ↦ (3 : ℝ)] i)
        (y i)) := by
  refine h.map_monotone fun i ↦ ?_
  fin_cases i
  · intro x y hxy
    change (if x < 1 then (0 : ℝ) else 5) ≤ if y < 1 then (0 : ℝ) else 5
    split_ifs with hx hy hy <;> linarith
  · exact fun _ _ hxy ↦ min_le_min_right 1 hxy
  · exact monotone_const

private theorem isProbabilityMeasure_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  exact ENNReal.add_halves 1

private theorem measureReal_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α)
    {s : Set α} (hs : MeasurableSet s) [Decidable (a ∈ s)] [Decidable (b ∈ s)] :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).real s =
      (if a ∈ s then (1 / 2 : ℝ) else 0) + (if b ∈ s then (1 / 2 : ℝ) else 0) := by
  have h1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac a) s ≠ ⊤ := by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' a hs]
    by_cases ha : a ∈ s <;> simp [ha]
  have h2 : ((1 / 2 : ℝ≥0∞) • Measure.dirac b) s ≠ ⊤ := by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' b hs]
    by_cases hb : b ∈ s <;> simp [hb]
  rw [measureReal_def, add_apply, ENNReal.toReal_add h1 h2]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, ENNReal.toReal_mul]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]

private theorem map_half_dirac_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : α) {f : α → β} (hf : Measurable f) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).map f =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (f a) + (1 / 2 : ℝ≥0∞) • Measure.dirac (f b) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf a, Measure.map_dirac' hf b]

private theorem measureReal_comonotoneLaw_uniform_fin_two (u : Fin 2 → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)).real (Iic u) =
      min (u 0) (u 1) := by
  rw [measureReal_comonotoneLaw_Iic]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
      cdf (volume.restrict (Icc (0 : ℝ) 1)) (u i)) =
      min (cdf (volume.restrict (Icc (0 : ℝ) 1)) (u 0))
        (cdf (volume.restrict (Icc (0 : ℝ) 1)) (u 1)) := by
    simp [Fin.univ_succ, Finset.inf'_insert]
  rw [hinf, ← isCopula_comonotoneLaw_uniform.map_eval (0 : Fin 2),
    isCopula_comonotoneLaw_uniform.cdf_map_eval 0 (hu 0),
    isCopula_comonotoneLaw_uniform.cdf_map_eval 0 (hu 1)]

private theorem isCopulaOf_comonotoneLaw_twoPoint_diag :
    IsCopulaOf (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ![(1 : ℝ), 1]) := by
  classical
  set ν : Measure (Fin 2 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] + (1 / 2 : ℝ≥0∞) • Measure.dirac ![(1 : ℝ), 1]
  refine isCopulaOf_iff.2 ⟨isCopula_comonotoneLaw_uniform, fun x ↦ ?_⟩
  have hmarg (i : Fin 2) :
      ν.map (fun y ↦ y i) = (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
    rw [map_half_dirac_add _ _ (measurable_pi_apply i)]
    fin_cases i <;> rfl
  have hF (i : Fin 2) :
      cdf (ν.map fun y ↦ y i) (x i) =
        (if (0 : ℝ) ≤ x i then (1 / 2 : ℝ) else 0) + (if (1 : ℝ) ≤ x i then 1 / 2 else 0) := by
    have : IsProbabilityMeasure (ν.map fun y ↦ y i) := by
      rw [hmarg i]; exact isProbabilityMeasure_half_dirac_add 0 1
    rw [cdf_eq_real, hmarg i, measureReal_half_dirac_add _ _ measurableSet_Iic]
    simp [mem_Iic]
  rw [measureReal_comonotoneLaw_uniform_fin_two _ (fun i ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩),
    hF 0, hF 1, measureReal_half_dirac_add _ _ measurableSet_Iic]
  simp only [mem_Iic, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h00 : (0 : ℝ) ≤ x 0 <;> by_cases h01 : (0 : ℝ) ≤ x 1 <;>
    by_cases h10 : (1 : ℝ) ≤ x 0 <;> by_cases h11 : (1 : ℝ) ≤ x 1 <;>
    simp [h00, h01, h10, h11] <;> linarith

/-- **Sharpness of `Monotone (T i)` in `IsCopulaOf.map_monotone`.** For the comonotone two-point
law `ν = (1/2) δ_{(0,0)} + (1/2) δ_{(1,1)}` and the comonotone copula `M`, `IsCopulaOf M ν` holds,
but negating the first coordinate (`T₀ t = -t`, `T₁ t = t`) yields a countermonotonic law for which
`IsCopulaOf M` fails at `(-1, 0)` (`0 ≠ 1/2`). -/
example :
    let M : Measure (Fin 2 → ℝ) := comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)
    let ν : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ![(1 : ℝ), 1]
    IsCopulaOf M ν ∧
      ¬ IsCopulaOf M (ν.map fun y i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (y i)) := by
  classical
  intro M ν
  refine ⟨isCopulaOf_comonotoneLaw_twoPoint_diag, fun hbad ↦ ?_⟩
  have hΦ : Measurable fun y : Fin 2 → ℝ ↦
      fun i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (y i) := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact (measurable_pi_apply 0).neg
    · exact measurable_pi_apply 1
  have hpt0 : (fun i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (![(0 : ℝ), 0] i)) =
      ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
  have hpt1 : (fun i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (![(1 : ℝ), 1] i)) =
      ![(-1 : ℝ), 1] := by ext i; fin_cases i <;> simp
  have hν' : ν.map (fun y i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (y i)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ![(-1 : ℝ), 1] := by
    rw [map_half_dirac_add _ _ hΦ, hpt0, hpt1]
  have heq := hbad.measureReal_Iic ![(-1 : ℝ), 0]
  rw [hν'] at heq
  have hm0 : ((1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![(-1 : ℝ), 1]).map (fun y : Fin 2 → ℝ ↦ y 0) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) := by
    rw [map_half_dirac_add _ _ (measurable_pi_apply 0)]; rfl
  have hm1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac ![(0 : ℝ), 0] +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![(-1 : ℝ), 1]).map (fun y : Fin 2 → ℝ ↦ y 1) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
    rw [map_half_dirac_add _ _ (measurable_pi_apply 1)]; rfl
  have := isProbabilityMeasure_half_dirac_add (0 : ℝ) (-1)
  have := isProbabilityMeasure_half_dirac_add (0 : ℝ) 1
  rw [measureReal_comonotoneLaw_uniform_fin_two _ (fun i ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩),
    measureReal_half_dirac_add _ _ measurableSet_Iic, hm0, hm1, cdf_eq_real, cdf_eq_real,
    measureReal_half_dirac_add _ _ measurableSet_Iic,
    measureReal_half_dirac_add _ _ measurableSet_Iic] at heq
  simp only [mem_Iic, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at heq
  norm_num at heq

/-- **Sharpness of `IsFiniteMeasure μ` in `exists_tendsto_measure_symmDiff_Iic`.** Under Lebesgue
measure on `ℝ`, every closed lower ray `Set.Iic (x n)` has infinite measure, so no sequence
approximates `∅` in symmetric difference. -/
example (x : ℕ → ℝ) :
    ¬ Tendsto (fun n ↦ volume (symmDiff (∅ : Set ℝ) (Iic (x n)))) atTop (𝓝 0) := by
  intro h
  have htop : (fun n ↦ volume (symmDiff (∅ : Set ℝ) (Iic (x n)))) = fun _ ↦ ⊤ := by
    ext n
    rw [← bot_eq_empty, bot_symmDiff, Real.volume_Iic]
  rw [htop] at h
  exact ENNReal.zero_ne_top (tendsto_nhds_unique h tendsto_const_nhds)

end TauCeti
