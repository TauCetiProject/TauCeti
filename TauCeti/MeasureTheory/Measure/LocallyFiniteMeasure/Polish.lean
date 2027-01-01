/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# The vague topology is Polish

Let `S` be a locally compact, second countable Hausdorff space with its Borel σ-algebra. The space
of locally finite measures on `S`, equipped with the vague topology, is itself Polish: it is second
countable and completely metrizable.

The argument uses the countable family of compactly supported continuous tests constructed in
`TauCeti.MeasureTheory.Integral.CompactlySupported`, which consists of cut-offs
along a compact exhaustion and the products of these cut-offs with the terms of a dense sequence in
`C(S, ℝ)`. This is the family used in
`TauCeti.exists_seq_compactlySupported_forall_integral_eq_imp_eq`.
Its further properties are recorded in `TauCeti.exists_seq_compactlySupported_integral_approx`.
Integrals against this family separate
measures and determine the vague topology, so locally finite measures embed into `ℕ → ℝ`. A Cauchy
sequence of measures yields a positive linear functional on `C_c(S, ℝ)` by taking limits of
integrals; the Riesz–Markov–Kakutani theorem produces the vague limit.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 4.5.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
  Vol. II, 2nd ed., Springer, 2008, Proposition 9.1.IV.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported

namespace TauCeti.LocallyFiniteMeasure

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

variable [MeasurableSpace S] [BorelSpace S]

private theorem vagueTestSeq_exists :
    ∃ g : ℕ → C_c(S, ℝ),
      (∀ ⦃μ ν : Measure S⦄ [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν],
        (∀ n, ∫ y, g n y ∂μ = ∫ y, g n y ∂ν) → μ = ν) ∧
      (∀ K : Set S, IsCompact K → ∃ p : ℕ,
        ∀ (μ : Measure S) [IsFiniteMeasureOnCompacts μ], μ.real K ≤ ∫ y, g p y ∂μ) ∧
      (∀ f : C_c(S, ℝ), ∃ K : Set S, IsCompact K ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
        ∀ (μ : Measure S) [IsFiniteMeasureOnCompacts μ],
          |∫ y, f y ∂μ - ∫ y, g n y ∂μ| ≤ δ * μ.real K) :=
  exists_seq_compactlySupported_integral_approx S

/-- A countable family of compactly supported continuous tests. -/
private def vagueTestSeq : ℕ → C_c(S, ℝ) := (vagueTestSeq_exists (S := S)).choose

/-- The coordinates of a locally finite measure `μ` on `S`: the integral of each
`vagueTestSeq n` against `μ`. -/
private def vagueCoords (μ : LocallyFiniteMeasure S) : ℕ → ℝ :=
  fun n ↦ ∫ x, vagueTestSeq n x ∂(μ : Measure S)

/-- The map `vagueCoords` is continuous for the vague topology on locally finite measures over
`S`. -/
private theorem continuous_vagueCoords : Continuous (vagueCoords (S := S)) :=
  -- Each coordinate integrates a fixed compactly supported continuous function.
  continuous_pi fun n ↦ continuous_integral (vagueTestSeq n)

/-- If each test integral is eventually bounded above, then the mass of each compact set is
eventually bounded by a positive constant. -/
private theorem exists_bound_measureReal {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S}
    (hb : ∀ n, ∃ M, ∀ᶠ i in l, ∫ x, vagueTestSeq n x ∂(μs i : Measure S) ≤ M)
    {K : Set S} (hK : IsCompact K) :
    ∃ M, 0 < M ∧ ∀ᶠ i in l, (μs i : Measure S).real K ≤ M := by
  obtain ⟨p, hp⟩ := (vagueTestSeq_exists (S := S)).choose_spec.2.1 K hK
  obtain ⟨M, hM⟩ := hb p
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  exact hM.mono fun i hi ↦ ((hp (μs i : Measure S)).trans hi).trans (le_max_left _ _)

/-- A single test approximates the integral of a compactly supported continuous function
uniformly over all measures giving a fixed compact set a bounded mass. -/
private theorem exists_vagueTestSeq_abs_integral_sub_le (f : C_c(S, ℝ)) :
    ∃ K : Set S, IsCompact K ∧ ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ n, ∀ ν : LocallyFiniteMeasure S,
        (ν : Measure S).real K ≤ M →
        |∫ x, f x ∂(ν : Measure S) - ∫ x, vagueTestSeq n x ∂(ν : Measure S)| ≤ ε := by
  obtain ⟨K, hK, h⟩ := (vagueTestSeq_exists (S := S)).choose_spec.2.2 f
  refine ⟨K, hK, fun M ε hM hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := h (ε / M) (div_pos hε hM)
  refine ⟨n, fun ν hν ↦ (hn (ν : Measure S)).trans ?_⟩
  calc
    ε / M * (ν : Measure S).real K ≤ ε / M * M :=
      mul_le_mul_of_nonneg_left hν (div_pos hε hM).le
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- For two families of locally finite measures whose masses on compact sets are eventually
bounded, if the integrals of every test become arbitrarily close, so do the integrals of every
compactly supported continuous function. -/
private theorem tendsto_integral_sub_integral_of_vagueTestSeq {ι : Type*} {l : Filter ι}
    {μs νs : ι → LocallyFiniteMeasure S}
    (hbound : ∀ K : Set S, IsCompact K → ∃ M, ∀ᶠ i in l,
      (μs i : Measure S).real K ≤ M ∧ (νs i : Measure S).real K ≤ M)
    (h : ∀ n, Tendsto (fun i ↦ ∫ x, vagueTestSeq n x ∂(μs i : Measure S) -
      ∫ x, vagueTestSeq n x ∂(νs i : Measure S)) l (𝓝 0))
    (f : C_c(S, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure S) -
      ∫ x, f x ∂(νs i : Measure S)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨K, hK, hKapprox⟩ := exists_vagueTestSeq_abs_integral_sub_le (S := S) f
  obtain ⟨M, hM⟩ := hbound _ hK
  have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨n, hn⟩ := hKapprox (max M 1) (ε / 3) hMpos hε3
  filter_upwards [hM, (h n).eventually (Metric.ball_mem_nhds 0 hε3)] with i hi hgi
  have h1 := hn (μs i) (hi.1.trans (le_max_left _ _))
  have h2 := hn (νs i) (hi.2.trans (le_max_left _ _))
  rw [Real.dist_eq, sub_zero] at hgi ⊢
  have t := dist_triangle4 (∫ x, f x ∂(μs i : Measure S))
    (∫ x, vagueTestSeq n x ∂(μs i : Measure S))
    (∫ x, vagueTestSeq n x ∂(νs i : Measure S))
    (∫ x, f x ∂(νs i : Measure S))
  simp only [Real.dist_eq] at t
  rw [abs_sub_comm (∫ x, vagueTestSeq n x ∂(νs i : Measure S))] at t
  linarith

/-- For each compact `K` there is a positive `M` bounding the mass of `K` under `μ` and,
eventually along `l`, under `μs i`, whenever the test coordinates of `μs` converge to those
of `μ`. -/
private theorem exists_bound_measureReal_of_tendsto_vagueCoords {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S}
    (h : Tendsto (vagueCoords ∘ μs) l (𝓝 (vagueCoords μ))) {K : Set S} (hK : IsCompact K) :
    ∃ M, 0 < M ∧ (μ : Measure S).real K ≤ M ∧
      ∀ᶠ i in l, (μs i : Measure S).real K ≤ M := by
  have hb (n : ℕ) : ∃ M, ∀ᶠ i in l,
      ∫ x, vagueTestSeq n x ∂(μs i : Measure S) ≤ M := by
    refine ⟨∫ x, vagueTestSeq n x ∂(μ : Measure S) + 1, ?_⟩
    exact ((tendsto_pi_nhds.1 h) n).eventually
      (eventually_le_nhds (lt_add_one _))
  obtain ⟨M, hMpos, hM⟩ := exists_bound_measureReal hb hK
  refine ⟨max M ((μ : Measure S).real K), lt_of_lt_of_le hMpos (le_max_left _ _),
    le_max_right _ _, hM.mono fun _ hi ↦ hi.trans (le_max_left _ _)⟩

/-- If the integrals of the countable test family converge, then every compactly supported
integral converges. -/
private theorem tendsto_integral_of_tendsto_vagueCoords {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S}
    (h : Tendsto (vagueCoords ∘ μs) l (𝓝 (vagueCoords μ))) (f : C_c(S, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure S)) l (𝓝 (∫ x, f x ∂(μ : Measure S))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_integral_sub_integral_of_vagueTestSeq (νs := fun _ ↦ μ) (fun K hK ↦ ?_)
    (fun n ↦ ?_) f
  · obtain ⟨M, _, hμ, hM⟩ := exists_bound_measureReal_of_tendsto_vagueCoords h hK
    exact ⟨M, hM.mono fun _ hi ↦ ⟨hi, hμ⟩⟩
  · exact tendsto_sub_nhds_zero_iff.2 ((tendsto_pi_nhds.1 h) n)

private theorem isInducing_vagueCoords : IsInducing (vagueCoords (S := S)) := by
  refine isInducing_iff_nhds.2 fun μ ↦ le_antisymm ?_ ?_
  · exact (continuous_vagueCoords.tendsto μ).le_comap
  · intro s hs
    have htend : Tendsto id (comap (vagueCoords (S := S)) (𝓝 (vagueCoords μ))) (𝓝 μ) :=
      tendsto_iff_forall_integral_tendsto.2 fun f ↦
        tendsto_integral_of_tendsto_vagueCoords (μs := id) (μ := μ) tendsto_comap f
    exact htend.eventually hs

/-- The coordinates `vagueCoords` embed the locally finite measures on `S`, with the vague
topology, into `ℕ → ℝ` with the product topology. -/
private theorem isEmbedding_vagueCoords : IsEmbedding (vagueCoords (S := S)) :=
  ⟨isInducing_vagueCoords, fun _ _ h ↦
    ext ((vagueTestSeq_exists (S := S)).choose_spec.1 (congrFun h))⟩

/-- There is a countable sequence of compactly supported continuous functions whose integrals
embed locally finite measures with the vague topology into `ℕ → ℝ`. -/
theorem exists_seq_isEmbedding_integral :
    ∃ g : ℕ → C_c(S, ℝ), IsEmbedding
      (fun μ : LocallyFiniteMeasure S ↦ fun n ↦ ∫ x, g n x ∂(μ : Measure S)) :=
  ⟨vagueTestSeq, isEmbedding_vagueCoords⟩

/-! ### Completeness -/

/-- If the countable test integrals form a Cauchy sequence, then every compactly supported
integral is Cauchy. -/
private theorem cauchySeq_integral_of_cauchySeq_vagueCoords {μs : ℕ → LocallyFiniteMeasure S}
    (hμs : CauchySeq (vagueCoords ∘ μs)) (f : C_c(S, ℝ)) :
    CauchySeq fun k ↦ ∫ x, f x ∂(μs k : Measure S) := by
  have hcoord (n : ℕ) : CauchySeq fun k ↦ ∫ x, vagueTestSeq n x ∂(μs k : Measure S) :=
    (Pi.uniformContinuous_proj (fun _ : ℕ ↦ ℝ) n).comp_cauchySeq hμs
  have hb (n : ℕ) : ∃ M, ∀ᶠ k in atTop,
      ∫ x, vagueTestSeq n x ∂(μs k : Measure S) ≤ M := by
    obtain ⟨R, _, hR⟩ := cauchySeq_bdd (hcoord n)
    refine ⟨∫ x, vagueTestSeq n x ∂(μs 0 : Measure S) + R,
      Eventually.of_forall fun k ↦ ?_⟩
    have hd := hR k 0
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.1 hd).2]
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun b ↦
    (eventually_ge_atTop ((b, 0) : ℕ × ℕ)).mono fun _ hx ↦ hx.1
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun b ↦
    (eventually_ge_atTop ((0, b) : ℕ × ℕ)).mono fun _ hx ↦ hx.2
  have ht := tendsto_integral_sub_integral_of_vagueTestSeq (l := (atTop : Filter (ℕ × ℕ)))
    (μs := μs ∘ Prod.fst) (νs := μs ∘ Prod.snd) (fun K hK ↦ ?_) (fun n ↦ ?_) f
  · have := ht.abs
    simpa only [Real.dist_eq, abs_zero, Function.comp_apply] using this
  · obtain ⟨M, _, hM⟩ := exists_bound_measureReal hb hK
    exact ⟨M, (hfst.eventually hM).and (hsnd.eventually hM)⟩
  · have hd := cauchySeq_iff_tendsto_dist_atTop_0.1 (hcoord n)
    rw [Metric.tendsto_nhds] at hd ⊢
    intro ε hε
    filter_upwards [hd ε hε] with i hi
    simpa only [Real.dist_eq, sub_zero, abs_abs, Function.comp_apply] using hi

/-- A Cauchy sequence of locally finite measures, read in test coordinates, converges vaguely. -/
private theorem exists_tendsto_of_cauchySeq_vagueCoords {μs : ℕ → LocallyFiniteMeasure S}
    (hμs : CauchySeq (vagueCoords ∘ μs)) :
    ∃ μ : LocallyFiniteMeasure S, Tendsto μs atTop (𝓝 μ) := by
  have hcauchy_int (f : C_c(S, ℝ)) : CauchySeq fun k ↦ ∫ x, f x ∂(μs k : Measure S) :=
    cauchySeq_integral_of_cauchySeq_vagueCoords hμs f
  let Λf (f : C_c(S, ℝ)) : ℝ := limUnder atTop fun k ↦ ∫ x, f x ∂(μs k : Measure S)
  have hΛtendsto (f : C_c(S, ℝ)) :
      Tendsto (fun k ↦ ∫ x, f x ∂(μs k : Measure S)) atTop (𝓝 (Λf f)) :=
    (hcauchy_int f).tendsto_limUnder
  let Λlin : C_c(S, ℝ) →ₗ[ℝ] ℝ :=
    linearMapOfTendsto Λf
      (fun k ↦ (CompactlySupportedContinuousMap.integralPositiveLinearMap
        (μs k : Measure S)).toLinearMap)
      (tendsto_pi_nhds.2 hΛtendsto)
  have hΛpos : ∀ f, 0 ≤ f → 0 ≤ Λf f := fun f hf ↦
    ge_of_tendsto (hΛtendsto f) (Eventually.of_forall fun k ↦ integral_nonneg hf)
  let Λ : C_c(S, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λlin hΛpos
  let μmeas : Measure S := RealRMK.rieszMeasure Λ
  let μ : LocallyFiniteMeasure S := mk μmeas
  refine ⟨μ, (tendsto_iff_forall_integral_tendsto).2 fun f ↦ ?_⟩
  -- PositiveLinearMap.mk₀ and linearMapOfTendsto retain their underlying function.
  have hΛeq : (Λ f : ℝ) = Λf f := rfl
  have : ∫ x, f x ∂μmeas = Λf f := by
    rw [RealRMK.integral_rieszMeasure, hΛeq]
  simpa [μ, this] using hΛtendsto f
/-- The coordinates give a closed embedding of locally finite measures into `ℕ → ℝ`. -/
private theorem isClosedEmbedding_vagueCoords : IsClosedEmbedding (vagueCoords (S := S)) := by
  refine ⟨isEmbedding_vagueCoords, IsSeqClosed.isClosed ?_⟩
  intro u y hu huy
  choose μs hμs using hu
  have hcu : vagueCoords ∘ μs = u := funext hμs
  obtain ⟨μ, hμ⟩ := exists_tendsto_of_cauchySeq_vagueCoords (μs := μs)
    (hcu ▸ huy.cauchySeq)
  refine ⟨μ, tendsto_nhds_unique (l := atTop)
    ((continuous_vagueCoords.tendsto μ).comp hμ) ?_⟩
  simpa only [← hcu, Function.comp_def] using huy

/-- **The space of locally finite measures is Polish** in the vague topology, on a locally compact
second countable Hausdorff space `S` with its Borel σ-algebra [Kallenberg, Lemma 4.5]. -/
instance instPolishSpace : PolishSpace (LocallyFiniteMeasure S) :=
  isClosedEmbedding_vagueCoords.polishSpace

end TauCeti.LocallyFiniteMeasure
