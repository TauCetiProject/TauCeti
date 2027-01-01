/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Data.Finset.GridNext
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Tagged sums for vector measures

Tagged sums on real intervals converge to the vector-measure integral of a continuous
integrand whenever the mesh tends to zero. The integrator may have atoms: the cells are
open on the left and closed on the right, so terminal jumps are retained and the initial
atom is excluded. Repeated partition points and empty partitions are allowed.

The estimate behind these limits holds on every measurable space, for a finite family of disjoint
measurable sets (`MeasureTheory.VectorMeasure.norm_sum_sub_setIntegral_biUnion_le`). It is also
stated on a linear order, for the cells of a finite grid
(`MeasureTheory.VectorMeasure.norm_sum_gridNext_sub_setIntegral_Ioc_le`), for the cells of a finite
monotone sequence (`MeasureTheory.VectorMeasure.norm_sum_sub_setIntegral_Ioc_le`), and for these
cells clipped at an observation time
(`MeasureTheory.VectorMeasure.norm_sum_min_sub_setIntegral_Ioc_le`). The measure only has to be of
finite variation on the interval of integration.

Clipping each cell at an observation time gives uniform convergence over the horizon.
The quantitative estimate bounds the error by the oscillation of the integrand on the
cells, times the norm of the bilinear pairing and the variation of the measure. Applying
this to the derivative vector measure of a right-continuous bounded-variation path gives
the usual tagged Riemann–Stieltjes sums. These limits interpret finite-variation terms in
change-of-variables formulas.

## References

* Philip Protter, *Stochastic Integration and Differential Equations*, second edition,
  Chapter I, finite-variation integration.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Function

namespace MeasureTheory.VectorMeasure

section Cover

variable {X E F G : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G} {f : X → E}

/-- Let `f` be within `ε` of a value `c i` on each of finitely many disjoint measurable sets `S i`.
The error of the sum `∑ i, B (c i) (μ (S i))` as an approximation of the integral of `f` over the
union is at most `ε`, times the pairing norm and the variation of the union. -/
theorem norm_sum_sub_setIntegral_biUnion_le {ι : Type*} {I : Finset ι} {S : ι → Set X}
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hd : (I : Set ι).PairwiseDisjoint S)
    (hμ : μ.variation (⋃ i ∈ I, S i) ≠ ⊤) (hf : μ.IntegrableOn f (⋃ i ∈ I, S i)) {c : ι → E}
    {ε : ℝ} (hc : ∀ i ∈ I, ∀ x ∈ S i, ‖c i - f x‖ ≤ ε) :
    ‖∑ i ∈ I, B (c i) (μ (S i)) - ∫ᵛ x in ⋃ i ∈ I, S i, f x ∂[B; μ]‖ ≤
      ε * ‖B‖ * μ.variation.real (⋃ i ∈ I, S i) := by
  have hsub (i : ι) (hi : i ∈ I) : S i ⊆ ⋃ i ∈ I, S i := subset_biUnion_of_mem (u := S) hi
  have hfin (i : ι) (hi : i ∈ I) : μ.variation (S i) ≠ ⊤ := measure_ne_top_of_subset (hsub i hi) hμ
  have hfi (i : ι) (hi : i ∈ I) : μ.IntegrableOn f (S i) :=
    hf.mono (I.measurableSet_biUnion hS) (hsub i hi)
  rw [setIntegral_biUnion_finset _ hS hd hfi, ← Finset.sum_sub_distrib,
    measureReal_biUnion_finset hd hS hfin, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  have : IsFiniteMeasure (μ.variation.restrict (S i)) := isFiniteMeasure_restrict.2 (hfin i hi)
  have : IsFiniteMeasure (μ.restrict (S i)).variation := by rwa [variation_restrict (hS i hi)]
  rw [← setIntegral_const, ← integral_fun_sub (integrable_const _) (hfi i hi)]
  exact norm_setIntegral_le_of_norm_le_const (hc i hi)

/-- Let `f` be within `ε` of a value `c s` on each cell `(s, s']` from a point `s ∈ [a, b)` of a
finite grid containing `a` and `b` to its successor `s'` in the grid. The error of the sum
`∑ s, B (c s) (μ (s, s'])` as an approximation of the integral of `f` over `(a, b]` is at most `ε`,
times the pairing norm and the variation of `(a, b]`. -/
theorem norm_sum_gridNext_sub_setIntegral_Ioc_le [LinearOrder X] [TopologicalSpace X]
    [ClosedIicTopology X] [OpensMeasurableSpace X] {a b : X}
    (hμ : μ.variation (Ioc a b) ≠ ⊤) (hf : μ.IntegrableOn f (Ioc a b)) {P : Finset X}
    (ha : a ∈ P) (hb : b ∈ P) {c : X → E} {ε : ℝ}
    (hc : ∀ s ∈ P, s ∈ Ico a b → ∀ x ∈ Ioc s (P.gridNext s), ‖c s - f x‖ ≤ ε) :
    ‖∑ s ∈ {s ∈ P | s ∈ Ico a b}, B (c s) (μ (Ioc s (P.gridNext s))) -
      ∫ᵛ x in Ioc a b, f x ∂[B; μ]‖ ≤ ε * ‖B‖ * μ.variation.real (Ioc a b) := by
  have hcover := Finset.biUnion_Ioc_gridNext ha hb
  rw [← hcover] at hμ hf ⊢
  exact norm_sum_sub_setIntegral_biUnion_le (fun _ _ ↦ measurableSet_Ioc)
    (P.pairwiseDisjoint_Ioc_gridNext.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    hμ hf fun s hs ↦ hc s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2

/-- The error of a tagged sum along a finite sequence `τ 0 ≤ ⋯ ≤ τ n` of a linear order is bounded
by the oscillation on each cell, times the pairing norm and the variation of `(τ 0, τ n]`. -/
theorem norm_sum_sub_setIntegral_Ioc_le [LinearOrder X] [TopologicalSpace X]
    [ClosedIicTopology X] [OpensMeasurableSpace X] {n : ℕ} {τ ξ : ℕ → X}
    (hτ : MonotoneOn τ (Iic n)) (hμ : μ.variation (Ioc (τ 0) (τ n)) ≠ ⊤)
    (hf : μ.IntegrableOn f (Ioc (τ 0) (τ n))) {ε : ℝ}
    (hosc : ∀ i < n, ∀ x ∈ Ioc (τ i) (τ (i + 1)), ‖f (ξ i) - f x‖ ≤ ε) :
    ‖(∑ i ∈ Finset.range n, B (f (ξ i)) (μ (Ioc (τ i) (τ (i + 1))))) -
      ∫ᵛ x in Ioc (τ 0) (τ n), f x ∂[B; μ]‖ ≤
        ε * ‖B‖ * μ.variation.real (Ioc (τ 0) (τ n)) := by
  have hcover : (⋃ i ∈ Finset.range n, Ioc (τ i) (τ (i + 1))) = Ioc (τ 0) (τ n) := by
    refine (iUnion₂_subset fun i hi ↦ ?_).antisymm fun x hx ↦ ?_
    · have hin := Finset.mem_range.1 hi
      exact Ioc_subset_Ioc (hτ n.zero_le hin.le i.zero_le) (hτ hin self_mem_Iic hin)
    · obtain ⟨i, hi, hxi⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hx
      exact mem_biUnion (Finset.mem_range.2 hi) hxi
  rw [← hcover] at hμ hf ⊢
  exact norm_sum_sub_setIntegral_biUnion_le (fun _ _ ↦ measurableSet_Ioc)
    (fun i hi j hj hij ↦ disjoint_left.2 fun _ hxi hxj ↦ hτ.notMem_Ioc_of_mem_Ioc_of_ne
      (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij hxj hxi)
    hμ hf fun i hi ↦ hosc i (Finset.mem_range.1 hi)

/-- The error of a clipped tagged sum is controlled uniformly in the observation time
by the oscillation on the original cells and the variation on the full horizon. -/
theorem norm_sum_min_sub_setIntegral_Ioc_le [LinearOrder X] [TopologicalSpace X]
    [ClosedIicTopology X] [OpensMeasurableSpace X] {n : ℕ} {τ ξ : ℕ → X}
    (hτ : MonotoneOn τ (Iic n)) (hμ : μ.variation (Ioc (τ 0) (τ n)) ≠ ⊤)
    (hf : μ.IntegrableOn f (Ioc (τ 0) (τ n))) {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ i < n, ∀ x ∈ Ioc (τ i) (τ (i + 1)), ‖f (ξ i) - f x‖ ≤ ε)
    {t : X} (ht : t ∈ Icc (τ 0) (τ n)) :
    ‖(∑ i ∈ Finset.range n,
        B (f (ξ i)) (μ (Ioc (min (τ i) t) (min (τ (i + 1)) t)))) -
      ∫ᵛ x in Ioc (τ 0) t, f x ∂[B; μ]‖ ≤
        ε * ‖B‖ * μ.variation.real (Ioc (τ 0) (τ n)) := by
  have hsub : Ioc (τ 0) t ⊆ Ioc (τ 0) (τ n) := Ioc_subset_Ioc_right ht.2
  have hclip : MonotoneOn (fun i ↦ min (τ i) t) (Iic n) := hτ.min monotoneOn_const
  have hfi : μ.IntegrableOn f (Ioc (min (τ 0) t) (min (τ n) t)) := by
    rw [min_eq_left ht.1, min_eq_right ht.2]
    exact hf.mono measurableSet_Ioc hsub
  have hμt : μ.variation (Ioc (min (τ 0) t) (min (τ n) t)) ≠ ⊤ := by
    rw [min_eq_left ht.1, min_eq_right ht.2]
    exact measure_ne_top_of_subset hsub hμ
  have herr := norm_sum_sub_setIntegral_Ioc_le (B := B) hclip hμt hfi
    (ξ := ξ) (ε := ε) (fun i hi x hx ↦ hosc i hi x (by grind))
  rw [min_eq_left ht.1, min_eq_right ht.2] at herr
  exact herr.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono hsub hμ) (mul_nonneg hε (norm_nonneg B)))

end Cover

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : VectorMeasure ℝ F} [IsFiniteMeasure μ.variation]
  {B : E →L[ℝ] F →L[ℝ] G} {f : ℝ → E}

/-- Tagged vector-measure sums clipped at `t` converge uniformly for all `t` in the
horizon. Original tags may be either endpoint or any point of their original cell,
even if the tag lies after `t` in the last partial cell. -/
theorem tendstoUniformlyOn_sum_tagged_min_Ioc {ι : Type*} {l : Filter ι} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (f (ξ k i)) (μ (Ioc (min (τ k i) t) (min (τ k (i + 1)) t))))
      (fun t ↦ ∫ᵛ x in Ioc a t, f x ∂[B; μ]) l (Icc a b) := by
  let C := ‖B‖ * μ.variation.real (Ioc a b)
  have hfi : μ.IntegrableOn f (Ioc a b) := by
    apply (integrable_indicator_iff measurableSet_Ioc).1
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      ((hf.integrableOn_Icc (μ := μ.variation)).mono_set Ioc_subset_Icc_self)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  -- One modulus of continuity controls all cells at all observation times.
  obtain ⟨d, hd, hosc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (C + 1)) (by positivity)
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with k hk t ht
  have hcell := (hτ k).mapsTo_Icc (a := 0) (b := n k)
  rw [h₀ k, hn k] at hcell
  have hosc' (i : ℕ) (hi : i < n k) (x : ℝ)
      (hx : x ∈ Ioc (τ k i) (τ k (i + 1))) : ‖f (ξ k i) - f x‖ ≤ ε / (C + 1) := by
    have htag := hξ k i hi
    have hx' : x ∈ Icc a b := ⟨(hcell ⟨Nat.zero_le i, hi.le⟩).1.trans hx.1.le,
      hx.2.trans (hcell ⟨Nat.zero_le _, hi⟩).2⟩
    have htag' : ξ k i ∈ Icc a b := ⟨(hcell ⟨Nat.zero_le i, hi.le⟩).1.trans htag.1,
      htag.2.trans (hcell ⟨Nat.zero_le _, hi⟩).2⟩
    rw [← dist_eq_norm]
    apply (hosc _ htag' _ hx' ?_).le
    rw [Real.dist_eq, abs_lt]
    have hlen := (hmesh k i hi).trans_lt hk
    constructor <;> linarith [htag.1, htag.2, hx.1, hx.2]
  have herr := norm_sum_min_sub_setIntegral_Ioc_le (B := B) ((hτ k).monotoneOn _)
    (measure_ne_top _ _) (by simpa only [h₀ k, hn k] using hfi)
    (by positivity : 0 ≤ ε / (C + 1)) hosc' (by simpa only [h₀ k, hn k] using ht)
  simp only [h₀ k, hn k] at herr
  rw [dist_comm, dist_eq_norm]
  apply herr.trans_lt
  calc
    ε / (C + 1) * ‖B‖ * μ.variation.real (Ioc a b) = ε / (C + 1) * C := by
      dsimp [C]
      ring
    _ < ε := by
      have hC₁ : 0 < C + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC₁]
      nlinarith [hε]

/-- Tagged sums for a finite-variation vector measure converge along every family of
partitions with vanishing mesh. Tags may be either endpoint or any point between them. -/
theorem tendsto_sum_tagged_Ioc {ι : Type*} {l : Filter ι} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1))))) l
        (𝓝 (∫ᵛ x in Ioc a b, f x ∂[B; μ])) := by
  by_cases hab : a ≤ b
  · have hlimit := (tendstoUniformlyOn_sum_tagged_min_Ioc
      (B := B) (μ := μ) hf hτ h₀ hn hξ hmesh hδ).tendsto_at ⟨hab, le_rfl⟩
    apply hlimit.congr
    intro k
    apply Finset.sum_congr rfl
    intro i hi
    have hright : τ k (i + 1) ≤ b := by
      simpa only [hn k] using hτ k (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
    rw [min_eq_left ((hτ k (Nat.le_succ i)).trans hright), min_eq_left hright]
  · have : IsEmpty ι := ⟨fun k ↦ hab (by
      simpa only [h₀ k, hn k] using hτ k (Nat.zero_le (n k)))⟩
    exact tendsto_of_isEmpty

end MeasureTheory.VectorMeasure

/-- Tagged Riemann–Stieltjes sums for a right-continuous bounded-variation path converge
to its vector-measure integral. No continuity of the integrator across jumps is required.
The interval convention excludes the initial atom and includes the terminal jump. -/
theorem BoundedVariationOn.tendsto_sum_tagged_sub
    {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : ℝ → F} (hg : BoundedVariationOn g univ) {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Ici x) x)
    (B : E →L[ℝ] F →L[ℝ] G) {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i))) l
        (𝓝 (∫ᵛ x in Ioc a b, f x ∂[B; hg.vectorMeasure])) := by
  have heq (k : ι) :
      (∑ i ∈ Finset.range (n k),
        B (f (ξ k i)) (hg.vectorMeasure (Ioc (τ k i) (τ k (i + 1))))) =
      ∑ i ∈ Finset.range (n k), B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i)) := by
    have hcell := (hτ k).mapsTo_Icc (a := 0) (b := n k)
    rw [h₀ k, hn k] at hcell
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg.vectorMeasure_Ioc (hτ k (Nat.le_succ i)),
      (hgr _ (hcell ⟨Nat.zero_le _, Finset.mem_range.1 hi⟩)).rightLim_eq,
      (hgr _ (hcell ⟨Nat.zero_le _, (Finset.mem_range.1 hi).le⟩)).rightLim_eq]
  simpa only [heq] using
    (MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc (μ := hg.vectorMeasure) (B := B)
      hf hτ h₀ hn hξ hmesh hδ)
