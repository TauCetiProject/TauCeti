/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Gauge.Variation
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval.Family
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.Hull
import TauCeti.Topology.EMetricSpace.PartitionVariation
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Fourier multipliers of bounded variation on an interval

Let `X` and `Y` be complex Banach spaces, `1 ≤ p < ∞`, and suppose that the Hilbert transform is
bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. Let `D` be a family of operators `X → Y` with finite
bound `R = familyBound ν p p D`, where `ν` is a field-symmetric probability law with finite nonzero
scalar moment of order `p`. For uniform phases this says that `D` is `R`-bounded.

Consider the symbols that equal a function `f : ℝ → X →L[ℂ] Y` on an interval `I`, that is, on an
order-connected set, and vanish elsewhere, where the variation norm
`gaugeVariationNorm ℂ D f I ≤ M` is measured in the gauge of `D`. Both `I` and `f` may vary.

* `TauCeti.fourierMultiplierBound_indicator_of_gaugeVariationNorm_le`: every such symbol has Fourier
  multiplier bound `M C R`, so it is realized by a bounded operator on `Lᵖ`.
* `TauCeti.familyBound_multiplierOperators_indicator_of_gaugeVariationNorm_le`: the family of all
  operators realizing such symbols has bound at most `M C R` for the law `ν`.

The set `D` need not be convex or balanced. The assumption `R < ∞` cannot be omitted for `M = 0`:
in an unbounded `D` a nonzero operator can have gauge zero.

A function of finite variation norm has at most countably many discontinuities relative to `I`. It
is therefore almost everywhere the limit of step functions on finer and finer grids in compact
subintervals. Each step function is its initial value plus increments on nested tails, so the
operator that realizes it is a combination of operators whose symbols are constant on an interval.
The variation norm bounds the total weight of this combination.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal FourierTransform ComplexOrder Pointwise

namespace TauCeti

open RBounded

/-! ### Step functions on grids -/

section Step

variable {E : Type*} [AddCommGroup E]

/-- The step function on `[u 0, b]` with initial value `f (u 0)` and the increments of `f` along
the grid `u 0, …, u k`, written as a sum over the nested tails `[u (i + 1), b]`. -/
private def stepFun (f : ℝ → E) (u : ℕ → ℝ) (k : ℕ) (b : ℝ) : ℝ → E :=
  ((Icc (u 0) b).indicator fun _ ↦ f (u 0)) +
    ∑ i ∈ Finset.range k, (Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i)

/-- Along a monotone grid the increments up to `ξ` add up to the value at the last grid point
before `ξ`. -/
private theorem exists_add_sum_ite_eq {u : ℕ → ℝ} (hu : Monotone u) (F : ℕ → E) {ξ : ℝ}
    (h0 : u 0 ≤ ξ) (k : ℕ) : ∃ j ≤ k, u j ≤ ξ ∧ (j < k → ξ < u (j + 1)) ∧
      F 0 + ∑ i ∈ Finset.range k, (if u (i + 1) ≤ ξ then F (i + 1) - F i else 0) = F j := by
  induction k with
  | zero => exact ⟨0, le_rfl, h0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨j, hjk, hj, hlt, hsum⟩ := ih
    simp only [Finset.sum_range_succ, ← add_assoc, hsum]
    rcases hjk.lt_or_eq with hjk | hjk
    · have hk : ¬u (k + 1) ≤ ξ := not_le.2 ((hlt hjk).trans_le (hu (by omega)))
      exact ⟨j, by omega, hj, fun _ ↦ hlt hjk, by rw [ite_eq_right hk, add_zero]⟩
    · by_cases h : u (k + 1) ≤ ξ
      · exact ⟨k + 1, le_rfl, h, by simp, by rw [ite_eq_left h, hjk, add_sub_cancel]⟩
      · exact ⟨j, by omega, hj, fun _ ↦ hjk ▸ not_le.1 h, by rw [ite_eq_right h, add_zero]⟩

/-- On `[u 0, b]` the step function takes the value of `f` at the last grid point before `ξ`. -/
private theorem exists_stepFun_eq {f : ℝ → E} {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) {b ξ : ℝ}
    (hξ : ξ ∈ Icc (u 0) b) :
    ∃ j ≤ k, u j ≤ ξ ∧ (j < k → ξ < u (j + 1)) ∧ stepFun f u k b ξ = f (u j) := by
  obtain ⟨j, hjk, hj, hlt, hsum⟩ := exists_add_sum_ite_eq hu (fun i ↦ f (u i)) hξ.1 k
  refine ⟨j, hjk, hj, hlt, ?_⟩
  simpa [stepFun, indicator_apply, hξ.1, hξ.2] using hsum

/-- Outside `[u 0, b]` the step function vanishes. -/
private theorem stepFun_of_notMem {f : ℝ → E} {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) {b ξ : ℝ}
    (hξ : ξ ∉ Icc (u 0) b) : stepFun f u k b ξ = 0 := by
  have h (i : ℕ) : ξ ∉ Icc (u (i + 1)) b := fun h ↦ hξ ⟨(hu (Nat.zero_le _)).trans h.1, h.2⟩
  simp only [stepFun, Pi.add_apply, Finset.sum_apply, indicator_of_notMem hξ,
    indicator_of_notMem (h _), Finset.sum_const_zero, add_zero]

/-- A nonempty order-connected set contains compact intervals `[a n, b n]`, each with a grid of mesh
at most `1 / (n + 1)`, such that every point of the set lies in all but finitely many of them. -/
private theorem exists_grids {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      (∀ n, ∀ i < k n, u n (i + 1) - u n i ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ ξ ∈ I, ∀ᶠ n in atTop, ξ ∈ Icc (u n 0) (u n (k n)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hI.exists_iUnion_Icc_eq hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hab.symm.subset hx)
  -- From the index `N` on, the compact intervals contain `x`, so they are nonempty.
  have hle (n : ℕ) : a (n + N) ≤ b (n + N) :=
    (ha (Nat.le_add_left N n)).trans ((hN.1.trans hN.2).trans (hb (Nat.le_add_left N n)))
  have hgrid (n : ℕ) : ∃ (k : ℕ) (u : ℕ → ℝ), Monotone u ∧ (u 0 = a (n + N) ∧ u k = b (n + N)) ∧
      (∀ i, u i ∈ Icc (a (n + N)) (b (n + N))) ∧ ∀ i < k, u (i + 1) - u i ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨k, u, hu, -, hends, hmem, -, hmesh, -⟩ :=
      exists_nested_grids_tendsto_sum_edist (fun _ ↦ (0 : ℝ)) (hle n)
        (fun _ ↦ 1 / ((n : ℝ) + 1)) fun _ ↦ by positivity
    exact ⟨k 0, u 0, hu 0, hends 0, hmem 0, hmesh 0⟩
  choose k u hu hends hmem hmesh using hgrid
  refine ⟨k, u, hu, fun n i ↦ hab.subset (mem_iUnion.2 ⟨n + N, hmem n i⟩), hmesh, fun ξ hξ ↦ ?_⟩
  obtain ⟨K, hK⟩ := mem_iUnion.1 (hab.symm.subset hξ)
  filter_upwards [eventually_ge_atTop K] with n hn
  rw [(hends n).1, (hends n).2]
  exact ⟨(ha (by omega)).trans hK.1, hK.2.trans (hb (by omega))⟩

/-- A function on a nonempty order-connected set with at most countably many relative
discontinuities is almost everywhere the limit of step functions along grids in the set. -/
private theorem exists_tendsto_stepFun [TopologicalSpace E] {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nonempty) {f : ℝ → E} (hf : {x ∈ I | ¬ContinuousWithinAt f I x}.Countable) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        Tendsto (fun n ↦ stepFun f (u n) (k n) (u n (k n)) ξ) atTop (𝓝 (I.indicator f ξ)) := by
  obtain ⟨k, u, hu, hmem, hmesh, hev⟩ := exists_grids hI hne
  refine ⟨k, u, hu, hmem, ?_⟩
  filter_upwards [hf.ae_notMem volume] with ξ hξ
  by_cases hξI : ξ ∈ I
  swap
  · rw [indicator_of_notMem hξI]
    refine tendsto_const_nhds.congr fun n ↦ (stepFun_of_notMem (hu n) _ fun h ↦ hξI ?_).symm
    exact hI.out (hmem n 0) (hmem n (k n)) h
  have hcont : ContinuousWithinAt f I ξ := by
    by_contra h
    exact hξ ⟨hξI, h⟩
  -- The step function takes the value of `f` at a grid point close to `ξ`.
  have hpt : ∀ᶠ n : ℕ in atTop, ∃ t, t ∈ I ∧ dist t ξ ≤ 1 / ((n : ℝ) + 1) ∧
      stepFun f (u n) (k n) (u n (k n)) ξ = f t := by
    filter_upwards [hev ξ hξI] with n hn
    obtain ⟨j, hjk, hj, hlt, hstep⟩ := exists_stepFun_eq (f := f) (hu n) (k n) hn
    refine ⟨u n j, hmem n j, ?_, hstep⟩
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hj)]
    rcases hjk.lt_or_eq with hjk | rfl
    · linarith [hlt hjk, hmesh n j hjk]
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith [hn.2]
  obtain ⟨t, ht⟩ := hpt.choice
  have htξ : Tendsto t atTop (𝓝[I] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (ht.mono fun _ h ↦ h.2.1)
        tendsto_one_div_add_atTop_nhds_zero_nat, ht.mono fun _ h ↦ h.1⟩
  rw [indicator_of_mem hξI]
  exact (hcont.tendsto.comp htξ).congr' (ht.mono fun _ h ↦ h.2.2.symm)

end Step

/-! ### Operators realizing step functions -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
  {D : Set (X →L[ℂ] Y)}

variable (p D) in
/-- The operators on `Lᵖ` whose symbol equals some `A ∈ D` on some interval and zero elsewhere. -/
private def constOperators : Set (Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)) :=
  multiplierOperators p {m | ∃ I : Set ℝ, I.OrdConnected ∧ ∃ A ∈ D, m = I.indicator fun _ ↦ A}

/-- Step functions are strongly measurable in operator norm. -/
private theorem aestronglyMeasurable_stepFun (f : ℝ → X →L[ℂ] Y) (u : ℕ → ℝ) (k : ℕ) (b : ℝ) :
    AEStronglyMeasurable (stepFun f u k b) (volume : Measure ℝ) := by
  have h (a : ℝ) (A : X →L[ℂ] Y) :
      AEStronglyMeasurable ((Icc a b).indicator fun _ ↦ A) (volume : Measure ℝ) :=
    (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  rw [stepFun]
  exact (h _ _).add (Finset.aestronglyMeasurable_sum _ fun i _ ↦ h _ _)

/-- Operators realizing the terms of a step function add up to an operator realizing the step
function. -/
private theorem hasFourierSymbol_stepFun {f : ℝ → X →L[ℂ] Y} {u : ℕ → ℝ} {k : ℕ} {b : ℝ}
    {T₀ : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)}
    {T : ℕ → Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)}
    (hT₀ : T₀.HasFourierSymbol ((Icc (u 0) b).indicator fun _ ↦ f (u 0)))
    (hT : ∀ i, (T i).HasFourierSymbol
      ((Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i))) :
    (T₀ + ∑ i ∈ Finset.range k, T i).HasFourierSymbol (stepFun f u k b) := by
  rw [stepFun]
  exact hT₀.add (.finsetSum _ fun i _ ↦ hT i)

variable [CompleteSpace X] [CompleteSpace Y]

/-- An operator realizing the symbol `A` on an interval has gauge, with respect to the operators
with symbols in `D` on intervals, at most the gauge of `A` with respect to `D`. -/
private theorem exists_hasFourierSymbol_egauge_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (A : X →L[ℂ] Y) {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ T : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ),
      T.HasFourierSymbol (I.indicator fun _ ↦ A) ∧
        egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ egauge ℂ D A := by
  have hex (B : X →L[ℂ] Y) := (FourierMultiplierBound.indicator_ordConnected_const hH
    (Fact.out : 1 ≤ p) hI B).exists_hasFourierSymbol hp
  obtain ⟨T, hT⟩ := hex A
  refine ⟨T, hT, (egauge_anti ℂ subset_absConvexHull T).trans (le_egauge_iff.2 fun c hc ↦ ?_)⟩
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨S, hS⟩ := hex B
  -- By uniqueness of realizations, `T` is the multiple by `c` of the operator for `B ∈ D`.
  refine egauge_le_of_mem_smul ⟨S, mem_multiplierOperators.2 ⟨_, ⟨I, hI, B, hB, rfl⟩, hS⟩, ?_⟩
  refine ((hS.smul c).congr (.of_forall fun ξ ↦ ?_)).unique hT hp
  by_cases hξ : ξ ∈ I <;> simp [hξ]

/-- A step function along a grid is realized by an operator whose gauge is at most the variation
norm. -/
private theorem exists_hasFourierSymbol_stepFun
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : D.Nonempty) (f : ℝ → X →L[ℂ] Y) {I : Set ℝ} {u : ℕ → ℝ} (hu : Monotone u)
    (hmem : ∀ i, u i ∈ I) (k : ℕ) (b : ℝ) :
    ∃ T : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ),
      egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ gaugeVariationNorm ℂ D f I ∧
        T.HasFourierSymbol (stepFun f u k b) := by
  have hne : (constOperators p D).Nonempty := by
    obtain ⟨A, hA⟩ := hD
    obtain ⟨S, hS⟩ := (FourierMultiplierBound.indicator_ordConnected_const hH
      (Fact.out : 1 ≤ p) ordConnected_univ A).exists_hasFourierSymbol hp
    exact ⟨S, mem_multiplierOperators.2 ⟨_, ⟨univ, ordConnected_univ, A, hA, rfl⟩, hS⟩⟩
  have hex (a : ℝ) (A : X →L[ℂ] Y) :=
    exists_hasFourierSymbol_egauge_le (D := D) hH hp A (ordConnected_Icc (a := a) (b := b))
  obtain ⟨T₀, hT₀, hg₀⟩ := hex (u 0) (f (u 0))
  choose T hT hg using fun i ↦ hex (u (i + 1)) (f (u (i + 1)) - f (u i))
  have hconv : AbsConvex ℂ (absConvexHull ℂ (constOperators p D)) := absConvex_absConvexHull
  refine ⟨T₀ + ∑ i ∈ Finset.range k, T i, ?_, hasFourierSymbol_stepFun hT₀ hT⟩
  refine (hconv.egauge_add_le T₀ _).trans <| (add_le_add hg₀ ?_).trans
    (egauge_add_sum_le_gaugeVariationNorm hu hmem k)
  exact (hconv.egauge_sum_le (hne.mono subset_absConvexHull) _ T).trans
    (Finset.sum_le_sum fun i _ ↦ hg i)

/-! ### Symbols of bounded variation -/

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- A symbol of finite variation norm on an interval is a limit of step functions, all realized by
operators whose gauge is at most the variation norm. The zero operator is adjoined to include the
empty interval. -/
private theorem isSymbolLimit_indicator
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : Bornology.IsBounded D) {M : ℝ≥0} {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → X →L[ℂ] Y} (hf : gaugeVariationNorm ℂ D f I ≤ M) :
    IsSymbolLimit (insert 0 {T | egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ M})
      (I.indicator f) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact isSymbolLimit_iff.2 ⟨fun _ ↦ 0, fun _ ↦ aestronglyMeasurable_zero,
      fun _ ↦ ⟨0, mem_insert _ _, ContinuousLinearMap.hasFourierSymbol_zero⟩, by simp⟩
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ne_empty_iff_nonempty.1 fun h ↦ ?_
    have := (egauge_le_gaugeVariationNorm (f := f) (𝕜 := ℂ) (D := D) hx).trans hf
    simp [h] at this
  obtain ⟨k, u, hu, hmem, hlim⟩ := exists_tendsto_stepFun hI hne
    (countable_not_continuousWithinAt_of_gaugeVariationOn_ne_top (𝕜 := ℂ) hD (ne_top_of_le_ne_top
      ENNReal.coe_ne_top (gaugeVariationOn_le_gaugeVariationNorm.trans hf)))
  have hstep (n : ℕ) :=
    exists_hasFourierSymbol_stepFun hH hp hDne f (hu n) (hmem n) (k n) (u n (k n))
  refine isSymbolLimit_iff.2 ⟨fun n ↦ stepFun f (u n) (k n) (u n (k n)),
    fun n ↦ aestronglyMeasurable_stepFun _ _ _ _, fun n ↦ ?_, ?_⟩
  · obtain ⟨T, hT, hreal⟩ := hstep n
    exact ⟨T, mem_insert_of_mem _ (hT.trans hf), hreal⟩
  · filter_upwards [hlim] with ξ hξ x
    exact ((ContinuousLinearMap.apply ℂ Y x).continuous.tendsto _).comp hξ

/-- The operators approximating symbols of variation norm at most `M` have bound at most
`M C R`. -/
private theorem familyBound_insert_zero_setOf_egauge_le (hν : SymmetricLaw ℂ id ν)
    (hνp : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : familyBound ν p p D ≠ ∞) (M : ℝ≥0) :
    familyBound ν p p (insert 0 {T | egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ M}) ≤
      M * (C * familyBound ν p p D) := by
  have := hν.isNegInvariant
  have hK : familyBound ν p p (constOperators p D) ≤ C * familyBound ν p p D :=
    familyBound_multiplierOperators_indicator_const_le hν hνp h0 hH hp D
  rw [familyBound_insert_zero (Fact.out : 1 ≤ p)]
  refine (familyBound_setOf_egauge_absConvexHull_le hν Fact.out
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD) hK) M).trans
    (mul_le_mul' le_rfl hK)

/-- **Multipliers of bounded variation on an interval.** Let `1 ≤ p < ∞` and let the Hilbert
transform be bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. Let `D` be a family of operators
`X → Y` with finite bound for a field-symmetric probability law `ν` with finite nonzero scalar
moment of order `p`. If `f` has variation norm at most `M` on the order-connected set `I` in the
gauge of `D`, then the symbol equal to `f` on `I` and to zero elsewhere has Fourier multiplier
bound `M C R`, where `R` is the bound of `D`. -/
theorem fourierMultiplierBound_indicator_of_gaugeVariationNorm_le (hν : SymmetricLaw ℂ id ν)
    (hνp : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : familyBound ν p p D ≠ ∞) {M : ℝ≥0} {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → X →L[ℂ] Y} (hf : gaugeVariationNorm ℂ D f I ≤ M) :
    FourierMultiplierBound p (I.indicator f) (M * (C * (familyBound ν p p D).toNNReal)) := by
  have hS := familyBound_insert_zero_setOf_egauge_le hν hνp h0 hH hp hD M
  have htop : (M * (C * familyBound ν p p D) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD)
  have hDb := isBounded_of_familyBound_ne_top h0 hνp.eLpNorm_ne_top hD
  refine ((isSymbolLimit_indicator hH hp hDb hI hf).fourierMultiplierBound hνp h0
    (ne_top_of_le_ne_top htop hS)).mono ?_
  exact (ENNReal.toNNReal_mono htop hS).trans_eq (by simp only [ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe])

/-- **Family bound for multipliers of bounded variation on intervals.** Let `1 ≤ p < ∞` and let the
Hilbert transform be bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. Let `D` be a family of operators
`X → Y` with finite bound for a field-symmetric probability law `ν` with finite nonzero scalar
moment of order `p`. Consider all symbols equal to some `f` on some order-connected set `I` and to
zero elsewhere, where `f` has variation norm at most `M` on `I` in the gauge of `D`. The operators
on `Lᵖ` realizing them have bound at most `M C` times that of `D`. -/
theorem familyBound_multiplierOperators_indicator_of_gaugeVariationNorm_le
    (hν : SymmetricLaw ℂ id ν) (hνp : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : familyBound ν p p D ≠ ∞) (M : ℝ≥0) :
    familyBound ν p p (multiplierOperators p {m | ∃ (I : Set ℝ) (f : ℝ → X →L[ℂ] Y),
      I.OrdConnected ∧ gaugeVariationNorm ℂ D f I ≤ M ∧ m = I.indicator f}) ≤
        M * (C * familyBound ν p p D) := by
  refine (familyBound_multiplierOperators_le hp hνp h0 ?_).trans
    (familyBound_insert_zero_setOf_egauge_le hν hνp h0 hH hp hD M)
  rintro _ ⟨I, f, hI, hf, rfl⟩
  exact isSymbolLimit_indicator hH hp
    (isBounded_of_familyBound_ne_top h0 hνp.eLpNorm_ne_top hD) hI hf

end TauCeti
