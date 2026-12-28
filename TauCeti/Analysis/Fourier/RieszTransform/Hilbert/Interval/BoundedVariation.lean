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
import TauCeti.MeasureTheory.Function.IntervalStep.Grid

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

/-! ### Operators realizing step functions -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
  {D : Set (X →L[ℂ] Y)}

variable (p D) in
/-- The operators on `Lᵖ` whose symbol equals some `A ∈ D` on some interval and zero elsewhere. -/
private def constOperators : Set (Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)) :=
  multiplierOperators p {m | ∃ I : Set ℝ, I.OrdConnected ∧ ∃ A ∈ D, m = I.indicator fun _ ↦ A}

/-- Operators realizing the terms of a step function add up to an operator realizing the step
function. -/
private theorem hasFourierSymbol_gridStep {f : ℝ → X →L[ℂ] Y} {u : ℕ → ℝ} {k : ℕ} {b : ℝ}
    {T₀ : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)}
    {T : ℕ → Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)}
    (hT₀ : T₀.HasFourierSymbol ((Icc (u 0) b).indicator fun _ ↦ f (u 0)))
    (hT : ∀ i, (T i).HasFourierSymbol
      ((Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i))) :
    (T₀ + ∑ i ∈ Finset.range k, T i).HasFourierSymbol (gridStep f u k b) := by
  rw [gridStep_def]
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
private theorem exists_hasFourierSymbol_gridStep
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : D.Nonempty) (f : ℝ → X →L[ℂ] Y) {I : Set ℝ} {u : ℕ → ℝ} (hu : Monotone u)
    (hmem : ∀ i, u i ∈ I) (k : ℕ) (b : ℝ) :
    ∃ T : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ),
      egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ gaugeVariationNorm ℂ D f I ∧
        T.HasFourierSymbol (gridStep f u k b) := by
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
  refine ⟨T₀ + ∑ i ∈ Finset.range k, T i, ?_, hasFourierSymbol_gridStep hT₀ hT⟩
  refine (hconv.egauge_add_le T₀ _).trans <| (add_le_add hg₀ ?_).trans
    (hu.egauge_add_sum_le_gaugeVariationNorm hmem k)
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
  have hcount := hD.countable_not_continuousWithinAt_of_gaugeVariationOn_ne_top (𝕜 := ℂ)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (gaugeVariationOn_le_gaugeVariationNorm.trans hf))
  obtain ⟨k, u, hu, hmem, hlim⟩ := hI.exists_tendsto_gridStep (E := X →L[ℂ] Y) hne
  have hstep (n : ℕ) :=
    exists_hasFourierSymbol_gridStep hH hp hDne f (hu n) (hmem n) (k n) (u n (k n))
  refine isSymbolLimit_iff.2 ⟨fun n ↦ gridStep f (u n) (k n) (u n (k n)),
    fun n ↦ (stronglyMeasurable_gridStep _ _ _ _).aestronglyMeasurable, fun n ↦ ?_, ?_⟩
  · obtain ⟨T, hT, hreal⟩ := hstep n
    exact ⟨T, mem_insert_of_mem _ (hT.trans hf), hreal⟩
  · filter_upwards [hcount.ae_notMem volume] with ξ hξ x
    exact ((ContinuousLinearMap.apply ℂ Y x).continuous.tendsto _).comp
      (hlim f ξ fun hξI ↦ not_not.1 fun h ↦ hξ ⟨hξI, h⟩)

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
