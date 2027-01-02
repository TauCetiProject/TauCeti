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

Let `X` and `Y` be complex Banach spaces and `1 ≤ p`. This file treats operator-valued symbols that
equal a function `f : ℝ → X →L[ℂ] Y` of bounded variation on an interval `I`, that is, on an
order-connected set, and vanish elsewhere. In all results but the first, the Hilbert transform is
bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`.

* `TauCeti.FourierMultiplierBound.indicator_ordConnected_of_forall_Icc_of_eVariationOn_le`: suppose
  that for every operator `A : X → Y` the symbols equal to `A` on a compact interval and to zero
  elsewhere have Fourier multiplier bound `‖A‖ C`. If the supremum of `‖f‖` on `I` plus the
  variation of `f` on `I` in operator norm is at most `M`, then the symbol has Fourier multiplier
  bound `M C`.
* `TauCeti.FourierMultiplierBound.indicator_ordConnected_of_eVariationOn_le`: the same conclusion if
  the Hilbert transform is bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`.
* `TauCeti.familyBound_multiplierOperators_indicator_of_gaugeVariationNorm_le`: let `p < ∞`, let `ν`
  be a field-symmetric probability law, and let `D` be a family of operators `X → Y` with finite
  bound `R = familyBound ν p p D`. The operators whose symbols are given by some interval `I` and
  some `f` with variation norm `gaugeVariationNorm ℂ D f I ≤ M`, measured in the gauge of `D`, have
  bound at most `M C R`. For uniform phases, `R`-boundedness of `D` thus gives `R`-boundedness of
  this family of multipliers.
* `TauCeti.exists_hasFourierSymbol_indicator_of_gaugeVariationNorm_ne_top`: if `p < ∞` and `D` is
  bounded in operator norm, then every symbol of finite variation norm in the gauge of `D` is
  realized by a bounded operator on `Lᵖ`. A family `D` with finite bound is bounded in operator norm
  if the scalar moment of `ν` of order `p` is finite and nonzero
  (`TauCeti.RBounded.isBounded_of_familyBound_ne_top`).

The set `D` need not be convex or balanced. The assumption `R < ∞` cannot be omitted for `M = 0`:
in an unbounded `D` a nonzero operator can have gauge zero.

A function of bounded variation has at most countably many discontinuities relative to `I`. It is
therefore almost everywhere the limit of step functions on finer and finer grids in compact
subintervals. Each step function is its initial value plus increments on nested tails, so its symbol
is a sum of symbols that are constant on an interval, and the variation norm bounds the total weight
of this sum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal ComplexOrder

namespace TauCeti

open RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {p : ℝ≥0∞} {C : ℝ≥0}

/-! ### A single symbol -/

/-- Suppose that the symbols equal to an operator `A` on a compact interval and to zero elsewhere
have multiplier bound `‖A‖ C`. Then a step function on a grid has multiplier bound `C` times the
norm of its initial value plus the norms of its increments. -/
private theorem fourierMultiplierBound_gridStep
    (h : ∀ (a b : ℝ) (A : X →L[ℂ] Y),
      FourierMultiplierBound p ((Icc a b).indicator fun _ ↦ A) (‖A‖₊ * C))
    (hp : 1 ≤ p) (f : ℝ → X →L[ℂ] Y) (u : ℕ → ℝ) (k : ℕ) (b : ℝ) :
    FourierMultiplierBound p (gridStep f u k b)
      ((‖f (u 0)‖₊ + ∑ i ∈ Finset.range k, ‖f (u (i + 1)) - f (u i)‖₊) * C) := by
  rw [gridStep_def, add_mul, Finset.sum_mul]
  refine (h _ _ _).add ((fourierMultiplierBound_finsetSum hp fun i _ ↦ h (u (i + 1)) b
    (f (u (i + 1)) - f (u i))).congr (.of_eq ?_)) hp
  exact funext fun ξ ↦ (Finset.sum_apply ξ _ _).symm

/-- **Multipliers of bounded variation from interval projections.** Let `1 ≤ p`, and suppose that
for every operator `A : X → Y` the symbols equal to `A` on a compact interval and to zero elsewhere
have Fourier multiplier bound `‖A‖ C`. This holds if the Fourier projections onto compact intervals
are bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. If the supremum of `‖f‖` on the order-connected
set `I` plus the variation of `f` on `I` in operator norm is at most `M`, then the symbol equal to
`f` on `I` and to zero elsewhere has Fourier multiplier bound `M C`. -/
theorem FourierMultiplierBound.indicator_ordConnected_of_forall_Icc_of_eVariationOn_le
    (h : ∀ (a b : ℝ) (A : X →L[ℂ] Y),
      FourierMultiplierBound p ((Icc a b).indicator fun _ ↦ A) (‖A‖₊ * C))
    (hp : 1 ≤ p) {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → X →L[ℂ] Y} {M : ℝ≥0}
    (hf : (⨆ t ∈ I, ‖f t‖ₑ) + eVariationOn f I ≤ M) :
    FourierMultiplierBound p (I.indicator f) (M * C) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [indicator_empty']
    exact fourierMultiplierBound_zero
  have hbv : BoundedVariationOn f I :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans hf)
  obtain ⟨k, u, hu, hmem, hlim⟩ :=
    hbv.locallyBoundedVariationOn.exists_ae_tendsto_gridStep hI hne volume
  refine .of_ae_tendsto (zero_lt_one.trans_le hp).ne'
    (fun n ↦ (stronglyMeasurable_gridStep f (u n) (k n) (u n (k n))).aestronglyMeasurable)
    (fun n ↦ (fourierMultiplierBound_gridStep h hp f _ _ _).mono ?_)
    (hlim.mono fun _ hξ x ↦ hξ.eval_const x)
  -- The weight of each step function is at most the supremum plus the variation.
  gcongr
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [← eNorm_eq_nnNorm, ← eDist_eq_eNorm_sub]
  exact (add_le_add (le_biSup (fun t ↦ ‖f t‖ₑ) (hmem n 0))
    (eVariationOn.sum_le (hu n) (hmem n))).trans hf

/-- **Multipliers of bounded variation on an interval.** Let `1 ≤ p` and let the Hilbert transform
be bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. If the supremum of `‖f‖` on the order-connected
set `I` plus the variation of `f` on `I` in operator norm is at most `M`, then the symbol equal to
`f` on `I` and to zero elsewhere has Fourier multiplier bound `M C`. -/
theorem FourierMultiplierBound.indicator_ordConnected_of_eVariationOn_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → X →L[ℂ] Y} {M : ℝ≥0}
    (hf : (⨆ t ∈ I, ‖f t‖ₑ) + eVariationOn f I ≤ M) :
    FourierMultiplierBound p (I.indicator f) (M * C) :=
  .indicator_ordConnected_of_forall_Icc_of_eVariationOn_le
    (fun _ _ A ↦ .indicator_ordConnected_const hH hp ordConnected_Icc A) hp hI hf

variable [Fact (1 ≤ p)] {D : Set (X →L[ℂ] Y)}

/-- Let `1 ≤ p < ∞` and let the Hilbert transform be bounded on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. If `D`
is bounded in operator norm and `f` has finite variation norm on the order-connected set `I` in the
gauge of `D`, then the symbol equal to `f` on `I` and to zero elsewhere is realized by a bounded
operator on `Lᵖ`. -/
theorem exists_hasFourierSymbol_indicator_of_gaugeVariationNorm_ne_top
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : Bornology.IsBounded D) {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → X →L[ℂ] Y} (hf : gaugeVariationNorm ℂ D f I ≠ ∞) :
    ∃ T : Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ),
      T.HasFourierSymbol (I.indicator f) := by
  obtain ⟨r, hr, hDr⟩ := hD.subset_closedBall_lt 0 0
  lift r to ℝ≥0 using hr.le
  have hle := iSup_eNorm_add_eVariationOn_le_mul_gaugeVariationNorm (𝕜 := ℂ) (f := f) (s := I)
    (by exact_mod_cast hr.ne') hDr
  lift gaugeVariationNorm ℂ D f I to ℝ≥0 using hf with M
  exact (FourierMultiplierBound.indicator_ordConnected_of_eVariationOn_le hH Fact.out hI
    (hle.trans_eq (ENNReal.coe_mul r M).symm)).exists_hasFourierSymbol hp

/-! ### Families of symbols -/

variable (p D) in
/-- The operators on `Lᵖ` whose symbol equals some `A ∈ D` on some interval and zero elsewhere. -/
private def constOperators : Set (Lp X p (volume : Measure ℝ) →L[ℂ] Lp Y p (volume : Measure ℝ)) :=
  multiplierOperators p {m | ∃ I : Set ℝ, I.OrdConnected ∧ ∃ A ∈ D, m = I.indicator fun _ ↦ A}

/-- The symbol equal to `A` on an interval and to zero elsewhere is realized by an operator whose
gauge, with respect to the absolutely convex hull of `constOperators p D`, is at most the gauge of
`A` with respect to `D`. -/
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
  exact ((hS.smul c).congr (.of_eq (indicator_const_smul I c _).symm)).unique hT hp

/-- Let `D` be nonempty. The step function of `f` along a grid in `I` is realized by an operator
whose gauge, with respect to the absolutely convex hull of `constOperators p D`, is at most the
variation norm of `f` on `I` in the gauge of `D`. -/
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
  refine ⟨T₀ + ∑ i ∈ Finset.range k, T i, ?_, ?_⟩
  · refine (hconv.egauge_add_le T₀ _).trans <| (add_le_add hg₀ ?_).trans
      (hu.egauge_add_sum_le_gaugeVariationNorm hmem k)
    exact (hconv.egauge_sum_le (hne.mono subset_absConvexHull) _ T).trans
      (Finset.sum_le_sum fun i _ ↦ hg i)
  · rw [gridStep_def]
    exact hT₀.add ((Finset.range k).hasFourierSymbol_sum fun i _ ↦ hT i)

/-- Let `D` be bounded in operator norm and let `f` have variation norm at most `M` on an interval,
in the gauge of `D`. The symbol equal to `f` on the interval and to zero elsewhere is almost
everywhere the strong limit of a sequence of almost everywhere strongly measurable symbols. Each of
these is realized by zero or by an operator whose gauge, with respect to the absolutely convex hull
of `constOperators p D`, is at most `M`. Zero is adjoined to include the empty interval. -/
private theorem exists_tendsto_indicator
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : Bornology.IsBounded D) {M : ℝ≥0} {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → X →L[ℂ] Y} (hf : gaugeVariationNorm ℂ D f I ≤ M) :
    ∃ m : ℕ → ℝ → X →L[ℂ] Y, (∀ n, AEStronglyMeasurable (m n) volume) ∧
      (∀ n, ∃ T ∈ insert 0 {T | egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ M},
        T.HasFourierSymbol (m n)) ∧
      ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ m n ξ x) atTop (𝓝 (I.indicator f ξ x)) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ ↦ aestronglyMeasurable_zero,
      fun _ ↦ ⟨0, mem_insert _ _, ContinuousLinearMap.hasFourierSymbol_zero⟩, by simp⟩
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ne_empty_iff_nonempty.1 fun h ↦ ?_
    have := (egauge_le_gaugeVariationNorm (f := f) (𝕜 := ℂ) (D := D) hx).trans hf
    simp [h] at this
  have hbv := hD.boundedVariationOn_of_gaugeVariationOn_ne_top (𝕜 := ℂ)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (gaugeVariationOn_le_gaugeVariationNorm.trans hf))
  obtain ⟨k, u, hu, hmem, hlim⟩ :=
    hbv.locallyBoundedVariationOn.exists_ae_tendsto_gridStep hI hne volume
  refine ⟨fun n ↦ gridStep f (u n) (k n) (u n (k n)),
    fun n ↦ (stronglyMeasurable_gridStep _ _ _ _).aestronglyMeasurable, fun n ↦ ?_,
    hlim.mono fun _ hξ x ↦ hξ.eval_const x⟩
  obtain ⟨T, hT, hreal⟩ :=
    exists_hasFourierSymbol_gridStep hH hp hDne f (hu n) (hmem n) (k n) (u n (k n))
  exact ⟨T, mem_insert_of_mem _ (hT.trans hf), hreal⟩

/-- **Family bound for multipliers of bounded variation on intervals.** Let `1 ≤ p < ∞` and let the
Hilbert transform be bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. Let `D` be a family of operators
`X → Y` with finite bound for a field-symmetric probability law `ν`, at the equal moment `p`.
Consider all symbols equal to some `f` on some order-connected set `I` and to zero elsewhere, where
`f` has variation norm at most `M` on `I` in the gauge of `D`. The operators on `Lᵖ` realizing them
have bound at most `M C` times that of `D`. No scalar moment of `ν` is assumed to be finite or
nonzero. -/
theorem familyBound_multiplierOperators_indicator_of_gaugeVariationNorm_le {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : SymmetricLaw ℂ id ν)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (hD : familyBound ν p p D ≠ ∞) (M : ℝ≥0) :
    familyBound ν p p (multiplierOperators p {m | ∃ (I : Set ℝ) (f : ℝ → X →L[ℂ] Y),
      I.OrdConnected ∧ gaugeVariationNorm ℂ D f I ≤ M ∧ m = I.indicator f}) ≤
        M * (C * familyBound ν p p D) := by
  -- If the scalar moment of `ν` vanishes or is infinite, then every family has bound zero.
  rcases eq_or_ne (eLpNorm id p ν) 0 with h0 | h0
  · rw [familyBound_eq_zero_of_eLpNorm_eq_zero h0]
    exact zero_le
  rcases eq_or_ne (eLpNorm id p ν) ∞ with htop | htop
  · rw [familyBound_eq_zero_of_eLpNorm_eq_top htop]
    exact zero_le
  have := hν.isNegInvariant
  have hK : familyBound ν p p (constOperators p D) ≤ C * familyBound ν p p D :=
    familyBound_multiplierOperators_indicator_ordConnected_const_le hν hH hp D
  refine (familyBound_multiplierOperators_le hp
    (F := insert 0 {T | egauge ℂ (absConvexHull ℂ (constOperators p D)) T ≤ M}) ?_).trans ?_
  · rintro _ ⟨I, f, hI, hf, rfl⟩
    exact exists_tendsto_indicator hH hp (isBounded_of_familyBound_ne_top h0 htop hD) hI hf
  · rw [familyBound_insert_zero (Fact.out : 1 ≤ p)]
    exact (familyBound_setOf_egauge_absConvexHull_le hν Fact.out
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD) hK) M).trans
      (mul_le_mul' le_rfl hK)

end TauCeti
