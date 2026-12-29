/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Algebra
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound
import TauCeti.Analysis.Normed.Operator.RBounded.Dense

/-!
# Families of Fourier multiplier operators

A bounded operator `T` on `Lᵖ`, `1 ≤ p`, realizes an operator-valued symbol `m` if
`T.HasFourierSymbol m`, that is, `T (𝓕⁻ a) = 𝓕⁻ (m a)` for every integrable frequency datum `a`
with `𝓕⁻ a ∈ Lᵖ`. For a set `M` of symbols, `TauCeti.multiplierOperators p M` is the set of all
operators on `Lᵖ` realizing some symbol in `M`. Bounds for such families, for example `R`-bounds,
are statements about `TauCeti.RBounded.familyBound ν p p (multiplierOperators p M)`.

## Main definitions and results

* `TauCeti.IsSymbolLimit F m`: the symbol `m` is the strong almost everywhere limit of a sequence of
  norm measurable symbols that are realized by operators in `F`.
* `TauCeti.familyBound_multiplierOperators_le`: for complete spaces and `1 ≤ p < ∞`, if every symbol
  in `M` is such a limit, then `multiplierOperators p M` has bound at most that of `F`. The
  coefficient law must be a probability law with finite nonzero scalar moment of order `p`.
* `TauCeti.IsSymbolLimit.fourierMultiplierBound`: if `F` has finite bound `R` for a law with finite
  nonzero scalar moment of order `p`, then such a limit has Fourier multiplier bound `R`, between
  complete spaces. In particular, for `p < ∞` it is realized by an operator on `Lᵖ`.

No uniform bound on the approximating symbols is assumed: it follows from the bound of `F`. The
passage to the limit uses dominated convergence in the inverse Fourier integrals and Fatou's lemma
for finite random sums, on the dense set of inverse Fourier transforms of integrable data.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → X →L[ℂ] Y}
  {T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}

variable (p) in
/-- The bounded operators on `Lᵖ` that realize some symbol in the set `M`. -/
def multiplierOperators (M : Set (V → X →L[ℂ] Y)) :
    Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)) :=
  {T | ∃ m ∈ M, T.HasFourierSymbol m}

/-- Membership in the family of operators realizing symbols in `M`. -/
@[simp]
theorem mem_multiplierOperators {M : Set (V → X →L[ℂ] Y)} :
    T ∈ multiplierOperators p M ↔ ∃ m ∈ M, T.HasFourierSymbol m := (Iff.rfl)

/-- Enlarging the set of symbols enlarges the family of operators. -/
@[gcongr]
theorem multiplierOperators_mono {M N : Set (V → X →L[ℂ] Y)} (h : M ⊆ N) :
    multiplierOperators p M ⊆ multiplierOperators p N := fun _ hT ↦ by
  obtain ⟨m, hm, hT⟩ := mem_multiplierOperators.1 hT
  exact mem_multiplierOperators.2 ⟨m, h hm, hT⟩

/-! ### Limits of symbols -/

/-- The symbol `m` is the strong almost everywhere limit of a sequence of symbols that are almost
everywhere strongly measurable in operator norm and are realized by operators in `F`. The
exceptional null set is common to all vectors. -/
def IsSymbolLimit (F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)))
    (m : V → X →L[ℂ] Y) : Prop :=
  ∃ m' : ℕ → V → X →L[ℂ] Y, (∀ n, AEStronglyMeasurable (m' n) volume) ∧
    (∀ n, ∃ T ∈ F, T.HasFourierSymbol (m' n)) ∧
    ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ m' n ξ x) atTop (𝓝 (m ξ x))

/-- The defining property of limits of symbols of operators in `F`. -/
theorem isSymbolLimit_iff
    {F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))} :
    IsSymbolLimit F m ↔ ∃ m' : ℕ → V → X →L[ℂ] Y, (∀ n, AEStronglyMeasurable (m' n) volume) ∧
      (∀ n, ∃ T ∈ F, T.HasFourierSymbol (m' n)) ∧
      ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ m' n ξ x) atTop (𝓝 (m ξ x)) := (Iff.rfl)

/-- Enlarging the family of operators enlarges the set of limits of symbols. -/
theorem IsSymbolLimit.mono
    {F G : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))} (h : F ⊆ G)
    (hm : IsSymbolLimit F m) : IsSymbolLimit G m := by
  obtain ⟨m', hmeas, hreal, hlim⟩ := isSymbolLimit_iff.1 hm
  exact isSymbolLimit_iff.2 ⟨m', hmeas, fun n ↦ (hreal n).imp fun _ hT ↦ ⟨h hT.1, hT.2⟩, hlim⟩

/-- Limits of symbols are unchanged by almost everywhere changes to the limit. -/
theorem IsSymbolLimit.congr
    {F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))}
    {m₂ : V → X →L[ℂ] Y} (hm : IsSymbolLimit F m) (he : m =ᵐ[volume] m₂) : IsSymbolLimit F m₂ := by
  obtain ⟨m', hmeas, hreal, hlim⟩ := isSymbolLimit_iff.1 hm
  refine isSymbolLimit_iff.2 ⟨m', hmeas, hreal, ?_⟩
  filter_upwards [hlim, he] with ξ hξ h
  simpa only [h] using hξ

variable [CompleteSpace X] [CompleteSpace Y] {ν : Measure ℂ}
  {F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))}

/-- Let the law `ν` have finite nonzero scalar moment of order `p`. A symbol realized by a member of
a family with finite bound has that bound as Fourier multiplier bound. -/
theorem _root_.ContinuousLinearMap.HasFourierSymbol.fourierMultiplierBound_familyBound
    (hT : T.HasFourierSymbol m) (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (hF : RBounded.familyBound ν p p F ≠ ∞) (hTF : T ∈ F) :
    FourierMultiplierBound p m (RBounded.familyBound ν p p F).toNNReal := by
  refine hT.fourierMultiplierBound.mono (ENNReal.coe_le_coe.1 ?_)
  rw [ENNReal.coe_toNNReal hF, ← eNorm_eq_nnNorm]
  exact RBounded.eNorm_le_familyBound h0 hν.eLpNorm_ne_top hTF

/-- Let the law `ν` have finite nonzero scalar moment of order `p`, and let `F` be a family of
operators with finite bound. Every strong almost everywhere limit of norm measurable
symbols of operators in `F` has the bound of `F` as Fourier multiplier bound. -/
theorem IsSymbolLimit.fourierMultiplierBound (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (hF : RBounded.familyBound ν p p F ≠ ∞) (hm : IsSymbolLimit F m) :
    FourierMultiplierBound p m (RBounded.familyBound ν p p F).toNNReal := by
  obtain ⟨m', hmeas, hreal, hlim⟩ := isSymbolLimit_iff.1 hm
  refine .of_ae_tendsto (zero_lt_one.trans_le Fact.out).ne' hmeas (fun n ↦ ?_) hlim
  obtain ⟨T, hTF, hT⟩ := hreal n
  exact hT.fourierMultiplierBound_familyBound hν h0 hF hTF

/-- **Limits of symbols preserve family bounds.** Let `1 ≤ p < ∞` and let `ν` be a probability law
with finite nonzero scalar moment of order `p`. If every symbol in `M` is a strong almost everywhere
limit of norm measurable symbols of operators in `F`, then the operators realizing symbols in `M`
have bound at most that of `F`. -/
theorem familyBound_multiplierOperators_le [IsProbabilityMeasure ν] (hp : p ≠ ∞)
    (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) {M : Set (V → X →L[ℂ] Y)}
    (hM : ∀ m ∈ M, IsSymbolLimit F m) :
    RBounded.familyBound ν p p (multiplierOperators p M) ≤ RBounded.familyBound ν p p F := by
  rcases eq_or_ne (RBounded.familyBound ν p p F) ∞ with hF | hF
  · exact hF ▸ le_top
  refine RBounded.familyBound_Lp_le_of_ae_tendsto hp hν Fact.out
    (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp) fun G hG ↦ ?_
  obtain ⟨m, hm, hG⟩ := mem_multiplierOperators.1 hG
  obtain ⟨m', hmeas, hreal, hlim⟩ := isSymbolLimit_iff.1 (hM m hm)
  choose T hTF hT using hreal
  rintro _ ⟨a, rfl⟩
  refine ⟨T, hTF, ?_⟩
  -- The bound of `F` is a common essential bound for the approximating symbols.
  have hB (n : ℕ) : ∀ᵐ ξ ∂volume, ‖m' n ξ‖ ≤ (RBounded.familyBound ν p p F).toNNReal :=
    ((hT n).fourierMultiplierBound_familyBound hν h0 hF (hTF n)).ae_norm_le
      (zero_lt_one.trans_le Fact.out).ne' (hmeas n)
  have ht := tendsto_fourierInv_clm_apply_of_ae_tendsto
    (fun n ↦ (isFourierSymbol_iff.1 (hT n).isFourierSymbol).2) hB hlim
    (fourierInvLpDomain.integrable a)
  filter_upwards [ae_all_iff.2 fun n ↦ (hT n).apply_toLp a, hG.apply_toLp a] with x hTx hGx
  simp only [hTx, hGx]
  exact ht x

end TauCeti
