/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Algebra
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Normed.Operator.RBounded.Dense

/-!
# Families of Fourier multiplier operators

A bounded operator `T` on `Lᵖ`, `1 ≤ p`, realizes an operator-valued symbol `m` if
`T.HasFourierSymbol m`, that is, `T (𝓕⁻ a) = 𝓕⁻ (m a)` for every integrable frequency datum `a`
with `𝓕⁻ a ∈ Lᵖ`. For a set `M` of symbols, `TauCeti.multiplierOperators p M` is the set of all
operators on `Lᵖ` realizing some symbol in `M`. Bounds for such families, for example `R`-bounds,
are statements about `TauCeti.RBounded.familyBound ν r q (multiplierOperators p M)`.

The main result is that such bounds pass to limits of symbols
(`TauCeti.familyBound_multiplierOperators_le`). Let `F` be a family of operators on `Lᵖ`,
`1 ≤ p < ∞`, between complete spaces, and suppose that every symbol in `M` is the strong almost
everywhere limit of a sequence of norm measurable symbols realized by operators in `F`. Then
`multiplierOperators p M` has bound at most that of `F`, for every output moment and every
probability law with finite scalar input moment of order at least one.

No uniform bound on the approximating symbols is assumed: it follows from the bound of `F`. The
passage to the limit uses dominated convergence in the inverse Fourier integrals and Fatou's lemma
for finite random sums, on the dense set of inverse Fourier transforms of integrable data.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The bounded operators on `Lᵖ` that realize some symbol in the set `M`. -/
def multiplierOperators (M : Set (V → X →L[ℂ] Y)) :
    Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)) :=
  {T | ∃ m ∈ M, T.HasFourierSymbol m}

/-- Membership in the family of operators realizing symbols in `M`. -/
@[simp]
theorem mem_multiplierOperators {M : Set (V → X →L[ℂ] Y)}
    {T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)} :
    T ∈ multiplierOperators p M ↔ ∃ m ∈ M, T.HasFourierSymbol m := (Iff.rfl)

/-- Enlarging the set of symbols enlarges the family of operators. -/
@[gcongr]
theorem multiplierOperators_mono {M N : Set (V → X →L[ℂ] Y)} (h : M ⊆ N) :
    multiplierOperators p M ⊆ multiplierOperators p N := fun _ hT ↦ by
  obtain ⟨m, hm, hT⟩ := mem_multiplierOperators.1 hT
  exact mem_multiplierOperators.2 ⟨m, h hm, hT⟩

/-- **Limits of symbols preserve family bounds.** Let `1 ≤ p < ∞`, let `X` and `Y` be complete, and
let `ν` be a probability law with finite scalar moment of order `q ≥ 1`. Suppose that every symbol
in `M` is the strong almost everywhere limit, with an exceptional null set common to all vectors, of
a sequence of norm measurable symbols realized by operators in `F`. Then the operators realizing
symbols in `M` have bound at most that of `F`, for every output moment `r`. -/
theorem familyBound_multiplierOperators_le [CompleteSpace X] [CompleteSpace Y] {ν : Measure ℂ}
    [IsProbabilityMeasure ν] {r q : ℝ≥0∞} (hp : p ≠ ∞) (hν : MemLp id q ν) (hq : 1 ≤ q)
    {F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))}
    {M : Set (V → X →L[ℂ] Y)}
    (hM : ∀ m ∈ M, ∃ m' : ℕ → V → X →L[ℂ] Y, (∀ n, AEStronglyMeasurable (m' n) volume) ∧
      (∀ n, ∃ T ∈ F, T.HasFourierSymbol (m' n)) ∧
      ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ m' n ξ x) atTop (𝓝 (m ξ x))) :
    RBounded.familyBound ν r q (multiplierOperators p M) ≤ RBounded.familyBound ν r q F := by
  rcases eq_or_ne (eLpNorm id r ν) 0 with h0 | h0
  · rw [RBounded.familyBound_eq_zero_of_eLpNorm_eq_zero h0]
    exact bot_le
  rcases eq_or_ne (RBounded.familyBound ν r q F) ∞ with hF | hF
  · exact hF ▸ le_top
  obtain ⟨B, hB⟩ :=
    (RBounded.isBounded_of_familyBound_ne_top h0 hν.eLpNorm_ne_top hF).exists_norm_le
  refine RBounded.familyBound_Lp_le_of_ae_tendsto hν hq
    (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp) fun G hG ↦ ?_
  obtain ⟨m, hm, hG⟩ := mem_multiplierOperators.1 hG
  obtain ⟨m', hmeas, hreal, hlim⟩ := hM m hm
  choose T hTF hT using hreal
  rintro _ ⟨a, rfl⟩
  refine ⟨T, hTF, ?_⟩
  have ht := tendsto_fourierInv_clm_apply_of_ae_tendsto
    (fun n ↦ (isFourierSymbol_iff.1 (hT n).isFourierSymbol).2)
    -- The approximating symbols are bounded by the operator norms of their realizations.
    (fun n ↦ ((hT n).ae_norm_le (hmeas n)).mono fun _ hξ ↦ hξ.trans (hB _ (hTF n))) hlim
    (fourierInvLpDomain.integrable a)
  filter_upwards [ae_all_iff.2 fun n ↦ (hT n).apply_toLp a, hG.apply_toLp a] with x hTx hGx
  simp only [hTx, hGx]
  exact ht x

end TauCeti
