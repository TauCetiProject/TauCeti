/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Algebra
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.Dense
import TauCeti.Analysis.Normed.Operator.RBounded.Pointwise

/-!
# Families of Fourier multiplier operators

A bounded operator `T` on `Lᵖ`, `1 ≤ p`, realizes an operator-valued symbol `m` if
`T.HasFourierSymbol m`. This means that `m` is essentially bounded in operator norm, that
`ξ ↦ m ξ x` is almost everywhere strongly measurable for every vector `x`, and that
`T (𝓕⁻ a) = 𝓕⁻ (m a)` almost everywhere for every integrable frequency datum `a` with
`𝓕⁻ a ∈ Lᵖ`. For a set `M` of symbols, `TauCeti.multiplierOperators p M` is the set of all operators
on `Lᵖ` realizing some symbol in `M`. Bounds for such families, for example `R`-bounds, are
statements about `TauCeti.RBounded.familyBound ν r q (multiplierOperators p M)`.

The first result is that such bounds pass to limits of symbols
(`TauCeti.familyBound_multiplierOperators_le`). Let `F` be a family of operators on `Lᵖ`,
`1 ≤ p < ∞`, between complete spaces, and suppose that every symbol in `M` is the strong almost
everywhere limit of a sequence of norm measurable symbols realized by operators in `F`. Then
`multiplierOperators p M` has bound at most that of `F`, for every finite measure `ν` and all output
and input moments.

No uniform bound on the approximating symbols is assumed. If the bound of `F` is finite, the scalar
output moment of the law is nonzero and its scalar input moment is finite, then `F` is bounded in
operator norm, and hence the approximating symbols are uniformly essentially bounded. If the bound
of `F` is infinite, the scalar output moment vanishes or the scalar input moment is infinite, then
the comparison is trivial. The passage to the limit uses dominated convergence in the inverse
Fourier integrals and Fatou's lemma for finite random sums, on the dense set of inverse Fourier
transforms of integrable data.

The other results concern products with constant symbols, for `1 ≤ p < ∞` and complete spaces. The
input and output moments are equal and, except in the first result, `ν` is a probability law
invariant under negation.

* `TauCeti.familyBound_multiplierOperators_const_le`: the constant symbols with values in a family
  `D` of operators `X → Y` have bound at most that of `D`, at the moment `p` and for every σ-finite
  measure `ν`.
* `TauCeti.familyBound_multiplierOperators_comp_le`: the pointwise composites of two families of
  symbols realized on `Lᵖ` have bound at most the product of the two bounds.
* `TauCeti.familyBound_multiplierOperators_indicator_const_le`: suppose that the Fourier projections
  onto the members of a collection of sets exist and have bound at most `C`, on `Lᵖ(V; X)` or on
  `Lᵖ(V; Y)`. Then the symbols equal to some `A ∈ D` on a set of the collection and zero elsewhere
  have bound at most `C` times that of `D`, at the moment `p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Limits of symbols preserve family bounds.** Let `1 ≤ p < ∞`, let `X` and `Y` be complete, and
let `ν` be a finite measure. Suppose that every symbol in `M` is the strong almost everywhere
limit, with an exceptional null set common to all vectors, of a sequence of norm measurable symbols
realized by operators in `F`. Then the operators realizing symbols in `M` have bound at most that of
`F`, for every output moment `r` and every input moment `q`. No scalar moment of `ν` is assumed to
be finite or nonzero. -/
theorem familyBound_multiplierOperators_le [CompleteSpace X] [CompleteSpace Y] {ν : Measure ℂ}
    [IsFiniteMeasure ν] {r q : ℝ≥0∞} (hp : p ≠ ∞)
    {F : Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))}
    {M : Set (V → X →L[ℂ] Y)}
    (hM : ∀ m ∈ M, ∃ m' : ℕ → V → X →L[ℂ] Y, (∀ n, AEStronglyMeasurable (m' n) volume) ∧
      (∀ n, ∃ T ∈ F, T.HasFourierSymbol (m' n)) ∧
      ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ m' n ξ x) atTop (𝓝 (m ξ x))) :
    RBounded.familyBound ν r q (multiplierOperators p M) ≤ RBounded.familyBound ν r q F := by
  rcases eq_or_ne (eLpNorm id r ν) 0 with h0 | h0
  · rw [RBounded.familyBound_eq_zero_of_eLpNorm_eq_zero h0]
    exact bot_le
  rcases eq_or_ne (eLpNorm id q ν) ∞ with htop | htop
  · rw [RBounded.familyBound_eq_zero_of_eLpNorm_eq_top htop]
    exact bot_le
  rcases eq_or_ne (RBounded.familyBound ν r q F) ∞ with hF | hF
  · exact hF ▸ le_top
  obtain ⟨B, hB⟩ :=
    (RBounded.isBounded_of_familyBound_ne_top h0 htop hF).exists_norm_le
  refine Dense.familyBound_Lp_le_of_ae_tendsto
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

/-- For `1 ≤ p < ∞` and complete spaces, the operators on `Lᵖ` whose symbols are constant with value
in a family `D` have bound at most that of `D`, at the equal moment `p`. The coefficient law may be
any σ-finite measure. -/
theorem familyBound_multiplierOperators_const_le [CompleteSpace X] [CompleteSpace Y]
    {ν : Measure ℂ} [SigmaFinite ν] (hp : p ≠ ∞) (D : Set (X →L[ℂ] Y)) :
    RBounded.familyBound ν p p (multiplierOperators p ((fun (A : X →L[ℂ] Y) (_ : V) ↦ A) '' D)) ≤
      RBounded.familyBound ν p p D := by
  refine RBounded.familyBound_Lp_le_of_ae_eq_apply hp fun T hT ↦ ?_
  obtain ⟨_, ⟨A, hA, rfl⟩, hT⟩ := mem_multiplierOperators.1 hT
  rw [hT.unique A.hasFourierSymbol_compLpL hp]
  exact ⟨fun _ ↦ A, .of_forall fun _ ↦ hA, fun f ↦ A.coeFn_compLpL f⟩

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- **Products of symbols.** Let `1 ≤ p < ∞`, let `X` be complete, and let `ν` be a probability law
invariant under negation. If all symbols in `R` and `M` are realized by operators on `Lᵖ`, then the
operators realizing the pointwise composites `ξ ↦ r ξ ∘ m ξ` with `r ∈ R` and `m ∈ M` have bound at
most the product of the bounds for `R` and `M`, at every equal moment `q`. -/
theorem familyBound_multiplierOperators_comp_le [CompleteSpace X] [ν.IsNegInvariant] {q : ℝ≥0∞}
    (hp : p ≠ ∞) {R : Set (V → Y →L[ℂ] Z)} {M : Set (V → X →L[ℂ] Y)}
    (hR : ∀ r ∈ R, ∃ S : Lp Y p (volume : Measure V) →L[ℂ] Lp Z p (volume : Measure V),
      S.HasFourierSymbol r)
    (hM : ∀ m ∈ M, ∃ T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
      T.HasFourierSymbol m) :
    RBounded.familyBound ν q q (multiplierOperators p (image2 (fun r m ξ ↦ (r ξ).comp (m ξ)) R M)) ≤
      RBounded.familyBound ν q q (multiplierOperators p R) *
        RBounded.familyBound ν q q (multiplierOperators p M) := by
  refine (RBounded.familyBound_mono fun G hG ↦ ?_).trans
    (RBounded.familyBound_comp_le_of_moment_eq _ _)
  obtain ⟨_, ⟨r, hr, m, hm, rfl⟩, hG⟩ := mem_multiplierOperators.1 hG
  obtain ⟨S, hS⟩ := hR r hr
  obtain ⟨T, hT⟩ := hM m hm
  exact ⟨S, mem_multiplierOperators.2 ⟨r, hr, hS⟩, T, mem_multiplierOperators.2 ⟨m, hm, hT⟩,
    (hS.comp hT).unique hG hp⟩

/-- **Constant operators on sets.** Let `1 ≤ p < ∞`, let `X` and `Y` be complete, and let `ν` be a
probability law invariant under negation. Let `𝓘` be a collection of subsets of `V` whose Fourier
projections, the operators with symbol the identity on `I ∈ 𝓘` and zero elsewhere, exist and have
bound at most `C`, on `Lᵖ(V; X)` or on `Lᵖ(V; Y)`. Then, for a family `D` of operators `X → Y`, the
operators whose symbols equal some `A ∈ D` on some `I ∈ 𝓘` and zero elsewhere have bound at most `C`
times that of `D`, at the equal moment `p`. -/
theorem familyBound_multiplierOperators_indicator_const_le [CompleteSpace X] [CompleteSpace Y]
    [ν.IsNegInvariant] (hp : p ≠ ∞) {𝓘 : Set (Set V)} {C : ℝ≥0∞}
    (h : ((∀ I ∈ 𝓘, ∃ P : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V),
          P.HasFourierSymbol (I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X)) ∧
        RBounded.familyBound ν p p (multiplierOperators p
          {m : V → X →L[ℂ] X | ∃ I ∈ 𝓘, m = I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X}) ≤ C) ∨
      ((∀ I ∈ 𝓘, ∃ P : Lp Y p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
          P.HasFourierSymbol (I.indicator fun _ ↦ ContinuousLinearMap.id ℂ Y)) ∧
        RBounded.familyBound ν p p (multiplierOperators p
          {m : V → Y →L[ℂ] Y | ∃ I ∈ 𝓘, m = I.indicator fun _ ↦ ContinuousLinearMap.id ℂ Y}) ≤ C))
    (D : Set (X →L[ℂ] Y)) :
    RBounded.familyBound ν p p (multiplierOperators p
      {m : V → X →L[ℂ] Y | ∃ I ∈ 𝓘, ∃ A ∈ D, m = I.indicator fun _ ↦ A}) ≤
      C * RBounded.familyBound ν p p D := by
  have hD := familyBound_multiplierOperators_const_le (V := V) (ν := ν) hp D
  have hreal : ∀ m ∈ (fun (A : X →L[ℂ] Y) (_ : V) ↦ A) '' D,
      ∃ T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
        T.HasFourierSymbol m := by
    rintro _ ⟨A, -, rfl⟩
    exact ⟨_, A.hasFourierSymbol_compLpL⟩
  -- Compose the constant symbols with the projections on the side where these are bounded.
  rcases h with ⟨hX, hC⟩ | ⟨hY, hC⟩
  · refine (RBounded.familyBound_mono (multiplierOperators_mono ?_)).trans
      ((familyBound_multiplierOperators_comp_le hp hreal ?_).trans
        ((mul_le_mul' hD hC).trans_eq (mul_comm _ _)))
    · rintro _ ⟨I, hI, A, hA, rfl⟩
      refine ⟨_, ⟨A, hA, rfl⟩, _, ⟨I, hI, rfl⟩, ?_⟩
      simpa only [ContinuousLinearMap.comp_id] using
        comp_indicator_const (s := I) (ContinuousLinearMap.id ℂ X) A.comp A.comp_zero
    · rintro _ ⟨I, hI, rfl⟩
      exact hX I hI
  · refine (RBounded.familyBound_mono (multiplierOperators_mono ?_)).trans
      ((familyBound_multiplierOperators_comp_le hp ?_ hreal).trans (mul_le_mul' hC hD))
    · rintro _ ⟨I, hI, A, hA, rfl⟩
      refine ⟨_, ⟨I, hI, rfl⟩, _, ⟨A, hA, rfl⟩, ?_⟩
      simpa only [ContinuousLinearMap.id_comp] using
        comp_indicator_const (s := I) (ContinuousLinearMap.id ℂ Y) (·.comp A) A.zero_comp
    · rintro _ ⟨I, hI, rfl⟩
      exact hY I hI

end TauCeti
