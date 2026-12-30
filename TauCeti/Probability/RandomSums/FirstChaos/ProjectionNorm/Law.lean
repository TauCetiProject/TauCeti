/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Basic
import TauCeti.Probability.RandomSums.Norm.EssentialSupremum
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Probability.RandomSums.Realization

/-!
# First-order projections and the law of the coordinates

Let `a i` be independent scalar random variables with a common law `ν` that are their own
biorthogonal tests, for example centered variables of second absolute moment one. The projection
`P f = ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of `Lᵖ(μ; E)` onto the random sums with `n = |t|`
coordinates is the truncation `TauCeti.BiorthogonalAt.truncation`. For Rademacher variables it is
the Rademacher projection, whose boundedness uniformly in `n` defines K-convexity of `E`.

Suppose that `ν` is invariant under conjugation, as is every law invariant under multiplication by
scalars of modulus one (`TauCeti.SymmetricLaw.map_star_eq`). Then the norm of `P` is the supremum
over the `n`-tuples `x` in `E` of the ratio of `ν.lawNorm p x`, the `Lᵖ` norm of a random sum with
independent coefficients of law `ν`, and the dual test
`sup {|∑ i, y i (x i)| : ν.lawNorm p' y ≤ 1}` over tuples `y` in `E⋆`
(`TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup_lawNorm`). In particular it depends only on `ν`,
`p`, `E` and `n`, not on the probability space or the coordinates
(`TauCeti.BiorthogonalAt.enorm_truncation_eq_of_card_eq`).

A change of the law or the exponent changes the norm by at most the product of a comparison
constant for random sums in `E` and one for random sums in `E⋆` at the conjugate exponents
(`TauCeti.BiorthogonalAt.enorm_truncation_le_mul_mul_of_forall_lawNorm_le`). We record four cases.

* Two exponents and one law, with moment comparisons in `E` and `E⋆`
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_mul_mul_of_momentBound`).
* If `ν` is invariant under scalars of modulus one and `ξ` has law `ν`, then the norm for `ν` is at
  least `‖ξ‖₁²` times the norm for unit coordinates
  (`TauCeti.BiorthogonalAt.eLpNorm_one_sq_mul_enorm_truncation_le`).
* Conversely the norm for `ν` is at most `‖ξ‖_∞²` times the norm for unit coordinates
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_eLpNorm_top_sq_mul`). This is of interest for
  bounded `ξ`.
* On a complex space the norms for real signs and for uniform phases differ by a factor of at most
  `π² / 4` (`TauCeti.BiorthogonalAt.enorm_truncation_phaseLaw_le` and
  `TauCeti.BiorthogonalAt.enorm_truncation_rademacherMeasure_le`).

All statements include the endpoints `p = 1` and `p = ∞` if the coordinates are bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.1–7.4.8, pp. 109–113, and pp. 121–122.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability (phaseLaw rademacherMeasure)
open scoped ENNReal NNReal ComplexConjugate Real

namespace TauCeti.BiorthogonalAt

section RCLike

variable {Ω Ω' ι ι' κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [RCLike 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype κ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {μ' : Measure Ω'} {ν ν' : Measure 𝕜} {p p' : ℝ≥0∞}
  {a : ι → Ω → 𝕜} {a' : ι' → Ω' → 𝕜} {t : Finset ι} {t' : Finset ι'}

/-- The coefficient sums of independent coordinates with common law `ν` have the norm
`ν.lawNorm`. -/
private theorem jointSumNorm_eq_lawNorm (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (e : κ ≃ t) (q : ℝ≥0∞) (x : κ → E) :
    jointSumNorm (fun k ↦ a (e k)) q μ x = ν.lawNorm q x := by
  rw [jointSumNorm_def]
  exact (hi.precomp (Subtype.val_injective.comp e.injective)).eLpNorm_sum_smul_eq_lawNorm
    (fun k ↦ ha (e k)) q x

/-- The coefficient sums of the conjugates of independent coordinates with a common
conjugation-invariant law `ν` have the norm `ν.lawNorm`. -/
private theorem jointSumNorm_conj_eq_lawNorm (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.map star = ν) (e : κ ≃ t) (q : ℝ≥0∞) (x : κ → E) :
    jointSumNorm (fun k ω ↦ conj (a (e k) ω)) q μ x = ν.lawNorm q x := by
  have hs : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  exact jointSumNorm_eq_lawNorm (a := fun i ω ↦ star (a i ω)) (hi.comp _ fun _ ↦ hs)
    (fun i ↦ (show HasLaw star ν ν from ⟨hs.aemeasurable, hν⟩).comp (ha i)) e q x

variable [Fact (1 ≤ p)] [Fact (1 ≤ p')] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The exact norm of the first-order projection.** For independent coordinates `a i` with a
common conjugation-invariant law `ν`, the projection `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of
`Lᵖ(μ; E)` has norm equal to the best constant in the estimate of `ν.lawNorm p x` by the dual test
of `x`, the supremum of `|∑ k, y k (x k)|` over the functionals with `ν.lawNorm p' y ≤ 1`. The
tuples `x` are indexed by any type `κ` with as many elements as `t`. -/
theorem enorm_truncation_eq_iSup_lawNorm (h : BiorthogonalAt a a p μ) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.map star = ν) (e : κ ≃ t) :
    ‖h.truncation E t‖ₑ = ⨆ x : κ → E, ν.lawNorm p x /
      ⨆ (y : κ → StrongDual 𝕜 E) (_ : ν.lawNorm p.conjExponent y ≤ 1), ‖∑ k, y k (x k)‖ₑ := by
  have := hi.isProbabilityMeasure
  simp only [h.enorm_truncation_eq_iSup e (.inr inferInstance) (.inr inferInstance),
    jointDualNorm_def, jointSumNorm_eq_lawNorm hi ha, jointSumNorm_conj_eq_lawNorm hi ha hν,
    NormedSpace.dual_def]

/-- **Change of law and exponent.** Let `a i` be independent with a common conjugation-invariant law
`ν`, and `a' i` independent with a common conjugation-invariant law `ν'`, possibly on another
probability space. If random sums with law `ν'` at the exponent `p'` are at most `A` times those
with law `ν` at `p` for vectors in `E`, and at the conjugate exponents at most `B` times those with
law `ν` for functionals in `E⋆`, then the norm of the projection for `a'` at `p'` is at most `A * B`
times that for `a` at `p`, for equally many coordinates. -/
theorem enorm_truncation_le_mul_mul_of_forall_lawNorm_le (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.map star = ν)
    (h' : BiorthogonalAt a' a' p' μ') (hi' : iIndepFun a' μ') (ha' : ∀ i, HasLaw (a' i) ν' μ')
    (hν' : ν'.map star = ν') (e : κ ≃ t) (e' : κ ≃ t') {A B : ℝ≥0∞}
    (hA : ∀ x : κ → E, ν'.lawNorm p' x ≤ A * ν.lawNorm p x)
    (hB : ∀ y : κ → StrongDual 𝕜 E,
      ν'.lawNorm p'.conjExponent y ≤ B * ν.lawNorm p.conjExponent y) :
    ‖h'.truncation E t'‖ₑ ≤ A * B * ‖h.truncation E t‖ₑ := by
  have := hi.isProbabilityMeasure
  refine h.enorm_truncation_le_mul_mul_of_forall_jointSumNorm_le h' e e' (.inr inferInstance)
    (.inr inferInstance) (fun x ↦ ?_) fun y ↦ ?_
  · simpa only [jointSumNorm_eq_lawNorm hi ha, jointSumNorm_eq_lawNorm hi' ha'] using hA x
  · simpa only [jointSumNorm_conj_eq_lawNorm hi ha hν, jointSumNorm_conj_eq_lawNorm hi' ha' hν']
      using hB y

/-- The norm of the first-order projection depends only on the common law of the independent
coordinates, assumed conjugation-invariant, and on their number. -/
theorem enorm_truncation_eq_of_card_eq (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun a' μ') (ha' : ∀ i, HasLaw (a' i) ν μ') (hν : ν.map star = ν)
    (hcard : t.card = t'.card) : ‖h.truncation E t‖ₑ = ‖h'.truncation E t'‖ₑ := by
  rw [h.enorm_truncation_eq_iSup_lawNorm hi ha hν (.refl t),
    h'.enorm_truncation_eq_iSup_lawNorm hi' ha' hν (Finset.equivOfCardEq hcard)]

/-- **Change of exponent.** If moments of random sums with law `ν` satisfy the comparison from `p`
to `p'` in `E` with constant `A` and the comparison between the conjugate exponents in `E⋆` with
constant `B`, then the norm of the projection at `p'` is at most `A * B` times the norm at `p`. -/
theorem enorm_truncation_le_mul_mul_of_momentBound [IsProbabilityMeasure ν]
    (h : BiorthogonalAt a a p μ) (h' : BiorthogonalAt a a p' μ) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.map star = ν) {A B : ℝ≥0} (hA : MomentBound ν E p' p A)
    (hB : MomentBound ν (StrongDual 𝕜 E) p'.conjExponent p.conjExponent B) :
    ‖h'.truncation E t‖ₑ ≤ A * B * ‖h.truncation E t‖ₑ :=
  h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi ha hν h' hi ha hν (.refl t) (.refl t)
    (fun x ↦ by simpa only [lawNorm_def] using hA.eLpNorm_sum_smul_le x)
    fun y ↦ by simpa only [lawNorm_def] using hB.eLpNorm_sum_smul_le y

section Unit

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

/-- **Lower bound by unit coordinates.** Let `a i` be independent with a common law
`ν` invariant under scalars of modulus one, and `a' i` independent with a common unit law, such as
random signs over `ℝ` or uniform phases over `ℂ`. For equally many coordinates, the norm of the
projection for `a'` times the square of the first absolute moment of `ν` is at most the norm of the
projection for `a`. -/
theorem eLpNorm_one_sq_mul_enorm_truncation_le (h : BiorthogonalAt a a p μ) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : SymmetricLaw 𝕜 id ν) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun a' μ') (ha' : ∀ i, HasLaw (a' i) ν' μ') (hν' : ν'.IsUnitLaw)
    (hcard : t.card = t'.card) :
    eLpNorm id 1 ν ^ 2 * ‖h'.truncation E t'‖ₑ ≤ ‖h.truncation E t‖ₑ := by
  -- The comparison of random sums is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  have := hi.isProbabilityMeasure
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, -⟩
  · obtain rfl : t' = ∅ := Finset.card_eq_zero.1 hcard.symm
    have h0 : ‖h'.truncation E ∅‖ₑ = 0 := nonpos_iff_eq_zero.1 <|
      h'.enorm_truncation_le_of_forall_jointSumNorm_le (.refl _) fun x ↦ by
        simp [jointSumNorm_def]
    simp [h0]
  rcases eq_or_ne (eLpNorm id 1 ν) 0 with h0 | h0
  · simp [h0]
  have htop : eLpNorm id 1 ν ≠ ∞ := by
    rw [← (ha i).map_eq, eLpNorm_map_measure (by fun_prop) (ha i).aemeasurable]
    exact ((h.memLp_left i).mono_exponent Fact.out).eLpNorm_ne_top
  rw [ENNReal.mul_le_iff_le_inv (pow_ne_zero 2 h0) (ENNReal.pow_ne_top htop), ENNReal.inv_pow, sq]
  exact h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi ha hν.map_star_eq h' hi' ha'
    hν'.map_star_eq (.refl t) (Finset.equivOfCardEq hcard)
    (fun x ↦ (ENNReal.mul_le_iff_le_inv h0 htop).1 (eLpNorm_one_mul_lawNorm_le hν' hν Fact.out x))
    fun y ↦ (ENNReal.mul_le_iff_le_inv h0 htop).1
      (eLpNorm_one_mul_lawNorm_le hν' hν (ENNReal.HolderConjugate.one_le p.conjExponent p) y)

/-- **Upper bound by unit coordinates.** Let `a i` be independent with a common law `ν` invariant
under scalars of modulus one, and `a' i` independent with a common unit law. For equally many
coordinates, the norm of the projection for `a` is at most the square of the essential supremum of
`ν` times the norm of the projection for `a'`. This is of interest for bounded coordinates. -/
theorem enorm_truncation_le_eLpNorm_top_sq_mul (h : BiorthogonalAt a a p μ) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : SymmetricLaw 𝕜 id ν) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun a' μ') (ha' : ∀ i, HasLaw (a' i) ν' μ') (hν' : ν'.IsUnitLaw)
    (hcard : t.card = t'.card) :
    ‖h.truncation E t‖ₑ ≤ eLpNorm id ∞ ν ^ 2 * ‖h'.truncation E t'‖ₑ := by
  -- The comparison of random sums is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  rw [sq]
  exact h'.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi' ha' hν'.map_star_eq h hi ha
    hν.map_star_eq (Finset.equivOfCardEq hcard) (.refl t)
    (fun x ↦ lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hν hν' Fact.out x) fun y ↦
      lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hν hν'
        (ENNReal.HolderConjugate.one_le p.conjExponent p) y

end Unit

end RCLike

section Complex

variable {Ω Ω' ι ι' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure Ω} {μ' : Measure Ω'} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {r : ι → Ω → ℂ} {c : ι' → Ω' → ℂ} {t : Finset ι} {t' : Finset ι'}

private theorem map_star_map_ofReal (ν : Measure ℝ) :
    (ν.map Complex.ofReal).map star = ν.map Complex.ofReal := by
  rw [Measure.map_map continuous_star.measurable Complex.measurable_ofReal]
  exact congrArg (ν.map ·) (funext Complex.conj_ofReal)

private theorem ofReal_pi_sq_div_four :
    ENNReal.ofReal (π ^ 2 / 4) = ENNReal.ofReal (π / 2) * ENNReal.ofReal (π / 2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Phases against signs.** On a complex space, the norm of the first-order projection for
independent uniform phases `c i` is at most `π² / 4` times the norm for equally many independent
real signs `r i`. -/
theorem enorm_truncation_phaseLaw_le (h : BiorthogonalAt r r p μ) (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) (rademacherMeasure.map Complex.ofReal) μ)
    (h' : BiorthogonalAt c c p μ') (hi' : iIndepFun c μ')
    (hc : ∀ i, HasLaw (c i) phaseLaw μ') (hcard : t.card = t'.card) :
    ‖h'.truncation E t'‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4) * ‖h.truncation E t‖ₑ := by
  rw [ofReal_pi_sq_div_four]
  refine h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi hr (map_star_map_ofReal _) h' hi' hc
    isUnitLaw_phaseLaw.map_star_eq (.refl t) (Finset.equivOfCardEq hcard) (fun x ↦ ?_) fun y ↦ ?_
  · exact (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure Fact.out x).trans_eq
      (congrArg (_ * ·) (lawNorm_map_ofReal _ x).symm)
  · exact (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure
      (ENNReal.HolderConjugate.one_le p.conjExponent p) y).trans_eq
        (congrArg (_ * ·) (lawNorm_map_ofReal _ y).symm)

/-- **Signs against phases.** On a complex space, the norm of the first-order projection for
independent real signs `r i` is at most `π² / 4` times the norm for equally many independent uniform
phases `c i`. -/
theorem enorm_truncation_rademacherMeasure_le (h : BiorthogonalAt r r p μ) (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) (rademacherMeasure.map Complex.ofReal) μ)
    (h' : BiorthogonalAt c c p μ') (hi' : iIndepFun c μ')
    (hc : ∀ i, HasLaw (c i) phaseLaw μ') (hcard : t.card = t'.card) :
    ‖h.truncation E t‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4) * ‖h'.truncation E t'‖ₑ := by
  rw [ofReal_pi_sq_div_four]
  refine h'.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi' hc isUnitLaw_phaseLaw.map_star_eq h
    hi hr (map_star_map_ofReal _) (Finset.equivOfCardEq hcard) (.refl t) (fun x ↦ ?_) fun y ↦ ?_
  · exact (lawNorm_map_ofReal _ x).trans_le
      (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw Fact.out x)
  · exact (lawNorm_map_ofReal _ y).trans_le
      (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw
        (ENNReal.HolderConjugate.one_le p.conjExponent p) y)

end Complex

end TauCeti.BiorthogonalAt
