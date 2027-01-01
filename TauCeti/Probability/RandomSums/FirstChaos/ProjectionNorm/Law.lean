/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Basic
import TauCeti.Probability.RandomSums.Norm.EssentialSupremum
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# First-order projections and the law of the coordinates

Let `a i` be scalar random variables that are their own biorthogonal tests at `p`, and suppose that
those with index in a finite set `t` are independent with a common law `ν`. Examples are
independent centered variables of second absolute moment one that lie in both `Lᵖ` and `L^{p'}`
(`Pairwise.biorthogonalAt_self_of_hasLaw`). The projection
`P f = ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of `Lᵖ(μ; E)` onto the random sums with `n = |t|`
coordinates is the truncation `TauCeti.BiorthogonalAt.truncation`. For Rademacher variables it is
the Rademacher projection, whose boundedness uniformly in `n` for some `1 < p < ∞` defines
K-convexity of `E`.

The norm of `P` is the supremum over the `n`-tuples `x` in `E` of the ratio of `ν.lawNorm p x`, the
`Lᵖ` norm of a random sum with independent coefficients of law `ν`, and the dual test
`sup {|∑ i, y i (x i)| : (ν.map star).lawNorm p' y ≤ 1}` over tuples `y` in `E⋆`, in which the
coefficients have the conjugate law
(`TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup_lawNorm`). In particular it depends only on `ν`,
`p`, `E` and `n`, not on the probability space or the coordinates
(`TauCeti.BiorthogonalAt.enorm_truncation_eq_of_card_eq`). If `ν` is invariant under multiplication
by scalars of modulus one, then `ν.map star = ν` (`TauCeti.SymmetricLaw.map_star_eq`) and both sides
use the same law.

If `ν.map star = ν`, then the projection of `L^{p'}(E⋆)` at the conjugate exponent has at most the
norm of the projection of `Lᵖ(E)`
(`TauCeti.BiorthogonalAt.enorm_truncation_strongDual_le_of_map_star_eq`).

Suppose that random sums in `E` for a second law and exponent are at most `A` times those for `ν`
and `p`, and that random sums in `E⋆` for the conjugates of the second law and exponent are at most
`B` times those for the conjugates of `ν` and `p`. Then the norm of the projection for the second
law and exponent is at most `A * B` times that for `ν` and `p`
(`TauCeti.BiorthogonalAt.enorm_truncation_le_mul_mul_of_forall_lawNorm_le`). We record four cases.

* Two exponents and one law, with moment comparisons in `E` and `E⋆`
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_mul_mul_of_momentBound`).
* If `ν` is invariant under scalars of modulus one and `ξ` has law `ν`, then the norm for `ν` is at
  least `‖ξ‖₁²` times the norm for unit coordinates
  (`TauCeti.BiorthogonalAt.eLpNorm_one_sq_mul_enorm_truncation_le`).
* Conversely the norm for `ν` is at most `‖ξ‖_∞²` times the norm for unit coordinates
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_eLpNorm_top_sq_mul`). This is of interest for
  bounded `ξ`.
* On a complex space each of the norms for real signs and for uniform phases is at most `π² / 4`
  times the other (`TauCeti.BiorthogonalAt.enorm_truncation_phaseLaw_le` and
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

variable [Fact (1 ≤ p)] [Fact (1 ≤ p')] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The exact norm of the first-order projection.** Let `a i` be coordinates that are their own
biorthogonal tests at `p`, and let those with `i ∈ t` be independent with a common law `ν`. The
projection `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of `Lᵖ(μ; E)` has norm equal to the best constant
in the estimate of `ν.lawNorm p x` by the dual test of `x`, the supremum of `|∑ k, y k (x k)|` over
the functionals with `(ν.map star).lawNorm p' y ≤ 1`. If `ν` is invariant under conjugation, then
`ν.map star = ν`. The tuples `x` are indexed by any type `κ` with as many elements as `t`. -/
theorem enorm_truncation_eq_iSup_lawNorm (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ) (e : κ ≃ t) :
    ‖h.truncation E t‖ₑ = ⨆ x : κ → E, ν.lawNorm p x /
      ⨆ (y : κ → StrongDual 𝕜 E) (_ : (ν.map star).lawNorm p.conjExponent y ≤ 1),
        ‖∑ k, y k (x k)‖ₑ := by
  have := hi.isProbabilityMeasure
  rw [h.enorm_truncation_eq_iSup e
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩)]
  refine iSup_congr fun x ↦ ?_
  rw [hi.jointSumNorm_comp_eq_lawNorm e.injective fun k ↦ ha (e k), jointDualNorm_def]
  simp only [hi.jointSumNorm_conj_comp_eq_lawNorm e.injective fun k ↦ ha (e k),
    NormedSpace.dual_def]

/-- **Change of law and exponent.** Let the coordinates `a i`, `i ∈ t`, be independent with a common
law `ν`, and `a' i`, `i ∈ t'`, independent with a common law `ν'`, possibly on another probability
space. If random sums with law `ν'` at the exponent `p'` are at most `A` times those with law `ν` at
`p` for vectors in `E`, and random sums with the conjugate law of `ν'` at the conjugate exponent of
`p'` are at most `B` times those with the conjugate law of `ν` at the conjugate exponent of `p` for
functionals in `E⋆`, then the norm of the projection for `a'` at `p'` is at most `A * B` times that
for `a` at `p`, for equally many coordinates. -/
theorem enorm_truncation_le_mul_mul_of_forall_lawNorm_le (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ)
    (h' : BiorthogonalAt a' a' p' μ') (hi' : iIndepFun (fun i : t' ↦ a' i) μ')
    (ha' : ∀ i : t', HasLaw (a' i) ν' μ') (e : κ ≃ t) (e' : κ ≃ t')
    {A B : ℝ≥0∞} (hA : ∀ x : κ → E, ν'.lawNorm p' x ≤ A * ν.lawNorm p x)
    (hB : ∀ y : κ → StrongDual 𝕜 E, (ν'.map star).lawNorm p'.conjExponent y ≤
      B * (ν.map star).lawNorm p.conjExponent y) :
    ‖h'.truncation E t'‖ₑ ≤ A * B * ‖h.truncation E t‖ₑ := by
  have := hi.isProbabilityMeasure
  refine h.enorm_truncation_le_mul_mul_of_forall_jointSumNorm_le h' e e'
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩)
    (fun x ↦ ?_) fun y ↦ ?_
  · exact (hi'.jointSumNorm_comp_eq_lawNorm e'.injective (fun k ↦ ha' (e' k)) p' x).trans_le <|
      (hA x).trans_eq <| congrArg (A * ·)
        (hi.jointSumNorm_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)) p x).symm
  · exact (hi'.jointSumNorm_conj_comp_eq_lawNorm e'.injective (fun k ↦ ha' (e' k)) _ y).trans_le
      <| (hB y).trans_eq <| congrArg (B * ·)
        (hi.jointSumNorm_conj_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)) _ y).symm

/-- For fixed `p` and `E`, the norm of the first-order projection onto independent coordinates with
a common law depends only on this law and on the number of coordinates. -/
theorem enorm_truncation_eq_of_card_eq (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ)
    (h' : BiorthogonalAt a' a' p μ') (hi' : iIndepFun (fun i : t' ↦ a' i) μ')
    (ha' : ∀ i : t', HasLaw (a' i) ν μ') (hcard : t.card = t'.card) :
    ‖h.truncation E t‖ₑ = ‖h'.truncation E t'‖ₑ := by
  rw [h.enorm_truncation_eq_iSup_lawNorm hi ha (.refl t),
    h'.enorm_truncation_eq_iSup_lawNorm hi' ha' (Finset.equivOfCardEq hcard)]

/-- **Projections on the dual space.** Let `p` and `p'` be conjugate exponents, endpoints included,
and let the coordinates `a i`, `i ∈ t`, be independent with a common law `ν` that is invariant under
conjugation. The projection of `L^{p'}(E⋆)` onto the sums in these coordinates has at most the norm
of the projection of `Lᵖ(E)`. -/
theorem enorm_truncation_strongDual_le_of_map_star_eq [p.HolderConjugate p']
    (h : BiorthogonalAt a a p μ) (h' : BiorthogonalAt a a p' μ) (hi : iIndepFun (fun i : t ↦ a i) μ)
    (ha : ∀ i : t, HasLaw (a i) ν μ) (hν : ν.map star = ν) :
    ‖h'.truncation (StrongDual 𝕜 E) t‖ₑ ≤ ‖h.truncation E t‖ₑ := by
  have := hi.isProbabilityMeasure
  have hstar : MeasurePreserving (star : 𝕜 → 𝕜) ν ν := ⟨continuous_star.measurable, hν⟩
  have hc : BiorthogonalAt (fun i ω ↦ conj (a i ω)) (fun i ω ↦ conj (a i ω)) p' μ :=
    ⟨fun i ↦ (h'.memLp_left i).star, fun i ↦ (h'.memLp_right i).star,
      fun i ↦ by simpa only [RCLike.conj_conj, mul_comm] using h'.integral_mul_conj_self i,
      fun i j hij ↦ by
        simpa only [RCLike.conj_conj, mul_comm] using h'.integral_mul_conj_of_ne hij.symm⟩
  -- The conjugated coordinates have the same law, so they give a projection of the same norm.
  rw [h'.enorm_truncation_eq_of_card_eq hi ha hc
    (hi.comp (fun _ ↦ star) fun _ ↦ hstar.measurable)
    (fun i ↦ hstar.comp_hasLaw (ha i)) rfl]
  exact h.enorm_truncation_strongDual_le hc
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩)

/-- **Change of exponent.** If moments of random sums with law `ν` satisfy the comparison from `p`
to `p'` in `E` with constant `A`, and those with the conjugate law `ν.map star` the comparison
between the conjugate exponents in `E⋆` with constant `B`, then the norm of the projection at `p'`
is at most `A * B` times the norm at `p`. If `ν` is invariant under conjugation, then
`ν.map star = ν`. -/
theorem enorm_truncation_le_mul_mul_of_momentBound (h : BiorthogonalAt a a p μ)
    (h' : BiorthogonalAt a a p' μ) (hi : iIndepFun (fun i : t ↦ a i) μ)
    (ha : ∀ i : t, HasLaw (a i) ν μ) {A B : ℝ≥0} (hA : MomentBound ν E p' p A)
    (hB : MomentBound (ν.map star) (StrongDual 𝕜 E) p'.conjExponent p.conjExponent B) :
    ‖h'.truncation E t‖ₑ ≤ A * B * ‖h.truncation E t‖ₑ :=
  h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi ha h' hi ha t.equivFin.symm t.equivFin.symm
    (fun x ↦ by simpa only [lawNorm_def] using momentBound_iff.1 hA t.card x)
    fun y ↦ by simpa only [lawNorm_def] using momentBound_iff.1 hB t.card y

/-- Both comparisons with unit coordinates. For empty index sets the projections vanish; otherwise
the laws of the coordinates are probability measures and their random sums can be compared. -/
private theorem enorm_truncation_bounds_of_isUnitLaw (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ)
    (hν : SymmetricLaw 𝕜 id ν) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun (fun i : t' ↦ a' i) μ') (ha' : ∀ i : t', HasLaw (a' i) ν' μ')
    (hν' : ν'.IsUnitLaw) (hcard : t.card = t'.card) :
    eLpNorm id 1 ν ^ 2 * ‖h'.truncation E t'‖ₑ ≤ ‖h.truncation E t‖ₑ ∧
      ‖h.truncation E t‖ₑ ≤ eLpNorm id ∞ ν ^ 2 * ‖h'.truncation E t'‖ₑ := by
  -- The comparison of random sums is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, hit⟩
  · obtain rfl : t' = ∅ := Finset.card_eq_zero.1 hcard.symm
    have h0 : ‖h.truncation E ∅‖ₑ = 0 := nonpos_iff_eq_zero.1 <|
      h.enorm_truncation_le_of_forall_jointSumNorm_le (.refl _) fun x ↦ by simp [jointSumNorm_def]
    have h0' : ‖h'.truncation E ∅‖ₑ = 0 := nonpos_iff_eq_zero.1 <|
      h'.enorm_truncation_le_of_forall_jointSumNorm_le (.refl _) fun x ↦ by simp [jointSumNorm_def]
    simp [h0, h0']
  obtain ⟨j, hjt⟩ := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 ⟨i, hit⟩)
  have := hi.isProbabilityMeasure
  have := hi'.isProbabilityMeasure
  have := (ha ⟨i, hit⟩).isProbabilityMeasure_iff.1 inferInstance
  have := (ha' ⟨j, hjt⟩).isProbabilityMeasure_iff.1 inferInstance
  have hp : 1 ≤ p.conjExponent := ENNReal.HolderConjugate.one_le p.conjExponent p
  constructor
  · rcases eq_or_ne (eLpNorm id 1 ν) 0 with h0 | h0
    · simp [h0]
    have htop : eLpNorm id 1 ν ≠ ∞ := by
      rw [← (ha ⟨i, hit⟩).map_eq, eLpNorm_map_measure (by fun_prop) (ha ⟨i, hit⟩).aemeasurable]
      exact ((h.memLp_left i).mono_exponent Fact.out).eLpNorm_ne_top
    rw [ENNReal.mul_le_iff_le_inv (pow_ne_zero 2 h0) (ENNReal.pow_ne_top htop), ENNReal.inv_pow, sq]
    refine h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi ha h' hi' ha' (.refl t)
      (Finset.equivOfCardEq hcard) (fun x ↦ (ENNReal.mul_le_iff_le_inv h0 htop).1
        (eLpNorm_one_mul_lawNorm_le hν' hν Fact.out x)) fun y ↦ ?_
    rw [hν.map_star_eq, hν'.map_star_eq]
    exact (ENNReal.mul_le_iff_le_inv h0 htop).1 (eLpNorm_one_mul_lawNorm_le hν' hν hp y)
  · rw [sq]
    refine h'.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi' ha' h hi ha
      (Finset.equivOfCardEq hcard) (.refl t)
      (fun x ↦ lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hν hν' Fact.out x) fun y ↦ ?_
    rw [hν.map_star_eq, hν'.map_star_eq]
    exact lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hν hν' hp y

/-- **Lower bound by unit coordinates.** Let the coordinates `a i`, `i ∈ t`, be independent with a
common law `ν` invariant under scalars of modulus one, and `a' i`, `i ∈ t'`, independent with a
common unit law, such as random signs over `ℝ` or uniform phases over `ℂ`. For equally many
coordinates, the norm of the projection for `a'` times the square of the first absolute moment of
`ν` is at most the norm of the projection for `a`. -/
theorem eLpNorm_one_sq_mul_enorm_truncation_le (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ)
    (hν : SymmetricLaw 𝕜 id ν) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun (fun i : t' ↦ a' i) μ') (ha' : ∀ i : t', HasLaw (a' i) ν' μ')
    (hν' : ν'.IsUnitLaw) (hcard : t.card = t'.card) :
    eLpNorm id 1 ν ^ 2 * ‖h'.truncation E t'‖ₑ ≤ ‖h.truncation E t‖ₑ :=
  (h.enorm_truncation_bounds_of_isUnitLaw hi ha hν h' hi' ha' hν' hcard).1

/-- **Upper bound by unit coordinates.** Let the coordinates `a i`, `i ∈ t`, be independent with a
common law `ν` invariant under scalars of modulus one, and `a' i`, `i ∈ t'`, independent with a
common unit law. For equally many coordinates, the norm of the projection for `a` is at most the
square of the essential supremum of `ν` times the norm of the projection for `a'`. This is of
interest for bounded coordinates. -/
theorem enorm_truncation_le_eLpNorm_top_sq_mul (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ)
    (hν : SymmetricLaw 𝕜 id ν) (h' : BiorthogonalAt a' a' p μ')
    (hi' : iIndepFun (fun i : t' ↦ a' i) μ') (ha' : ∀ i : t', HasLaw (a' i) ν' μ')
    (hν' : ν'.IsUnitLaw) (hcard : t.card = t'.card) :
    ‖h.truncation E t‖ₑ ≤ eLpNorm id ∞ ν ^ 2 * ‖h'.truncation E t'‖ₑ :=
  (h.enorm_truncation_bounds_of_isUnitLaw hi ha hν h' hi' ha' hν' hcard).2

end RCLike

section Complex

variable {Ω Ω' ι ι' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure Ω} {μ' : Measure Ω'} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {r : ι → Ω → ℂ} {c : ι' → Ω' → ℂ} {t : Finset ι} {t' : Finset ι'}

private theorem ofReal_pi_sq_div_four :
    ENNReal.ofReal (π ^ 2 / 4) = ENNReal.ofReal (π / 2) * ENNReal.ofReal (π / 2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Phases against signs.** On a complex space, the norm of the first-order projection for
independent uniform phases `c i` is at most `π² / 4` times the norm for equally many independent
real signs `r i`. -/
theorem enorm_truncation_phaseLaw_le (h : BiorthogonalAt r r p μ)
    (hi : iIndepFun (fun i : t ↦ r i) μ)
    (hr : ∀ i : t, HasLaw (r i) (rademacherMeasure.map Complex.ofReal) μ)
    (h' : BiorthogonalAt c c p μ') (hi' : iIndepFun (fun i : t' ↦ c i) μ')
    (hc : ∀ i : t', HasLaw (c i) phaseLaw μ') (hcard : t.card = t'.card) :
    ‖h'.truncation E t'‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4) * ‖h.truncation E t‖ₑ := by
  rw [ofReal_pi_sq_div_four]
  refine h.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi hr h' hi' hc (.refl t)
    (Finset.equivOfCardEq hcard) (fun x ↦ ?_) fun y ↦ ?_
  · exact (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure Fact.out x).trans_eq
      (congrArg (_ * ·) (lawNorm_map_ofReal _ x).symm)
  · rw [isUnitLaw_phaseLaw.map_star_eq, Complex.star_def, map_conj_map_ofReal]
    exact (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure
      (ENNReal.HolderConjugate.one_le p.conjExponent p) y).trans_eq
        (congrArg (_ * ·) (lawNorm_map_ofReal _ y).symm)

/-- **Signs against phases.** On a complex space, the norm of the first-order projection for
independent real signs `r i` is at most `π² / 4` times the norm for equally many independent uniform
phases `c i`. -/
theorem enorm_truncation_rademacherMeasure_le (h : BiorthogonalAt r r p μ)
    (hi : iIndepFun (fun i : t ↦ r i) μ)
    (hr : ∀ i : t, HasLaw (r i) (rademacherMeasure.map Complex.ofReal) μ)
    (h' : BiorthogonalAt c c p μ') (hi' : iIndepFun (fun i : t' ↦ c i) μ')
    (hc : ∀ i : t', HasLaw (c i) phaseLaw μ') (hcard : t.card = t'.card) :
    ‖h.truncation E t‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4) * ‖h'.truncation E t'‖ₑ := by
  rw [ofReal_pi_sq_div_four]
  refine h'.enorm_truncation_le_mul_mul_of_forall_lawNorm_le hi' hc h hi hr
    (Finset.equivOfCardEq hcard) (.refl t) (fun x ↦ ?_) fun y ↦ ?_
  · exact (lawNorm_map_ofReal _ x).trans_le
      (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw Fact.out x)
  · rw [isUnitLaw_phaseLaw.map_star_eq, Complex.star_def, map_conj_map_ofReal]
    exact (lawNorm_map_ofReal _ y).trans_le
      (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw
        (ENNReal.HolderConjugate.one_le p.conjExponent p) y)

end Complex

end TauCeti.BiorthogonalAt
