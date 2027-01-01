/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.StrongDual
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Cotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Duality
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Lp
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.FiniteRepresentability

/-!
# Bounded first-order projections give finite cotype

Let `u` be the unit probability law on `𝕜 = ℝ` or `ℂ`, that is, random signs or uniform phases. For
a Banach space `E` and `1 ≤ p < ∞` consider the projections of `Lᵖ(E)` onto the random sums
`∑ i, z i • x i` with `n` independent coordinates of law `u`. If their norms are bounded uniformly
in `n`, that is, if `E` is K-convex for `1 < p < ∞`, then `E` has finite cotype
(`TauCeti.TypeCotype.exists_cot_lt_top_of_enorm_truncation_le`).

The proof uses triangular mask constants. If `E` has no finite cotype, then `ℓ¹` is finitely
representable in `E`, so the projections for `ℓ¹` are bounded as well. Then the lower triangular
mask constant of `(ℓ¹)⋆ = ℓ^∞` is finite together with that of `ℓ¹`. At moment one, Fubini's theorem
identifies the constant of `ℓ¹` with the scalar one. Moment comparison transfers finiteness to
every positive finite moment. But every normed space is finitely representable in `ℓ^∞`, so its
constant is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–100, 7.4.10–7.4.12, pp. 114–115, and 7.5.10–7.5.15, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

/-- **Bounded first-order projections give finite cotype.** Let `u` be the unit probability law over
`ℝ` or `ℂ` and `1 ≤ p < ∞`. If the projections of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in finitely
many independent coordinates of law `u` are uniformly bounded, then `E` has some finite cotype. -/
theorem exists_cot_lt_top_of_enorm_truncation_le [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {u : Measure 𝕜} [IsProbabilityMeasure u] (hu : IsUnitLaw u) {p K : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ u))
    (hK : ∀ n, ‖(h n).truncation E Finset.univ‖ₑ ≤ K) (hK' : K ≠ ∞) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E u q q < ∞ := by
  by_contra hc
  have := hu.symmetricLaw.isNegInvariant
  have hq : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p.conjExponent p)).ne'
  have hL : FinitelyRepresentable 𝕜 (Lp 𝕜 1 (count : Measure ℕ)) E :=
    finitelyRepresentable_of_not_exists_cot_lt_top hu hc
  have hmask := (maskConst_dual_lt_top_iff (q := p.conjExponent) hu.map_star_eq h
    (fun n ↦ (hL.enorm_truncation_le (h n) hp _).trans (hK n)) hK' .lower).2
      (maskConst_Lp_lt_top_of_innerProductSpace hu ENNReal.one_ne_top
        (zero_lt_one.trans_le Fact.out).ne' hp)
  exact hmask.ne (maskConst_lower_eq_top_of_forall_finitelyRepresentable hu.ae_norm_eq_one hq
    fun _ ↦ finitelyRepresentable_strongDual_Lp_one)

end TauCeti.TypeCotype
