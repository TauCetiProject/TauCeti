/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Cotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Duality
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.InnerProductSpace
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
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
mask constant of `(ℓ¹)⋆ = ℓ^∞` is finite together with that of `ℓ¹`, which equals the scalar one by
Fubini's theorem. But every normed space is finitely representable in `ℓ^∞`, so its constant is
infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–100, 7.4.10–7.4.12, pp. 114–115, and 7.5.10–7.5.15, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

/-- Every normed space is finitely representable in the dual of `ℓ¹`, which contains all finite
scalar supremum spaces isometrically. Here `ℓ¹` is `L¹` of the counting measure on `ℕ`. -/
private theorem finitelyRepresentable_strongDual_Lp_one [NormedSpace 𝕜 E] :
    FinitelyRepresentable 𝕜 E (StrongDual 𝕜 (Lp 𝕜 1 (count : Measure ℕ))) := by
  refine finitelyRepresentable_of_forall_fin_pi fun n D hD ↦ ?_
  -- Place the coordinates on disjoint points, and let `L^∞` act on `L¹` by integration.
  let J := linftyDisjointIndicatorₗᵢ (μ := (count : Measure ℕ)) (E := 𝕜) 𝕜
    (s := fun i : Fin n ↦ {(i : ℕ)}) (fun _ ↦ measurableSet_singleton _) (fun _ ↦ by simp)
    fun _ _ hij ↦ Set.disjoint_singleton.2 (Fin.val_injective.ne hij)
  let T : (Fin n → 𝕜) →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 (count : Measure ℕ)) :=
    (Lp.toDual 𝕜 count ∞ 1).comp <| J.comp <|
      ((PiLp.equivₗᵢ (𝕜 := 𝕜) fun _ : Fin n ↦ 𝕜).symm.trans
        (lpPiLpₗᵢ (p := ∞) (fun _ : Fin n ↦ 𝕜) 𝕜).symm).toLinearIsometry
  refine ⟨T.toContinuousLinearMap, 1, one_pos, fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, T.norm_map, one_mul, mul_one]
  exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg x) hD.le⟩

/-- At the unit law the mask constants of a scalar `L¹` space are finite at all finite moments. -/
private theorem maskConst_Lp_one_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Measure 𝕜} [IsProbabilityMeasure u] (hu : IsUnitLaw u) (M : Mask) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) : maskConst (Lp 𝕜 1 μ) M u p < ∞ := by
  obtain ⟨_, h₁⟩ := hu.exists_momentBound (E := Lp 𝕜 1 μ) ENNReal.one_ne_top hp₀
  obtain ⟨_, h₂⟩ := hu.exists_momentBound (E := Lp 𝕜 1 μ) hp one_ne_zero
  obtain ⟨_, h₃⟩ := hu.exists_momentBound (E := 𝕜) ENNReal.ofNat_ne_top one_ne_zero (p := 2)
  obtain ⟨_, h₄⟩ := hu.exists_momentBound (E := 𝕜) ENNReal.one_ne_top two_ne_zero
  rw [maskConst_lt_top_iff_of_momentBounds h₁ h₂]
  refine (maskConst_Lp_le ENNReal.one_ne_top).trans_lt ?_
  rw [maskConst_lt_top_iff_of_momentBounds h₃ h₄]
  exact (maskConst_two_le_one (hu.memLp_id 2) hu.integral_id).trans_lt ENNReal.one_lt_top

/-- **Bounded first-order projections give finite cotype.** Let `u` be the unit probability law over
`ℝ` or `ℂ` and `p < ∞`. If the projections of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in finitely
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
      (maskConst_Lp_one_lt_top hu .lower (zero_lt_one.trans_le Fact.out).ne' hp)
  exact hmask.ne (maskConst_lower_eq_top_of_forall_finitelyRepresentable hu.ae_norm_eq_one hq
    fun _ ↦ finitelyRepresentable_strongDual_Lp_one)

end TauCeti.TypeCotype
