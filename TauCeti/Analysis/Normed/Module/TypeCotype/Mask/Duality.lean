/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Module.TypeCotype.Biorthogonal
import TauCeti.Analysis.Normed.Module.TypeCotype.RademacherProjection
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.FirstChaos.Multiplier
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation
import TauCeti.Probability.RandomSums.FirstChaos.RademacherProjection

/-!
# Duality of the mask constants

Let `E` be a Banach space over `𝕜 = ℝ` or `𝕜 = ℂ`, let `1 ≤ p ≤ ∞` with conjugate exponent `q`, and
let `ν` be a law on `𝕜`, for example the law of a uniform sign or phase, whose independent copies
`z i` are their own biorthogonal tests at `p`. Suppose that for every `n` the projection
`F ↦ ∑ i, z i ⊗ ∫ conj (z i) • F` of `Lᵖ(E)` onto the sums in `n` independent copies has norm at
most `K`; the least such `K` is the K-convexity constant of `E`. Then for either class `M` of
entrywise multipliers of square arrays, that is, for the contraction constant `α` and for the
triangular truncation constant `Δ`,

`maskConst E⋆ M q ≤ K² maskConst E M p` and `maskConst E M p ≤ K² maskConst E⋆ M q`

(`TauCeti.TypeCotype.maskConst_dual_le`, `TauCeti.TypeCotype.maskConst_le_mul_maskConst_dual`).
The constant of `E⋆` is taken for the law of `conj z`, which is `ν` itself if `ν` is a unit law
(`MeasureTheory.Measure.IsUnitLaw.map_star_eq`). For finite `K` the two constants are therefore
finite together (`TauCeti.TypeCotype.maskConst_dual_lt_top_iff`). No reflexivity is assumed: the
second bound tests against functions with values in `E⋆` and does not use the bidual.

By Pisier's theorem a real Banach space of nontrivial type satisfies the hypothesis for real signs
and `1 < p < ∞`, so its mask constants and those of its dual are finite together
(`TauCeti.TypeCotype.maskConst_dual_lt_top_iff_of_tau_lt_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.5.15, p. 140.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal ComplexConjugate

namespace TauCeti.TypeCotype

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {ν ν' : Measure 𝕜} [SigmaFinite ν] {p q K : ℝ≥0∞} [Fact (1 ≤ p)]
  [p.HolderConjugate q]

omit [Fact (1 ≤ p)] in
/-- If the coordinates of law `ν` are their own tests at `p`, then the coordinates of the conjugate
law are their own tests at the conjugate exponent. -/
private theorem biorthogonalAt_map_star {ι : Type*} [Fintype ι]
    (h : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν)) :
    BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) q
      (Measure.pi fun _ ↦ ν.map star) := by
  have : q.HolderConjugate p := (inferInstance : p.HolderConjugate q).symm
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have : SigmaFinite (ν.map star) :=
    (MeasurableEquiv.ofInvolutive star star_involutive hstar).sigmaFinite_map
  have hφ : MeasurePreserving (fun (z : ι → 𝕜) (i : ι) ↦ star (z i)) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν.map star) :=
    measurePreserving_pi _ _ fun _ ↦ hstar.measurePreserving ν
  have hmem {r : ℝ≥0∞} (i : ι) (hi : MemLp (fun z : ι → 𝕜 ↦ z i) r (Measure.pi fun _ ↦ ν)) :
      MemLp (fun z : ι → 𝕜 ↦ z i) r (Measure.pi fun _ ↦ ν.map star) := by
    rw [← hφ.map_eq]
    exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable hφ.aemeasurable).2
      hi.star
  have hint (i j : ι) : ∫ z : ι → 𝕜, z i * conj (z j) ∂(Measure.pi fun _ ↦ ν.map star) =
      ∫ z : ι → 𝕜, z j * conj (z i) ∂(Measure.pi fun _ ↦ ν) := by
    have hcont : Continuous fun z : ι → 𝕜 ↦ z i * conj (z j) :=
      (continuous_apply i).mul (RCLike.continuous_conj.comp (continuous_apply j))
    rw [← hφ.map_eq, integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
    simp [mul_comm]
  refine ⟨fun i ↦ hmem i ?_, fun i ↦ hmem i ?_, fun i ↦ (hint i i).trans
    (h.integral_mul_conj_self i), fun i j hij ↦ (hint i j).trans
    (h.integral_mul_conj_of_ne hij.symm)⟩
  · simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)] using h.memLp_right i
  · simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := p)] using h.memLp_left i

/-- **Dual mask constants.** If the projections of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in
finitely many independent coordinates of law `ν` have norm at most `K`, then either mask constant of
the dual space at the conjugate exponent, for the conjugate law, is at most `K²` times that of
`E`. -/
theorem maskConst_dual_le (hν' : ν.map star = ν')
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν))
    (hK : ∀ n, ‖(h n).truncation E Finset.univ‖ₑ ≤ K) (M : Mask) :
    maskConst (StrongDual 𝕜 E) M ν' q ≤ K ^ 2 * maskConst E M ν p := by
  subst hν'
  refine maskConst_le_of_forall fun n f a ha ↦ ?_
  rw [doubleNorm_map_star, doubleNorm_map_star, ← jointSumNorm_def, ← jointSumNorm_def]
  refine (((h n).prod (h n)).jointSumNorm_conj_smul_le_of_forall_jointSumNorm_smul_le (E := E)
    (q := q) (m := a) (M := maskConst E M ν p) (.inr inferInstance) (fun x ↦ ?_) f).trans ?_
  · rw [jointSumNorm_def, jointSumNorm_def, ← doubleNorm_eq_eLpNorm_sum,
      ← doubleNorm_eq_eLpNorm_sum]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (h n) ha x
  · gcongr
    exact (h n).enorm_truncation_prod_univ_le (hK n)

/-- **Mask constants from the dual space.** If the projections of `Lᵖ(E)` onto the sums
`∑ i, z i • x i` in finitely many independent coordinates of law `ν` have norm at most `K`, then
either mask constant of `E` is at most `K²` times that of the dual space at the conjugate exponent,
for the conjugate law. The space `E` need not be reflexive. -/
theorem maskConst_le_mul_maskConst_dual (hν' : ν.map star = ν')
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν))
    (hK : ∀ n, ‖(h n).truncation E Finset.univ‖ₑ ≤ K) (M : Mask) :
    maskConst E M ν p ≤ K ^ 2 * maskConst (StrongDual 𝕜 E) M ν' q := by
  subst hν'
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : SigmaFinite (ν.map star) := (MeasurableEquiv.ofInvolutive (star : 𝕜 → 𝕜) star_involutive
    continuous_star.measurable).sigmaFinite_map
  refine maskConst_le_of_forall fun n x a ha ↦ ?_
  have hn := (h n).prod (h n)
  rw [doubleNorm_eq_eLpNorm_sum, doubleNorm_eq_eLpNorm_sum, ← jointSumNorm_def,
    ← jointSumNorm_def]
  refine (hn.jointSumNorm_smul_le_of_forall_jointSumNorm_conj_smul_le (E := E) (q := q) (m := a)
    (M := maskConst (StrongDual 𝕜 E) M (ν.map star) q) (.inr inferInstance) (.inr inferInstance)
    (fun f ↦ ?_) x).trans ?_
  · rw [jointSumNorm_def, jointSumNorm_def, ← doubleNorm_map_star, ← doubleNorm_map_star]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (biorthogonalAt_map_star (h n)) ha f
  · gcongr
    exact (h n).enorm_truncation_prod_univ_le (hK n)

/-- If the projections of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in finitely many independent
coordinates of law `ν` are uniformly bounded, then either mask constant is finite for the dual space
at the conjugate exponent, for the conjugate law, exactly if it is finite for `E`. -/
theorem maskConst_dual_lt_top_iff (hν' : ν.map star = ν')
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν))
    (hK : ∀ n, ‖(h n).truncation E Finset.univ‖ₑ ≤ K) (hK' : K ≠ ∞) (M : Mask) :
    maskConst (StrongDual 𝕜 E) M ν' q < ∞ ↔ maskConst E M ν p < ∞ :=
  ⟨fun hM ↦ (maskConst_le_mul_maskConst_dual hν' h hK M).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top hK'.lt_top) hM),
    fun hM ↦ (maskConst_dual_le hν' h hK M).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top hK'.lt_top) hM)⟩

end RCLike

/-- **Mask constants of the dual of a space of nontrivial type.** Let `E` be a real Banach space of
Rademacher type `p₀ > 1`, for any nonzero moment `s`. For `1 < p < ∞` and the conjugate exponent
`q`, the contraction constant of `E⋆` at `q` is finite exactly if that of `E` at `p` is finite. The
same holds for the triangular truncation constants. -/
theorem maskConst_dual_lt_top_iff_of_tau_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p₀ s p q : ℝ≥0∞} [p.HolderConjugate q] (hp₀ : 1 < p₀)
    (hs : s ≠ 0) (hT : tau E rademacherMeasure p₀ s < ∞) (hp : 1 < p) (hp' : p ≠ ∞) (M : Mask) :
    maskConst (StrongDual ℝ E) M rademacherMeasure q < ∞ ↔
      maskConst E M rademacherMeasure p < ∞ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have h (n : ℕ) : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℝ) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    isUnitLaw_rademacherMeasure.biorthogonalAt_self
      (fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_pi (X := fun _ (z : ℝ) ↦ z)
        fun _ ↦ aemeasurable_id).indepFun hij)
      (fun i ↦ (measurePreserving_eval (fun _ ↦ rademacherMeasure) i).hasLaw) p
  obtain ⟨C, hC⟩ := exists_uniform_rademacherProjection_bound_of_tau_lt_top hp₀ hs hT hp hp'
  exact maskConst_dual_lt_top_iff isUnitLaw_rademacherMeasure.map_star_eq h
    (fun n ↦ (h n).enorm_truncation_univ_le_iff_rademacherProjection.2 (hC n)) ENNReal.coe_ne_top M

end TauCeti.TypeCotype
