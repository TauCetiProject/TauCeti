/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner.Biorthogonal
public import TauCeti.Analysis.Normed.Module.TypeCotype.Biorthogonal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation

/-!
# Real interpolation of cotype and mask constants

Let `(X₀, X₁)` be a compatible couple of real or complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Write `S(X₀, X₁)` for the second
mean space of Lions and Peetre with representation exponents `p₀, p₁`
(`TauCeti.CompatibleCouple.MeanSpace`). Let `ν` be a law on the scalar field whose independent
copies `z₁, …, zₙ` have common biorthogonal tests `bᵢ` at `p₀` and `p₁`. Suppose the projections
`f ↦ ∑ᵢ zᵢ ⊗ E(conj(bᵢ) f)` have norm at most `K₀` on `L^{p₀}(X₀)` and at most `K₁` on
`L^{p₁}(X₁)`, for every `n`. Random signs and uniform complex phases are biorthogonal to themselves
at every exponent, and standard Gaussian variables at every exponent strictly between one and
infinity (`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`,
`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`).

* `TauCeti.TypeCotype.cot_meanSpace_le`: the cotype `p` constant of `S(X₀, X₁)` with moment `p` is
  at most `(K₀ c₀) ^ (1 - θ) (K₁ c₁) ^ θ`, where `cₖ` is the cotype `pₖ` constant of `Xₖ` with
  moment `pₖ`. `TauCeti.TypeCotype.cotypeAt_meanSpace_le` is the bound for a fixed number of
  vectors.
* `TauCeti.TypeCotype.maskConst_meanSpace_le`: for a σ-finite law, the contraction constant and the
  triangular contraction constant of `S(X₀, X₁)` with moment `p` are at most
  `(K₀² M₀) ^ (1 - θ) (K₁² M₁) ^ θ`, where `Mₖ` is the constant of `Xₖ` with moment `pₖ`.

The projections extend these inequalities, which concern random sums only, to operators on the whole
Bochner spaces, and those interpolate
(`TauCeti.CompatibleCouple.eLpNorm_sum_smul_meanSpace_le`). The constants take values in `[0, ∞]`
and may be infinite.

The results for the complex method are in `TauCeti.Analysis.Normed.Module.TypeCotype.ComplexMethod`.
There the exponent of the cotype and the moment are independent of each other. Here they agree,
because the space `S(X₀, X₁)` depends on its representation exponents `p₀, p₁`, which have to be the
exponents of the Bochner spaces on both sides of the inequality.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 X₀ X₁ V : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {ν : Measure 𝕜} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

/-- **Interpolating cotype by the second mean, at a fixed length.** The cotype constant of the
second mean space `S(X₀, X₁)` for `n` vectors is at most the geometric mean of those of `X₀` and
`X₁`, each multiplied by the norm of the projection onto the sums of `n` independent copies of the
law. The sequence exponent of each constant is its moment. -/
theorem cotypeAt_meanSpace_le {n : ℕ} {β : Fin n → (Fin n → 𝕜) → 𝕜}
    (h₀ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β p₀ (Measure.pi fun _ ↦ ν))
    (h₁ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β p₁ (Measure.pi fun _ ↦ ν))
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    cotypeAt (C.MeanSpace θ p₀ p₁) ν p p n ≤
      (‖h₀.truncation X₀ Finset.univ‖ₑ * cotypeAt X₀ ν p₀ p₀ n) ^ (1 - θ) *
        (‖h₁.truncation X₁ Finset.univ‖ₑ * cotypeAt X₁ ν p₁ p₁ n) ^ θ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ.out) hp⟩
  -- The coordinates of `ℓ^p` are the indicators of points for the counting measure.
  exact cotypeAt_le_of_forall_eLpNorm_sum_ite_smul_le
    (C.eLpNorm_sum_smul_meanSpace_le h₀ h₁ (t := Finset.univ) (fun _ _ ↦ .of_discrete)
      (fun _ _ ↦ .of_discrete) le_rfl le_rfl
      (eLpNorm_sum_ite_smul_le_cotypeAt_mul_of_biorthogonalAt h₀)
      (eLpNorm_sum_ite_smul_le_cotypeAt_mul_of_biorthogonalAt h₁) hp hp_top)

variable {β : ∀ n, Fin n → (Fin n → 𝕜) → 𝕜}
  (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₀
    (Measure.pi fun _ ↦ ν))
  (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₁
    (Measure.pi fun _ ↦ ν))
  {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
  (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

include hK₀ hK₁ hp hp_top

/-- **Interpolating cotype by the second mean.** Let the projections onto the sums of independent
copies of the law be bounded by `K₀` on `L^{p₀}(X₀)` and by `K₁` on `L^{p₁}(X₁)`, for every number
of copies. Write `cₖ` for the cotype `pₖ` constant of `Xₖ` with moment `pₖ`. Then the cotype `p`
constant of `S(X₀, X₁)` with moment `p` is at most `(K₀ c₀) ^ (1 - θ) * (K₁ c₁) ^ θ` in `[0, ∞]`.
When this bound is finite, `S(X₀, X₁)` has cotype `p` for the given law and moment `p`. -/
theorem cot_meanSpace_le :
    cot (C.MeanSpace θ p₀ p₁) ν p p ≤
      (K₀ * cot X₀ ν p₀ p₀) ^ (1 - θ) * (K₁ * cot X₁ ν p₁ p₁) ^ θ := by
  rw [cot_def]
  refine iSup_le fun n ↦ (cotypeAt_meanSpace_le C (h₀ n) (h₁ n) hp hp_top).trans ?_
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.out.2.le
  gcongr
  exacts [hK₀ n, cotypeAt_le_cot n, hθ.out.1.le, hK₁ n, cotypeAt_le_cot n]

/-- **Interpolating mask constants by the second mean.** Let the projections onto sums of
independent copies of a σ-finite law with common biorthogonal tests be bounded by `K₀` on
`L^{p₀}(X₀)` and by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Then the contraction constant
and the triangular contraction constant of `S(X₀, X₁)` are at most the geometric means of `K₀² M₀`
and `K₁² M₁`, where `M₀` and `M₁` are the constants of `X₀` and `X₁` for the same mask. -/
theorem maskConst_meanSpace_le [SigmaFinite ν] (M : Mask) :
    maskConst (C.MeanSpace θ p₀ p₁) M ν p ≤
      (K₀ ^ 2 * maskConst X₀ M ν p₀) ^ (1 - θ) * (K₁ ^ 2 * maskConst X₁ M ν p₁) ^ θ := by
  refine maskConst_le_of_forall fun n y a ha ↦ ?_
  rw [doubleNorm_smul_eq_eLpNorm_sum, doubleNorm_eq_eLpNorm_sum]
  exact C.eLpNorm_sum_smul_meanSpace_le ((h₀ n).prod (h₀ n)) ((h₁ n).prod (h₁ n))
    (fun k _ ↦ (((h₀ n).prod (h₀ n)).memLp_left k).mul_const (a k))
    (fun k _ ↦ (((h₁ n).prod (h₁ n)).memLp_left k).mul_const (a k))
    ((h₀ n).enorm_truncation_prod_univ_le (hK₀ n)) ((h₁ n).enorm_truncation_prod_univ_le (hK₁ n))
    (eLpNorm_sum_mul_smul_le_maskConst_mul_of_biorthogonalAt (h₀ n) ha)
    (eLpNorm_sum_mul_smul_le_maskConst_mul_of_biorthogonalAt (h₁ n) ha) hp hp_top y

end TauCeti.TypeCotype
