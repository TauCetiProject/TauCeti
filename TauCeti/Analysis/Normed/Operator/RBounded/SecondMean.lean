/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Biorthogonal
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Biorthogonal

/-!
# Real interpolation of R-bounds

Let `(X₀, X₁)` and `(Y₀, Y₁)` be compatible couples of real or complex Banach spaces, let
`0 < θ < 1`, and let `1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Let
`T₀ⱼ : X₀ → Y₀` and `T₁ⱼ : X₁ → Y₁` be bounded operators that agree on `X₀ ∩ X₁`, for `j` in any
index type, and let `Tⱼ` be the operators they induce between the Lions–Peetre second mean spaces of
the two couples with representation exponents `p₀, p₁`.

Let the independent copies `z₁, …, zₙ` of a scalar law `ν` have common biorthogonal tests `bᵢ` at
`p₀` and `p₁`, and let the projections `f ↦ ∑ᵢ zᵢ ⊗ E(conj(bᵢ) f)` have norm at most `K₀` on
`L^{p₀}(X₀)` and at most `K₁` on `L^{p₁}(X₁)`, for every `n`. Then
`TauCeti.RBounded.familyBound_meanSpace_le` states that

`R_p({Tⱼ}) ≤ (K₀ R_{p₀}({T₀ⱼ})) ^ (1 - θ) * (K₁ R_{p₁}({T₁ⱼ})) ^ θ`,

where `R_q` is `TauCeti.RBounded.familyBound ν q q`. The random moment and the representation
exponents of the second mean spaces are the same, because the second mean of `L^{p₀}(X₀)` and
`L^{p₁}(X₁)` is a Bochner space for these exponents.

This is the second mean counterpart of `TauCeti.RBounded.familyBound_complexMethodSpace_le`. For
random signs or uniform complex phases with `bᵢ = zᵢ` and `1 < pₖ < ∞`, a finite bound on the
projection norms on `L^{pₖ}(Xₖ)` uniform in `n` is equivalent to K-convexity of `Xₖ`. No condition
is imposed on `Y₀` and `Y₁`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 8.4.4, pp. 213–214.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 J X₀ X₁ V Y₀ Y₁ W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedSpace ℝ Y₀] [IsScalarTower ℝ 𝕜 Y₀]
  [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁]
  [CompleteSpace Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ W) {ν : Measure 𝕜}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} [Fact (θ ∈ Ioo 0 1)]

/-- **Real interpolation of R-bounds.** Let `T₀ⱼ : X₀ → Y₀` and `T₁ⱼ : X₁ → Y₁` agree on `X₀ ∩ X₁`.
Let the independent copies of the law have common biorthogonal tests at `p₀` and `p₁`, and let the
projections onto their random sums be bounded by `K₀` on `L^{p₀}(X₀)` and by `K₁` on `L^{p₁}(X₁)`,
for every number of copies. Then the bound at moment `p` of the family of induced operators between
the second mean spaces is at most `(K₀ R₀) ^ (1 - θ) * (K₁ R₁) ^ θ` in `[0, ∞]`, where `R₀` and `R₁`
are the bounds of the endpoint families at the moments `p₀` and `p₁`. -/
theorem familyBound_meanSpace_le
    {T₀ : J → X₀ →L[𝕜] Y₀} {T₁ : J → X₁ →L[𝕜] Y₁}
    (hT : ∀ j, ∀ x : C.inter, D.fstToSum (T₀ j (C.interFst x)) = D.sndToSum (T₁ j (C.interSnd x)))
    {β : ∀ n, Fin n → (Fin n → 𝕜) → 𝕜}
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₁
      (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    familyBound ν p p
        (range fun j ↦ CompatibleCouple.MeanSpace.map θ p₀ p₁ (T₀ j) (T₁ j) (hT j)) ≤
      (K₀ * familyBound ν p₀ p₀ (range T₀)) ^ (1 - θ) *
        (K₁ * familyBound ν p₁ p₁ (range T₁)) ^ θ := by
  refine familyBound_le_of_forall fun n T hT' y ↦ ?_
  choose σ hσ using hT'
  simp only [← hσ, lawNorm_def]
  refine C.eLpNorm_sum_smul_map_meanSpace_le D (h₀ n) (h₁ n) (t := Finset.univ)
    (γ := fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i _ ↦ (h₀ n).memLp_left i)
    (fun i _ ↦ (h₁ n).memLp_left i) (T₀ := fun i ↦ T₀ (σ i)) (T₁ := fun i ↦ T₁ (σ i))
    (fun i ↦ hT (σ i)) (hK₀ n) (hK₁ n) (fun x ↦ ?_) (fun x ↦ ?_) hp hp_top y
  · simpa only [lawNorm_def] using
      lawNorm_le_familyBound_mul_of_biorthogonalAt (h₀ n) (fun i ↦ mem_range_self (σ i)) x
  · simpa only [lawNorm_def] using
      lawNorm_le_familyBound_mul_of_biorthogonalAt (h₁ n) (fun i ↦ mem_range_self (σ i)) x

end TauCeti.RBounded
