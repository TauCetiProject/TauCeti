/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.SimpleFunc
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density

/-!
# A simple core for real interpolation of Bochner spaces

Let `(X₀, X₁)` be a compatible couple and consider a couple of Bochner spaces
`(L^{p₀}(μ; X₀), P)` with finite first exponent `p₀`, where `P` is a complete subspace of
`L^{p₁}(μ; X₁)` and the second exponent `p₁` may be infinite. For `0 < θ < 1`, finite-measure
simple functions with values in the fibre intersection `X₀ ∩ X₁` are dense in both real
interpolation spaces of this couple:

* in the `K`-method space `(L^{p₀}(μ; X₀), P)_{θ,q}` for every finite `q`
  (`TauCeti.CompatibleCouple.KMethodSpace.dense_simpleFunc_inter`);
* in the Lions–Peetre second mean space with exponents `q₀` and `q₁`, not both infinite
  (`TauCeti.CompatibleCouple.MeanSpace.dense_simpleFunc_inter`).

These are the dense cores on which the real interpolation space of a Bochner couple is compared
with the Bochner space of the real interpolation space of the fibres. On the other side, the
classes of `s ↦ x(s)` for the same simple functions `x`, now viewed in the fibre interpolation
space, are dense in `Lᵖ(μ; (X₀, X₁)_{θ,q})` for finite `p` by
`ContinuousLinearMap.dense_compLp_simpleFunc` applied to the dense inclusion of `X₀ ∩ X₁`
(`TauCeti.CompatibleCouple.KMethodSpace.denseRange_ofInter`,
`TauCeti.CompatibleCouple.MeanSpace.denseRange_ofInter`).

As for the complex method, the upper endpoint may be any complete subspace `P` of
`L^{p₁}(μ; X₁)` containing the classes of the second projections of these simple functions, so
the support-restricted infinity endpoint is included, and the endpoint embeddings only need to
identify a pair exactly when its fibre embeddings agree almost everywhere. The simple
approximants converge in the first endpoint and stay bounded in the second
(`TauCeti.CompatibleCouple.exists_simpleFunc_inter_tendsto_norm_interFst_sub`), which suffices by
the interpolation inequalities `KMethodSpace.norm_ofInter_le_rpow_mul_rpow` and
`MeanSpace.norm_ofInter_le_rpow_mul_rpow` together with density of the endpoint intersection.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Filter Function Set Topology
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 S X₀ X₁ V W : Type*} [NormedField 𝕜] [MeasurableSpace S]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {μ : Measure S} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (P : Submodule 𝕜 (Lp X₁ p₁ μ))
  (D : CompatibleCouple 𝕜 (Lp X₀ p₀ μ) P W) {θ : ℝ}

namespace KMethodSpace

/-- For `0 < θ < 1` and finite `q`, finite-measure simple functions in the fibre intersection
form a dense core in the real interpolation space `(Lp X₀ p₀ μ, P)_{θ,q}` of Bochner spaces with
finite first exponent. The upper endpoint can be any subspace `P` of `Lp X₁ p₁ μ` containing the
classes of the `X₁`-valued second projections of these simple functions, including the
support-restricted `L∞` space. The hypothesis on the embeddings says that they identify a pair
exactly when its fibre embeddings agree almost everywhere; it does not depend on the chosen
common ambient space. -/
theorem dense_simpleFunc_inter {q : ℝ≥0∞} [Fact (1 ≤ q)] (hθ : θ ∈ Ioo 0 1) (hq : q ≠ ∞)
    (hp₀ : p₀ ≠ ∞)
    (hP : ∀ w : SimpleFunc S C.inter, μ (support w) < ∞ →
      ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) :
    Dense {z : D.KMethodSpace θ q | ∃ (u : D.inter) (w : SimpleFunc S C.inter),
      μ (support w) < ∞ ∧
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) ∧
      ofInter θ q hθ u = z} := by
  apply Dense.of_closure
  refine (denseRange_ofInter (C := D) hθ hq).mono ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, v, hw, h₀, h₁, hlim, hb⟩ :=
    C.exists_simpleFunc_inter_tendsto_norm_interFst_sub P D hp₀ hP hD u
  exact mem_closure_of_tendsto (tendsto_ofInter_of_tendsto_norm_interFst_sub hθ hlim hb)
    (Eventually.of_forall fun n ↦ ⟨v n, w n, hw n, h₀ n, h₁ n, rfl⟩)

end KMethodSpace

namespace MeanSpace

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace (Lp X₀ p₀ μ)] [CompleteSpace P] [Fact (θ ∈ Ioo 0 1)]

/-- For `0 < θ < 1`, finite-measure simple functions in the fibre intersection form a dense core
in the Lions–Peetre second mean space with exponents `q₀` and `q₁`, not both infinite, of the
couple `(Lp X₀ p₀ μ, P)` of Bochner spaces with finite first exponent `p₀`. The upper
endpoint can be any complete subspace `P` of `Lp X₁ p₁ μ` containing the classes of the
`X₁`-valued second projections of these simple functions, including the support-restricted `L∞`
space. The hypothesis on the embeddings says that they identify a pair exactly when its fibre
embeddings agree almost everywhere; it does not depend on the chosen common ambient space. -/
theorem dense_simpleFunc_inter {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (hq : q₀ ≠ ∞ ∨ q₁ ≠ ∞) (hp₀ : p₀ ≠ ∞)
    (hP : ∀ w : SimpleFunc S C.inter, μ (support w) < ∞ →
      ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) :
    Dense {z : D.MeanSpace θ q₀ q₁ | ∃ (u : D.inter) (w : SimpleFunc S C.inter),
      μ (support w) < ∞ ∧
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) ∧
      ofInter θ q₀ q₁ u = z} := by
  apply Dense.of_closure
  refine (denseRange_ofInter (C := D) hq).mono ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, v, hw, h₀, h₁, hlim, hb⟩ :=
    C.exists_simpleFunc_inter_tendsto_norm_interFst_sub P D hp₀ hP hD u
  exact mem_closure_of_tendsto (tendsto_ofInter_of_tendsto_norm_interFst_sub hlim hb)
    (Eventually.of_forall fun n ↦ ⟨v n, w n, hw n, h₀ n, h₁ n, rfl⟩)

end MeanSpace

end TauCeti.CompatibleCouple
