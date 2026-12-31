/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Divergence
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Probability.Malliavin.IntegrationByParts

/-!
# The Ornstein–Uhlenbeck generator as a divergence

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with
Malliavin derivative `D`, divergence `δ` and Ornstein–Uhlenbeck generator `L F = -∑ₙ n Jₙ F`. This
file proves `L = -δ D`, with equality of domains: `F` is in the domain of `L` exactly when
`F ∈ 𝔻^{1,2}` and `DF` is in the domain of `δ`, and then `δ(DF) = -L F`.

The description of the domain, and the fact that `-L F` is a divergence of `DF`, hold for every
isonormal process on a complete `H`. The value of `δ(DF)` is determined only when every element of
`L²(P)` is a functional of `W`, so the identity `δ(DF) = -L F` assumes `gaussianL2 W P = ⊤`. Under
this hypothesis it holds for every `F ∈ L²(P)`, both sides being `0` outside the domain of `L`.

## Main results

* `TauCeti.IsIsonormal.isDivergence_neg_ouGenerator`: for `F` in the domain of `L`, `-L F` is a
  divergence of `DF`.
* `TauCeti.IsIsonormal.mem_ouGeneratorDom_iff_malliavinDeriv_mem_divergenceDom`: the domain of `L`
  consists of the `F ∈ 𝔻^{1,2}` with `DF` in the domain of `δ`.
* `TauCeti.IsIsonormal.divergence_malliavinDeriv`: `δ(DF) = -L F`, when `gaussianL2 W P = ⊤`.
* `TauCeti.IsIsonormal.mem_ouGeneratorDom_iff`: the last two results together.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.4.3, p. 59.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.8.8, p. 48.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsIsonormal

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}
  {F : Lp ℝ 2 P}

/-- For `F` in the domain of the Ornstein–Uhlenbeck generator `L`, `-L F` is a divergence of
`DF`: `E⟪DΦ, DF⟫ = -E[Φ L F]` for every `Φ ∈ 𝔻^{1,2}`. -/
theorem isDivergence_neg_ouGenerator (hW : IsIsonormal W P) (hF : F ∈ ouGeneratorDom W P) :
    IsDivergence W P (malliavinDeriv W P F) (-ouGenerator W P F) := by
  refine isDivergence_iff.2 fun Φ hΦ ↦ ?_
  -- Both sides are `∑ₙ n ⟪Jₙ Φ, Jₙ F⟫`.
  have hs := (hW.summable_smul_chaosProj_iff (a := fun n ↦ (n : ℝ))).2
    (mem_ouGeneratorDom_iff_summable.1 hF).2
  rw [ouGenerator_def, neg_neg]
  refine (hs.hasSum.mapL (innerSL ℝ Φ)).unique
    ((hW.hasSum_inner_malliavinDeriv hΦ (hW.ouGeneratorDom_le_sobolev12 hF)).congr_fun fun n ↦ ?_)
  have hproj := Submodule.inner_starProjection_left_of_mem (chaosProj_apply_mem W P n F) Φ
  rw [← chaosProj_def] at hproj
  rw [innerSL_apply_apply, inner_smul_right, hproj]

/-- **The domain of the Ornstein–Uhlenbeck generator.** For an isonormal process on a complete
`H`, `F` is in the domain of `L` exactly when `F ∈ 𝔻^{1,2}` and `DF` is in the domain of the
divergence. -/
theorem mem_ouGeneratorDom_iff_malliavinDeriv_mem_divergenceDom (hW : IsIsonormal W P) :
    F ∈ ouGeneratorDom W P ↔
      F ∈ sobolev12 W P ∧ malliavinDeriv W P F ∈ divergenceDom W P := by
  refine ⟨fun hF ↦ ⟨hW.ouGeneratorDom_le_sobolev12 hF,
    (hW.isDivergence_neg_ouGenerator hF).mem_divergenceDom⟩, fun ⟨hF, hD⟩ ↦ ?_⟩
  obtain ⟨G, hG⟩ := mem_divergenceDom_iff_exists.1 hD
  -- Testing against the chaos of order `n` gives `Jₙ G = n Jₙ F`.
  have hcomp (n : ℕ) : chaosProj W P n G = (n : ℝ) • chaosProj W P n F := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, chaosProj_apply_eq_zero_iff,
      Submodule.mem_orthogonal]
    intro X hX
    rw [inner_sub_right, inner_smul_right,
      isDivergence_iff.1 hG X (hW.wienerChaos_le_sobolev12 n hX), real_inner_comm,
      hW.inner_malliavinDeriv_of_mem_wienerChaos hX hF, real_inner_comm, sub_self]
  refine mem_ouGeneratorDom_iff_summable.2 ⟨hW.sobolev12_le_gaussianL2 hF,
    (hW.summable_norm_sq_chaosProj G).congr fun n ↦ ?_⟩
  rw [hcomp, norm_smul, Real.norm_natCast, mul_pow]

/-- **`δ D = -L`.** For an isonormal process on a complete `H` such that every element of `L²(P)`
is a functional of `W`, `δ(DF) = -L F` for every `F ∈ L²(P)`. For `F` outside the domain of `L`
both sides are `0` by convention. -/
@[simp]
theorem divergence_malliavinDeriv (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤)
    (F : Lp ℝ 2 P) : divergence W P (malliavinDeriv W P F) = -ouGenerator W P F := by
  by_cases hF : F ∈ ouGeneratorDom W P
  · exact hW.divergence_eq_of_isDivergence hgen (hW.isDivergence_neg_ouGenerator hF)
  -- Outside the domain, the series defining `L F` diverges.
  have hs : ¬ Summable fun n : ℕ ↦ (n : ℝ) • chaosProj W P n F := fun h ↦
    hF (mem_ouGeneratorDom_iff_summable.2
      ⟨hgen ▸ Submodule.mem_top, hW.summable_smul_chaosProj_iff.1 h⟩)
  rw [ouGenerator_def, tsum_eq_zero_of_not_summable hs, neg_zero, neg_zero]
  by_cases hF' : F ∈ sobolev12 W P
  · exact divergence_of_notMem fun hD ↦
      hF (hW.mem_ouGeneratorDom_iff_malliavinDeriv_mem_divergenceDom.2 ⟨hF', hD⟩)
  · rw [malliavinDeriv_of_notMem hF', hW.divergence_zero hgen]

/-- **The Ornstein–Uhlenbeck generator is `-δ D`.** For an isonormal process on a complete `H`
such that every element of `L²(P)` is a functional of `W`, `F` is in the domain of `L` exactly when
`F ∈ 𝔻^{1,2}` and `DF` is in the domain of `δ`, and then `δ(DF) = -L F`. -/
theorem mem_ouGeneratorDom_iff (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤)
    (F : Lp ℝ 2 P) :
    (F ∈ ouGeneratorDom W P ↔
      F ∈ sobolev12 W P ∧ malliavinDeriv W P F ∈ divergenceDom W P) ∧
    (F ∈ ouGeneratorDom W P →
      divergence W P (malliavinDeriv W P F) = -ouGenerator W P F) :=
  ⟨hW.mem_ouGeneratorDom_iff_malliavinDeriv_mem_divergenceDom,
    fun _ ↦ hW.divergence_malliavinDeriv hgen F⟩

end TauCeti.IsIsonormal
