/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Embedding
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Growth
import TauCeti.Probability.Martingale.TreeAverage.SeparatedHulls

/-!
# Reflexivity from an upper randomized martingale bound

A finite upper randomized bound on finite probability filtrations forces a Banach space
to be reflexive. The same holds for every Banach space finitely representable in it.
Only the upper bound is needed; no deterministic bound or lower randomized bound is assumed.
The conclusion holds over both the real and complex scalar fields.

Nonreflexivity gives uniformly bounded binary martingales with jumps bounded away from zero.
Rademacher synthesis embeds finite real supremum spaces into iterated Bochner spaces,
with uniformly bounded distortion. If the upper randomized bound is `C` and the jump lower
bound is `θ`, the upper randomized constants of all these supremum spaces are at most
`C² / θ`. This contradicts the growth of even their dyadic randomized constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.3.3 and 4.3.8, pp. 306–309, and the authors' errata, p. 307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory NormedSpace Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} {C : ℝ≥0} [Fact (1 ≤ p)]

/-- A finite upper randomized martingale bound at a finite exponent at least one implies
reflexivity, over either real or complex scalars. -/
theorem RandomBound.surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (h : RandomBound E true p C) (hp : p ≠ ∞) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  by_contra hE
  obtain ⟨θ, hθ, hf⟩ :=
    exists_bounded_binary_martingale_of_not_surjective_inclusionInDoubleDual hE
  lift θ to ℝ≥0 using hθ.le
  have hbound : (θ : ℝ≥0∞) * (⨆ n : ℕ, betaCubeRandom (Fin n → ℝ) true p) ≤
      (C : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    obtain ⟨f, hfm, hfb, hfj⟩ := hf n
    have hj (i : Fin n) : (θ : ℝ≥0∞) ≤
        eLpNorm (f (i + 1) - f i) p (uniformOn univ) := by
      have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      simpa using le_eLpNorm_of_bddBelow (f := f (i + 1) - f i) (μ := uniformOn univ)
        hp0 hp θ (s := univ) (.of_forall fun ω _ ↦ by
          simpa only [← NNReal.coe_le_coe, coe_nnNorm, Pi.sub_apply] using hfj i i.isLt ω)
    have hn : eLpNorm (f n) p (uniformOn univ) ≤ 1 := by
      simpa using eLpNorm_le_of_ae_bound (p := p) (μ := uniformOn univ) (f := f n)
        .of_discrete (.of_forall (hfb n))
    exact (mul_le_mul_right (betaCubeRandom_le_betaRandom true p) _).trans
      ((h.mul_betaRandom_sup_le_of_martingale hp hfm (Function.Embedding.refl _) hj).trans
        (mul_le_of_le_one_right' hn))
  have hθ' : θ ≠ 0 := (NNReal.coe_pos.mp hθ).ne'
  rw [iSup_betaCubeRandom_sup_eq_top Fact.out, ENNReal.mul_top (by simpa using hθ')] at hbound
  exact ENNReal.pow_ne_top ENNReal.coe_ne_top (top_unique hbound)

/-- Every Banach space finitely representable over the reals in a space with a finite upper
randomized bound is reflexive. This is the superreflexivity conclusion of the upper bound. -/
theorem RandomBound.surjective_inclusionInDoubleDual_of_finitelyRepresentable
    {G 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] [CompleteSpace G]
    (h : RandomBound E true p C) (hp : p ≠ ∞) (hG : FinitelyRepresentable ℝ G E) :
    Function.Surjective (inclusionInDoubleDual 𝕜 G) :=
  (h.finitelyRepresentable hG).surjective_inclusionInDoubleDual hp

end TauCeti.UMD
