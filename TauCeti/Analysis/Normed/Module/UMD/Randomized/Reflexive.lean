/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Bochner
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Growth
import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
import TauCeti.Probability.Martingale.TreeAverage.SeparatedHulls

/-!
# Reflexivity from an upper randomized martingale bound

A finite upper randomized bound on finite probability filtrations forces a Banach space
to be reflexive. The same holds for every Banach space finitely representable in it.
Only the upper bound is needed; no deterministic bound or lower randomized bound is assumed.
The conclusion holds over both the real and complex scalar fields.

Nonreflexivity gives uniformly bounded binary martingales with jumps bounded away from zero.
Rademacher synthesis embeds finite real supremum spaces into iterated Bochner spaces,
with uniformly bounded distortion. The upper randomized bound passes to these Bochner spaces
at the matching exponent. This contradicts the growth of the upper dyadic randomized
constants of finite supremum spaces.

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

private theorem RandomBound.norm_synthesis_jumps_le {N n : ℕ} {μ : Measure (Fin N)}
    [IsProbabilityMeasure μ] {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    (h : RandomBound E true p C) (hp : p ≠ ∞) {f : ℕ → Fin N → E}
    (hf : Martingale f F μ) (h0 : ∀ ω, ‖f 0 ω‖ ≤ 1)
    (hn : ∀ ω, ‖f n ω‖ ≤ 1) :
    ‖rademacherSynthesis p (fun i : Fin n ↦
      (MemLp.of_discrete : MemLp (f (i + 1) - f i) p μ).toLp (f (i + 1) - f i))‖ ≤ 2 * C := by
  have ht := (randomBound_iff true p (C : ℝ≥0∞)).mp h N μ F n _
    (hf.lpDifferences (fun _ _ ↦ .of_discrete))
  have hsum : (fun ω ↦ ∑ i : Fin n, (f (i + 1) - f i) ω) = f n - f 0 := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1) - f j),
      Finset.sum_range_sub]
  have hbound : eLpNorm (f n - f 0) p μ ≤ 2 := by
    simpa only [measure_univ, ENNReal.one_rpow, one_mul, ← ENNReal.ofReal_ofNat,
      one_add_one_eq_two] using
      eLpNorm_le_of_ae_bound (p := p) (μ := μ) (f := f n - f 0) .of_discrete
      (.of_forall fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hn ω) (h0 ω)))
  simp only [↓reduceIte, hsum] at ht
  rw [norm_rademacherSynthesis hp]
  suffices hh : ENNReal.ofReal (rademacherMoment p.toReal (fun i : Fin n ↦
      (MemLp.of_discrete : MemLp (f (i + 1) - f i) p μ).toLp (f (i + 1) - f i))) ≤
      ((2 * C : ℝ≥0) : ℝ≥0∞) by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using ENNReal.ofReal_le_coe.mp hh
  rw [ofReal_rademacherMoment_toLp hp]
  simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm] using
    ht.trans (mul_le_mul_right hbound C)

private theorem RandomBound.betaCubeRandom_sup_le_of_bounded_martingale
    {N n : ℕ} {μ : Measure (Fin N)} [IsProbabilityMeasure μ]
    {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    (h : RandomBound E true p C) (hp : p ≠ ∞) {f : ℕ → Fin N → E}
    (hf : Martingale f F μ) (h0 : ∀ ω, ‖f 0 ω‖ ≤ 1)
    (hn : ∀ ω, ‖f n ω‖ ≤ 1) {θ : ℝ≥0}
    (hθ : 0 < θ) (hj : ∀ j < n, ∀ ω, (θ : ℝ) ≤ ‖f (j + 1) ω - f j ω‖) :
    betaCubeRandom (Fin n → ℝ) true p ≤ ((θ⁻¹ * C * (2 * C) : ℝ≥0) : ℝ≥0∞) := by
  let x (i : Fin n) : Lp E p μ :=
    (MemLp.of_discrete : MemLp (f (i + 1) - f i) p μ).toLp (f (i + 1) - f i)
  have hx (i : Fin n) : (θ : ℝ) ≤ ‖x i‖ := by
    rw [Lp.norm_toLp]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have he : (θ : ℝ≥0∞) ≤ eLpNorm (f (i + 1) - f i) p μ := by
      simpa using le_eLpNorm_of_bddBelow' (f := f (i + 1) - f i) (μ := μ) hp0 hp
        (θ : ℝ≥0∞) (s := univ) (.of_forall fun ω _ ↦ by
          simp only [Pi.sub_apply, eNorm_eq_nnNorm]
          exact_mod_cast hj i i.isLt ω)
    exact_mod_cast (ENNReal.toReal_mono (MemLp.eLpNorm_ne_top MemLp.of_discrete) he)
  let T := rademacherSynthesis p x
  have hlow (a) : ‖a‖ ≤ (θ⁻¹ : ℝ≥0) * ‖T a‖ := by
    have ha := mul_norm_le_norm_rademacherSynthesis_apply hp x hx a
    simpa only [div_eq_inv_mul, NNReal.coe_inv] using
      (le_div_iff₀ (NNReal.coe_pos.mpr hθ)).2 (by simpa only [mul_comm] using ha)
  have hhigh (a) : ‖T a‖ ≤ (2 * C : ℝ≥0) * ‖a‖ :=
    (T.le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (h.norm_synthesis_jumps_le hp hf h0 hn) (norm_nonneg a))
  have hB := ((h.lp hp).lp hp).cubeRandomBound.of_norm_bounds T.toLinearMap hlow hhigh
  exact (hB.of_linearIsometry
    (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ)).symm.toLinearIsometry).betaCubeRandom_le

/-- A finite upper randomized martingale bound at a finite exponent at least one implies
reflexivity, over either real or complex scalars. -/
theorem RandomBound.surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (h : RandomBound E true p C) (hp : p ≠ ∞) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  by_contra hE
  obtain ⟨θ, hθ, hf⟩ :=
    exists_bounded_binary_martingale_of_not_surjective_inclusionInDoubleDual hE
  let θ' : ℝ≥0 := ⟨θ, hθ.le⟩
  have hθ' : 0 < θ' := hθ
  have hbound : (⨆ n : ℕ, betaCubeRandom (Fin n → ℝ) true p) ≤
      ((θ'⁻¹ * C * (2 * C) : ℝ≥0) : ℝ≥0∞) := by
    refine iSup_le fun n ↦ ?_
    obtain ⟨f, hfm, hfb, hfj⟩ := hf n
    exact h.betaCubeRandom_sup_le_of_bounded_martingale hp hfm (hfb 0) (hfb n) hθ' hfj
  rw [iSup_betaCubeRandom_sup_eq_top Fact.out] at hbound
  exact ENNReal.not_top_le_coe hbound

/-- Every Banach space finitely representable over the reals in a space with a finite upper
randomized bound is reflexive. This is the superreflexivity conclusion of the upper bound. -/
theorem RandomBound.surjective_inclusionInDoubleDual_of_finitelyRepresentable
    {G 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] [CompleteSpace G]
    (h : RandomBound E true p C) (hp : p ≠ ∞) (hG : FinitelyRepresentable ℝ G E) :
    Function.Surjective (inclusionInDoubleDual 𝕜 G) :=
  (h.finitelyRepresentable hG).surjective_inclusionInDoubleDual hp

end TauCeti.UMD
