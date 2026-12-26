/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
public import TauCeti.Probability.Martingale.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Bochner
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Randomized bounds from embeddings of finite supremum spaces

A linear embedding pulls either randomized martingale bound back at the cost of its
distortion. Applied to Rademacher synthesis, this controls the corresponding constant of
a finite real supremum space by the moment of a family of vectors and a common lower
bound on their norms.

For martingale jumps of Lᵖ norm at least `θ`, an upper randomized bound `A` gives
`θ βₚ⁺(ℓ∞ⁿ) ≤ A² ‖fₙ‖ₚ`. The terminal norm includes the initial value, even though the
embedding uses only the jumps. The bound also applies to a selection of jumps, with the
dimension given by the size of the selection. This is the quantitative obstruction to
bounded martingales with arbitrarily many large jumps in a space with finite upper bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 4.3.3, pp. 306–307, and the authors' errata, p. 307.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {upper : Bool} {p C : ℝ≥0∞}

/-- Either randomized bound pulls back along a continuous linear embedding with loss
at most the operator norm times a Lipschitz constant of the inverse on the range. -/
theorem RandomBound.of_antilipschitz (h : RandomBound G upper p C) (T : E →L[ℝ] G)
    {K : ℝ≥0} (hT : AntilipschitzWith K T) :
    RandomBound E upper p (K * C * ‖T‖ₑ) := by
  rw [randomBound_iff]
  intro N μ _ F n d hd
  have hpull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
      [Finite Ω] [MeasurableSingletonClass Ω] {ν : Measure Ω} {ν' : Measure Ω'}
      {f : Ω → E} {g : Ω' → E}
      (ht : eLpNorm (fun ω ↦ T (f ω)) p ν ≤ C * eLpNorm (fun ω ↦ T (g ω)) p ν') :
      eLpNorm f p ν ≤ K * C * ‖T‖ₑ * eLpNorm g p ν' := by
    have hlo := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := ν) (f := f)
      (g := fun ω ↦ T (f ω)) .of_discrete
      (.of_forall fun ω ↦ T.bound_of_antilipschitz hT (f ω)) p
    rw [ENNReal.ofReal_coe_nnreal] at hlo
    rw [mul_assoc, mul_assoc]
    exact hlo.trans (mul_le_mul_right (ht.trans (mul_le_mul_right T.eLpNorm_comp_le _)) _)
  have ht := (randomBound_iff upper p C).mp h N μ F n _ (hd.map T)
  rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun _ ↦ .of_discrete)] at ht ⊢
  simp only [← map_sum, Units.smul_def, ← map_zsmul] at ht
  cases upper <;> exact hpull ht

variable {ι : Type*} [Fintype ι] [Fact (1 ≤ p)] {θ : ℝ≥0}

/-- A family with norms at least `θ` bounds the corresponding randomized constant of the
real supremum space in terms of its Rademacher moment. The two directions of randomization
are independent. -/
theorem RandomBound.mul_betaRandom_sup_le_mul_rademacherMoment [DecidableEq ι]
    (h : RandomBound E upper p C)
    (hp : p ≠ ∞) (x : ι → E) (hx : ∀ i, (θ : ℝ) ≤ ‖x i‖) :
    θ * betaRandom (ι → ℝ) upper p ≤ C * ENNReal.ofReal (rademacherMoment p.toReal x) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  have hT := antilipschitzWith_rademacherSynthesis hp x (pos_of_ne_zero hθ) hx
  have hb := ((h.lp hp).of_antilipschitz _ hT).betaRandom_le
  have he := (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : ι ↦ ℝ)).symm.toLinearIsometry
    |>.finitelyRepresentable.betaRandom_le upper p
  refine (mul_le_mul_right (he.trans hb) (θ : ℝ≥0∞)).trans_eq ?_
  rw [← ofReal_norm, norm_rademacherSynthesis hp]
  simp only [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hθ, ENNReal.coe_one, one_mul]

/-- If a selection of martingale jumps has Lᵖ norms at least `θ`, the upper randomized
constant of the real supremum space on that selection, multiplied by `θ`, is bounded by
the square of the upper bound times the terminal Lᵖ norm. No zero-start assumption is
needed. -/
theorem RandomBound.mul_betaRandom_sup_le_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m} {f : ℕ → Ω → E}
    {A : ℝ≥0} (h : RandomBound E true p A) (hp : p ≠ ∞) (hf : Martingale f F μ)
    {n : ℕ} (e : ι ↪ Fin n)
    (hj : ∀ i, (θ : ℝ≥0∞) ≤ eLpNorm (f (e i + 1) - f (e i)) p μ) :
    θ * betaRandom (ι → ℝ) true p ≤ (A : ℝ≥0∞) ^ 2 * eLpNorm (f n) p μ := by
  classical
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne (eLpNorm (f n) p μ) ∞ with ht | ht
  · rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Subsingleton.elim (f n) 0] at ht
    · have hA := (zero_lt_one.trans_le (h.one_le hp0)).ne'
      rw [ht, ENNReal.mul_top (pow_ne_zero _ hA)]
      exact le_top
  have hfn := (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr ht)
  let d (i : Fin n) := f (i + 1) - f i
  have hd (i : ι) : MemLp ((d ∘ e) i) p μ :=
    (hf.memLp_of_le (e i).isLt Fact.out hfn).sub
      (hf.memLp_of_le (e i).isLt.le Fact.out hfn)
  let x (i : ι) := (hd i).toLp ((d ∘ e) i)
  have hx (i : ι) : (θ : ℝ) ≤ ‖x i‖ := by
    rw [Lp.norm_toLp, ← ENNReal.coe_toReal θ]
    exact ENNReal.toReal_mono (hd i).eLpNorm_ne_top (hj i)
  refine ((h.lp hp).mul_betaRandom_sup_le_mul_rademacherMoment hp x hx).trans ?_
  rw [ofReal_rademacherMoment_toLp hp hd, sq, mul_assoc]
  exact mul_le_mul_right ((rademacherELpNorm_comp_embedding_le p μ d e Fact.out).trans
    (h.rademacherELpNorm_le_with_initial_value hf Fact.out hp hfn)) _

end TauCeti.UMD
