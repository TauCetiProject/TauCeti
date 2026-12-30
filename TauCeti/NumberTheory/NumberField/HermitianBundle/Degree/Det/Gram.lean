/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Gram
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# The degree of a hermitian bundle in a basis

If `b₁, …, bᵣ` is a basis of a hermitian bundle `Ē` over `𝓞 K` and `M σ = (h_σ(bᵢ, bⱼ))ᵢⱼ` are the
Gram matrices of its metric, then `b₁ ∧ ⋯ ∧ bᵣ` spans the determinant line and has norm
`(det M σ)^{1/2}` at `σ`, so the Arakelov degree is `-(1/2) Σ_σ log det M σ`. The bundles
`TauCeti.HermitianBundle.ofGram` and `TauCeti.HermitianBundle.spanCol`, given by their Gram
matrices, are special cases.

## Main results

* `TauCeti.HermitianBundle.degree_eq_neg_sum_log_det_div_two`: the degree of a hermitian bundle
  in a basis.
* `TauCeti.HermitianBundle.degree_ofGram` and `TauCeti.HermitianBundle.degree_spanCol`: the
  degree of a bundle given by its Gram matrices.

## References

The degree is that of `TauCeti/NumberTheory/NumberField/HermitianBundle/Degree/Det/Basic.lean`.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate ComplexOrder
open Module NumberField NumberField.ComplexEmbedding Matrix

namespace TauCeti.HermitianBundle

variable {K E ι : Type*} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype ι] [DecidableEq ι]

/-- **The degree in a basis**: if `b` is a basis of a hermitian bundle `Ē` and
`M σ = (h_σ(bᵢ, bⱼ))ᵢⱼ` is the Gram matrix of its metric at `σ`, then the Arakelov degree of `Ē`
is `-(1/2) Σ_σ log det M σ`. -/
theorem degree_eq_neg_sum_log_det_div_two (Ē : HermitianBundle K) (b : Basis ι (𝓞 K) Ē) :
    Ē.degree = -(∑ σ : K →+* ℂ,
      Real.log (Matrix.of fun i j ↦ Ē.metric.form σ (1 ⊗ₜ b i) (1 ⊗ₜ b j)).det.re) / 2 := by
  set r := finrank (𝓞 K) Ē
  have : Module.Invertible (𝓞 K) (⋀[𝓞 K]^r Ē) := exteriorPower.invertible_of_finrank_eq rfl
  let e : Fin r ≃ ι := (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm).symm
  set s := exteriorPower.ιMulti (𝓞 K) r (b ∘ e)
  -- The section `s` spans the determinant line, so it is nonzero.
  have hspan : Submodule.span (𝓞 K) {s} = ⊤ :=
    exteriorPower.span_singleton_ιMulti_eq_top_of_span_eq_top <| by
      rw [EquivLike.range_comp, b.span_eq]
  have hs : s ≠ 0 := by
    have := Module.Invertible.nontrivial (𝓞 K) (⋀[𝓞 K]^r Ē)
    intro h0
    rw [h0, Submodule.span_zero_singleton] at hspan
    exact bot_ne_top hspan
  -- The squared norm of `s` at `σ` is the Gram determinant in the basis `b`.
  have hlog (σ : K →+* ℂ) : Real.log ((Ē.metric.exteriorPower r).norm σ (1 ⊗ₜ s)) =
      Real.log (Matrix.of fun i j ↦ Ē.metric.form σ (1 ⊗ₜ b i) (1 ⊗ₜ b j)).det.re / 2 := by
    have hsq : (Ē.metric.exteriorPower r).norm σ (1 ⊗ₜ s) ^ 2 =
        (Matrix.of fun i j ↦ Ē.metric.form σ (1 ⊗ₜ b i) (1 ⊗ₜ b j)).det.re := by
      rw [HermitianMetric.norm_exteriorPower_tmul_ιMulti_sq, ← det_submatrix_equiv_self e]
      -- The Gram matrix of `b ∘ e` is that of `b` reindexed along `e`, by definition.
      rfl
    rw [← hsq, Real.log_pow]
    push_cast
    ring
  -- The degree is `-Σ_σ log ‖s‖_σ`.
  rw [Ē.degree_eq_lineDegree_of_isometryEquiv
      (Ē.metric.isometryEquivExteriorPowerOfEq (rank_def Ē)),
    (Ē.metric.exteriorPower r).lineDegree_eq_sectionDegree_of_invertible hs,
    HermitianMetric.sectionDegree_def, hspan]
  simp only [Submodule.cardQuot_top, Nat.cast_one, Real.log_one, zero_sub, hlog, Finset.sum_div,
    neg_div]

/-- **The degree of a bundle given by Gram matrices**: the Arakelov degree of
`ofGram b M hM hconj` is `-(1/2) Σ_σ log det M σ`, since `M σ` is its Gram matrix in the
basis `b`. -/
theorem degree_ofGram (b : Basis ι (𝓞 K) E) {M : (K →+* ℂ) → Matrix ι ι ℂ}
    (hM : ∀ σ, (M σ).PosDef) (hconj : ∀ σ, M (conjugate σ) = (M σ).map conj) :
    (ofGram b M hM hconj).degree = -(∑ σ : K →+* ℂ, Real.log (M σ).det.re) / 2 := by
  rw [degree_eq_neg_sum_log_det_div_two _ b]
  congr! with σ
  exact Matrix.ext (HermitianMetric.ofGram_form_one_tmul_basis b hM hconj σ)

variable {C n : Type*} [Fintype C] [Fintype n] [DecidableEq n] {G : Matrix C C ℚ}

/-- **The degree of the span of the columns**: the Arakelov degree of `spanCol hG Y hY` is
`-(1/2) Σ_σ log det (σ(Y)ᴴ G σ(Y))`. -/
theorem degree_spanCol (hG : (G.map (algebraMap ℚ ℂ)).PosDef) {Y : Matrix C n K}
    (hY : LinearIndependent K Y.col) : (spanCol hG Y hY).degree =
      -(∑ σ : K →+* ℂ, Real.log ((Y.map σ)ᴴ * G.map (algebraMap ℚ ℂ) * Y.map σ).det.re) / 2 :=
  degree_ofGram _ _ _

end TauCeti.HermitianBundle
