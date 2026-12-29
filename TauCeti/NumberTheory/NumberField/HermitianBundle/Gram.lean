/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Codomain.Basis
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Matrix
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Basic

import Mathlib.LinearAlgebra.SesquilinearForm.Star
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Hermitian metrics given by Gram matrices of a basis

Let `b` be a finite basis of an `𝓞 K`-module `E`. Positive definite matrices `M σ`, indexed by
the complex embeddings `σ` of `K`, with `M (conj σ) = conj (M σ)`, are the Gram matrices
`(h_σ(1 ⊗ bᵢ, 1 ⊗ bⱼ))ᵢⱼ` of the hermitian metric `TauCeti.HermitianMetric.ofGram`. A special
case is the `𝓞 K`-span of the linearly independent columns of `Y ∈ M_{C×n}(K)`, with the forms
`h_σ(x, x') = σ(x)ᴴ G σ(x')` of a rational matrix `G`, positive definite over `ℂ`.

## Main definitions

* `TauCeti.HermitianMetric.ofGram`, `TauCeti.HermitianBundle.ofGram`: the metric with given Gram
  matrices in a basis, and the bundle on `E` with this metric.
* `TauCeti.HermitianBundle.spanCol`: the span of the columns of `Y` with the metric of `G`.

## Main results

* `TauCeti.HermitianMetric.ofGram_form_apply`: `h_σ(u, v) = uᴴ M_σ v` in the coordinates of the
  basis `(1 ⊗ bᵢ)ᵢ` of the fibre; `ofGram_form_one_tmul`: `h_σ(1 ⊗ x, 1 ⊗ y) = σ(x)ᴴ M_σ σ(y)`.
* `TauCeti.HermitianBundle.spanCol_metric_form_one_tmul`: the metric of `spanCol`.

## References

The hermitian bundles are those of `TauCeti/NumberTheory/NumberField/HermitianBundle/Basic.lean`.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate ComplexOrder
open Module NumberField NumberField.ComplexEmbedding Matrix
open NumberField.ComplexEmbedding.Codomain (fiberBasis fiberBasis_apply fiberBasis_repr_one_tmul)

namespace TauCeti

namespace HermitianMetric

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module (𝓞 K) E] [Fintype ι] [DecidableEq ι]

/-- The **hermitian metric with Gram matrices `M σ`** in the basis `b`: the form at `σ` is
`Matrix.toLinearMapₛₗ₂` of `M σ` in the basis `(1 ⊗ bᵢ)ᵢ` of the complex fibre, so that
`h_σ(1 ⊗ bᵢ, 1 ⊗ bⱼ) = M σ i j`. The matrices are positive definite, and the matrix at the
complex conjugate embedding is the complex conjugate matrix. -/
def ofGram (b : Basis ι (𝓞 K) E) (M : (K →+* ℂ) → Matrix ι ι ℂ) (hM : ∀ σ, (M σ).PosDef)
    (hconj : ∀ σ, M (conjugate σ) = (M σ).map conj) : HermitianMetric K E where
  form σ := Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (fiberBasis σ b) (fiberBasis σ b) (M σ)
  isSymm_form σ := (LinearMap.isSymm_iff_isHermitian_toMatrix (fiberBasis σ b)).mpr <| by
    simpa only [LinearMap.toMatrix₂_toLinearMapₛₗ₂] using (hM σ).isHermitian
  form_self_pos σ u hu := by
    rw [apply_eq_star_dotProduct_toMatrix₂_mulVec (fiberBasis σ b),
      LinearMap.toMatrix₂_toLinearMapₛₗ₂]
    exact (hM σ).dotProduct_mulVec_pos (by simpa using hu)
  form_conjugate_tmul σ x y := by
    rw [apply_eq_star_dotProduct_toMatrix₂_mulVec (fiberBasis _ b),
      apply_eq_star_dotProduct_toMatrix₂_mulVec (fiberBasis σ b),
      RingHom.map_dotProduct_mulVec (starRingEnd ℂ)]
    simp only [LinearMap.toMatrix₂_toLinearMapₛₗ₂, hconj, fiberBasis_repr_one_tmul,
      conjugate_coe_eq, Function.comp_def, Pi.star_def, starRingEnd_apply, star_star]

variable (b : Basis ι (𝓞 K) E) {M : (K →+* ℂ) → Matrix ι ι ℂ} (hM : ∀ σ, (M σ).PosDef)
  (hconj : ∀ σ, M (conjugate σ) = (M σ).map conj)

/-- The form of `ofGram b M hM hconj` at `σ` is `u, v ↦ uᴴ M_σ v` in the coordinates of the basis
`(1 ⊗ bᵢ)ᵢ` of the complex fibre (`NumberField.ComplexEmbedding.Codomain.fiberBasis`). -/
theorem ofGram_form_apply (σ : K →+* ℂ) (u v : Codomain σ ⊗[𝓞 K] E) :
    (ofGram b M hM hconj).form σ u v =
      star ⇑((fiberBasis σ b).repr u) ⬝ᵥ M σ *ᵥ ⇑((fiberBasis σ b).repr v) := by
  rw [ofGram, apply_eq_star_dotProduct_toMatrix₂_mulVec (fiberBasis σ b),
    LinearMap.toMatrix₂_toLinearMapₛₗ₂]

/-- The form of `ofGram b M hM hconj` on vectors of `E`: `h_σ(1 ⊗ x, 1 ⊗ y) = σ(x)ᴴ M_σ σ(y)`,
where `σ(x)` is the image under `σ` of the coordinate vector of `x` in the basis `b`. -/
theorem ofGram_form_one_tmul (σ : K →+* ℂ) (x y : E) :
    (ofGram b M hM hconj).form σ (1 ⊗ₜ x) (1 ⊗ₜ y) =
      star (fun i ↦ σ (b.repr x i)) ⬝ᵥ M σ *ᵥ fun i ↦ σ (b.repr y i) := by
  rw [ofGram_form_apply, fiberBasis_repr_one_tmul, fiberBasis_repr_one_tmul]

/-- The Gram matrix of `ofGram b M hM hconj` in the basis `b` at `σ` is `M σ`. -/
@[simp]
theorem ofGram_form_one_tmul_basis (σ : K →+* ℂ) (i j : ι) :
    (ofGram b M hM hconj).form σ (1 ⊗ₜ b i) (1 ⊗ₜ b j) = M σ i j := by
  rw [← fiberBasis_apply σ, ← fiberBasis_apply σ]
  exact Matrix.toLinearMapₛₗ₂_apply_basis _ _ _ i j

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module (𝓞 K) E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **hermitian vector bundle with Gram matrices `M σ`** in a finite basis `b` of `E`:
the module `E` with the metric `TauCeti.HermitianMetric.ofGram b M hM hconj`. -/
@[expose] def ofGram (b : Basis ι (𝓞 K) E) (M : (K →+* ℂ) → Matrix ι ι ℂ)
    (hM : ∀ σ, (M σ).PosDef) (hconj : ∀ σ, M (conjugate σ) = (M σ).map conj) :
    HermitianBundle.{u, v} K where
  carrier := E
  isFinite := .of_basis b
  isProjective := .of_basis b
  metric := HermitianMetric.ofGram b M hM hconj

variable (b : Basis ι (𝓞 K) E) (M : (K →+* ℂ) → Matrix ι ι ℂ) (hM : ∀ σ, (M σ).PosDef)
  (hconj : ∀ σ, M (conjugate σ) = (M σ).map conj)

/-- The metric of `ofGram b M hM hconj` is `TauCeti.HermitianMetric.ofGram b M hM hconj`. -/
theorem ofGram_metric : (ofGram b M hM hconj).metric = HermitianMetric.ofGram b M hM hconj :=
  (rfl)

/-- The rank of `ofGram b M hM hconj` is the cardinality of the basis `b`. -/
@[simp]
theorem rank_ofGram : (ofGram b M hM hconj).rank = Fintype.card ι := by
  rw [rank_def]
  exact finrank_eq_card_basis b

section SpanCol

variable {C n : Type*} [Fintype C] {G : Matrix C C ℚ}

variable [Fintype n] [DecidableEq n]

/-- The **span of the columns** of `Y ∈ M_{C×n}(K)` in `K^C`, as a hermitian vector bundle: the
`𝓞 K`-module spanned by the linearly independent columns `y₁, …, yₙ` of `Y`, with the forms
`h_σ(x, x') = σ(x)ᴴ G σ(x')` (`TauCeti.HermitianBundle.spanCol_metric_form_one_tmul`) of a
rational matrix `G` positive definite over `ℂ`. Its Gram matrix at `σ` in the basis `y` is
`σ(Y)ᴴ G σ(Y)`. -/
@[expose] def spanCol (hG : (G.map (algebraMap ℚ ℂ)).PosDef) (Y : Matrix C n K)
    (hY : LinearIndependent K Y.col) : HermitianBundle K :=
  ofGram (Basis.span (hY.restrict_scalars' (𝓞 K)))
    (fun σ ↦ (Y.map σ)ᴴ * G.map (algebraMap ℚ ℂ) * Y.map σ)
    (fun σ ↦ hG.conjTranspose_map_mul_mul_map (mulVec_injective_iff.mpr hY) σ)
    (conjTranspose_map_conjugate_mul_mul_map G Y)

variable (hG : (G.map (algebraMap ℚ ℂ)).PosDef) {Y : Matrix C n K} (hY : LinearIndependent K Y.col)

/-- The rank of `spanCol hG Y hY` is the number of columns of `Y`. -/
@[simp]
theorem rank_spanCol : (spanCol hG Y hY).rank = Fintype.card n :=
  rank_ofGram _ _ _ _

/-- The metric of `spanCol hG Y hY` is `h_σ(x, x') = σ(x)ᴴ G σ(x')`, where `σ(x)` is the image
under `σ` of the vector `x ∈ K^C`. -/
theorem spanCol_metric_form_one_tmul (σ : K →+* ℂ)
    (x x' : Submodule.span (𝓞 K) (Set.range Y.col)) :
    (spanCol hG Y hY).metric.form σ (1 ⊗ₜ x) (1 ⊗ₜ x') =
      star (σ ∘ (x : C → K)) ⬝ᵥ G.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ (x' : C → K)) := by
  set b := Basis.span (hY.restrict_scalars' (𝓞 K))
  -- The image of `x` under `σ` is `σ(Y)` applied to the image of its coordinates in `b`.
  have hx (x : Submodule.span (𝓞 K) (Set.range Y.col)) :
      σ ∘ (x : C → K) = Y.map σ *ᵥ fun i ↦ σ (b.repr x i) := by
    conv_lhs => rw [← b.sum_repr x]
    ext c
    simp [b, mulVec, dotProduct, Basis.span_apply, map_sum, Algebra.smul_def, mul_comm]
  -- The carrier of `spanCol hG Y hY` is the span, with its own instances, by definition.
  change (HermitianMetric.ofGram b _ (fun σ ↦ hG.conjTranspose_map_mul_mul_map
    (mulVec_injective_iff.mpr hY) σ) (conjTranspose_map_conjugate_mul_mul_map G Y)).form σ
    (1 ⊗ₜ x) (1 ⊗ₜ x') = _
  rw [HermitianMetric.ofGram_form_one_tmul, hx x, hx x',
    star_dotProduct_conjTranspose_mul_mul_mulVec]

end SpanCol

end HermitianBundle

end TauCeti
