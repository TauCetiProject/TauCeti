/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ProductTrace
public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.AsymptoticDomain
import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix
import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Net
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Tensor products of amenable traces

If `τ` and `γ` are amenable traces of C⋆-algebras `A` and `B`, then `τ ⊗ γ`
(`TauCeti.MinTensorProduct.productFunctional τ γ`) is an amenable trace of `A ⊗min B`. The same
holds for quasidiagonal traces and for uniform amenable traces.

Let `φᵢ : A → M_{k(i)}` and `ψⱼ : B → M_{l(j)}` be nets of completely positive contractions
approximating `τ` and `γ`. The maps `φᵢ ⊗ ψⱼ : A ⊗min B → M_{k(i)} ⊗ M_{l(j)} = M_{k(i)l(j)}`,
indexed by the product net, approximate `τ ⊗ γ`:

* on elementary tensors the multiplicativity defect is
  `(φ(aa') - φ(a)φ(a')) ⊗ ψ(bb') + φ(a)φ(a') ⊗ (ψ(bb') - ψ(b)ψ(b'))`, which tends to `0` because
  `‖x ⊗ y‖₂ = ‖x‖₂‖y‖₂` and `‖x ⊗ y‖ = ‖x‖‖y‖`. The generating-set criteria
  `TauCeti.tendsto_normalizedTwoNorm_map_mul_sub_of_adjoin` and
  `TauCeti.tendsto_norm_map_mul_sub_of_adjoin` extend this to all of `A ⊗min B`;
* `tr ∘ (φ ⊗ ψ) = (tr ∘ φ) ⊗ (tr ∘ ψ)`, so the traces converge on elementary tensors, hence
  everywhere since the maps are contractions. When the traces converge in the norm of the dual,
  the slice formulas for product functionals give
  `‖ω ⊗ ω' - τ ⊗ γ‖ ≤ ‖ω - τ‖‖ω'‖ + ‖τ‖‖ω' - γ‖`.

For unital `A` and `B` and states `τ` and `γ` the converse holds as well, by restriction to
`A ⊗ 1` and `1 ⊗ B`: tensoring with an amenable trace cannot create amenability.

## Main results

* `PositiveContinuousLinearMap.IsAmenableTrace.productFunctional`,
  `PositiveContinuousLinearMap.IsQuasidiagonalTrace.productFunctional` and
  `PositiveContinuousLinearMap.IsUniformAmenableTrace.productFunctional`.
* `PositiveContinuousLinearMap.isAmenableTrace_productFunctional_iff` and its siblings: the
  equivalences for unital algebras.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865, Proposition 3.5.7.
-/

public section

open Filter Topology
open TauCeti TauCeti.CStarTensorProduct TauCeti.MinTensorProduct
open scoped CStarAlgebra ComplexOrder TensorProduct

namespace PositiveContinuousLinearMap

open CStarMatrix

/-- The elementary tensors generate `A ⊗min B` as a C⋆-algebra. -/
private theorem topologicalClosure_adjoin_tmul (A B : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range fun p : A × B ↦
      of (minCStarTensorNorm A B) (p.1 ⊗ₜ p.2))).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ closure_mono ?_ (denseRange_of u)
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

section Approximant

/-! ### The approximants `φ ⊗ ψ` with values in `M_{kl}` -/

variable {k l : ℕ}

/-- The identification `M_k ⊗min M_l ≃ M_{kl}`. -/
private noncomputable def finKroneckerEquiv (k l : ℕ) :
    MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (k * l)) (Fin (k * l)) ℂ :=
  (kroneckerEquiv (Fin k) (Fin l)).trans (reindexₐ ℂ ℂ finProdFinEquiv)

private theorem norm_finKroneckerEquiv_apply
    (u : MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ)) :
    ‖finKroneckerEquiv k l u‖ = ‖u‖ :=
  NonUnitalStarAlgHom.norm_map _ (EquivLike.injective (finKroneckerEquiv k l)) u

/-- The matrix `x ⊗ y ∈ M_{kl}`. -/
private noncomputable def kron (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) : CStarMatrix (Fin (k * l)) (Fin (k * l)) ℂ :=
  finKroneckerEquiv k l (of _ (x ⊗ₜ y))

private theorem kron_eq (x : CStarMatrix (Fin k) (Fin k) ℂ) (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    kron x y = reindexₐ ℂ ℂ finProdFinEquiv
      (ofMatrix (Matrix.kroneckerMap (· * ·) (ofMatrix.symm x) (ofMatrix.symm y))) := by
  rw [kron, finKroneckerEquiv, StarAlgEquiv.trans_apply, kroneckerEquiv_of_tmul]

private theorem normalizedTrace_kron (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    normalizedTrace (kron x y) = normalizedTrace x * normalizedTrace y := by
  rw [kron_eq, normalizedTrace_reindexₐ]
  exact normalizedTrace_kronecker x y

private theorem normalizedTwoNorm_kron (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    normalizedTwoNorm (kron x y) = normalizedTwoNorm x * normalizedTwoNorm y := by
  rw [kron_eq, normalizedTwoNorm_reindexₐ]
  exact normalizedTwoNorm_kronecker x y

private theorem norm_kron (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) : ‖kron x y‖ = ‖x‖ * ‖y‖ := by
  rw [kron, norm_finKroneckerEquiv_apply, norm_of_tmul]

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]

/-- The completely positive map `φ ⊗ ψ : A ⊗min B → M_k ⊗ M_l = M_{kl}`. -/
private noncomputable def approximant (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ) :
    MinTensorProduct A B →CP CStarMatrix (Fin (k * l)) (Fin (k * l)) ℂ :=
  letI := CStarAlgebra.spectralOrder
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))
  letI := CStarAlgebra.spectralOrderedRing
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))
  (CompletelyPositiveMap.ofClass (finKroneckerEquiv k l)).comp (mapCompletelyPositiveMap φ ψ)

private theorem approximant_apply (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ) (u : MinTensorProduct A B) :
    approximant φ ψ u = finKroneckerEquiv k l (mapCP φ ψ u) := by
  let := CStarAlgebra.spectralOrder
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))
  let := CStarAlgebra.spectralOrderedRing
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))
  rw [approximant, CompletelyPositiveMap.comp_apply, coe_mapCompletelyPositiveMap]
  rfl

private theorem approximant_of_tmul (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ) (a : A) (b : B) :
    approximant φ ψ (of _ (a ⊗ₜ b)) = kron (φ a) (ψ b) := by
  rw [approximant_apply, mapCP_of_tmul, kron]

/-- `φ ⊗ ψ` is a contraction when `φ` and `ψ` are. -/
private theorem norm_approximant_apply_le {φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ}
    {ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ} (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hψ : ∀ b, ‖ψ b‖ ≤ ‖b‖)
    (u : MinTensorProduct A B) : ‖approximant φ ψ u‖ ≤ ‖u‖ := by
  have h1 : ‖φ.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simpa using hφ a
  have h2 : ‖ψ.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by simpa using hψ b
  rw [approximant_apply, norm_finKroneckerEquiv_apply]
  simpa using (mapCP φ ψ).le_of_opNorm_le
    ((norm_mapCP_le φ ψ).trans <|
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) u

/-- `φ ⊗ ψ` has multiplicativity defect
`(φ(aa') - φ(a)φ(a')) ⊗ ψ(bb') + φ(a)φ(a') ⊗ (ψ(bb') - ψ(b)ψ(b'))` on elementary tensors. -/
private theorem approximant_mul_sub (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ) (a a' : A) (b b' : B) :
    approximant φ ψ (of _ (a ⊗ₜ b) * of _ (a' ⊗ₜ b')) -
        approximant φ ψ (of _ (a ⊗ₜ b)) * approximant φ ψ (of _ (a' ⊗ₜ b')) =
      kron (φ (a * a') - φ a * φ a') (ψ (b * b')) +
        kron (φ a * φ a') (ψ (b * b') - ψ b * ψ b') := by
  rw [← map_mul (of _), Algebra.TensorProduct.tmul_mul_tmul]
  simp only [approximant_of_tmul, kron, ← map_mul, ← map_sub, ← map_add,
    Algebra.TensorProduct.tmul_mul_tmul]
  congr 2
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- `tr ∘ (φ ⊗ ψ) = (tr ∘ φ) ⊗ (tr ∘ ψ)`. -/
private theorem normalizedTrace_approximant (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : B →CP CStarMatrix (Fin l) (Fin l) ℂ) (u : MinTensorProduct A B) :
    normalizedTrace (approximant φ ψ u) = productFunctional
      (normalizedTrace.comp (.ofClass φ)) (normalizedTrace.comp (.ofClass ψ)) u := by
  have h : ((normalizedTrace.comp (.ofClass (approximant φ ψ)) :
      MinTensorProduct A B →P[ℂ] ℂ) : MinTensorProduct A B →L[ℂ] ℂ) =
      productFunctional (normalizedTrace.comp (.ofClass φ)) (normalizedTrace.comp (.ofClass ψ)) :=
    continuousLinearMap_ext fun a b ↦ by simp [approximant_of_tmul, normalizedTrace_kron]
  simpa using DFunLike.congr_fun h u

end Approximant

section Limits

/-! ### Convergence along the product net -/

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]
  {ι κ : Type*} {l₁ : Filter ι} {l₂ : Filter κ} {k : ι → ℕ} {m : κ → ℕ}
  {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ}
  {ψ : ∀ j, B →CP CStarMatrix (Fin (m j)) (Fin (m j)) ℂ}

/-- For a family `N` of nonnegative subadditive functions on matrix algebras with
`N (x ⊗ y) ≤ N x * ‖y‖` and `N (x ⊗ y) ≤ ‖x‖ * N y`, such as the normalized 2-norm or the operator
norm, the `N`-defects of `φᵢ ⊗ ψⱼ` tend to `0` on elementary tensors if those of `φᵢ` and `ψⱼ` tend
to `0`. -/
private theorem tendsto_defect_approximant {N : ∀ {n : ℕ}, CStarMatrix (Fin n) (Fin n) ℂ → ℝ}
    (h0 : ∀ {n} (x : CStarMatrix (Fin n) (Fin n) ℂ), 0 ≤ N x)
    (hadd : ∀ {n} (x y : CStarMatrix (Fin n) (Fin n) ℂ), N (x + y) ≤ N x + N y)
    (hl : ∀ {n p} (x : CStarMatrix (Fin n) (Fin n) ℂ) (y : CStarMatrix (Fin p) (Fin p) ℂ),
      N (kron x y) ≤ N x * ‖y‖)
    (hr : ∀ {n p} (x : CStarMatrix (Fin n) (Fin n) ℂ) (y : CStarMatrix (Fin p) (Fin p) ℂ),
      N (kron x y) ≤ ‖x‖ * N y)
    (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖) (hψ : ∀ j b, ‖ψ j b‖ ≤ ‖b‖)
    (hφm : ∀ a a', Tendsto (fun i ↦ N (φ i (a * a') - φ i a * φ i a')) l₁ (𝓝 0))
    (hψm : ∀ b b', Tendsto (fun j ↦ N (ψ j (b * b') - ψ j b * ψ j b')) l₂ (𝓝 0))
    (a a' : A) (b b' : B) :
    Tendsto (fun p : ι × κ ↦ N (approximant (φ p.1) (ψ p.2) (of _ (a ⊗ₜ b) * of _ (a' ⊗ₜ b')) -
        approximant (φ p.1) (ψ p.2) (of _ (a ⊗ₜ b)) *
          approximant (φ p.1) (ψ p.2) (of _ (a' ⊗ₜ b')))) (l₁ ×ˢ l₂) (𝓝 0) := by
  have h1 := ((hφm a a').comp (tendsto_fst (g := l₂))).mul_const ‖b * b'‖
  have h2 := ((hψm b b').comp (tendsto_snd (f := l₁))).const_mul (‖a‖ * ‖a'‖)
  refine squeeze_zero (fun _ ↦ h0 _) (fun p ↦ ?_) (by simpa using h1.add h2)
  rw [approximant_mul_sub]
  refine (hadd _ _).trans (add_le_add ((hl _ _).trans ?_) ((hr _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (hψ _ _) (h0 _)
  · refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (h0 _)
    exact mul_le_mul (hφ _ _) (hφ _ _) (norm_nonneg _) (norm_nonneg _)

private theorem tendsto_normalizedTwoNorm_approximant (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hψ : ∀ j b, ‖ψ j b‖ ≤ ‖b‖)
    (hφm : ∀ a a', Tendsto (fun i ↦ normalizedTwoNorm (φ i (a * a') - φ i a * φ i a')) l₁ (𝓝 0))
    (hψm : ∀ b b', Tendsto (fun j ↦ normalizedTwoNorm (ψ j (b * b') - ψ j b * ψ j b')) l₂ (𝓝 0))
    (u v : MinTensorProduct A B) :
    Tendsto (fun p : ι × κ ↦ normalizedTwoNorm (approximant (φ p.1) (ψ p.2) (u * v) -
      approximant (φ p.1) (ψ p.2) u * approximant (φ p.1) (ψ p.2) v)) (l₁ ×ˢ l₂) (𝓝 0) := by
  have key := tendsto_defect_approximant (N := fun {_} ↦ normalizedTwoNorm)
    (fun _ ↦ normalizedTwoNorm_nonneg _) normalizedTwoNorm_add_le
    (fun x y ↦ (normalizedTwoNorm_kron x y).trans_le
      (mul_le_mul_of_nonneg_left (normalizedTwoNorm_le_norm y) (normalizedTwoNorm_nonneg x)))
    (fun x y ↦ (normalizedTwoNorm_kron x y).trans_le
      (mul_le_mul_of_nonneg_right (normalizedTwoNorm_le_norm x) (normalizedTwoNorm_nonneg y)))
    hφ hψ hφm hψm
  refine tendsto_normalizedTwoNorm_map_mul_sub_of_adjoin
    (φ := fun p : ι × κ ↦ approximant (φ p.1) (ψ p.2))
    (fun p ↦ norm_approximant_apply_le (hφ p.1) (hψ p.2))
    (topologicalClosure_adjoin_tmul A B) ?_ ?_ u v
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa only [← map_star, TensorProduct.star_tmul] using key (star a) a (star b) b
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa only [← map_star, TensorProduct.star_tmul] using key a (star a) b (star b)

private theorem tendsto_norm_approximant (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖) (hψ : ∀ j b, ‖ψ j b‖ ≤ ‖b‖)
    (hφm : ∀ a a', Tendsto (fun i ↦ ‖φ i (a * a') - φ i a * φ i a'‖) l₁ (𝓝 0))
    (hψm : ∀ b b', Tendsto (fun j ↦ ‖ψ j (b * b') - ψ j b * ψ j b'‖) l₂ (𝓝 0))
    (u v : MinTensorProduct A B) :
    Tendsto (fun p : ι × κ ↦ ‖approximant (φ p.1) (ψ p.2) (u * v) -
      approximant (φ p.1) (ψ p.2) u * approximant (φ p.1) (ψ p.2) v‖) (l₁ ×ˢ l₂) (𝓝 0) := by
  have key := tendsto_defect_approximant (N := fun {_} x ↦ ‖x‖) (fun _ ↦ norm_nonneg _)
    norm_add_le (fun x y ↦ (norm_kron x y).le) (fun x y ↦ (norm_kron x y).le) hφ hψ hφm hψm
  refine tendsto_norm_map_mul_sub_of_adjoin (φ := fun p : ι × κ ↦ approximant (φ p.1) (ψ p.2))
    (fun p ↦ norm_approximant_apply_le (hφ p.1) (hψ p.2))
    (topologicalClosure_adjoin_tmul A B) ?_ ?_ u v
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa only [← map_star, TensorProduct.star_tmul] using key (star a) a (star b) b
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa only [← map_star, TensorProduct.star_tmul] using key a (star a) b (star b)

variable {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ}

/-- The normalized traces of `φᵢ ⊗ ψⱼ` converge pointwise to `τ ⊗ γ`. -/
private theorem tendsto_normalizedTrace_approximant (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hψ : ∀ j b, ‖ψ j b‖ ≤ ‖b‖)
    (hφt : ∀ a, Tendsto (fun i ↦ normalizedTrace (φ i a)) l₁ (𝓝 (τ a)))
    (hψt : ∀ b, Tendsto (fun j ↦ normalizedTrace (ψ j b)) l₂ (𝓝 (γ b)))
    (u : MinTensorProduct A B) :
    Tendsto (fun p : ι × κ ↦ normalizedTrace (approximant (φ p.1) (ψ p.2) u)) (l₁ ×ˢ l₂)
      (𝓝 (productFunctional τ γ u)) := by
  let f (p : ι × κ) : MinTensorProduct A B →L[ℂ] ℂ :=
    (normalizedTrace.comp (.ofClass (approximant (φ p.1) (ψ p.2))) : MinTensorProduct A B →P[ℂ] ℂ)
  have hf (p u) : f p u = normalizedTrace (approximant (φ p.1) (ψ p.2) u) := by simp [f]
  simp only [← hf]
  refine ContinuousLinearMap.tendsto_apply_of_dense (g := (productFunctional τ γ :
    MinTensorProduct A B →L[ℂ] ℂ)) (C := 1) denseRange_of (.of_forall fun p ↦ ?_) ?_ u
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [hf, one_mul]
    exact (norm_normalizedTrace_le_norm _).trans (norm_approximant_apply_le (hφ _) (hψ _) u)
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simpa [hf, approximant_of_tmul, normalizedTrace_kron] using
        ((hφt a).comp tendsto_fst).mul ((hψt b).comp tendsto_snd)
    | add x y hx hy => simpa only [map_add] using hx.add hy

end Limits

section Main

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]
  {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ}

/-- **Tensor products of amenable traces are amenable.** -/
theorem IsAmenableTrace.productFunctional (hτ : τ.IsAmenableTrace) (hγ : γ.IsAmenableTrace) :
    (productFunctional τ γ).IsAmenableTrace := by
  obtain ⟨ι, l₁, _, k, φ, hφ, hφm, hφt⟩ := isAmenableTrace_iff_exists_tendsto.1 hτ
  obtain ⟨κ, l₂, _, m, ψ, hψ, hψm, hψt⟩ := isAmenableTrace_iff_exists_tendsto.1 hγ
  exact isAmenableTrace_of_tendsto (l := l₁ ×ˢ l₂)
    (φ := fun p : ι × κ ↦ approximant (φ p.1) (ψ p.2))
    (fun p ↦ norm_approximant_apply_le (hφ p.1) (hψ p.2))
    (tendsto_normalizedTwoNorm_approximant hφ hψ hφm hψm)
    (tendsto_normalizedTrace_approximant hφ hψ hφt hψt)

/-- **Tensor products of quasidiagonal traces are quasidiagonal.** -/
theorem IsQuasidiagonalTrace.productFunctional (hτ : τ.IsQuasidiagonalTrace)
    (hγ : γ.IsQuasidiagonalTrace) : (productFunctional τ γ).IsQuasidiagonalTrace := by
  obtain ⟨ι, l₁, _, k, φ, hφ, hφm, hφt⟩ := isQuasidiagonalTrace_iff_exists_tendsto.1 hτ
  obtain ⟨κ, l₂, _, m, ψ, hψ, hψm, hψt⟩ := isQuasidiagonalTrace_iff_exists_tendsto.1 hγ
  exact isQuasidiagonalTrace_of_tendsto (l := l₁ ×ˢ l₂)
    (φ := fun p : ι × κ ↦ approximant (φ p.1) (ψ p.2))
    (fun p ↦ norm_approximant_apply_le (hφ p.1) (hψ p.2))
    (tendsto_norm_approximant hφ hψ hφm hψm)
    (tendsto_normalizedTrace_approximant hφ hψ hφt hψt)

/-- **Tensor products of uniform amenable traces are uniform amenable.** -/
theorem IsUniformAmenableTrace.productFunctional (hτ : τ.IsUniformAmenableTrace)
    (hγ : γ.IsUniformAmenableTrace) : (productFunctional τ γ).IsUniformAmenableTrace := by
  obtain ⟨ι, l₁, _, k, φ, hφ, hφm, hφt⟩ := isUniformAmenableTrace_iff_exists_tendsto.1 hτ
  obtain ⟨κ, l₂, _, m, ψ, hψ, hψm, hψt⟩ := isUniformAmenableTrace_iff_exists_tendsto.1 hγ
  refine isUniformAmenableTrace_of_tendsto (l := l₁ ×ˢ l₂)
    (φ := fun p : ι × κ ↦ approximant (φ p.1) (ψ p.2))
    (fun p ↦ norm_approximant_apply_le (hφ p.1) (hψ p.2))
    (tendsto_normalizedTwoNorm_approximant hφ hψ hφm hψm) fun ε hε ↦ ?_
  -- choose `δ` with `δ (1 + ‖τ‖) ≤ ε`
  set δ := ε / (1 + ‖(τ : A →L[ℂ] ℂ)‖)
  have hδ : 0 < δ := by positivity
  filter_upwards [(hφt δ hδ).prod_mk (hψt δ hδ)] with p hp u
  have hω' : ‖((normalizedTrace.comp (.ofClass (ψ p.2)) : B →P[ℂ] ℂ) : B →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by
      simpa using (norm_normalizedTrace_le_norm _).trans (hψ p.2 b)
  -- `ω ⊗ ω' - τ ⊗ γ = (ω - τ) ⊗ ω' + τ ⊗ (ω' - γ)`, each term evaluated through a slice of `u`
  obtain ⟨a, ha, hau⟩ :=
    exists_productFunctional_eq_apply_left (normalizedTrace.comp (.ofClass (ψ p.2))) u
  obtain ⟨b, hb, hbu⟩ := exists_productFunctional_eq_apply_right τ u
  have h1 := hp.1 a
  have h2 := hp.2 b
  rw [normalizedTrace_approximant, hau, hbu γ, ← sub_add_sub_cancel _ (τ a) _]
  nth_rw 2 [← hau τ]
  rw [hbu]
  calc _ ≤ δ * ‖a‖ + δ * ‖b‖ := (norm_add_le _ _).trans (add_le_add (by simpa using h1)
        (by simpa using h2))
    _ ≤ δ * (1 * ‖u‖) + δ * (‖(τ : A →L[ℂ] ℂ)‖ * ‖u‖) := by
        gcongr
        exact ha.trans (by gcongr)
    _ = ε * ‖u‖ := by simp only [δ]; field_simp

end Main

section Unital

/-! ### The converse for unital algebras -/

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)] {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ}

/-- For states `τ` and `γ` of unital C⋆-algebras, `τ ⊗ γ` is an amenable trace exactly when `τ` and
`γ` are. -/
theorem isAmenableTrace_productFunctional_iff (hτ : τ 1 = 1) (hγ : γ 1 = 1) :
    (productFunctional τ γ).IsAmenableTrace ↔ τ.IsAmenableTrace ∧ γ.IsAmenableTrace :=
  ⟨fun h ↦ ⟨productFunctional_comp_includeLeft τ hγ ▸ h.comp (includeLeft _),
    productFunctional_comp_includeRight hτ γ ▸ h.comp (includeRight _)⟩,
    fun h ↦ h.1.productFunctional h.2⟩

/-- For states `τ` and `γ` of unital C⋆-algebras, `τ ⊗ γ` is a quasidiagonal trace exactly when
`τ` and `γ` are. -/
theorem isQuasidiagonalTrace_productFunctional_iff (hτ : τ 1 = 1) (hγ : γ 1 = 1) :
    (productFunctional τ γ).IsQuasidiagonalTrace ↔
      τ.IsQuasidiagonalTrace ∧ γ.IsQuasidiagonalTrace :=
  ⟨fun h ↦ ⟨productFunctional_comp_includeLeft τ hγ ▸ h.comp (includeLeft _),
    productFunctional_comp_includeRight hτ γ ▸ h.comp (includeRight _)⟩,
    fun h ↦ h.1.productFunctional h.2⟩

/-- For states `τ` and `γ` of unital C⋆-algebras, `τ ⊗ γ` is a uniform amenable trace exactly when
`τ` and `γ` are. -/
theorem isUniformAmenableTrace_productFunctional_iff (hτ : τ 1 = 1) (hγ : γ 1 = 1) :
    (productFunctional τ γ).IsUniformAmenableTrace ↔
      τ.IsUniformAmenableTrace ∧ γ.IsUniformAmenableTrace :=
  ⟨fun h ↦ ⟨productFunctional_comp_includeLeft τ hγ ▸ h.comp (includeLeft _),
    productFunctional_comp_includeRight hτ γ ▸ h.comp (includeRight _)⟩,
    fun h ↦ h.1.productFunctional h.2⟩

end Unital

end PositiveContinuousLinearMap
