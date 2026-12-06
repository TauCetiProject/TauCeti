/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Multi-place Gram matrices and Weyl kernels for dual Weyl modules

Let `Φ` be a finite index type (of places), `N, N' : Φ → ℕ`, and `μ : Φ → YoungDiagram`. Taking
the Kronecker product `Matrix.kroneckerPi` of the one-place Gram matrices
`TauCeti.DualWeylModule.gramMatrix` yields the multi-place Gram matrix `prodGramMatrix`, together
with the multi-place Weyl kernel `prodWeylKernel`.

This lifts the integral Gram matrix theory of `DualWeylModule.Gram.Basic` to arbitrary finite
families of places: base change, the factorization `G = ιᵀ * ι` via `prodTensorEmbedding`,
symmetry, positive definiteness over ordered star rings, transpose adjointness
`G * S(g) = S(gᵀ)ᵀ * G`, and the kernel expansion `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`.

## Main definitions

* `TauCeti.DualWeylModule.prodGramMatrix`: Kronecker product of the one-place Gram matrices
  `gramMatrix R (N τ) (μ τ)`.
* `TauCeti.DualWeylModule.prodWeylKernel`: product over `τ` of the one-place Weyl kernels
  `weylKernel (μ τ) (hμ τ) (x τ) (y τ)`.

## Main results

* `TauCeti.DualWeylModule.prodGramMatrix_def`,
  `TauCeti.DualWeylModule.prodGramMatrix_apply`,
  `TauCeti.DualWeylModule.prodGramMatrix_map`,
  `TauCeti.DualWeylModule.prodGramMatrix_eq_transpose_mul_self`,
  `TauCeti.DualWeylModule.isSymm_prodGramMatrix`,
  `TauCeti.DualWeylModule.transpose_prodGramMatrix`, and
  `TauCeti.DualWeylModule.posDef_prodGramMatrix`: entry formula, base change, factorization
  `G = ιᵀ * ι`, symmetry, and positive definiteness over any commutative star ring with
  translation-invariant partial order satisfying `0 < star x * x` for `x ≠ 0`.
* `TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`: transpose adjointness
  `G * S(g) = S(gᵀ)ᵀ * G` for rectangular families `g`.
* `TauCeti.DualWeylModule.prodWeylKernel_def`,
  `TauCeti.DualWeylModule.prodWeylKernel_map`,
  `TauCeti.DualWeylModule.prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec`,
  `TauCeti.DualWeylModule.span_prod_eq_top_of_span_eq_top`,
  `TauCeti.DualWeylModule.span_prod_evalVector_eq_top`, and
  `TauCeti.DualWeylModule.prodGramMatrix_eq_iff`: defining formula, base change, kernel expansion
  `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`, spanning by pure products and product evaluation vectors, and
  uniqueness of `prodGramMatrix` over infinite integral domains.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003).
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer (2009),
  ch. 5.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/Basic.lean`
(`New.sum_weylGram_smul_eq_weylKernel_of_exists`) and `src/Lib/GLn/SchurModule/WeylKernel.lean`
(`New.fillingMatrix_transpose_mul_self`, `New.weylGram_isSymm`, `New.weylGramOver_posDef`,
`New.weylGramOver_mul_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' : Φ → ℕ}

variable (R N) in
/-- The multi-place Gram matrix `G`, defined as the Kronecker product of the one-place Gram
matrices `gramMatrix R (N τ) (μ τ)`. -/
noncomputable def prodGramMatrix (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ)

/-- Defining formula for `prodGramMatrix`. -/
theorem prodGramMatrix_def (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ) :=
  (rfl)

/-- Entry formula for `prodGramMatrix`. -/
@[simp]
theorem prodGramMatrix_apply (μ : Φ → YoungDiagram)
    (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U = ∏ τ : Φ, gramMatrix R (N τ) (μ τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of `prodGramMatrix` along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem prodGramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ).map φ = prodGramMatrix S N μ := by
  rw [prodGramMatrix, map_kroneckerPi]
  simp only [prodGramMatrix, gramMatrix_map]

/-- **Factorization of the multi-place Gram matrix**: `G = ιᵀ * ι`. -/
theorem prodGramMatrix_eq_transpose_mul_self [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (prodTensorEmbedding R N μ)ᵀ * prodTensorEmbedding R N μ := by
  ext T U
  simp only [prodGramMatrix_apply, gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    prodTensorEmbedding_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The multi-place Gram matrix is symmetric. -/
theorem isSymm_prodGramMatrix (μ : Φ → YoungDiagram) : (prodGramMatrix R N μ).IsSymm := by
  simp only [Matrix.IsSymm, prodGramMatrix, transpose_kroneckerPi, transpose_gramMatrix]

/-- Transpose of `prodGramMatrix` is itself. -/
@[simp]
theorem transpose_prodGramMatrix (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ)ᵀ = prodGramMatrix R N μ :=
  isSymm_prodGramMatrix μ

/-- **The multi-place Gram matrix is positive definite** over every commutative star ring with a
translation-invariant partial order in which `0 < star x * x` for every nonzero `x`. -/
theorem posDef_prodGramMatrix [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] (μ : Φ → YoungDiagram) (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (prodGramMatrix R N μ).PosDef := by
  classical
  rw [prodGramMatrix_eq_transpose_mul_self, ← conjTranspose_prodTensorEmbedding]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _
    (prodTensorEmbedding_mulVec_injective μ)

/-- **Transpose adjointness for the multi-place Gram matrix**:
`G * S(g) = S(gᵀ)ᵀ * G` for every family of rectangular matrices `g`. -/
theorem prodGramMatrix_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodGramMatrix R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) (g τ)ᵀ)ᵀ * prodGramMatrix R N μ := by
  simp only [prodGramMatrix, transpose_kroneckerPi, ← kroneckerPi_mul, gramMatrix_mul_schurMatrix]

/-- The multi-place Weyl kernel `K(x, y)`, defined as the product over `τ` of the one-place Weyl
kernels `weylKernel (μ τ) (hμ τ) (x τ) (y τ)`. -/
noncomputable def prodWeylKernel {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) : R :=
  ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ)

/-- Defining formula for `prodWeylKernel`. -/
theorem prodWeylKernel_def {n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y = ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ) := by
  rw [prodWeylKernel]

/-- Base change of `prodWeylKernel` along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem prodWeylKernel_map {S : Type*} [CommRing S] (φ : R →+* S) {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    φ (prodWeylKernel μ hμ x y) =
      prodWeylKernel μ hμ (fun τ ↦ (x τ).map φ) (fun τ ↦ (y τ).map φ) := by
  simp only [prodWeylKernel, map_prod, weylKernel_map]

/-- **The multi-place Gram matrix expands the multi-place Weyl kernel**:
`K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)` whenever each `μ τ` has at most `n τ` rows. -/
theorem prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y =
      (fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ)) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) := by
  rw [prodGramMatrix, prod_dotProduct_kroneckerPi_mulVec_prod, prodWeylKernel]
  exact Finset.prod_congr rfl fun τ _ ↦
    weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ τ) (x τ) (y τ)

/-- If for each `τ` a set `S τ` spans `α τ → K`, then the pure products `fun T ↦ ∏ τ, v τ (T τ)`
with `v τ ∈ S τ` span `(∀ τ, α τ) → K`. -/
theorem span_prod_eq_top_of_span_eq_top {K : Type*} [CommRing K] {α : Φ → Type*}
    [∀ τ, Finite (α τ)] {S : ∀ τ : Φ, Set (α τ → K)} (hspan : ∀ τ, Submodule.span K (S τ) = ⊤) :
    Submodule.span K {f : (∀ τ : Φ, α τ) → K |
        ∃ v : ∀ τ : Φ, α τ → K, (∀ τ, v τ ∈ S τ) ∧ f = fun T ↦ ∏ τ : Φ, v τ (T τ)} = ⊤ := by
  classical
  have : ∀ τ, Fintype (α τ) := fun τ ↦ Fintype.ofFinite _
  set P := Submodule.span K {f : (∀ τ : Φ, α τ) → K |
    ∃ v : ∀ τ : Φ, α τ → K, (∀ τ, v τ ∈ S τ) ∧ f = fun T ↦ ∏ τ : Φ, v τ (T τ)}
  have hstep (s : Finset Φ) : ∀ v : ∀ τ : Φ, α τ → K,
      (∀ τ, τ ∉ s → v τ ∈ S τ) → (fun T ↦ ∏ τ : Φ, v τ (T τ)) ∈ P := by
    induction s using Finset.induction with
    | empty => exact fun v hv ↦ Submodule.subset_span ⟨v, fun τ ↦ hv τ (Finset.notMem_empty τ), rfl⟩
    | @insert a s ha ih =>
      intro v hv
      have hrest (w) (T : ∀ τ : Φ, α τ) :
          ∏ τ ∈ Finset.univ.erase a, Function.update v a w τ (T τ) =
            ∏ τ ∈ Finset.univ.erase a, v τ (T τ) :=
        Finset.prod_congr rfl fun τ hτ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ)]
      simpa only [Function.update_eq_self] using Submodule.span_induction (p := fun w _ ↦
        (fun T ↦ ∏ τ, Function.update v a w τ (T τ)) ∈ P)
        (fun w hw ↦ ih (Function.update v a w) fun τ hτ ↦ by
          by_cases hτa : τ = a
          · subst hτa; simpa using hw
          · simpa [Function.update_of_ne hτa] using hv τ (by simp [hτa, hτ]))
        (by
          convert P.zero_mem using 1
          ext T; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp))
        (fun w₁ w₂ _ _ h₁ h₂ ↦ by
          convert P.add_mem h₁ h₂ using 1
          ext T; simp only [Pi.add_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            Function.update_self, hrest, add_mul])
        (fun c w _ hw ↦ by
          convert P.smul_mem c hw using 1
          ext T; simp only [Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, hrest,
            mul_assoc])
        (hspan a ▸ Submodule.mem_top : v a ∈ Submodule.span K (S a))
  rw [eq_top_iff]
  intro u _
  rw [← Finset.univ_sum_single u]
  refine P.sum_mem fun T _ ↦ ?_
  convert P.smul_mem (u T) (hstep Finset.univ (fun τ ↦ Pi.single (T τ) 1) (by simp)) using 1
  ext U; simp [Pi.single_apply, Finset.prod_boole, ← funext_iff]

/-- Over the fraction field of an infinite integral domain `R`, the product evaluation vectors
`fun T ↦ ∏ τ, algebraMap R (FractionRing R) (evalVector (μ τ) (hμ τ) (x τ) (T τ))` span
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → FractionRing R`, whenever each `μ τ` has at most `n τ` rows. -/
theorem span_prod_evalVector_eq_top [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    Submodule.span (FractionRing R) (Set.range fun
        x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦
        fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ : Φ, algebraMap R (FractionRing R) (evalVector (μ τ) (hμ τ) (x τ) (T τ))) = ⊤ := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let S (τ : Φ) : Set (BoundedSSYT (N τ) (μ τ) → K) :=
    Set.range fun x : Matrix (Fin (N τ)) (Fin (n τ)) R ↦ φ ∘ evalVector (μ τ) (hμ τ) x
  have hspan (τ : Φ) : Submodule.span K (S τ) = ⊤ := by
    have hs := span_range_evalVector_eq_top (N := N τ) (μ τ) (hμ τ)
      (s := fun _ ↦ Set.range φ) (fun _ ↦ Set.infinite_range_of_injective hφ) (g := 1) one_ne_zero
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ : x.val ∈ Set.range (Pi.map fun _ : Fin (N τ) × Fin (n τ) ↦ φ) := by
      rw [Set.range_piMap]; exact x.prop.1
    refine Submodule.subset_span ⟨Matrix.of fun a b ↦ x' (a, b), ?_⟩
    have hx : (Matrix.of fun a b ↦ x.val (a, b)) = (Matrix.of fun a b ↦ x' (a, b)).map φ := by
      ext a b; simp [← hx']
    dsimp only
    rw [hx, evalVector_map]
  rw [eq_top_iff, ← span_prod_eq_top_of_span_eq_top hspan, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  choose x hx using hv
  exact Submodule.subset_span ⟨x, by ext T; simp only [← hx]; rfl⟩

/-- **Uniqueness of the multi-place Gram matrix.** Over an infinite integral domain, for instance
`ℤ`, `prodGramMatrix R N μ` is the unique matrix `A` satisfying
`prodWeylKernel μ hμ x y = ev_x ⬝ᵥ (A *ᵥ ev_y)` for all families of matrices `x, y`, whenever each
`μ τ` has at most `n τ` rows. -/
theorem prodGramMatrix_eq_iff [DecidableEq Φ] [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {A : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R} :
    prodGramMatrix R N μ = A ↔
      ∀ x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R,
        prodWeylKernel μ hμ x y =
          (fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ)) ⬝ᵥ
            (A *ᵥ fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) := by
  classical
  refine ⟨fun h x y ↦ h ▸ prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec μ hμ x y, fun h ↦ ?_⟩
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hspan := span_prod_evalVector_eq_top (R := R) (N := N) μ hμ
  suffices hA : (A - prodGramMatrix R N μ).map φ = 0 by
    rw [eq_comm, ← sub_eq_zero]
    exact (Matrix.map_injective hφ) (hA.trans (Matrix.map_zero φ (map_zero φ)).symm)
  refine (Matrix.toLinearMap₂' K).injective (LinearMap.ext_on_range hspan
    fun x ↦ LinearMap.ext_on_range hspan fun y ↦ ?_)
  have hD : (fun T ↦ ∏ τ, evalVector (μ τ) (hμ τ) (x τ) (T τ)) ⬝ᵥ
      ((A - prodGramMatrix R N μ) *ᵥ fun T ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← h, ← prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec,
      sub_self]
  have hmap : (A - prodGramMatrix R N μ).map φ *ᵥ
      (φ ∘ fun T ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) =
      φ ∘ ((A - prodGramMatrix R N μ) *ᵥ fun T ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) :=
    funext fun T ↦ (RingHom.map_mulVec φ _ _ T).symm
  have hprod (w : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
      (fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ : Φ, algebraMap R (FractionRing R) (evalVector (μ τ) (hμ τ) (w τ) (T τ))) =
        φ ∘ fun T ↦ ∏ τ, evalVector (μ τ) (hμ τ) (w τ) (T τ) := by
    ext T; simp only [Function.comp_apply, map_prod]; rfl
  simp only [hprod, toLinearMap₂'_apply', map_zero, LinearMap.zero_apply]
  rw [hmap, ← RingHom.map_dotProduct, hD, map_zero]

end DualWeylModule

end TauCeti
