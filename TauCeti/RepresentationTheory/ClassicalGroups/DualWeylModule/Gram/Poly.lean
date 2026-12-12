/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Gram polynomial map from the Weyl module to the dual Weyl module

Let `R` be a commutative ring, `μ` a Young diagram, and `n ≥ μ.colLen 0`. The Gram matrix
`G = TauCeti.DualWeylModule.gramMatrix R N μ` defines an `R`-linear map
`TauCeti.DualWeylModule.gramPoly R N μ hμ` sending each vector `ξ` of the Weyl module
`BoundedSSYT N μ → R` to the semi-invariant polynomial
`P(ξ) = ∑ T, (G *ᵥ ξ) T • b_T ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)`.

This map realizes the Weyl lattice inside the dual Weyl lattice:

* `TauCeti.DualWeylModule.gramPoly_eq_sum_tensorEmbedding_mulVec`: expansion of `P(ξ)` over all
  column-strict fillings via `tensorEmbedding`.
* `TauCeti.DualWeylModule.gramPoly_mem_dualWeylModule`: `P(ξ)` lies in
  `dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)`.
* `TauCeti.DualWeylModule.map_gramPoly`: `gramPoly` commutes with base change along any ring
  homomorphism.
* `TauCeti.DualWeylModule.eval_gramPoly_evalVector`: `P(ev_y)` evaluates at `x` to the Weyl
  kernel `weylKernel μ hμ x y`.
* `TauCeti.DualWeylModule.gramPoly_schurMatrix_mulVec` and
  `TauCeti.DualWeylModule.gramPoly_submatrix_schurMatrix_mulVec`: `P` intertwines the Schur
  action `S(z)` with left multiplication by `zᵀ` on the polynomial variables (including with
  full columns split off).
* `TauCeti.DualWeylModule.gramPoly_injective` and `TauCeti.DualWeylModule.range_gramPoly`:
  `P` is injective over every torsion-free commutative ring (`[IsAddTorsionFree R]`) and maps onto
  `dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` over every field of characteristic zero.
* `TauCeti.DualWeylModule.gramPoly_single_highestWeight`: `P` sends the highest-weight basis vector
  to the highest-weight bideterminant.

## Provenance

Adapted and generalized from `New.toPoly`, `New.toPoly_weylEval`, `New.toPoly_schur`,
`New.toPoly_injective`, and `New.range_toPoly` in `src/Lib/GLn/SchurModule/Basic.lean` and
`src/Lib/GLn/SchurModule/WeylKernel.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where
surjectivity was stated over `ℂ`; here equivariance holds over any commutative ring and
surjectivity over any field of characteristic zero.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

variable (R N μ) in
/-- The `R`-linear map from `BoundedSSYT N μ → R` to `MvPolynomial (Fin N × Fin n) R`
sending `ξ` to `∑ T, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T)`. -/
noncomputable def gramPoly (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → R) →ₗ[R] MvPolynomial (Fin N × Fin n) R :=
  (Fintype.linearCombination R fun T : BoundedSSYT N μ ↦
    bideterminant R μ hμ (ssytFilling T)).comp (gramMatrix R N μ).mulVecLin

/-- Expansion of `gramPoly` in the standard bideterminant basis. -/
theorem gramPoly_apply (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ =
      ∑ T : BoundedSSYT N μ, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T) := by
  simp only [gramPoly, LinearMap.comp_apply, mulVecLin_apply, Fintype.linearCombination_apply]

/-- Expansion of `gramPoly` over all column-strict fillings via `tensorEmbedding`. -/
theorem gramPoly_eq_sum_tensorEmbedding_mulVec (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ =
      ∑ S : ColumnStrictFilling N μ, (tensorEmbedding R N μ *ᵥ ξ) S •
        bideterminant R μ hμ S.filling := by
  rw [gramPoly_apply]
  simp_rw [bideterminant_filling_eq_sum hμ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_smul, gramMatrix_def, ← mulVec_mulVec]
  congr 1
  simp [mulVec, dotProduct, mul_comm]

/-- Every polynomial in the image of `gramPoly` belongs to the dual Weyl module. -/
theorem gramPoly_mem_dualWeylModule (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s) := by
  rw [← span_bideterminant_ssytFilling_eq R N hμ, gramPoly_apply]
  exact Submodule.sum_mem _ fun T _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- `gramPoly` commutes with base change along any ring homomorphism `φ : R →+* S`. -/
theorem map_gramPoly {S : Type*} [CommRing S] (φ : R →+* S) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → R) :
    MvPolynomial.map φ (gramPoly R N μ hμ ξ) = gramPoly S N μ hμ (φ ∘ ξ) := by
  simp only [gramPoly_apply, map_sum, smul_eq_C_mul, map_mul, map_C, map_bideterminant]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← gramMatrix_map φ, ← RingHom.map_mulVec]

/-- Evaluating `gramPoly` at an evaluation vector `evalVector μ hμ y` produces the Weyl kernel
`weylKernel μ hμ x y` at every matrix `x`. -/
theorem eval_gramPoly_evalVector (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ x p.fst p.snd) (gramPoly R N μ hμ (evalVector μ hμ y)) = weylKernel μ hμ x y := by
  simp only [gramPoly_apply, map_sum, smul_eval, ← evalVector_apply μ hμ x]
  rw [weylKernel_eq_dotProduct_gramMatrix_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _

/-- **Equivariance of `gramPoly`.** For every rectangular matrix `z : Matrix (Fin N') (Fin N) R`,
`gramPoly` intertwines the Schur action `schurMatrix μ z` with left multiplication by `zᵀ` on the
polynomial variables. -/
theorem gramPoly_schurMatrix_mulVec (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' μ hμ (schurMatrix μ z *ᵥ ξ) = mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ξ) := by
  rw [gramPoly_apply, gramPoly_apply, mulVec_mulVec, gramMatrix_mul_schurMatrix, ← mulVec_mulVec,
    map_sum]
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun U _ ↦ mul_comm _ _

/-- **Equivariance of `gramPoly` with full columns split off.** Let `ν` be `μ` with `d` columns of
full height `N` prepended, `N ≤ n`, and `z : Matrix (Fin N') (Fin N) R`. For
`S(z) = (schurMatrix ν z).submatrix id e.symm`, `gramPoly` sends `S(z) *ᵥ ξ` to the substitution
along `zᵀ` of `Δ ^ d * gramPoly μ ξ`, where `Δ` is the leading `N × N` minor. -/
theorem gramPoly_submatrix_schurMatrix_mulVec {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (hN : N ≤ n) (z : Matrix (Fin N') (Fin N) R) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' ν (hν.trans hN)
        ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) =
      mvPolynomialMulLeft zᵀ (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        gramPoly R N μ (hμ.trans hN) ξ) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : (schurMatrix ν z).submatrix id e.symm *ᵥ ξ = schurMatrix ν z *ᵥ (ξ ∘ e) := by
    simpa using submatrix_mulVec_equiv (schurMatrix ν z) ξ id e.symm
  have hG : gramMatrix R N ν *ᵥ (ξ ∘ e) = (gramMatrix R N μ *ᵥ ξ) ∘ e := by
    rw [gramMatrix_eq_submatrix hμ hν h, submatrix_mulVec_equiv]
    simp [e, Function.comp_def]
  rw [hsub, gramPoly_schurMatrix_mulVec]
  congr 1
  rw [gramPoly_apply, gramPoly_apply, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hG, Function.comp_apply, bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, mul_smul_comm]

/-- Over any torsion-free commutative ring, `gramPoly` is injective. -/
theorem gramPoly_injective [IsAddTorsionFree R] (hμ : μ.colLen 0 ≤ n) :
    Function.Injective (gramPoly R N μ hμ) := by
  classical
  have hR : (gramMatrix R N μ).det ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    rw [det_gramMatrix_eq_intCast, ← zsmul_eq_mul] at hx
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (det_gramMatrix_ne_zero N μ)).mp hx
  have hli := linearIndependent_bideterminant_ssytFilling R N μ hμ
  exact hli.fintypeLinearCombination_injective.comp
    (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hR)

/-- Over any field of characteristic zero, the range of `gramPoly` is the entire dual Weyl
module `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`. -/
theorem range_gramPoly {K : Type*} [Field K] [CharZero K] (hμ : μ.colLen 0 ≤ n) :
    LinearMap.range (gramPoly K N μ hμ) = dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact gramPoly_mem_dualWeylModule hμ ξ
  · rw [← span_bideterminant_ssytFilling_eq K N hμ, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    have hsurj : Function.Surjective (gramMatrix K N μ).mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero N μ)))
    obtain ⟨ξ, hξ⟩ := hsurj (Pi.single T 1)
    refine ⟨ξ, ?_⟩
    rw [gramPoly_apply, ← mulVecLin_apply, hξ]
    simp

/-- The Gram polynomial of the highest-weight basis vector is the highest-weight
bideterminant. -/
@[simp]
theorem gramPoly_single_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) :
    gramPoly R N μ hμ (Pi.single (BoundedSSYT.highestWeight μ hN) 1) =
      bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) := by
  have hcol : gramMatrix R N μ *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) 1 =
      Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
    rw [mulVec_single_one, col_gramMatrix_highestWeight]
  rw [gramPoly_apply, hcol]
  simp [Pi.single_apply]

/-- Evaluating `gramPoly ℤ N μ hμ v` along `Int.castRingHom T` and `x` agrees with evaluating
`gramPoly T N μ hμ (Int.castRingHom T ∘ v)` at `x`. -/
theorem eval₂Hom_intCast_gramPoly {T : Type*} [CommRing T] (hμ : μ.colLen 0 ≤ n)
    (x : Fin N × Fin n → T) (v : BoundedSSYT N μ → ℤ) :
    eval₂Hom (Int.castRingHom T) x (gramPoly ℤ N μ hμ v) =
      eval x (gramPoly T N μ hμ (Int.castRingHom T ∘ v)) := by
  rw [← map_gramPoly (Int.castRingHom T), coe_eval₂Hom, eval₂_eq_eval_map]

/-- Extracting a monomial coefficient `m` from `eval (C ∘ x) (gramPoly (MvPolynomial σ R) N μ hμ θ)`
equals evaluating `gramPoly R N μ hμ (fun i ↦ (θ i).coeff m)` at `x`. -/
theorem coeff_eval_gramPoly_C {σ : Type*} (hμ : μ.colLen 0 ≤ n)
    (θ : BoundedSSYT N μ → MvPolynomial σ R) (x : Fin N × Fin n → R) (m : σ →₀ ℕ) :
    (eval (C ∘ x) (gramPoly (MvPolynomial σ R) N μ hμ θ)).coeff m =
      eval x (gramPoly R N μ hμ fun i ↦ (θ i).coeff m) := by
  let e : BoundedSSYT N μ → R := fun U ↦ eval x (bideterminant R μ hμ (ssytFilling U))
  have hevB (U : BoundedSSYT N μ) :
      eval (C ∘ x) (bideterminant (MvPolynomial σ R) μ hμ (ssytFilling U)) = C (e U) := by
    rw [← map_bideterminant R (C : R →+* MvPolynomial σ R) μ hμ, ← MvPolynomial.map_eval]
  have hL : eval (C ∘ x) (gramPoly (MvPolynomial σ R) N μ hμ θ) =
      ((C : R →+* MvPolynomial σ R) ∘ (e ᵥ* gramMatrix R N μ)) ⬝ᵥ θ := by
    rw [gramPoly_apply, map_sum]
    calc ∑ T, eval (C ∘ x) ((gramMatrix (MvPolynomial σ R) N μ *ᵥ θ) T •
            bideterminant (MvPolynomial σ R) μ hμ (ssytFilling T))
        = (fun T ↦ C (e T)) ⬝ᵥ (gramMatrix (MvPolynomial σ R) N μ *ᵥ θ) := by
          simp only [smul_eval, hevB, dotProduct, mul_comm]
      _ = ((fun T ↦ C (e T)) ᵥ* (gramMatrix R N μ).map C) ⬝ᵥ θ := by
          rw [← gramMatrix_map (C : R →+* MvPolynomial σ R), Matrix.dotProduct_mulVec]
      _ = ((C : R →+* MvPolynomial σ R) ∘ (e ᵥ* gramMatrix R N μ)) ⬝ᵥ θ := by
          congr 1; funext i; exact (RingHom.map_vecMul C (gramMatrix R N μ) e i).symm
  rw [hL, dotProduct, coeff_sum]
  simp only [Function.comp_apply, coeff_C_mul]
  rw [← dotProduct]
  rw [← Matrix.dotProduct_mulVec, gramPoly_apply, map_sum]
  simp only [smul_eval, dotProduct, e, mul_comm]

end DualWeylModule

end TauCeti
