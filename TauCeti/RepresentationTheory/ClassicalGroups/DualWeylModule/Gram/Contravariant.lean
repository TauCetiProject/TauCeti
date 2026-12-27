/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

/-!
# Uniqueness of the contravariant form of the Weyl module

Let `R` be an integral domain of characteristic zero, `Φ` a finite set of places and, at each
place `τ`, a Young diagram `μ τ` with at most `N τ` rows. Write `S(g)` for the Kronecker product of
the Schur matrices of a family `g` of square matrices and `v⁺` for the family of highest weight
tableaux. The multi-place Gram matrix `G = prodGramMatrix R N μ` satisfies
`S(g)ᵀ * G = G * S(gᵀ)` (`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`) and
`G v⁺ v⁺ = 1` (`TauCeti.DualWeylModule.gramMatrix_apply_highestWeight`). This file proves that
these two properties determine `G`: a matrix `A` over `R` with `S(g)ᵀ * A = A * S(gᵀ)` for every
family `g` of square integer matrices and `A v⁺ v⁺ = 1` is `G`. So `(ξ, η) ↦ ξ ⬝ᵥ (G *ᵥ η)` is the
only bilinear form for which `S(g)` and `S(gᵀ)` are adjoint for all integer `g` and whose value at
`(v⁺, v⁺)` is `1`.

The Hermitian analogue over `ℂ`,
`exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq` (in
`TauCeti.DualWeylModule`), assumes a Hermitian matrix invariant under `∏_τ U(N_τ)` and gives `G`
up to a real factor. The statement here assumes neither symmetry nor any Hermitian property,
holds over every integral domain of characteristic zero and uses only integer matrices.

The proof does not use Schur's lemma. Over the fraction field, the diagonal integer matrices show
that the row of `A - G` at `v⁺` is supported on the tableaux of the weight of `v⁺`, that is at `v⁺`,
where it vanishes; then contravariance kills the product evaluation vectors at integer matrices,
which span.

## Main results

* `TauCeti.DualWeylModule.eq_prodGramMatrix_of_transpose_mul_eq_mul`: over an integral domain of
  characteristic zero, a matrix contravariant for all families of square integer matrices with
  entry `1` at `(v⁺, v⁺)` is `prodGramMatrix`.
* `TauCeti.DualWeylModule.eq_prodGramMatrix_of_dotProduct_mulVec`: the same statement for the
  bilinear form `(ξ, η) ↦ ξ ⬝ᵥ (A *ᵥ η)`.
* `TauCeti.DualWeylModule.eq_gramMatrix_of_transpose_mul_eq_mul`: the one-place statement for
  `gramMatrix`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* The Gram matrix and its contravariance follow the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.weylGramOver_mul_schur`); the uniqueness statement is not part of it.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {K R : Type*} [Field K] [CharZero K] [CommRing R] [IsDomain R] [CharZero R]
  {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- If `D` commutes up to transposition with the Schur matrices of the diagonal integer matrices,
then its row at the highest weight tableaux `v⁺` is supported on the tableaux of the same weight as
`v⁺`, that is, at `v⁺`. -/
private theorem eq_highestWeight_of_apply_ne_zero (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {D : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) K}
    (hD : ∀ d : ∀ τ, Fin (N τ) → ℤ,
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) ((diagonal (d τ)).map (Int.castRingHom K)))ᵀ * D =
        D * kroneckerPi fun τ ↦ schurMatrix (μ τ) ((diagonal (d τ)).map (Int.castRingHom K)))
    {U : ∀ τ, BoundedSSYT (N τ) (μ τ)}
    (hU : D (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) U ≠ 0) :
    U = fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ) := by
  classical
  set p : ∀ τ, BoundedSSYT (N τ) (μ τ) := fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)
  -- The weight monomials of `p` and `U` agree at every integer point, so their exponents agree.
  have hweight (σ : Σ τ, Fin (N τ)) :
      BoundedSSYT.weight (p σ.1) σ.2 = BoundedSSYT.weight (U σ.1) σ.2 := by
    refine Finset.eq_of_prod_pow_mul_eq (u := fun σ ↦ BoundedSSYT.weight (p σ.1) σ.2)
      (w := fun σ ↦ BoundedSSYT.weight (U σ.1) σ.2) (one_ne_zero (α := ℤ)) (fun x ↦ ?_)
      (Finset.mem_univ σ)
    have h := congrFun (congrFun (hD fun τ a ↦ x ⟨τ, a⟩) p) U
    simp only [diagonal_map (map_zero _)] at h
    rw [← prodSchurMatrix_def, prodSchurMatrix_diagonal, diagonal_transpose, diagonal_mul,
      mul_diagonal, mul_comm] at h
    rw [mul_one, mul_one, Fintype.prod_sigma, Fintype.prod_sigma]
    refine Int.cast_injective (α := K) ?_
    simpa only [eq_intCast, Int.cast_prod, Int.cast_pow] using mul_left_cancel₀ hU h
  funext τ
  have hw : BoundedSSYT.weight (U τ) = BoundedSSYT.weight (p τ) :=
    Finsupp.ext fun a ↦ (hweight ⟨τ, a⟩).symm
  -- Equal weights give equal contents, and the content of `v⁺` determines it.
  refine Subtype.ext ((SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen ?_).trans
    (BoundedSSYT.val_highestWeight (μ τ) (hμ τ)).symm)
  rw [← BoundedSSYT.mapDomain_weight, hw, BoundedSSYT.mapDomain_weight,
    BoundedSSYT.val_highestWeight, SemistandardYoungTableau.content_highestWeight]

/-- A matrix that is contravariant for all families of square integer matrices and vanishes at
the highest weight tableaux `(v⁺, v⁺)` is zero. -/
private theorem eq_zero_of_transpose_mul_eq_mul (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {D : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) K}
    (hD : ∀ g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) ℤ,
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom K)))ᵀ * D =
        D * kroneckerPi fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom K))ᵀ)
    (h0 : D (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ))
      (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) = 0) :
    D = 0 := by
  classical
  set p : ∀ τ, BoundedSSYT (N τ) (μ τ) := fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)
  have hdiag (d : ∀ τ, Fin (N τ) → ℤ) :
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) ((diagonal (d τ)).map (Int.castRingHom K)))ᵀ * D =
        D * kroneckerPi fun τ ↦ schurMatrix (μ τ) ((diagonal (d τ)).map (Int.castRingHom K)) := by
    simpa only [← transpose_map, diagonal_transpose] using hD fun τ ↦ diagonal (d τ)
  have hrow : D.row p = 0 := by
    funext U
    by_contra hU
    exact hU (by rwa [eq_highestWeight_of_apply_ne_zero hμ hdiag hU])
  -- Each product evaluation vector at integer matrices is killed by `ᵥ* D`.
  have hev (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) ℤ) :
      D.vecMulLinear (prodEvalVector μ hμ fun τ ↦ (g τ).map (Int.castRingHom K)) = 0 := by
    -- The evaluation vector at `g` is `S(g)` applied to the coordinate vector of `v⁺`.
    have hg := kroneckerPi_schurMatrix_mulVec_prod_evalVector hμ
      (fun τ ↦ (g τ).map (Int.castRingHom K)) fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) K)
    simp only [Matrix.mul_one, ← prodEvalVector_def, prodEvalVector_one] at hg
    rw [vecMulLinear_apply, ← hg]
    calc _ = (Pi.single p 1 ᵥ* D) ᵥ*
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom K))ᵀ) := by
          rw [← vecMul_transpose (α := K), vecMul_vecMul, hD, ← vecMul_vecMul]
      _ = 0 := by rw [single_one_vecMul, hrow, zero_vecMul]
  have hzero : D.vecMulLinear = 0 :=
    LinearMap.ext_on_range (span_range_prodEvalVector_map_eq_top μ hμ (Int.castRingHom K)
      (Set.infinite_range_of_injective (Int.castRingHom K).injective_int)) fun g ↦ hev g
  ext T U
  simpa [single_one_vecMul] using congrFun (LinearMap.congr_fun hzero (Pi.single T 1)) U

/-- **Uniqueness of the contravariant form.** Over an integral domain `R` of characteristic zero,
let each `μ τ` have at most `N τ` rows. If a matrix `A` satisfies `S(g)ᵀ * A = A * S(gᵀ)` for every
family `g` of square integer matrices, where `S(g)` is the Kronecker product of the Schur matrices
of the `g τ`, and `A v⁺ v⁺ = 1` for the family `v⁺` of highest weight tableaux, then `A` is the
multi-place Gram matrix `prodGramMatrix R N μ`. -/
theorem eq_prodGramMatrix_of_transpose_mul_eq_mul (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R}
    (hA : ∀ g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) ℤ,
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom R)))ᵀ * A =
        A * kroneckerPi fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom R))ᵀ)
    (h1 : A (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ))
      (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) = 1) :
    A = prodGramMatrix R N μ := by
  classical
  -- Pass to the fraction field `F` of `R`, where integer matrices are cast directly into `F`.
  have hcast {m : ℕ} (z : Matrix (Fin m) (Fin m) ℤ) :
      (z.map (Int.castRingHom R)).map (algebraMap R (FractionRing R)) =
        z.map (Int.castRingHom (FractionRing R)) := by
    ext i j
    simp
  refine Matrix.map_injective (IsFractionRing.injective R (FractionRing R)) ?_
  dsimp only
  rw [prodGramMatrix_map, ← sub_eq_zero]
  refine eq_zero_of_transpose_mul_eq_mul hμ (fun g ↦ ?_) ?_
  · have h := congrArg (Matrix.map · (algebraMap R (FractionRing R))) (hA g)
    simp only [Matrix.map_mul, transpose_map, map_kroneckerPi, ← schurMatrix_map,
      hcast] at h
    rw [Matrix.mul_sub, Matrix.sub_mul, h, prodGramMatrix_mul_kroneckerPi_schurMatrix]
    simp only [transpose_transpose]
  · simp [h1, gramMatrix_apply_highestWeight]

/-- **Uniqueness of the contravariant form, bilinear-form version.** Over an integral domain `R`
of characteristic zero, let each `μ τ` have at most `N τ` rows. If the bilinear form
`(ξ, η) ↦ ξ ⬝ᵥ (A *ᵥ η)` satisfies `⟨S(g) ξ, η⟩ = ⟨ξ, S(gᵀ) η⟩` for every family `g` of square
integer matrices and all vectors `ξ, η`, and `A v⁺ v⁺ = 1` for the family `v⁺` of highest weight
tableaux, then `A = prodGramMatrix R N μ`. -/
theorem eq_prodGramMatrix_of_dotProduct_mulVec (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R}
    (hA : ∀ (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) ℤ)
      (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((g τ).map (Int.castRingHom R))) *ᵥ ξ) ⬝ᵥ
          (A *ᵥ η) =
        ξ ⬝ᵥ (A *ᵥ (kroneckerPi (fun τ ↦
          schurMatrix (μ τ) ((g τ).map (Int.castRingHom R))ᵀ) *ᵥ η)))
    (h1 : A (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ))
      (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) = 1) :
    A = prodGramMatrix R N μ := by
  classical
  refine eq_prodGramMatrix_of_transpose_mul_eq_mul hμ (fun g ↦ ?_) h1
  ext T U
  have h := hA g (Pi.single T 1) (Pi.single U 1)
  rw [dotProduct_mulVec, ← vecMul_transpose (α := R), vecMul_vecMul, mulVec_mulVec,
    ← dotProduct_mulVec] at h
  simpa [mulVec_single_one] using h

/-- **Uniqueness of the contravariant form, one place.** Over an integral domain `R` of
characteristic zero, let `μ` have at most `N` rows. If `S(g)ᵀ * A = A * S(gᵀ)` for every square
integer matrix `g`, `S(g)` its Schur matrix, and `A v⁺ v⁺ = 1` for the highest weight tableau
`v⁺`, then `A = gramMatrix R N μ`. -/
theorem eq_gramMatrix_of_transpose_mul_eq_mul {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R}
    (hA : ∀ g : Matrix (Fin N) (Fin N) ℤ,
      (schurMatrix μ (g.map (Int.castRingHom R)))ᵀ * A =
        A * schurMatrix μ (g.map (Int.castRingHom R))ᵀ)
    (h1 : A (BoundedSSYT.highestWeight μ hμ) (BoundedSSYT.highestWeight μ hμ) = 1) :
    A = gramMatrix R N μ := by
  let e : (PUnit.{1} → BoundedSSYT N μ) ≃ BoundedSSYT N μ :=
    Equiv.piUnique fun _ : PUnit.{1} ↦ BoundedSSYT N μ
  have h := eq_prodGramMatrix_of_transpose_mul_eq_mul (Φ := PUnit.{1}) (N := fun _ ↦ N)
    (μ := fun _ ↦ μ) (A := A.submatrix e e) (fun _ ↦ hμ) (fun g ↦ by
      rw [kroneckerPi_schurMatrix_unique, kroneckerPi_schurMatrix_unique, transpose_submatrix,
        submatrix_mul_equiv _ _ e e e, submatrix_mul_equiv _ _ e e e, hA]) h1
  rw [prodGramMatrix_unique] at h
  ext T U
  simpa [e] using congrFun (congrFun h (e.symm T)) (e.symm U)

end TauCeti.DualWeylModule
