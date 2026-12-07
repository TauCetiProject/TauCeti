/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Hermitian adjointness and unitary invariance of the Weyl Gram matrix

Over any commutative star ring `R`, combining `TauCeti.DualWeylModule.conjTranspose_schurMatrix`
with contravariance (`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`) gives the Hermitian
adjoint identity `S_μ(w)ᴴ * G' * S_μ(z) = G * S_μ(wᴴ * z)`, and with `d` full columns split
off by `TauCeti.BoundedSSYT.fullColumnsEquiv` it yields the determinant factor `det (wᴴ * z) ^ d`.
Taking `Matrix.kroneckerPi` extends this to a finite family of places.

Specializing to unitary matrices shows that `schurMatrix μ u` and `schurRep μ e u` preserve the
Hermitian Gram form `star v ⬝ᵥ (G *ᵥ w)`.

## Main results

* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix`: single-place matrix
  contravariance `S_μ(g)ᴴ * G = G * S_μ(gᴴ)`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_contravariant` and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_contravariant`:
  single- and multi-place contravariance `⟨S(g)ξ, η⟩_G = ⟨ξ, S(gᴴ)η⟩_G`.
* `TauCeti.DualWeylModule.kroneckerPi_tensorEmbedding_mulVec_injective` and
  `TauCeti.DualWeylModule.posDef_kroneckerPi_gramMatrix`: injectivity of the multi-place tensor
  embedding and positive definiteness of the multi-place Weyl Gram matrix.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul` and
  `TauCeti.DualWeylModule.conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul`: Hermitian
  adjointness of rectangular Schur matrices for `gramMatrix`, without and with `d` full columns.
* `TauCeti.DualWeylModule.conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_gramMatrix_mul`:
  multi-place Hermitian adjointness via `Matrix.kroneckerPi`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup` and
  `TauCeti.DualWeylModule.conjTranspose_schurRep_toUnits_mul_gramMatrix_mul`: unitary invariance
  of `gramMatrix` under `schurMatrix` and `schurRep`.
* `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix` and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep`: multi-place
  invariance of the Hermitian Gram pairing under `schurMatrix` and `schurRep` of unitary
  matrices.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

The Hermitian adjoint identity and unitary invariance follow
`New.GL.schur_conjTranspose_weylGram_schur` and `New.gramForm_conjWeylRep` in
`src/Lib/GLn/SchurModule/SchurNorm.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic PBC) at revision `72fead1`, generalized here to arbitrary
commutative star rings and formulated in the semistandard-tableau basis.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] [StarRing R] {N N' : ℕ} {μ : YoungDiagram}

/-- **Hermitian adjoint formula for Schur matrices:** for rectangular matrices
`w : Matrix (Fin N') (Fin N₁) R` and `z : Matrix (Fin N') (Fin N₂) R` over any commutative star
ring `R`, `S_μ(w)ᴴ * G' * S_μ(z) = G₁ * S_μ(wᴴ * z)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul {N₁ N₂ : ℕ}
    (w : Matrix (Fin N') (Fin N₁) R) (z : Matrix (Fin N') (Fin N₂) R) :
    (schurMatrix μ w)ᴴ * gramMatrix R N' μ * schurMatrix μ z =
      gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z) := by
  rw [conjTranspose_schurMatrix, ← Matrix.conjTranspose_transpose w,
    ← gramMatrix_mul_schurMatrix (g := wᴴ), Matrix.mul_assoc, ← schurMatrix_mul]

/-- **Single-place matrix contravariance of `gramMatrix`:** `S_μ(g)ᴴ * G = G * S_μ(gᴴ)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix (g : Matrix (Fin N) (Fin N) R) :
    (schurMatrix μ g)ᴴ * gramMatrix R N μ = gramMatrix R N μ * schurMatrix μ gᴴ := by
  classical
  have h := conjTranspose_schurMatrix_mul_gramMatrix_mul (R := R) (μ := μ) g
    (1 : Matrix (Fin N) (Fin N) R)
  simpa only [schurMatrix_one, Matrix.mul_one] using h

/-- **Single-place contravariance of the Hermitian Weyl Gram form:** for every square matrix `g`
over a commutative star ring `R`, `⟨S_μ(g) ξ, η⟩_G = ⟨ξ, S_μ(gᴴ) η⟩_G`. -/
theorem star_dotProduct_gramMatrix_mulVec_contravariant (g : Matrix (Fin N) (Fin N) R)
    (ξ η : BoundedSSYT N μ → R) :
    star (schurMatrix μ g *ᵥ ξ) ⬝ᵥ (gramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (gramMatrix R N μ *ᵥ (schurMatrix μ gᴴ *ᵥ η)) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_schurMatrix_mul_gramMatrix,
    Matrix.mulVec_mulVec, dotProduct_mulVec]

/-- **Hermitian adjoint formula with full columns split off:** if `ν` is `μ` with `d` columns of
full height `N` prepended and `e := BoundedSSYT.fullColumnsEquiv hμ hν h`, then
`S_ν(w)ᴴ * G' * S_ν(z) = det (wᴴ * z) ^ d • (G * S_μ(wᴴ * z))` on the `μ`-indexed
columns. -/
theorem conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul
    {ν : YoungDiagram} {d : ℕ} (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (w z : Matrix (Fin N') (Fin N) R) :
    ((schurMatrix ν w).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm)ᴴ *
        gramMatrix R N' ν *
        (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm =
      (wᴴ * z).det ^ d • (gramMatrix R N μ * schurMatrix μ (wᴴ * z)) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : ((schurMatrix ν w).submatrix id e.symm)ᴴ * gramMatrix R N' ν *
      (schurMatrix ν z).submatrix id e.symm =
      ((schurMatrix ν w)ᴴ * gramMatrix R N' ν * schurMatrix ν z).submatrix e.symm e.symm := by
    rw [Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _),
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _)]
    simp [Matrix.mul_assoc]
  rw [hsub, conjTranspose_schurMatrix_mul_gramMatrix_mul, gramMatrix_eq_submatrix hμ hν h,
    schurMatrix_eq_det_pow_smul_submatrix hμ hν h, Matrix.mul_smul,
    Matrix.submatrix_mul_equiv _ _ _ e]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_submatrix, e,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **Unitary invariance of `gramMatrix` under `schurMatrix`:** every unitary matrix `u` over a
commutative star ring `R` satisfies `S_μ(u)ᴴ * G * S_μ(u) = G`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup
    {u : Matrix (Fin N) (Fin N) R} (hu : u ∈ unitaryGroup (Fin N) R) :
    (schurMatrix μ u)ᴴ * gramMatrix R N μ * schurMatrix μ u = gramMatrix R N μ := by
  classical
  rw [conjTranspose_schurMatrix_mul_gramMatrix_mul, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hu, schurMatrix_one, Matrix.mul_one]

/-- **Unitary invariance of `gramMatrix` under `schurRep`:** for every integer twist `e` and every
unitary matrix `u` over a commutative star ring `R`, `ρ_{μ, e}(u)ᴴ * G * ρ_{μ, e}(u) = G`. -/
theorem conjTranspose_schurRep_toUnits_mul_gramMatrix_mul
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (u : unitaryGroup (Fin N) R) :
    (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R)ᴴ * gramMatrix R N μ *
        (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R) =
      gramMatrix R N μ := by
  simp only [coe_schurRep_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Unitary.val_toUnits_apply, UnitaryGroup.det_toUnits, ← map_zpow,
    conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup u.property,
    Unitary.mul_star_self_of_mem (UnitaryGroup.detUnitary (u ^ e)).property, one_smul]

end SinglePlace

section MultiPlace

variable {R : Type*} [CommRing R] [StarRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Multi-place Hermitian adjoint formula:** for families of rectangular matrices `w τ, z τ` and
diagrams `ν τ` obtained by prepending `d τ` full columns of height `N τ` to `μ τ`, with `S_ν`
reindexed on columns by `BoundedSSYT.fullColumnsEquiv`, `G'` on `BoundedSSYT (N' τ) (ν τ)`, and
`G` on `BoundedSSYT (N τ) (μ τ)`,
`S_ν(w)ᴴ * G' * S_ν(z) = (∏ τ, det (w τᴴ * z τ) ^ d τ) • (G * S_μ(wᴴ * z))`. -/
theorem conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_gramMatrix_mul
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (w z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm)ᴴ *
        kroneckerPi (fun τ ↦ gramMatrix R (N' τ) (ν τ)) *
        kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) =
      (∏ τ, ((w τ)ᴴ * z τ).det ^ d τ) •
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((w τ)ᴴ * z τ))) := by
  rw [conjTranspose_kroneckerPi_mul_mul, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1; funext τ
  exact conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul
    (hμ τ) (hν τ) (h τ) (w τ) (z τ)

/-- **Multi-place unitary invariance of the Hermitian Gram pairing under `schurMatrix`:** for every
family of unitary matrices `u τ` over a commutative star ring `R`, the product action
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ))` preserves `star v ⬝ᵥ (G *ᵥ w)`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix
    {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ w) :=
  Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup (u τ).property) v w

/-- **Multi-place unitary invariance of the Hermitian Gram pairing under `schurRep`:** for every
family of unitary matrices `u τ` over a commutative star ring `R` and twists `e τ : ℤ`, the
product action `kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (u τ))` preserves `star v ⬝ᵥ (G *ᵥ w)`.
-/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦
          (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦
            (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ w) :=
  Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurRep_toUnits_mul_gramMatrix_mul (e τ) (u τ)) v w

/-- **Multi-place contravariance of the Hermitian Weyl Gram form:** for any finite family of square
matrices `g` over a commutative star ring `R`, `⟨S(g) ξ, η⟩_G = ⟨ξ, S(gᴴ) η⟩_G`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_contravariant
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) *ᵥ ξ) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ η) =
      star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) *ᵥ η)) := by
  have h : (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)))ᴴ *
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) := by
    rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    exact congrArg kroneckerPi (funext fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix (g τ))
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, Matrix.mulVec_mulVec, dotProduct_mulVec]

end MultiPlace

section MultiPlacePosDef

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- The multi-place tensor embedding `kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))` has
injective `mulVec` over every commutative ring `R`. -/
theorem kroneckerPi_tensorEmbedding_mulVec_injective [DecidableEq Φ] :
    Function.Injective (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).mulVec := by
  classical
  let emb : (∀ τ, BoundedSSYT (N τ) (μ τ)) → (∀ τ, ColumnStrictFilling (N τ) (μ τ)) :=
    fun T τ ↦ ColumnStrictFilling.ofBoundedSSYT (T τ)
  have h1 : (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).submatrix emb id = 1 := by
    have hsub : (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).submatrix emb id =
        kroneckerPi (fun τ ↦
          (tensorEmbedding R (N τ) (μ τ)).submatrix ColumnStrictFilling.ofBoundedSSYT id) := by
      ext T₁ T₂
      simp only [submatrix_apply, kroneckerPi_apply, emb, id_eq]
    rw [hsub]
    simp only [submatrix_tensorEmbedding_ofBoundedSSYT, kroneckerPi_one]
  intro v₁ v₂ hv
  have hsub₁ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
    v₁ emb (Equiv.refl _)
  have hsub₂ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
    v₂ emb (Equiv.refl _)
  rw [Equiv.coe_refl, h1, one_mulVec] at hsub₁ hsub₂
  rw [hsub₁, hsub₂]
  simpa using congrArg (· ∘ emb) hv

/-- **Multi-place positive definiteness of the Weyl Gram matrix:** over any commutative star ring
with a translation-invariant partial order in which `0 < star x * x` for every `x ≠ 0` (such as
`ℤ`, `ℚ`, `ℝ`, or `ℂ`), `kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))` is positive definite. -/
theorem posDef_kroneckerPi_gramMatrix [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))).PosDef := by
  classical
  have hG_eq : kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))ᴴ *
        kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)) := by
    rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul]
    refine congrArg kroneckerPi (funext fun τ ↦ ?_)
    rw [gramMatrix_def, ← conjTranspose_tensorEmbedding]
  rw [hG_eq]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _
    kroneckerPi_tensorEmbedding_mulVec_injective

end MultiPlacePosDef

end TauCeti.DualWeylModule
