/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Adjointness and unitary invariance of the Weyl Gram matrix

Over any commutative star ring `R`, combining `TauCeti.DualWeylModule.conjTranspose_schurMatrix`
with contravariance (`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`) gives the Hermitian
adjoint identity `S_μ(w)ᴴ * G' * S_μ(z) = G * S_μ(wᴴ * z)`, and with `d` full columns split
off by `TauCeti.BoundedSSYT.fullColumnsEquiv` it yields the determinant factor `det (wᴴ * z) ^ d`.
Taking `Matrix.kroneckerPi` extends this to a finite family of places.

Specializing to unitary matrices shows that `schurMatrix μ u` and `schurRep μ e u` preserve the
Hermitian Gram form `star v ⬝ᵥ (G *ᵥ w)`.

Over any commutative ring, transpose contravariance
(`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`) passes to the
determinant-twisted product representation `ρ = prodSchurRep μ e`, because the determinant twists
of a family `a` of invertible matrices and of its transpose agree.

## Main results

* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix`: single-place matrix
  contravariance `S_μ(g)ᴴ * G = G * S_μ(gᴴ)`.
* `TauCeti.DualWeylModule.schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul`: over any
  torsion-free commutative star ring, a Gram-adjoint `C` (`G_ν * C = Tᴴ * G_μ`) of an intertwiner
  `T` intertwines the corresponding Schur matrices with conjugate scalar `star a`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_schurMatrix_conjTranspose` and
  `TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurMatrix_conjTranspose`:
  single- and multi-place Hermitian adjointness `⟨S(g)ξ, η⟩_G = ⟨ξ, S(gᴴ)η⟩_G`.
* `TauCeti.DualWeylModule.conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul`: Hermitian
  adjointness of rectangular Schur matrices for `gramMatrix` with `d` full columns (without them it
  is `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix`).
* `TauCeti.DualWeylModule.conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_prodGramMatrix_mul`:
  multi-place Hermitian adjointness for `prodGramMatrix`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup` and
  `TauCeti.DualWeylModule.conjTranspose_schurRep_toUnits_mul_gramMatrix_mul`: unitary invariance
  of `gramMatrix` under `schurMatrix` and `schurRep`.
* `TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurMatrix` and
  `TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurRep`: multi-place
  invariance of the Hermitian Gram pairing under `schurMatrix` and `schurRep` of unitary
  matrices.
* `TauCeti.DualWeylModule.prodGramMatrix_mul_prodSchurRep`: transpose adjointness
  `G * ρ(a) = ρ(b)ᵀ * G` for the determinant-twisted product representation
  `ρ = prodSchurRep μ e` when `b τ = (a τ)ᵀ`.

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
`TauCeti.DualWeylModule.prodGramMatrix_mul_prodSchurRep` is ported from
`New.weylGramOver_mul_weylRep` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; it descends from
https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] [StarRing R] {N N' : ℕ} {μ : YoungDiagram}

/-- **Single-place matrix contravariance of `gramMatrix`:** `S_μ(g)ᴴ * G = G * S_μ(gᴴ)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix (g : Matrix (Fin N) (Fin N) R) :
    (schurMatrix μ g)ᴴ * gramMatrix R N μ = gramMatrix R N μ * schurMatrix μ gᴴ := by
  classical
  have h := conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix (R := R) (μ := μ) g
    (1 : Matrix (Fin N) (Fin N) R)
  simpa only [schurMatrix_one, Matrix.mul_one] using h

/-- **Intertwining of a Gram-adjoint matrix.** Over any torsion-free commutative star ring `R`, if
`G_ν * C = Tᴴ * G_μ` and `T * S_ν(Aᴴ) = a • (S_μ(Bᴴ) * T)`, then the Gram-adjoint `C` intertwines
`S_ν(A)` and `S_μ(B)` with conjugate scalar `star a`. -/
theorem schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul [IsAddTorsionFree R]
    {ν : YoungDiagram} {T : Matrix (BoundedSSYT N' μ) (BoundedSSYT N ν) R}
    {C : Matrix (BoundedSSYT N ν) (BoundedSSYT N' μ) R}
    {A : Matrix (Fin N) (Fin N) R} {B : Matrix (Fin N') (Fin N') R} {a : R}
    (hGC : gramMatrix R N ν * C = Tᴴ * gramMatrix R N' μ)
    (hT : T * schurMatrix ν Aᴴ = a • (schurMatrix μ Bᴴ * T)) :
    schurMatrix ν A * C = star a • (C * schurMatrix μ B) := by
  classical
  have hGC_adj : gramMatrix R N ν * (schurMatrix ν A * C) =
      gramMatrix R N ν * (star a • (C * schurMatrix μ B)) := calc
    gramMatrix R N ν * (schurMatrix ν A * C)
      = (T * schurMatrix ν Aᴴ)ᴴ * gramMatrix R N' μ := by
        rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose A,
          ← conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := ν) Aᴴ, Matrix.mul_assoc, hGC]
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = star a • (Tᴴ * (gramMatrix R N' μ * schurMatrix μ B)) := by
        rw [hT]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_assoc,
          conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := μ) Bᴴ,
          conjTranspose_conjTranspose]
    _ = gramMatrix R N ν * (star a • (C * schurMatrix μ B)) := by
        rw [← Matrix.mul_assoc, ← hGC, Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  have hcol : gramMatrix R N ν *ᵥ (schurMatrix ν A * C).col j =
      gramMatrix R N ν *ᵥ (star a • (C * schurMatrix μ B)).col j := by
    ext k; exact congrFun (congrFun hGC_adj k) j
  exact congrFun
    (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (det_gramMatrix_mem_nonZeroDivisors N ν)
      hcol) i

/-- **Single-place contravariance of the Hermitian Weyl Gram form:** for every square matrix `g`
over a commutative star ring `R`, `⟨S_μ(g) ξ, η⟩_G = ⟨ξ, S_μ(gᴴ) η⟩_G`. -/
theorem star_dotProduct_gramMatrix_mulVec_schurMatrix_conjTranspose (g : Matrix (Fin N) (Fin N) R)
    (ξ η : BoundedSSYT N μ → R) :
    star (schurMatrix μ g *ᵥ ξ) ⬝ᵥ (gramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (gramMatrix R N μ *ᵥ (schurMatrix μ gᴴ *ᵥ η)) :=
  Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq
    (conjTranspose_schurMatrix_mul_gramMatrix g) ξ η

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
  rw [hsub, conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix,
    gramMatrix_eq_submatrix hμ hν h, schurMatrix_eq_det_pow_smul_submatrix hμ hν h, Matrix.mul_smul,
    Matrix.submatrix_mul_equiv _ _ _ e]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_submatrix, e,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **Unitary invariance of `gramMatrix` under `schurMatrix`:** every unitary matrix `u` over a
commutative star ring `R` satisfies `S_μ(u)ᴴ * G * S_μ(u) = G`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup
    {u : Matrix (Fin N) (Fin N) R} (hu : u ∈ unitaryGroup (Fin N) R) :
    (schurMatrix μ u)ᴴ * gramMatrix R N μ * schurMatrix μ u = gramMatrix R N μ := by
  classical
  rw [conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix, ← Matrix.star_eq_conjTranspose,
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
theorem conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_prodGramMatrix_mul
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (w z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm)ᴴ *
        prodGramMatrix R N' ν *
        kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) =
      (∏ τ, ((w τ)ᴴ * z τ).det ^ d τ) •
        (prodGramMatrix R N μ *
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((w τ)ᴴ * z τ))) := by
  simp only [prodGramMatrix_def]
  rw [conjTranspose_kroneckerPi_mul_mul, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1; funext τ
  exact conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul
    (hμ τ) (hν τ) (h τ) (w τ) (z τ)

/-- **Multi-place unitary invariance of the Hermitian Gram pairing under `schurMatrix`:** for every
family of unitary matrices `u τ` over a commutative star ring `R`, the product action
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ))` preserves `star v ⬝ᵥ (G *ᵥ w)`. -/
theorem star_dotProduct_prodGramMatrix_mulVec_schurMatrix
    {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ
          (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (prodGramMatrix R N μ *ᵥ w) := by
  simp only [prodGramMatrix_def]
  exact Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup (u τ).property) v w

/-- **Multi-place unitary invariance of the Hermitian Gram pairing under `schurRep`:** for every
family of unitary matrices `u τ` over a commutative star ring `R` and twists `e τ : ℤ`, the
product action `kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (u τ))` preserves `star v ⬝ᵥ (G *ᵥ w)`.
-/
theorem star_dotProduct_prodGramMatrix_mulVec_schurRep
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦
          (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ
          (kroneckerPi (fun τ ↦
            (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (prodGramMatrix R N μ *ᵥ w) := by
  simp only [prodGramMatrix_def]
  exact Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurRep_toUnits_mul_gramMatrix_mul (e τ) (u τ)) v w

/-- **Multi-place contravariance of the Hermitian Weyl Gram form:** for any finite family of square
matrices `g` over a commutative star ring `R`, `⟨S(g) ξ, η⟩_G = ⟨ξ, S(gᴴ) η⟩_G`. -/
theorem star_dotProduct_prodGramMatrix_mulVec_schurMatrix_conjTranspose
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) *ᵥ ξ) ⬝ᵥ (prodGramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (prodGramMatrix R N μ *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) *ᵥ η)) := by
  have h : (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)))ᴴ * prodGramMatrix R N μ =
      prodGramMatrix R N μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) := by
    rw [prodGramMatrix_def, conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    exact congrArg kroneckerPi (funext fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix (g τ))
  exact Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq h ξ η

end MultiPlace

section TwistedRep

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ}

/-- **Transpose adjointness for the twisted product representation.** If `b τ` is the transpose
of `a τ` for every `τ`, then `G * ρ(a) = ρ(b)ᵀ * G` for the product Gram matrix `G` and
`ρ = prodSchurRep μ e`. -/
theorem prodGramMatrix_mul_prodSchurRep {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] {e : Φ → ℤ} {a b : ∀ τ, GL (Fin (N τ)) R}
    (hab : ∀ τ, (b τ).val = (a τ).valᵀ) :
    prodGramMatrix R N μ * (prodSchurRep μ e a).val =
      (prodSchurRep μ e b).valᵀ * prodGramMatrix R N μ := by
  have hdet (τ : Φ) : GeneralLinearGroup.det (b τ) = GeneralLinearGroup.det (a τ) :=
    Units.ext (by simp [hab τ])
  simp only [coe_prodSchurRep_apply, hdet, Matrix.mul_smul, Matrix.transpose_smul,
    Matrix.smul_mul, prodSchurMatrix_def, hab, prodGramMatrix_mul_kroneckerPi_schurMatrix]

end TwistedRep

end TauCeti.DualWeylModule
