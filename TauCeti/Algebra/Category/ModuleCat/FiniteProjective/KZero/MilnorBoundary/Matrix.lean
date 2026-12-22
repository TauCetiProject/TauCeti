/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Matrix
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Exact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
public import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# The Milnor boundary commutes with matrix Morita invariance

Let `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q` be ring homomorphisms, one of which is surjective, with
fibre product `D`, and let `ι` be a finite nonempty index type. Applying `Matrix ι ι` to the
square gives again a square with a surjective leg, whose fibre product is `Matrix ι ι D`
(`RingHom.pullbackMatrixEquiv`). Its Milnor boundary corresponds to that of the original square
under the Morita isomorphisms `K₁(Matrix ι ι Q) ≃ K₁(Q)` (`TauCeti.AlgebraicK1.matrixEquiv`) and
`K₀(D) ≃ K₀(Matrix ι ι D)` (`TauCeti.KZero.matrixEquiv`).

Both isomorphisms are given by flattening block matrices, on invertible and on idempotent matrices.
Changes of basis over `Matrix ι ι A₁` and `Matrix ι ι A₂` with transition `diag(u,v)` flatten to
changes of basis over `A₁` and `A₂` whose transition is `diag` of the flattenings of `u` and `v`,
after the indices `(n ⊕ m) × ι` are rewritten as `n × ι ⊕ m × ι`. So the idempotent over
`Matrix ι ι D` that represents the boundary flattens to the one over `D`.

## Main results

* `TauCeti.KZero.map_pullbackMatrixEquiv_matrixEquiv_milnorBoundary`: the compatibility of the
  boundary with the Morita isomorphisms.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Example 2.1.2 and
  the Mayer–Vietoris paragraph before Theorem 2.9, and Chapter III, §1 and Theorem 2.6.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.IdempotentMonoid

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S] {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype ι] [DecidableEq ι]

/-! ### Flattening matrices with two diagonal blocks -/

/-- Flattening `(n ⊕ m) × (n ⊕ m)` matrices with entries in `Matrix ι ι R`, with the resulting
index type `(n ⊕ m) × ι` rewritten as `n × ι ⊕ m × ι`. -/
private def flattenSum (n m ι R : Type*) [Ring R] [Fintype n] [Fintype m] [Fintype ι] :
    Matrix (n ⊕ m) (n ⊕ m) (Matrix ι ι R) ≃+* Matrix (n × ι ⊕ m × ι) (n × ι ⊕ m × ι) R :=
  (compRingEquiv (n ⊕ m) ι R).trans (reindexRingEquiv R (Equiv.sumProdDistrib n m ι))

omit [DecidableEq n] [DecidableEq m] [DecidableEq ι] in
private theorem flattenSum_apply (M : Matrix (n ⊕ m) (n ⊕ m) (Matrix ι ι R)) :
    flattenSum n m ι R M = (Matrix.comp _ _ ι ι R M).submatrix
      (Equiv.sumProdDistrib n m ι).symm (Equiv.sumProdDistrib n m ι).symm := by
  simp [flattenSum]

omit [DecidableEq m] in
private theorem flattenSum_fromBlocks_one_zero :
    flattenSum n m ι R (fromBlocks 1 0 0 0) = fromBlocks 1 0 0 0 := by
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp [flattenSum_apply, ← comp_one]

/-- The version of `flattenSum` for invertible matrices. -/
private def flattenSumGL (X : GL (n ⊕ m) (Matrix ι ι R)) : GL (n × ι ⊕ m × ι) R :=
  (Equiv.sumProdDistrib n m ι).reindexGL R (compGL (n ⊕ m) ι R X)

private theorem coe_flattenSumGL (X : GL (n ⊕ m) (Matrix ι ι R)) :
    (flattenSumGL X : Matrix (n × ι ⊕ m × ι) (n × ι ⊕ m × ι) R) = flattenSum n m ι R X := by
  simp [flattenSumGL, flattenSum_apply]

private theorem unitsMap_flattenSumGL (f : R →+* S) (X : GL (n ⊕ m) (Matrix ι ι R)) :
    Units.map f.mapMatrix.toMonoidHom (flattenSumGL X) =
      flattenSumGL (Units.map f.mapMatrix.mapMatrix.toMonoidHom X) := by
  rw [flattenSumGL, flattenSumGL, ← unitsMap_mapMatrix_compGL]
  ext
  simp

/-- Flattening commutes with conjugating the first block projection. -/
private theorem flattenSumGL_conj (X : GL (n ⊕ m) (Matrix ι ι R)) :
    (flattenSumGL X).val * fromBlocks 1 0 0 0 * (flattenSumGL X)⁻¹.val =
      flattenSum n m ι R (X.val * fromBlocks 1 0 0 0 * X⁻¹.val) := by
  have hinv : (flattenSumGL X)⁻¹ = flattenSumGL X⁻¹ := by simp [flattenSumGL]
  rw [map_mul, map_mul, flattenSum_fromBlocks_one_zero, hinv, coe_flattenSumGL, coe_flattenSumGL]

/-! ### Flattening the Milnor idempotent -/

variable {A₁ A₂ Q : Type*} [Ring A₁] [Ring A₂] [Ring Q] {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q}

omit [DecidableEq n] [DecidableEq m] in
/-- An entrywise projection of a flattened matrix over the fibre product. -/
private theorem flattenSum_map_pullbackMatrixEquiv_symm_map_fst
    (M : Matrix (n ⊕ m) (n ⊕ m) ((π₁.mapMatrix (m := ι)).pullback (π₂.mapMatrix (m := ι)))) :
    (flattenSum n m ι _ (M.map (π₁.pullbackMatrixEquiv π₂ (n := ι)).symm)).map (π₁.pullbackFst π₂) =
      flattenSum n m ι A₁
        (M.map ((π₁.mapMatrix (m := ι)).pullbackFst (π₂.mapMatrix (m := ι)))) := by
  ext
  simp [flattenSum_apply]

omit [DecidableEq n] [DecidableEq m] in
private theorem flattenSum_map_pullbackMatrixEquiv_symm_map_snd
    (M : Matrix (n ⊕ m) (n ⊕ m) ((π₁.mapMatrix (m := ι)).pullback (π₂.mapMatrix (m := ι)))) :
    (flattenSum n m ι _ (M.map (π₁.pullbackMatrixEquiv π₂ (n := ι)).symm)).map (π₁.pullbackSnd π₂) =
      flattenSum n m ι A₂
        (M.map ((π₁.mapMatrix (m := ι)).pullbackSnd (π₂.mapMatrix (m := ι)))) := by
  ext
  simp [flattenSum_apply]

variable {X : GL (n ⊕ m) (Matrix ι ι A₁)} {Y : GL (n ⊕ m) (Matrix ι ι A₂)}
  {u : GL n (Matrix ι ι Q)} {v : GL m (Matrix ι ι Q)}

/-- Changes of basis with transition `diag(u,v)` flatten to changes of basis whose transition has
the flattenings of `u` and `v` as its blocks. -/
private theorem unitsMap_flattenSumGL_eq_mul_fromBlocksGL
    (h : Units.map π₁.mapMatrix.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    Units.map π₁.mapMatrix.toMonoidHom (flattenSumGL X) =
      Units.map π₂.mapMatrix.toMonoidHom (flattenSumGL Y) *
        fromBlocksGL (compGL n ι Q u, compGL m ι Q v) := by
  rw [unitsMap_flattenSumGL, unitsMap_flattenSumGL, h,
    ← reindexGL_sumProdDistrib_compGL_fromBlocksGL]
  simp only [flattenSumGL, map_mul]

/-- The Milnor idempotent of the flattened changes of basis is the flattening of the Milnor
idempotent of the square of matrix rings. -/
private theorem milnorIdempotent_flattenSumGL
    (h : Units.map π₁.mapMatrix.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    milnorIdempotent π₁ π₂ (unitsMap_flattenSumGL_eq_mul_fromBlocksGL h) =
      flattenSum n m ι _
        ((milnorIdempotent (π₁.mapMatrix (m := ι)) (π₂.mapMatrix (m := ι)) h).map
          (π₁.pullbackMatrixEquiv π₂ (n := ι)).symm) := by
  apply matrix_pullback_ext
  · rw [flattenSum_map_pullbackMatrixEquiv_symm_map_fst, milnorIdempotent_map_fst,
      milnorIdempotent_map_fst, flattenSumGL_conj]
  · rw [flattenSum_map_pullbackMatrixEquiv_symm_map_snd, milnorIdempotent_map_snd,
      milnorIdempotent_map_snd, flattenSumGL_conj]

end RingHom

namespace TauCeti.KZero

open RingHom

universe u₁ u₂ v

variable {A₁ : Type u₁} {A₂ : Type u₂} {Q : Type v} [Ring A₁] [Ring A₂] [Ring Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The Morita isomorphism of `K₀(D)`, followed by the identification of `Matrix ι ι D` with the
fibre product of the matrix rings, sends the class of the flattening of `e` to the class of `e`. -/
private theorem map_pullbackMatrixEquiv_matrixEquiv_toKZero {l : Type*} [Fintype l]
    {e : Matrix l l ((π₁.mapMatrix (m := ι)).pullback (π₂.mapMatrix (m := ι)))}
    (he : IsIdempotentElem e) :
    map (π₁.pullbackMatrixEquiv π₂ (n := ι) : Matrix ι ι (π₁.pullback π₂) →+* _)
        (matrixEquiv (π₁.pullback π₂) ι (toKZero _ (IdempotentMonoid.mk _
          (he.matrix_map (π₁.pullbackMatrixEquiv π₂ (n := ι)).symm).matrix_comp))) =
      toKZero _ (IdempotentMonoid.mk e he) := by
  rw [toKZero_mk,
    matrixEquiv_of_ofIdempotent_comp (he.matrix_map (π₁.pullbackMatrixEquiv π₂ (n := ι)).symm),
    ← toKZero_mk, ← kZeroEquiv_of, map_kZeroEquiv_of_mk, kZeroEquiv_of]
  congr 1
  exact mk_congr_matrix _ _ (by ext1; simp)

/-- **The Milnor boundary commutes with matrix Morita invariance.** Under the Morita isomorphisms
`K₁(Matrix ι ι Q) ≃ K₁(Q)` and `K₀(D) ≃ K₀(Matrix ι ι D)`, the boundary of a square with fibre
product `D` corresponds to the boundary of the square of `ι × ι` matrix rings, whose fibre product
is identified with `Matrix ι ι D` by `RingHom.pullbackMatrixEquiv`. -/
@[simp]
theorem map_pullbackMatrixEquiv_matrixEquiv_milnorBoundary
    (h : Function.Surjective π₁ ∨ Function.Surjective π₂) (x : AlgebraicK1 (Matrix ι ι Q)) :
    map (π₁.pullbackMatrixEquiv π₂ (n := ι) : Matrix ι ι (π₁.pullback π₂) →+* _)
        (matrixEquiv (π₁.pullback π₂) ι
          (milnorBoundary π₁ π₂ h (Additive.ofMul (AlgebraicK1.matrixEquiv Q ι x)))) =
      milnorBoundary (π₁.mapMatrix (m := ι)) (π₂.mapMatrix (m := ι))
        (h.imp Matrix.map_surjective Matrix.map_surjective) (Additive.ofMul x) := by
  have h' : Function.Surjective (π₁.mapMatrix (m := ι)) ∨
      Function.Surjective (π₂.mapMatrix (m := ι)) :=
    h.imp Matrix.map_surjective Matrix.map_surjective
  obtain ⟨k, u, rfl⟩ := AlgebraicK1.exists_mk x
  rw [← AlgebraicK1.mkOfFintype_fin, AlgebraicK1.matrixEquiv_mkOfFintype]
  obtain ⟨X, Y, hXY⟩ := exists_unitsMap_eq_mul_fromBlocksGL_inv h' u
  rw [milnorBoundary_mkOfFintype_eq_sub h' hXY,
    milnorBoundary_mkOfFintype_eq_sub h (unitsMap_flattenSumGL_eq_mul_fromBlocksGL hXY),
    map_sub, map_sub, ← map_pullbackMatrixEquiv_matrixEquiv_toKZero,
    ← map_pullbackMatrixEquiv_matrixEquiv_toKZero]
  congr 4
  · rw [← mk_submatrix_equiv _ _ (Equiv.sumProdDistrib (Fin k) (Fin k) ι).symm]
    exact mk_congr_matrix _ _ (by rw [milnorIdempotent_flattenSumGL, flattenSum_apply])
  · exact mk_congr_matrix _ _ (by rw [Matrix.map_one _ (map_zero _) (map_one _), comp_one])

/-- **The Milnor boundary commutes with matrix Morita invariance**, as an identity of homomorphisms
`K₁(Matrix ι ι Q) → K₀(π₁.mapMatrix.pullback π₂.mapMatrix)`. -/
theorem map_pullbackMatrixEquiv_comp_matrixEquiv_comp_milnorBoundary
    (h : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    ((map (π₁.pullbackMatrixEquiv π₂ (n := ι) : Matrix ι ι (π₁.pullback π₂) →+* _)).comp
        (matrixEquiv (π₁.pullback π₂) ι : KZero (π₁.pullback π₂) →+ _)).comp
        ((milnorBoundary π₁ π₂ h).comp
          (AlgebraicK1.matrixEquiv Q ι : AlgebraicK1 (Matrix ι ι Q) →* _).toAdditive) =
      milnorBoundary (π₁.mapMatrix (m := ι)) (π₂.mapMatrix (m := ι))
        (h.imp Matrix.map_surjective Matrix.map_surjective) :=
  AddMonoidHom.ext fun x ↦ map_pullbackMatrixEquiv_matrixEquiv_milnorBoundary h x.toMul

end TauCeti.KZero
