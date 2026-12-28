/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Exact
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing

import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Kronecker
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Naturality
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Products of boundary classes in `K₀` of a Milnor square

Let `D = A₁ ×_Q A₂` be a Milnor square of commutative rings, with boundary homomorphism
`δ : K₁(Q) → K₀(D)`. The tensor product makes `K₀(D)` a commutative ring, and the restriction to
`K₀(A₁) × K₀(A₂)` is a ring homomorphism whose kernel is the image of `δ`. This file proves that
**the product of two boundary classes is zero**, so the kernel is an ideal of square zero.

Let `u ∈ GLₙ(Q)` and `v ∈ GLₘ(Q)`. Changes of basis `X`, `Y` over the endpoints with transition
`diag(u, u')` give an idempotent `E` over `D` with `δ[u] = [E] - n`, and similarly
`δ[v] = [E'] - m`. The Kronecker products of the changes of basis have transition
`diag(u, u') ⊗ diag(v, v')`, whose block on the `n × m` coordinates is `u ⊗ v`, and their idempotent
is `E ⊗ E'`. Since Kronecker products of idempotents are products in `K₀`, this gives

`δ[u] δ[v] = δ[u ⊗ v] - m δ[u] - n δ[v]`.

For `v = 1` it reads `δ[u ⊗ 1] = m δ[u]`, for `u = 1` it reads `δ[1 ⊗ v] = n δ[v]`, and
`u ⊗ v = (u ⊗ 1)(1 ⊗ v)`, so the right-hand side vanishes.

Products are taken in the split `K₀` of finitely generated projective left modules, which carries
the ring structure, through the identification `TauCeti.KZero.splitK0Equiv`.

## Main results

* `RingHom.splitK0Equiv_milnorBoundary_mul_eq_zero`: the product of two boundary classes is zero.
* `RingHom.mul_eq_zero_of_finiteProjectiveModulesSplitK0Extend_eq_zero`: the product of two classes
  that vanish over both endpoints is zero.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, §§2–3.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter II, §2 and Chapter III,
  Theorem 2.6.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.IdempotentMonoid
open scoped Kronecker

namespace RingHom

section Kronecker

variable {n n' m m' : Type*} [Fintype n] [Fintype n'] [Fintype m] [Fintype m']
  [DecidableEq n] [DecidableEq n'] [DecidableEq m] [DecidableEq m']

/-- The splitting of the pairs of indices with the block `n × m` first. -/
private def cornerSplit (n n' m m' : Type*) :
    (n × m) ⊕ ((n × m') ⊕ (n' × (m ⊕ m'))) ≃ (n ⊕ n') × (m ⊕ m') :=
  (Equiv.sumAssoc _ _ _).symm.trans <|
    ((Equiv.prodSumDistrib n m m').symm.sumCongr (.refl _)).trans
      (Equiv.sumProdDistrib n n' (m ⊕ m')).symm

/-- The Kronecker product of two block diagonal matrices is block diagonal along
`cornerSplit`. -/
private theorem kroneckerHom_fromBlocksGL {R : Type*} [CommRing R] (u : GL n R) (u' : GL n' R)
    (v : GL m R) (v' : GL m' R) :
    kroneckerHom (fromBlocksGL (u, u'), fromBlocksGL (v, v')) =
      (cornerSplit n n' m m').reindexGL R (fromBlocksGL (kroneckerHom (u, v),
        fromBlocksGL (kroneckerHom (u, v'), kroneckerHom (u', fromBlocksGL (v, v'))))) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  obtain ⟨(⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i' | i'⟩), rfl⟩ := (cornerSplit n n' m m').surjective i <;>
  obtain ⟨(⟨j, j'⟩ | ⟨j, j'⟩ | ⟨j, j' | j'⟩), rfl⟩ := (cornerSplit n n' m m').surjective j <;>
  simp [cornerSplit]

omit [Fintype n] [Fintype n'] [Fintype m] [Fintype m'] [DecidableEq n'] [DecidableEq m'] in
/-- The Kronecker product of two first block projections is the projection onto the block
`n × m`. -/
private theorem fromBlocks_one_zero_kronecker {R : Type*} [CommRing R] :
    (fromBlocks 1 0 0 0 : Matrix (n ⊕ n') (n ⊕ n') R) ⊗ₖ
        (fromBlocks 1 0 0 0 : Matrix (m ⊕ m') (m ⊕ m') R) =
      (fromBlocks 1 0 0 0 : Matrix ((n × m) ⊕ ((n × m') ⊕ (n' × (m ⊕ m')))) _ R).submatrix
        (cornerSplit n n' m m').symm (cornerSplit n n' m m').symm := by
  ext i j
  obtain ⟨(⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i' | i'⟩), rfl⟩ := (cornerSplit n n' m m').surjective i <;>
  obtain ⟨(⟨j, j'⟩ | ⟨j, j'⟩ | ⟨j, j' | j'⟩), rfl⟩ := (cornerSplit n n' m m').surjective j <;>
  simp [cornerSplit, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_comm]

/-- Conjugating the projection onto the block `n × m` by a Kronecker product gives the Kronecker
product of the conjugates of the first block projections. -/
private theorem conj_fromBlocks_one_zero_kroneckerHom {R : Type*} [CommRing R]
    (g : GL (n ⊕ n') R) (g' : GL (m ⊕ m') R) :
    ((cornerSplit n n' m m').symm.reindexGL R (kroneckerHom (g, g'))).val * fromBlocks 1 0 0 0 *
        ((cornerSplit n n' m m').symm.reindexGL R (kroneckerHom (g, g')))⁻¹.val =
      ((g.val * fromBlocks 1 0 0 0 * g⁻¹.val) ⊗ₖ
        (g'.val * fromBlocks 1 0 0 0 * g'⁻¹.val)).submatrix
          (cornerSplit n n' m m') (cornerSplit n n' m m') := by
  rw [mul_kronecker_mul, mul_kronecker_mul, fromBlocks_one_zero_kronecker, ← map_inv, ← map_inv]
  simp [← submatrix_mul_equiv _ _ _ (cornerSplit n n' m m')]

/-- Entrywise ring homomorphisms commute with reindexed Kronecker products. -/
private theorem unitsMap_reindexGL_kroneckerHom {R S ι κ l : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [Fintype κ] [Fintype l] [DecidableEq ι] [DecidableEq κ] [DecidableEq l]
    (f : R →+* S) (σ : ι × κ ≃ l) (g : GL ι R) (g' : GL κ R) :
    Units.map f.mapMatrix.toMonoidHom (σ.reindexGL R (kroneckerHom (g, g'))) =
      σ.reindexGL S (kroneckerHom (Units.map f.mapMatrix.toMonoidHom g,
        Units.map f.mapMatrix.toMonoidHom g')) := by
  ext; simp

variable {A₁ A₂ Q : Type*} [CommRing A₁] [CommRing A₂] [CommRing Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q}
  {X : GL (n ⊕ n') A₁} {Y : GL (n ⊕ n') A₂} {u : GL n Q} {u' : GL n' Q}
  {X' : GL (m ⊕ m') A₁} {Y' : GL (m ⊕ m') A₂} {v : GL m Q} {v' : GL m' Q}

/-- Kronecker products of changes of basis with transitions `diag(u, u')` and `diag(v, v')` have a
block diagonal transition with first block `u ⊗ v`. -/
private theorem unitsMap_reindexGL_kroneckerHom_eq_mul_fromBlocksGL
    (h : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, u'))
    (h' : Units.map π₁.mapMatrix.toMonoidHom X' =
      Units.map π₂.mapMatrix.toMonoidHom Y' * fromBlocksGL (v, v')) :
    Units.map π₁.mapMatrix.toMonoidHom
        ((cornerSplit n n' m m').symm.reindexGL A₁ (kroneckerHom (X, X'))) =
      Units.map π₂.mapMatrix.toMonoidHom
          ((cornerSplit n n' m m').symm.reindexGL A₂ (kroneckerHom (Y, Y'))) *
        fromBlocksGL (kroneckerHom (u, v),
          fromBlocksGL (kroneckerHom (u, v'), kroneckerHom (u', fromBlocksGL (v, v')))) := by
  rw [unitsMap_reindexGL_kroneckerHom, unitsMap_reindexGL_kroneckerHom, h, h', ← Prod.mk_mul_mk,
    map_mul, map_mul, kroneckerHom_fromBlocksGL]
  congr 1
  ext; simp

/-- The Milnor idempotent of the Kronecker products of two pairs of changes of basis is the
Kronecker product of the two Milnor idempotents. -/
private theorem milnorIdempotent_reindexGL_kroneckerHom
    (h : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, u'))
    (h' : Units.map π₁.mapMatrix.toMonoidHom X' =
      Units.map π₂.mapMatrix.toMonoidHom Y' * fromBlocksGL (v, v')) :
    milnorIdempotent π₁ π₂ (unitsMap_reindexGL_kroneckerHom_eq_mul_fromBlocksGL h h') =
      (milnorIdempotent π₁ π₂ h ⊗ₖ milnorIdempotent π₁ π₂ h').submatrix
        (cornerSplit n n' m m') (cornerSplit n n' m m') := by
  apply matrix_pullback_ext
  · rw [milnorIdempotent_map_fst, conj_fromBlocks_one_zero_kroneckerHom,
      ← milnorIdempotent_map_fst h, ← milnorIdempotent_map_fst h', ← submatrix_map, map_kronecker]
  · rw [milnorIdempotent_map_snd, conj_fromBlocks_one_zero_kroneckerHom,
      ← milnorIdempotent_map_snd h, ← milnorIdempotent_map_snd h', ← submatrix_map, map_kronecker]

end Kronecker

section Product

variable {A₁ A₂ Q : Type*} [CommRing A₁] [CommRing A₂] [CommRing Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} (h : Function.Surjective π₁ ∨ Function.Surjective π₂)

/-- The product of the boundaries of `u` and `v` through the boundary of `u ⊗ v`. -/
private theorem splitK0Equiv_milnorBoundary_mkOfFintype_mul {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (u : GL n Q) (v : GL m Q) :
    KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h (.ofMul (AlgebraicK1.mkOfFintype Q n u))) *
        KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h (.ofMul (AlgebraicK1.mkOfFintype Q m v))) =
      KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h
          (.ofMul (AlgebraicK1.mkOfFintype Q (n × m) (kroneckerHom (u, v))))) -
        Fintype.card m • KZero.splitK0Equiv _
          (milnorBoundary π₁ π₂ h (.ofMul (AlgebraicK1.mkOfFintype Q n u))) -
        Fintype.card n • KZero.splitK0Equiv _
          (milnorBoundary π₁ π₂ h (.ofMul (AlgebraicK1.mkOfFintype Q m v))) := by
  obtain ⟨X, Y, hX⟩ := exists_unitsMap_eq_mul_fromBlocksGL_inv h u
  obtain ⟨X', Y', hX'⟩ := exists_unitsMap_eq_mul_fromBlocksGL_inv h v
  have hE := KZero.splitK0Equiv_toKZero_mk_kronecker (isIdempotentElem_milnorIdempotent hX)
    (isIdempotentElem_milnorIdempotent hX')
  rw [← mk_submatrix_equiv _ _ (cornerSplit n n m m), mk_congr_matrix _
    (isIdempotentElem_milnorIdempotent (unitsMap_reindexGL_kroneckerHom_eq_mul_fromBlocksGL hX hX'))
    (milnorIdempotent_reindexGL_kroneckerHom hX hX').symm] at hE
  rw [milnorBoundary_mkOfFintype_eq_sub h hX, milnorBoundary_mkOfFintype_eq_sub h hX',
    milnorBoundary_mkOfFintype_eq_sub h
      (unitsMap_reindexGL_kroneckerHom_eq_mul_fromBlocksGL hX hX')]
  simp only [map_sub, hE, KZero.splitK0Equiv_toKZero_mk_one, Fintype.card_prod, nsmul_eq_mul,
    Nat.cast_mul]
  ring

/-- **The product of two boundary classes is zero** in `K₀` of the fibre product of a Milnor square
of commutative rings. -/
theorem splitK0Equiv_milnorBoundary_mul_eq_zero (x y : Additive (AlgebraicK1 Q)) :
    KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h x) *
      KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h y) = 0 := by
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨y, rfl⟩ := Additive.ofMul.surjective y
  obtain ⟨k, u, rfl⟩ := AlgebraicK1.exists_mk x
  obtain ⟨l, v, rfl⟩ := AlgebraicK1.exists_mk y
  rw [← AlgebraicK1.mkOfFintype_fin, ← AlgebraicK1.mkOfFintype_fin]
  -- The cases `v = 1` and `u = 1` of the product formula.
  have hu := splitK0Equiv_milnorBoundary_mkOfFintype_mul h u (1 : GL (Fin l) Q)
  have hv := splitK0Equiv_milnorBoundary_mkOfFintype_mul h (1 : GL (Fin k) Q) v
  simp only [map_one, ofMul_one, map_zero, mul_zero, zero_mul, smul_zero, sub_zero] at hu hv
  have huv : kroneckerHom (u, v) = kroneckerHom (u, 1) * kroneckerHom (1, v) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [splitK0Equiv_milnorBoundary_mkOfFintype_mul, huv, map_mul, ofMul_mul, map_add, map_add,
    ← sub_eq_zero.1 hu.symm, ← sub_eq_zero.1 hv.symm]
  abel

end Product

universe w

/-- **The kernel of restriction to the endpoints of a Milnor square has square zero.** In `K₀` of
the fibre product of a Milnor square of commutative rings, the product of two classes that vanish
over both endpoints is zero. -/
theorem mul_eq_zero_of_finiteProjectiveModulesSplitK0Extend_eq_zero
    {A₁ A₂ : Type w} {Q : Type*} [CommRing A₁] [CommRing A₂] [CommRing Q]
    {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} (h : Function.Surjective π₁ ∨ Function.Surjective π₂)
    {x y : SplitK0.{w} (finiteProjectiveModules (π₁.pullback π₂)).FullSubcategory}
    (hx₁ : (π₁.pullbackFst π₂).finiteProjectiveModulesSplitK0Extend x = 0)
    (hx₂ : (π₁.pullbackSnd π₂).finiteProjectiveModulesSplitK0Extend x = 0)
    (hy₁ : (π₁.pullbackFst π₂).finiteProjectiveModulesSplitK0Extend y = 0)
    (hy₂ : (π₁.pullbackSnd π₂).finiteProjectiveModulesSplitK0Extend y = 0) : x * y = 0 := by
  have key {z : SplitK0.{w} (finiteProjectiveModules (π₁.pullback π₂)).FullSubcategory}
      (hz₁ : (π₁.pullbackFst π₂).finiteProjectiveModulesSplitK0Extend z = 0)
      (hz₂ : (π₁.pullbackSnd π₂).finiteProjectiveModulesSplitK0Extend z = 0) :
      ∃ t, KZero.splitK0Equiv _ (milnorBoundary π₁ π₂ h t) = z := by
    have hz : (KZero.splitK0Equiv _).symm z ∈ (milnorBoundary π₁ π₂ h).range := by
      rw [← ker_prod_map_eq_range_milnorBoundary, AddMonoidHom.mem_ker, AddMonoidHom.prod_apply,
        KZero.map_splitK0Equiv_symm, KZero.map_splitK0Equiv_symm,
        ← finiteProjectiveModulesSplitK0Extend_apply, ← finiteProjectiveModulesSplitK0Extend_apply,
        hz₁, hz₂, map_zero, map_zero, Prod.mk_zero_zero]
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, by rw [ht, AddEquiv.apply_symm_apply]⟩
  obtain ⟨s, rfl⟩ := key hx₁ hx₂
  obtain ⟨t, rfl⟩ := key hy₁ hy₂
  exact splitK0Equiv_milnorBoundary_mul_eq_zero h s t

end RingHom
