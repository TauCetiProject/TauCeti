/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Abel

/-!
# Split quadratic forms over a ring with involution

Let `R` be a ring with involution and `ε = ±1`. A split `ε`-quadratic form on the based free left
module `R^n` of row vectors is a square matrix `ψ`, taken up to the relation
`ψ ∼ ψ + χ - ε χᴴ`. It has a symmetrization `λ = ψ + ε ψᴴ` and a quadratic refinement
`μ(x) = x ψ x*` with values in `R ⧸ {a - ε a*}`. This file defines the relation and the quadratic
refinement, and proves that the pair `(λ, μ)` determines `ψ` up to the relation, so that split forms
recover the quadratic forms `(λ, μ)` of Wall.

## Main definitions

* `TauCeti.QuadraticRel`: the relation `ψ ∼ ψ + χ - ε χᴴ`.
* `TauCeti.minFormParameter`: the additive subgroup `{a - ε a*}` of `R`.
* `TauCeti.quadraticRefinement`: the quadratic refinement `x ↦ x ψ x*`.
* `TauCeti.hyperbolicMatrix`: the hyperbolic split form `(0 1; 0 0)` on `R^r ⊕ R^r`.

## Main results

* `TauCeti.quadraticRel_iff`: two matrices are related exactly when they have the same
  symmetrization and the same quadratic refinement.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5, Theorem 5.2.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), Proposition 11.9.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {l m n : Type*}

/-- Two square matrices represent the same split `ε`-quadratic form, `ψ ∼ ψ'`, when
`ψ' = ψ + χ - ε χᴴ` for some matrix `χ`. -/
def QuadraticRel (ε : ℤˣ) (ψ ψ' : Matrix n n R) : Prop :=
  ∃ χ : Matrix n n R, ψ' = ψ + χ - (ε : ℤ) • χᴴ

/-- The defining property of `TauCeti.QuadraticRel`. -/
theorem quadraticRel_def {ψ ψ' : Matrix n n R} :
    QuadraticRel ε ψ ψ' ↔ ∃ χ : Matrix n n R, ψ' = ψ + χ - (ε : ℤ) • χᴴ :=
  Iff.rfl

namespace QuadraticRel

variable {ψ ψ' ψ'' φ φ' : Matrix n n R}

/-- The relation on split quadratic forms is reflexive. -/
@[refl]
protected theorem refl (ε : ℤˣ) (ψ : Matrix n n R) : QuadraticRel ε ψ ψ :=
  ⟨0, by simp⟩

/-- The relation on split quadratic forms is symmetric. -/
@[symm]
protected theorem symm (h : QuadraticRel ε ψ ψ') : QuadraticRel ε ψ' ψ := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨-χ, ?_⟩
  rw [conjTranspose_neg, smul_neg]
  abel

/-- The relation on split quadratic forms is transitive. -/
@[trans]
protected theorem trans (h : QuadraticRel ε ψ ψ') (h' : QuadraticRel ε ψ' ψ'') :
    QuadraticRel ε ψ ψ'' := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨χ + χ', ?_⟩
  rw [conjTranspose_add, smul_add]
  abel

/-- The relation on split quadratic forms is compatible with addition. -/
protected theorem add (h : QuadraticRel ε ψ ψ') (h' : QuadraticRel ε φ φ') :
    QuadraticRel ε (ψ + φ) (ψ' + φ') := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨χ + χ', ?_⟩
  rw [conjTranspose_add, smul_add]
  abel

/-- The relation on split quadratic forms is compatible with negation. -/
protected theorem neg (h : QuadraticRel ε ψ ψ') : QuadraticRel ε (-ψ) (-ψ') := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨-χ, ?_⟩
  rw [conjTranspose_neg, smul_neg]
  abel

/-- The relation on split quadratic forms is preserved by the change of basis
`ψ ↦ A ψ Aᴴ`. -/
protected theorem mul_mul_conjTranspose [Fintype n] (h : QuadraticRel ε ψ ψ')
    (A : Matrix m n R) : QuadraticRel ε (A * ψ * Aᴴ) (A * ψ' * Aᴴ) := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨A * χ * Aᴴ, ?_⟩
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc A χᴴ]

/-- The relation on split quadratic forms is preserved by relabelling the basis. -/
protected theorem submatrix (h : QuadraticRel ε ψ ψ') (f : m → n) :
    QuadraticRel ε (ψ.submatrix f f) (ψ'.submatrix f f) := by
  obtain ⟨χ, rfl⟩ := h
  exact ⟨χ.submatrix f f, rfl⟩

/-- The relation on split quadratic forms is compatible with block sums. -/
protected theorem fromBlocks {φ φ' : Matrix m m R} (h : QuadraticRel ε ψ ψ')
    (h' : QuadraticRel ε φ φ') :
    QuadraticRel ε (fromBlocks ψ 0 0 φ) (fromBlocks ψ' 0 0 φ') := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨Matrix.fromBlocks χ 0 0 χ', ?_⟩
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- Related matrices have the same symmetrization `ψ + ε ψᴴ`. -/
theorem add_smul_conjTranspose_eq (h : QuadraticRel ε ψ ψ') :
    ψ + (ε : ℤ) • ψᴴ = ψ' + (ε : ℤ) • ψ'ᴴ := by
  obtain ⟨χ, rfl⟩ := h
  have hε : (ε : ℤ) * (ε : ℤ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [conjTranspose_sub, conjTranspose_add, conjTranspose_zsmul, conjTranspose_conjTranspose,
    smul_sub, smul_add, smul_smul, hε, one_smul]
  abel

end QuadraticRel

/-- The minimal form parameter `{a - ε a*}` of a ring with involution. -/
def minFormParameter (R : Type*) [Ring R] [StarRing R] (ε : ℤˣ) : AddSubgroup R :=
  (AddMonoidHom.id R - (ε : ℤ) • (starAddEquiv : R ≃+ R).toAddMonoidHom).range

/-- Membership in the minimal form parameter. -/
theorem mem_minFormParameter {a : R} :
    a ∈ minFormParameter R ε ↔ ∃ b : R, b - (ε : ℤ) • star b = a :=
  Iff.rfl

variable [Fintype n]

/-- The quadratic refinement `μ(x) = x ψ x*` of the split `ε`-quadratic form `ψ`, evaluated on a
row vector `x`. -/
def quadraticRefinement (ε : ℤˣ) (ψ : Matrix n n R) (x : n → R) : R ⧸ minFormParameter R ε :=
  QuotientAddGroup.mk (x ⬝ᵥ ψ *ᵥ star x)

/-- The quadratic refinement is the class of `x ψ x*` modulo the minimal form parameter. -/
theorem quadraticRefinement_apply (ψ : Matrix n n R) (x : n → R) :
    quadraticRefinement ε ψ x = QuotientAddGroup.mk (x ⬝ᵥ ψ *ᵥ star x) :=
  (rfl)

/-- Related matrices have the same quadratic refinement. -/
theorem QuadraticRel.quadraticRefinement_eq {ψ ψ' : Matrix n n R} (h : QuadraticRel ε ψ ψ')
    (x : n → R) : quadraticRefinement ε ψ x = quadraticRefinement ε ψ' x := by
  obtain ⟨χ, rfl⟩ := h
  have hstar : star (x ⬝ᵥ χ *ᵥ star x) = x ⬝ᵥ χᴴ *ᵥ star x := by
    rw [← star_dotProduct_star, star_mulVec, star_star, ← dotProduct_mulVec]
  rw [quadraticRefinement_apply, quadraticRefinement_apply, eq_comm,
    QuotientAddGroup.eq_iff_sub_mem, mem_minFormParameter]
  refine ⟨x ⬝ᵥ χ *ᵥ star x, ?_⟩
  rw [hstar, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul]
  abel

/-- A change of basis pulls back the quadratic refinement: `μ_{A ψ Aᴴ}(x) = μ_ψ(x A)`. -/
theorem quadraticRefinement_mul_mul_conjTranspose [Fintype m] (ψ : Matrix n n R)
    (A : Matrix m n R) (x : m → R) :
    quadraticRefinement ε (A * ψ * Aᴴ) x = quadraticRefinement ε ψ (x ᵥ* A) := by
  rw [quadraticRefinement_apply, quadraticRefinement_apply, star_vecMul, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec]

/-- The quadratic refinement of a basis vector is the class of the diagonal entry. -/
theorem quadraticRefinement_single [DecidableEq n] (ψ : Matrix n n R) (i : n) :
    quadraticRefinement ε ψ (Pi.single i 1) = QuotientAddGroup.mk (ψ i i) := by
  rw [quadraticRefinement_apply, ← Pi.single_star, star_one, mulVec_single_one,
    single_one_dotProduct, col_apply]

/-- **Wall's Theorem 5.2**: two matrices represent the same split `ε`-quadratic form exactly when
they have the same symmetrization and the same quadratic refinement. -/
theorem quadraticRel_iff {ψ ψ' : Matrix n n R} :
    QuadraticRel ε ψ ψ' ↔ ψ + (ε : ℤ) • ψᴴ = ψ' + (ε : ℤ) • ψ'ᴴ ∧
      ∀ x, quadraticRefinement ε ψ x = quadraticRefinement ε ψ' x := by
  refine ⟨fun h => ⟨h.add_smul_conjTranspose_eq, h.quadraticRefinement_eq⟩, fun ⟨hs, hq⟩ => ?_⟩
  classical
  have hdiag (i : n) : ∃ a : R, a - (ε : ℤ) • star a = ψ' i i - ψ i i := by
    have h := hq (Pi.single i 1)
    rw [quadraticRefinement_single, quadraticRefinement_single, eq_comm,
      QuotientAddGroup.eq_iff_sub_mem] at h
    exact mem_minFormParameter.1 h
  choose a ha using hdiag
  have hoff (i j : n) : ψ' i j - ψ i j = -((ε : ℤ) • star (ψ' j i - ψ j i)) := by
    have h := congrFun₂ hs i j
    simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply] at h
    rw [star_sub, smul_sub, neg_sub, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  let e := Fintype.equivFin n
  refine ⟨Matrix.of fun i j => if i = j then a i else if e i < e j then ψ' i j - ψ i j else 0, ?_⟩
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, add_sub_assoc,
    ← sub_eq_iff_eq_add']
  rcases eq_or_ne i j with rfl | hij
  · simpa using (ha i).symm
  rcases lt_or_gt_of_ne (e.injective.ne hij) with hlt | hlt
  · simp [hij, hij.symm, hlt, hlt.not_gt]
  · simpa [hij, hij.symm, hlt, hlt.not_gt] using hoff i j

/-- The hyperbolic split form `(0 1; 0 0)` of rank `2r`. -/
def hyperbolicMatrix (R : Type*) [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r + r)) (Fin (r + r)) R :=
  (Matrix.fromBlocks 0 1 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The hyperbolic split form is the block matrix `(0 1; 0 0)`, relabelled along
`Fin r ⊕ Fin r ≃ Fin (r + r)`. -/
theorem hyperbolicMatrix_eq_submatrix (R : Type*) [Zero R] [One R] (r : ℕ) :
    hyperbolicMatrix R r =
      (Matrix.fromBlocks 0 1 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  (rfl)

end TauCeti
