/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Split quadratic forms over a ring with involution

Let `R` be a ring with involution and `ε = ±1`. A split `ε`-quadratic form on the based free left
module `R^n` of row vectors is a square matrix `ψ`, taken up to the relation
`ψ ∼ ψ + χ - ε χᴴ`. It has a symmetrization `λ = ψ + ε ψᴴ` and a quadratic refinement
`μ(x) = x ψ x*` with values in `R ⧸ {a - ε a*}`. This file defines the relation and the quadratic
refinement, and proves that the pair `(λ, μ)` determines `ψ` up to the relation: the invariants
`(λ, μ)` of Wall distinguish split forms up to the relation.

For an additive group `M` with involution, `TauCeti.minFormParameter M ε` is the subgroup
`{a - ε a*}` of `M`. The relation on square matrices is the additive congruence
`QuotientAddGroup.con` of the subgroup `minFormParameter (Matrix n n R) ε` of matrices
`χ - ε χᴴ`, so it is an equivalence relation compatible with addition and negation. The target
`R ⧸ {a - ε a*}` of the quadratic refinement is identified with the quadratic form parameter of the
involution `a ↦ ε a*` in `TauCeti.Algebra.LTheory.QuadraticRel.FormParameter`.

## Main definitions

* `TauCeti.minFormParameter`: the additive subgroup `{a - ε a*}` of an additive group with
  involution.
* `TauCeti.QuadraticRel`: the relation `ψ ∼ ψ + χ - ε χᴴ`.
* `Matrix.splitQuadraticRefinement`: the quadratic refinement `x ↦ x ψ x*`.
* `TauCeti.hyperbolicMatrix`: the hyperbolic split form `(0 1; 0 0)` on `R^r ⊕ R^r`.

## Main results

* `TauCeti.quadraticRel_iff`: two matrices are related exactly when they have the same
  symmetrization and the same quadratic refinement.
* `TauCeti.quadraticRel_mul_mul_conjTranspose_iff`: an invertible change of basis can be moved to
  the other side of the relation as its inverse.
* `Matrix.splitQuadraticRefinement_add_right`, `Matrix.splitQuadraticRefinement_smul_right`: the
  quadratic refinement is a quadratic refinement of the symmetrization `λ = ψ + ε ψᴴ`,
  `μ(x + y) = μ(x) + μ(y) + [λ(x, y)]` and `μ(r x) = [r (x ψ x*) r*]`.
* `Matrix.splitQuadraticRefinement_zero_right`, `Matrix.splitQuadraticRefinement_neg_right`:
  `μ(0) = 0` and `μ(-x) = μ(x)`.
* `Matrix.splitQuadraticRefinement_zero_left`, `Matrix.splitQuadraticRefinement_add_left`: the
  quadratic refinement of the zero matrix and of a sum of matrices.
* `Matrix.splitQuadraticRefinement_neg_left`, `Matrix.splitQuadraticRefinement_submatrix_equiv`,
  `Matrix.splitQuadraticRefinement_fromBlocks_zero`,
  `Matrix.splitQuadraticRefinement_fromBlocks_zero_one_zero_zero`: the quadratic refinement of
  `-ψ`, of a relabelling, of a block sum and of the hyperbolic matrix `(0 1; 0 0)`.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5, where forms are given
  by their intersection and self-intersection forms `(λ, μ)`.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), Proposition 11.9.
-/

public section

open Matrix

namespace TauCeti

/-- The minimal form parameter `{a - ε a*}` of an additive group with involution. -/
def minFormParameter (M : Type*) [AddCommGroup M] [StarAddMonoid M] (ε : ℤˣ) : AddSubgroup M :=
  (AddMonoidHom.id M - (ε : ℤ) • (starAddEquiv : M ≃+ M).toAddMonoidHom).range

/-- Membership in the minimal form parameter. -/
theorem mem_minFormParameter {M : Type*} [AddCommGroup M] [StarAddMonoid M] {ε : ℤˣ} {a : M} :
    a ∈ minFormParameter M ε ↔ ∃ b : M, b - (ε : ℤ) • star b = a :=
  Iff.rfl

section Additive

variable {R : Type*} [AddCommGroup R] [StarAddMonoid R] {ε : ℤˣ} {m n : Type*}

/-- Two square matrices represent the same split `ε`-quadratic form, `ψ ∼ ψ'`, when
`ψ' = ψ + χ - ε χᴴ` for some matrix `χ`. This is the additive congruence of the subgroup
`minFormParameter (Matrix n n R) ε` of the matrices `χ - ε χᴴ`. -/
def QuadraticRel (ε : ℤˣ) (ψ ψ' : Matrix n n R) : Prop :=
  QuotientAddGroup.con (minFormParameter (Matrix n n R) ε) ψ ψ'

/-- The defining property of `TauCeti.QuadraticRel`. -/
theorem quadraticRel_def {ψ ψ' : Matrix n n R} :
    QuadraticRel ε ψ ψ' ↔ ∃ χ : Matrix n n R, ψ' = ψ + χ - (ε : ℤ) • χᴴ := by
  rw [QuadraticRel, QuotientAddGroup.con, AddCon.rel_mk, QuotientAddGroup.leftRel_apply,
    mem_minFormParameter]
  refine exists_congr fun χ => ?_
  rw [star_eq_conjTranspose, eq_comm, neg_add_eq_iff_eq_add, add_sub_assoc]

namespace QuadraticRel

variable {ψ ψ' ψ'' φ φ' : Matrix n n R}

/-- The relation on split quadratic forms is reflexive. -/
@[refl]
protected theorem refl (ε : ℤˣ) (ψ : Matrix n n R) : QuadraticRel ε ψ ψ :=
  AddCon.refl _ ψ

/-- The relation on split quadratic forms is symmetric. -/
@[symm]
protected theorem symm (h : QuadraticRel ε ψ ψ') : QuadraticRel ε ψ' ψ :=
  AddCon.symm _ h

/-- The relation on split quadratic forms is transitive. -/
@[trans]
protected theorem trans (h : QuadraticRel ε ψ ψ') (h' : QuadraticRel ε ψ' ψ'') :
    QuadraticRel ε ψ ψ'' :=
  AddCon.trans _ h h'

/-- The relation on split quadratic forms is compatible with addition. -/
protected theorem add (h : QuadraticRel ε ψ ψ') (h' : QuadraticRel ε φ φ') :
    QuadraticRel ε (ψ + φ) (ψ' + φ') :=
  AddCon.add _ h h'

/-- The relation on split quadratic forms is compatible with negation. -/
protected theorem neg (h : QuadraticRel ε ψ ψ') : QuadraticRel ε (-ψ) (-ψ') :=
  AddCon.neg _ h

/-- The relation on split quadratic forms is preserved by the pullback along an index map `f`,
`ψ ↦ ψ.submatrix f f`. -/
protected theorem submatrix (h : QuadraticRel ε ψ ψ') (f : m → n) :
    QuadraticRel ε (ψ.submatrix f f) (ψ'.submatrix f f) := by
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 h
  refine quadraticRel_def.2 ⟨χ.submatrix f f, Matrix.ext fun i j => ?_⟩
  simp

/-- The relation on split quadratic forms is compatible with block sums. -/
protected theorem fromBlocks {φ φ' : Matrix m m R} (h : QuadraticRel ε ψ ψ')
    (h' : QuadraticRel ε φ φ') :
    QuadraticRel ε (fromBlocks ψ 0 0 φ) (fromBlocks ψ' 0 0 φ') := by
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 h
  obtain ⟨χ', rfl⟩ := quadraticRel_def.1 h'
  refine quadraticRel_def.2 ⟨Matrix.fromBlocks χ 0 0 χ', ?_⟩
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- Related matrices have the same symmetrization `ψ + ε ψᴴ`. -/
@[grind →]
theorem add_zsmul_conjTranspose_eq (h : QuadraticRel ε ψ ψ') :
    ψ + (ε : ℤ) • ψᴴ = ψ' + (ε : ℤ) • ψ'ᴴ := by
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 h
  have hε : (ε : ℤ) * (ε : ℤ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_zsmul, conjTranspose_conjTranspose,
    smul_sub, smul_add, smul_smul, hε, one_smul]
  abel

end QuadraticRel

end Additive

section Ring

variable {R : Type*} [NonUnitalRing R] [StarRing R] {ε : ℤˣ} {m n : Type*}

/-- The relation on split quadratic forms is preserved by the pullback `ψ ↦ A ψ Aᴴ` along a matrix
`A`. -/
protected theorem QuadraticRel.mul_mul_conjTranspose [Fintype n] {ψ ψ' : Matrix n n R}
    (h : QuadraticRel ε ψ ψ') (A : Matrix m n R) :
    QuadraticRel ε (A * ψ * Aᴴ) (A * ψ' * Aᴴ) := by
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 h
  refine quadraticRel_def.2 ⟨A * χ * Aᴴ, ?_⟩
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end Ring

/-- **Moving a change of basis across the relation**: an invertible change of basis relating two
split forms can be moved to the other side as its inverse. -/
theorem quadraticRel_mul_mul_conjTranspose_iff {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ}
    {n : Type*} [Fintype n] [DecidableEq n] {A : GL n R} {φ ψ : Matrix n n R} :
    QuadraticRel ε ((A : Matrix n n R) * φ * (A : Matrix n n R)ᴴ) ψ ↔
      QuadraticRel ε φ
        (((A⁻¹ : GL n R) : Matrix n n R) * ψ * ((A⁻¹ : GL n R) : Matrix n n R)ᴴ) := by
  have cancel (B : GL n R) (χ : Matrix n n R) :
      ((B⁻¹ : GL n R) : Matrix n n R) * ((B : Matrix n n R) * χ * (B : Matrix n n R)ᴴ) *
        ((B⁻¹ : GL n R) : Matrix n n R)ᴴ = χ :=
    mul_mul_mul_conjTranspose_mul_conjTranspose_of_mul_eq_one B.inv_mul χ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.mul_mul_conjTranspose ((A⁻¹ : GL n R) : Matrix n n R)
    rwa [cancel] at h'
  · have h' := h.mul_mul_conjTranspose ((A⁻¹⁻¹ : GL n R) : Matrix n n R)
    rwa [cancel, inv_inv] at h'

end TauCeti

namespace Matrix

open TauCeti

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R] [StarRing R] {ε : ℤˣ} {m n : Type*} [Fintype n]

/-- The quadratic refinement `μ(x) = x ψ x*` of the split `ε`-quadratic form `ψ`, evaluated on a
row vector `x`. -/
def splitQuadraticRefinement (ε : ℤˣ) (ψ : Matrix n n R) (x : n → R) : R ⧸ minFormParameter R ε :=
  QuotientAddGroup.mk (x ⬝ᵥ ψ *ᵥ star x)

/-- The quadratic refinement is the class of `x ψ x*` modulo the minimal form parameter. -/
theorem splitQuadraticRefinement_apply (ψ : Matrix n n R) (x : n → R) :
    ψ.splitQuadraticRefinement ε x = QuotientAddGroup.mk (x ⬝ᵥ ψ *ᵥ star x) :=
  (rfl)

/-- The quadratic refinement of the pullback `A ψ Aᴴ` along a matrix `A` is the pullback of the
quadratic refinement: `μ_{A ψ Aᴴ}(x) = μ_ψ(x A)`. -/
theorem splitQuadraticRefinement_mul_mul_conjTranspose [Fintype m] (ψ : Matrix n n R)
    (A : Matrix m n R) (x : m → R) :
    (A * ψ * Aᴴ).splitQuadraticRefinement ε x = ψ.splitQuadraticRefinement ε (x ᵥ* A) := by
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply, star_vecMul, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec]

/-- **The quadratic refinement refines the symmetrization**:
`μ(x + y) = μ(x) + μ(y) + [λ(x, y)]` for `λ = ψ + ε ψᴴ`. -/
theorem splitQuadraticRefinement_add_right (ψ : Matrix n n R) (x y : n → R) :
    ψ.splitQuadraticRefinement ε (x + y) =
      ψ.splitQuadraticRefinement ε x + ψ.splitQuadraticRefinement ε y +
        QuotientAddGroup.mk (x ⬝ᵥ (ψ + (ε : ℤ) • ψᴴ) *ᵥ star y) := by
  simp only [splitQuadraticRefinement_apply, ← QuotientAddGroup.mk_add]
  rw [QuotientAddGroup.eq_iff_sub_mem, mem_minFormParameter]
  refine ⟨y ⬝ᵥ ψ *ᵥ star x, ?_⟩
  rw [dotProduct_add_zsmul_conjTranspose_mulVec_star]
  simp only [star_add, mulVec_add, dotProduct_add, add_dotProduct]
  abel

/-- The quadratic refinement is quadratic for the left scalar action on row vectors:
`μ(r x) = [r (x ψ x*) r*]`. -/
theorem splitQuadraticRefinement_smul_right (ψ : Matrix n n R) (r : R) (x : n → R) :
    ψ.splitQuadraticRefinement ε (r • x) =
      QuotientAddGroup.mk (r * (x ⬝ᵥ ψ *ᵥ star x) * star r) := by
  rw [splitQuadraticRefinement_apply]
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The quadratic refinement vanishes on the zero vector. -/
@[simp]
theorem splitQuadraticRefinement_zero_right (ψ : Matrix n n R) :
    ψ.splitQuadraticRefinement ε 0 = 0 := by
  rw [splitQuadraticRefinement_apply, zero_dotProduct, QuotientAddGroup.mk_zero]

/-- The quadratic refinement is even: `μ(-x) = μ(x)`. -/
@[simp]
theorem splitQuadraticRefinement_neg_right (ψ : Matrix n n R) (x : n → R) :
    ψ.splitQuadraticRefinement ε (-x) = ψ.splitQuadraticRefinement ε x := by
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply, star_neg, mulVec_neg,
    neg_dotProduct, dotProduct_neg, neg_neg]

/-- The quadratic refinement of the zero matrix vanishes. -/
@[simp]
theorem splitQuadraticRefinement_zero_left (x : n → R) :
    (0 : Matrix n n R).splitQuadraticRefinement ε x = 0 := by
  rw [splitQuadraticRefinement_apply, zero_mulVec, dotProduct_zero, QuotientAddGroup.mk_zero]

/-- The quadratic refinement is additive in the matrix: `μ_{ψ + φ}(x) = μ_ψ(x) + μ_φ(x)`. -/
theorem splitQuadraticRefinement_add_left (ψ φ : Matrix n n R) (x : n → R) :
    (ψ + φ).splitQuadraticRefinement ε x =
      ψ.splitQuadraticRefinement ε x + φ.splitQuadraticRefinement ε x := by
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply,
    splitQuadraticRefinement_apply, add_mulVec, dotProduct_add, QuotientAddGroup.mk_add]

/-- The quadratic refinement of `-ψ` is the negative of the quadratic refinement of `ψ`. -/
@[simp]
theorem splitQuadraticRefinement_neg_left (ψ : Matrix n n R) (x : n → R) :
    (-ψ).splitQuadraticRefinement ε x = -ψ.splitQuadraticRefinement ε x := by
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply, neg_mulVec, dotProduct_neg,
    QuotientAddGroup.mk_neg]

/-- Relabelling the basis along an equivalence `e` relabels the row vector:
`μ_{ψ ∘ (e × e)}(x) = μ_ψ(x ∘ e⁻¹)`. -/
@[simp]
theorem splitQuadraticRefinement_submatrix_equiv [Fintype m] (ψ : Matrix n n R) (e : m ≃ n)
    (x : m → R) :
    (ψ.submatrix e e).splitQuadraticRefinement ε x =
      ψ.splitQuadraticRefinement ε (x ∘ e.symm) := by
  have hstar : star x ∘ e.symm = star (x ∘ e.symm) := rfl
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply, submatrix_mulVec_equiv, hstar,
    ← comp_equiv_symm_dotProduct]

/-- The quadratic refinement of a block diagonal matrix is the sum of the refinements of the
blocks: `μ_{ψ ⊕ φ}(x, y) = μ_ψ(x) + μ_φ(y)`. -/
@[simp]
theorem splitQuadraticRefinement_fromBlocks_zero [Fintype m] (ψ : Matrix m m R)
    (φ : Matrix n n R) (x : m → R) (y : n → R) :
    (fromBlocks ψ 0 0 φ).splitQuadraticRefinement ε (Sum.elim x y) =
      ψ.splitQuadraticRefinement ε x + φ.splitQuadraticRefinement ε y := by
  simp only [splitQuadraticRefinement_apply, ← QuotientAddGroup.mk_add, Function.star_sumElim,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]

end NonUnitalRing

/-- The quadratic refinement of the hyperbolic matrix `(0 1; 0 0)` at `(x, y)` is the class of
`x ⬝ᵥ star y`. -/
@[simp]
theorem splitQuadraticRefinement_fromBlocks_zero_one_zero_zero {R : Type*} [Ring R] [StarRing R]
    {ε : ℤˣ} {n : Type*} [Fintype n] [DecidableEq n] (x y : n → R) :
    (fromBlocks 0 1 0 0 : Matrix (n ⊕ n) (n ⊕ n) R).splitQuadraticRefinement ε (Sum.elim x y) =
      QuotientAddGroup.mk (x ⬝ᵥ star y) := by
  simp only [splitQuadraticRefinement_apply, Function.star_sumElim, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, one_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, dotProduct_zero]

/-- The quadratic refinement of a basis vector is the class of the diagonal entry. -/
@[simp]
theorem splitQuadraticRefinement_single {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {n : Type*}
    [Fintype n] [DecidableEq n] (ψ : Matrix n n R) (i : n) :
    ψ.splitQuadraticRefinement ε (Pi.single i 1) = QuotientAddGroup.mk (ψ i i) := by
  rw [splitQuadraticRefinement_apply, ← Pi.single_star, star_one, mulVec_single_one,
    single_one_dotProduct, col_apply]

end Matrix

namespace TauCeti

/-- Related matrices have the same quadratic refinement. -/
theorem QuadraticRel.splitQuadraticRefinement_eq {R : Type*} [NonUnitalRing R] [StarRing R]
    {ε : ℤˣ} {n : Type*} [Fintype n] {ψ ψ' : Matrix n n R} (h : QuadraticRel ε ψ ψ')
    (x : n → R) : ψ.splitQuadraticRefinement ε x = ψ'.splitQuadraticRefinement ε x := by
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 h
  have hstar : star (x ⬝ᵥ χ *ᵥ star x) = x ⬝ᵥ χᴴ *ᵥ star x := star_dotProduct_mulVec_star χ x x
  rw [splitQuadraticRefinement_apply, splitQuadraticRefinement_apply, eq_comm,
    QuotientAddGroup.eq_iff_sub_mem, mem_minFormParameter]
  refine ⟨x ⬝ᵥ χ *ᵥ star x, ?_⟩
  simp only [hstar, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul]
  abel

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {n : Type*} [Fintype n]

/-- **Split forms are determined by their symmetrization and quadratic refinement**: two matrices
represent the same split `ε`-quadratic form exactly when they have the same symmetrization and the
same quadratic refinement. -/
theorem quadraticRel_iff {ψ ψ' : Matrix n n R} :
    QuadraticRel ε ψ ψ' ↔ ψ + (ε : ℤ) • ψᴴ = ψ' + (ε : ℤ) • ψ'ᴴ ∧
      ∀ x, ψ.splitQuadraticRefinement ε x = ψ'.splitQuadraticRefinement ε x := by
  refine ⟨fun h => ⟨h.add_zsmul_conjTranspose_eq, h.splitQuadraticRefinement_eq⟩,
    fun ⟨hs, hq⟩ => ?_⟩
  classical
  have hdiag (i : n) : ∃ a : R, a - (ε : ℤ) • star a = ψ' i i - ψ i i := by
    have h := hq (Pi.single i 1)
    rw [splitQuadraticRefinement_single, splitQuadraticRefinement_single, eq_comm,
      QuotientAddGroup.eq_iff_sub_mem] at h
    exact mem_minFormParameter.1 h
  choose a ha using hdiag
  have hoff (i j : n) : ψ' i j - ψ i j = -((ε : ℤ) • star (ψ' j i - ψ j i)) := by
    have h := congrFun₂ hs i j
    simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply] at h
    rw [star_sub, smul_sub, neg_sub, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  let e := Fintype.equivFin n
  refine quadraticRel_def.2
    ⟨Matrix.of fun i j => if i = j then a i else if e i < e j then ψ' i j - ψ i j else 0, ?_⟩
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
