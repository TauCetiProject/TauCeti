/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.QuadraticRel
public import TauCeti.Algebra.LTheory.Simple.GL
public import TauCeti.Data.Matrix.Block
public import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Simple isometries of split quadratic forms

Two split `ε`-quadratic forms, given by square matrices `ψ` and `φ` over a ring with involution
with decoration `X`, are `X`-simply isometric when a relabelling of the basis followed by an
`X`-simple change of basis turns `φ` into `ψ`. This file sets up this equivalence relation for
matrices over arbitrary finite index types, together with block sums and negation, and proves the
normal form which underlies Wall's Lemmas 5.3 and 5.4: a form `ψ` on `R^k ⊕ R^k` whose first
summand is isotropic and pairs `X`-simply with the second summand is `X`-simply isometric to the
hyperbolic form `(0 1; 0 0)`.

## Main definitions

* `TauCeti.IsSimplyIsometric`: the `X`-simple isometry of split quadratic forms.

## Main results

* `TauCeti.IsSimplyIsometric.card_eq`: simply isometric forms have the same rank.
* `TauCeti.isSimplyIsometric_iff_exists_quadraticRel`: for forms on the same index type, the
  relabelling can be absorbed into the simple change of basis.
* `Matrix.isSimplyIsometric_fromBlocks_comm`, `Matrix.isSimplyIsometric_fromBlocks_assoc`: the
  block sum is commutative and associative up to simple isometry.
* `TauCeti.isSimplyIsometric_fromBlocks_hyperbolic`: the block sum of two hyperbolic forms is
  hyperbolic.
* `TauCeti.isSimplyIsometric_neg_fromBlocks_zero_one_zero_zero`: the negative of the hyperbolic
  form is hyperbolic.
* `TauCeti.exists_quadraticRel_hyperbolic`, `TauCeti.isSimplyIsometric_hyperbolic`: a form with a
  based lagrangian in block form is hyperbolic, by a simple change of basis fixing the lagrangian.
* `TauCeti.isSimplyIsometric_fromBlocks_neg`: the sum of a simple form and its negative is
  hyperbolic.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5, Lemmas 5.3 and 5.4.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), Proposition 11.56.
* The treatment of lagrangians follows `Novikov/WallSurgery/LGroup` in
  <https://github.com/FireflySentinel/novikov-conjecture>, restated here for matrices over an
  arbitrary ring with involution: a lagrangian is given by the first half of a simple basis, and
  isometries by simple changes of basis.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] [StarRing R] {X : Decoration R} {ε : ℤˣ} {ι κ μ ν : Type*}

/-- The split `ε`-quadratic forms `ψ` and `φ` are `X`-simply isometric: after relabelling the basis
of `φ`, an `X`-simple change of basis `A` satisfies `A φ Aᴴ ∼ ψ`. -/
def IsSimplyIsometric [Fintype ι] [DecidableEq ι] (X : Decoration R) (ε : ℤˣ) (ψ : Matrix ι ι R)
    (φ : Matrix κ κ R) : Prop :=
  ∃ e : ι ≃ κ, ∃ A ∈ X.simpleGL ι,
    QuadraticRel ε ((A : Matrix ι ι R) * φ.submatrix e e * (A : Matrix ι ι R)ᴴ) ψ

/-- The defining property of `TauCeti.IsSimplyIsometric`. -/
theorem isSimplyIsometric_def [Fintype ι] [DecidableEq ι] {ψ : Matrix ι ι R} {φ : Matrix κ κ R} :
    IsSimplyIsometric X ε ψ φ ↔ ∃ e : ι ≃ κ, ∃ A ∈ X.simpleGL ι,
      QuadraticRel ε ((A : Matrix ι ι R) * φ.submatrix e e * (A : Matrix ι ι R)ᴴ) ψ :=
  Iff.rfl

namespace IsSimplyIsometric

variable [Fintype ι] [DecidableEq ι] {ψ ψ' : Matrix ι ι R} {φ : Matrix κ κ R}

/-- Matrices representing the same split form are simply isometric. -/
theorem of_quadraticRel (h : QuadraticRel ε ψ' ψ) : IsSimplyIsometric X ε ψ ψ' :=
  ⟨Equiv.refl ι, 1, one_mem _, by simpa using h⟩

/-- Simply isometric forms have the same rank. -/
theorem card_eq [Fintype κ] (h : IsSimplyIsometric X ε ψ φ) :
    Fintype.card ι = Fintype.card κ := by
  obtain ⟨e, -⟩ := isSimplyIsometric_def.1 h
  exact Fintype.card_congr e

/-- Simple isometry is reflexive. -/
@[refl]
protected theorem refl (ψ : Matrix ι ι R) : IsSimplyIsometric X ε ψ ψ :=
  of_quadraticRel (QuadraticRel.refl ε ψ)

/-- Simple isometry is symmetric. -/
@[symm]
protected theorem symm [Fintype κ] [DecidableEq κ] (h : IsSimplyIsometric X ε ψ φ) :
    IsSimplyIsometric X ε φ ψ := by
  obtain ⟨e, A, hA, h⟩ := h
  refine ⟨e.symm, (e.reindexGL R A)⁻¹, inv_mem ((X.reindexGL_mem_simpleGL_iff e).2 hA), ?_⟩
  have h' := h.submatrix e.symm
  rw [Equiv.submatrix_mul_mul_conjTranspose, Equiv.symm_symm, submatrix_submatrix,
    Equiv.self_comp_symm, submatrix_id_id] at h'
  exact (quadraticRel_mul_mul_conjTranspose_iff.1 h').symm

/-- Simple isometry is transitive. -/
@[trans]
protected theorem trans [Fintype κ] [DecidableEq κ] {χ : Matrix μ μ R}
    (h : IsSimplyIsometric X ε ψ φ) (h' : IsSimplyIsometric X ε φ χ) :
    IsSimplyIsometric X ε ψ χ := by
  obtain ⟨e, A, hA, h⟩ := h
  obtain ⟨f, B, hB, h'⟩ := h'
  refine ⟨e.trans f, A * e.symm.reindexGL R B,
    mul_mem hA ((X.reindexGL_mem_simpleGL_iff e.symm).2 hB), QuadraticRel.trans ?_ h⟩
  have h'' := (h'.submatrix e).mul_mul_conjTranspose (A : Matrix ι ι R)
  rw [Equiv.submatrix_mul_mul_conjTranspose, submatrix_submatrix] at h''
  rw [Units.val_mul, conjTranspose_mul, Equiv.coe_trans]
  simpa only [Matrix.mul_assoc] using h''

/-- Simple isometry is compatible with block sums. -/
protected theorem fromBlocks [Fintype μ] [DecidableEq μ] {χ : Matrix μ μ R} {χ' : Matrix ν ν R}
    (h : IsSimplyIsometric X ε ψ φ) (h' : IsSimplyIsometric X ε χ χ') :
    IsSimplyIsometric X ε (fromBlocks ψ 0 0 χ) (fromBlocks φ 0 0 χ') := by
  obtain ⟨e, A, hA, h⟩ := h
  obtain ⟨f, B, hB, h'⟩ := h'
  refine ⟨e.sumCongr f, fromBlocksGL (A, B), X.fromBlocksGL_mem_simpleGL hA hB, ?_⟩
  have hblocks : (Matrix.fromBlocks φ 0 0 χ').submatrix (e.sumCongr f) (e.sumCongr f) =
      Matrix.fromBlocks (φ.submatrix e e) 0 0 (χ'.submatrix f f) := by
    ext (i | i) (j | j) <;> simp
  rw [hblocks, coe_fromBlocksGL, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simpa using h.fromBlocks h'

/-- Negation preserves simple isometry. -/
protected theorem neg (h : IsSimplyIsometric X ε ψ φ) : IsSimplyIsometric X ε (-ψ) (-φ) := by
  obtain ⟨e, A, hA, h⟩ := h
  refine ⟨e, A, hA, ?_⟩
  have hsub : (-φ).submatrix e e = -(φ.submatrix e e) := Matrix.ext fun i j => by simp
  rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
  exact h.neg

end IsSimplyIsometric

/-- Relabelling the basis of a split form gives a simply isometric form. -/
theorem _root_.Matrix.isSimplyIsometric_submatrix_left [Fintype κ] [DecidableEq κ]
    (ψ : Matrix μ μ R) (e : κ ≃ μ) : IsSimplyIsometric X ε (ψ.submatrix e e) ψ :=
  ⟨e, 1, one_mem _, by simpa using QuadraticRel.refl ε (ψ.submatrix e e)⟩

/-- A simple change of basis gives a simply isometric form. -/
theorem _root_.Matrix.isSimplyIsometric_mul_mul_conjTranspose [Fintype ι] [DecidableEq ι]
    (ψ : Matrix ι ι R) {A : GL ι R} (hA : A ∈ X.simpleGL ι) :
    IsSimplyIsometric X ε ((A : Matrix ι ι R) * ψ * (A : Matrix ι ι R)ᴴ) ψ :=
  ⟨Equiv.refl ι, A, hA, by simpa using QuadraticRel.refl ε _⟩

/-- For forms on the same index type, the relabelling of the basis in a simple isometry can be
absorbed into the simple change of basis, since permutation matrices are simple. -/
theorem isSimplyIsometric_iff_exists_quadraticRel [Fintype ι] [DecidableEq ι]
    {ψ φ : Matrix ι ι R} :
    IsSimplyIsometric X ε ψ φ ↔
      ∃ A ∈ X.simpleGL ι, QuadraticRel ε ((A : Matrix ι ι R) * φ * (A : Matrix ι ι R)ᴴ) ψ := by
  refine ⟨fun h => ?_, fun ⟨A, hA, h⟩ => ⟨Equiv.refl ι, A, hA, by simpa using h⟩⟩
  obtain ⟨σ, A, hA, h⟩ := h
  refine ⟨A * permutationGL σ⁻¹, mul_mem hA (X.permutationGL_mem_simpleGL _), ?_⟩
  have hP : (permutationGL (k := R) σ⁻¹ : Matrix ι ι R) * φ *
      (permutationGL (k := R) σ⁻¹ : Matrix ι ι R)ᴴ = φ.submatrix σ σ := by
    rw [permutationGL_coe, conjTranspose_permMatrix, ← Matrix.permMatrixHom_apply,
      ← Matrix.permMatrixHom_apply, Matrix.permMatrixHom_mul, Matrix.mul_permMatrixHom]
    simp only [submatrix_submatrix, Function.comp_id, Function.id_comp, Equiv.Perm.inv_def,
      Equiv.symm_symm]
  have h' : ((A * permutationGL σ⁻¹ : GL ι R) : Matrix ι ι R) * φ *
      ((A * permutationGL σ⁻¹ : GL ι R) : Matrix ι ι R)ᴴ =
        (A : Matrix ι ι R) * φ.submatrix σ σ * (A : Matrix ι ι R)ᴴ := by
    rw [← hP, Units.val_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rwa [h']

/-- Any two forms of rank zero are simply isometric. -/
theorem _root_.Matrix.isSimplyIsometric_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    [IsEmpty κ] (ψ : Matrix ι ι R) (φ : Matrix κ κ R) : IsSimplyIsometric X ε ψ φ := by
  refine ⟨Equiv.equivOfIsEmpty ι κ, 1, one_mem _, ?_⟩
  have h : ((1 : GL ι R) : Matrix ι ι R) *
      φ.submatrix (Equiv.equivOfIsEmpty ι κ) (Equiv.equivOfIsEmpty ι κ) *
        ((1 : GL ι R) : Matrix ι ι R)ᴴ = ψ :=
    Subsingleton.elim _ _
  exact (congrArg (QuadraticRel ε · ψ) h).mpr (.refl ε ψ)

/-- Relabelling the two summands of the hyperbolic form `(0 1; 0 0)` along the same bijection gives
a simply isometric form. -/
theorem _root_.Equiv.isSimplyIsometric_hyperbolic [Fintype κ] [DecidableEq κ] [DecidableEq μ]
    (e : κ ≃ μ) :
    IsSimplyIsometric X ε (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R)
      (fromBlocks 0 1 0 0 : Matrix (μ ⊕ μ) (μ ⊕ μ) R) := by
  have h : (fromBlocks 0 1 0 0 : Matrix (μ ⊕ μ) (μ ⊕ μ) R).submatrix (e.sumCongr e)
      (e.sumCongr e) = fromBlocks 0 1 0 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  exact h ▸ Matrix.isSimplyIsometric_submatrix_left _ _

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The block sum of split forms is commutative up to simple isometry. -/
theorem _root_.Matrix.isSimplyIsometric_fromBlocks_comm (ψ : Matrix ι ι R)
    (φ : Matrix κ κ R) : IsSimplyIsometric X ε (fromBlocks ψ 0 0 φ) (fromBlocks φ 0 0 ψ) := by
  have h : (fromBlocks φ 0 0 ψ).submatrix (Equiv.sumComm ι κ) (Equiv.sumComm ι κ) =
      fromBlocks ψ 0 0 φ := by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap]
  exact h ▸ Matrix.isSimplyIsometric_submatrix_left _ _

/-- The block sum of split forms is associative up to simple isometry. -/
theorem _root_.Matrix.isSimplyIsometric_fromBlocks_assoc [Fintype μ] [DecidableEq μ]
    (ψ : Matrix ι ι R) (φ : Matrix κ κ R) (χ : Matrix μ μ R) :
    IsSimplyIsometric X ε (fromBlocks (fromBlocks ψ 0 0 φ) 0 0 χ)
      (fromBlocks ψ 0 0 (fromBlocks φ 0 0 χ)) := by
  have h : (fromBlocks (fromBlocks ψ 0 0 φ) 0 0 χ).submatrix (Equiv.sumAssoc ι κ μ).symm
      (Equiv.sumAssoc ι κ μ).symm = fromBlocks ψ 0 0 (fromBlocks φ 0 0 χ) := by
    simpa only [fromRows_zero, fromCols_zero] using
      fromBlocks_fromBlocks_submatrix_sumAssoc_symm ψ 0 0 φ 0 0 0 0 χ
  have h' := Matrix.isSimplyIsometric_submatrix_left (X := X) (ε := ε)
    (fromBlocks (fromBlocks ψ 0 0 φ) 0 0 χ) (Equiv.sumAssoc ι κ μ).symm
  rw [h] at h'
  exact h'.symm

/-- Adding a form of rank zero gives a simply isometric form. -/
theorem _root_.Matrix.isSimplyIsometric_fromBlocks_of_isEmpty [IsEmpty κ] (ψ : Matrix ι ι R)
    (φ : Matrix κ κ R) : IsSimplyIsometric X ε (fromBlocks ψ 0 0 φ) ψ := by
  have h : ψ.submatrix (Equiv.sumEmpty ι κ) (Equiv.sumEmpty ι κ) = fromBlocks ψ 0 0 φ := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i
    · rcases j with j | j
      · simp
      · exact isEmptyElim j
    · exact isEmptyElim i
  exact h ▸ Matrix.isSimplyIsometric_submatrix_left _ _

/-- The block sum of the hyperbolic forms `(0 1; 0 0)` on `R^κ ⊕ R^κ` and on `R^μ ⊕ R^μ` is simply
isometric to the hyperbolic form on `R^(κ ⊕ μ) ⊕ R^(κ ⊕ μ)`. -/
theorem isSimplyIsometric_fromBlocks_hyperbolic [Fintype μ] [DecidableEq μ] :
    IsSimplyIsometric X ε
      (fromBlocks (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) 0 0
        (fromBlocks 0 1 0 0 : Matrix (μ ⊕ μ) (μ ⊕ μ) R))
      (fromBlocks 0 1 0 0 : Matrix ((κ ⊕ μ) ⊕ (κ ⊕ μ)) ((κ ⊕ μ) ⊕ (κ ⊕ μ)) R) := by
  have h : (fromBlocks (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) 0 0
      (fromBlocks 0 1 0 0 : Matrix (μ ⊕ μ) (μ ⊕ μ) R)).submatrix
        (Equiv.sumSumSumComm κ κ μ μ).symm (Equiv.sumSumSumComm κ κ μ μ).symm =
      fromBlocks 0 1 0 0 := by
    rw [← reindex_apply, reindex_sumSumSumComm_fromBlocks, fromBlocks_zero, fromBlocks_one]
  have h' := Matrix.isSimplyIsometric_submatrix_left (X := X) (ε := ε)
    (fromBlocks (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) 0 0
      (fromBlocks 0 1 0 0 : Matrix (μ ⊕ μ) (μ ⊕ μ) R)) (Equiv.sumSumSumComm κ κ μ μ).symm
  rw [h] at h'
  exact h'.symm

/-- The negative of the hyperbolic form `(0 1; 0 0)` is simply isometric to it, by the change of
basis `(1 0; 0 -1)`. -/
theorem isSimplyIsometric_neg_fromBlocks_zero_one_zero_zero :
    IsSimplyIsometric X ε (-fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R)
      (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) := by
  refine isSimplyIsometric_iff_exists_quadraticRel.2
    ⟨fromBlocksGL (1, -1), X.fromBlocksGL_mem_simpleGL (one_mem _) X.neg_one_mem_simpleGL, ?_⟩
  have h : ((fromBlocksGL (1, -1) : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R) *
      fromBlocks 0 1 0 0 * ((fromBlocksGL (1, -1) : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ =
        -fromBlocks 0 1 0 0 := by
    rw [coe_fromBlocksGL, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_neg]
    simp
  exact (congrArg (QuadraticRel ε · (-fromBlocks 0 1 0 0)) h).mpr (.refl ε _)

/-- **The hyperbolic normal form**, which underlies Wall's Lemma 5.3: let `ψ` be a split
`ε`-quadratic form on `R^k ⊕ R^k` whose restriction to the first summand vanishes and whose
symmetrization pairs the two summands by an `X`-simple matrix `B`. Then an `X`-simple change of
basis `C = (1 0; * *)`, which keeps the first summand, carries `ψ` to the hyperbolic form
`(0 1; 0 0)`. -/
theorem exists_quadraticRel_hyperbolic {ψ : Matrix (κ ⊕ κ) (κ ⊕ κ) R}
    (h : QuadraticRel ε ψ.toBlocks₁₁ 0) {B : GL κ R} (hB : B ∈ X.simpleGL κ)
    (hψ : (B : Matrix κ κ R) = ψ.toBlocks₁₂ + (ε : ℤ) • ψ.toBlocks₂₁ᴴ) :
    ∃ C ∈ X.simpleGL (κ ⊕ κ), (C : Matrix (κ ⊕ κ) (κ ⊕ κ) R).toBlocks₁₁ = 1 ∧
      (C : Matrix (κ ⊕ κ) (κ ⊕ κ) R).toBlocks₁₂ = 0 ∧
        QuadraticRel ε ((C : Matrix (κ ⊕ κ) (κ ⊕ κ) R) * ψ * (C : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ)
          (fromBlocks 0 1 0 0) := by
  obtain ⟨χ, hχ⟩ := quadraticRel_def.1 h
  have h₀ : QuadraticRel ε ψ (fromBlocks 0 B 0 ψ.toBlocks₂₂) := by
    refine quadraticRel_def.2 ⟨fromBlocks χ 0 (-ψ.toBlocks₂₁) 0, ?_⟩
    refine Matrix.ext fun i j => ?_
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        toBlocks₂₁, toBlocks₂₂, Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, star_zero,
        star_neg, smul_zero, smul_neg, add_zero, sub_zero, sub_neg_eq_add]
    · simpa only [toBlocks₁₁, Matrix.of_apply, Matrix.zero_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply] using congrFun₂ hχ i j
    · simpa only [toBlocks₁₂, toBlocks₂₁, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        conjTranspose_apply] using congrFun₂ hψ i j
    · exact (add_neg_cancel _).symm
  set C₁ : GL (κ ⊕ κ) R := fromBlocksGL (1, star B⁻¹) with hC₁
  set N : Matrix κ κ R := (star B⁻¹ : GL κ R).val * ψ.toBlocks₂₂ * (star B⁻¹ : GL κ R).valᴴ
  set C₂ : GL (κ ⊕ κ) R := lowerBlockGL (-N)
  have hC : C₂ * C₁ ∈ X.simpleGL (κ ⊕ κ) :=
    mul_mem (X.lowerBlockGL_mem_simpleGL _)
      (X.fromBlocksGL_mem_simpleGL (one_mem _) (X.star_mem_simpleGL (inv_mem hB)))
  have h₁ : (C₁ : Matrix (κ ⊕ κ) (κ ⊕ κ) R) * fromBlocks 0 B 0 ψ.toBlocks₂₂ *
      (C₁ : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ = fromBlocks 0 1 0 N := by
    rw [hC₁, coe_fromBlocksGL, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [N, star_eq_conjTranspose]
  have h₂ : (C₂ : Matrix (κ ⊕ κ) (κ ⊕ κ) R) * fromBlocks 0 1 0 N *
      (C₂ : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ = fromBlocks 0 1 0 0 := by
    rw [coe_lowerBlockGL, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have h₃ := h₀.mul_mul_conjTranspose ((C₂ * C₁ : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R)
  have h₄ : ((C₂ * C₁ : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R) *
      fromBlocks 0 B 0 ψ.toBlocks₂₂ *
        ((C₂ * C₁ : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ = fromBlocks 0 1 0 0 := by
    rw [← h₂, ← h₁, Units.val_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h₄] at h₃
  have hCv : ((C₂ * C₁ : GL (κ ⊕ κ) R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R) =
      fromBlocks 1 0 (-N) (star B⁻¹ : GL κ R).val := by
    rw [Units.val_mul, coe_lowerBlockGL, hC₁, coe_fromBlocksGL, fromBlocks_multiply]
    simp
  exact ⟨C₂ * C₁, hC, by rw [hCv, toBlocks_fromBlocks₁₁], by rw [hCv, toBlocks_fromBlocks₁₂], h₃⟩

/-- **The hyperbolic normal form**, which underlies Wall's Lemma 5.3: let `ψ` be a split
`ε`-quadratic form on `R^k ⊕ R^k` whose restriction to the first summand vanishes and whose
symmetrization pairs the two summands by an `X`-simple matrix `B`. Then `ψ` is `X`-simply isometric
to the hyperbolic form `(0 1; 0 0)`. -/
theorem isSimplyIsometric_hyperbolic {ψ : Matrix (κ ⊕ κ) (κ ⊕ κ) R}
    (h : QuadraticRel ε ψ.toBlocks₁₁ 0) {B : GL κ R} (hB : B ∈ X.simpleGL κ)
    (hψ : (B : Matrix κ κ R) = ψ.toBlocks₁₂ + (ε : ℤ) • ψ.toBlocks₂₁ᴴ) :
    IsSimplyIsometric X ε ψ (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) := by
  obtain ⟨C, hC, -, -, hrel⟩ := exists_quadraticRel_hyperbolic h hB hψ
  exact (ψ.isSimplyIsometric_mul_mul_conjTranspose hC).symm.trans
    (IsSimplyIsometric.of_quadraticRel hrel.symm)

/-- **Wall's Lemma 5.4**: the block sum of a form `ψ` with `X`-simple symmetrization and its
negative is `X`-simply isometric to the hyperbolic form. -/
theorem isSimplyIsometric_fromBlocks_neg {ψ : Matrix κ κ R} {L : GL κ R} (hL : L ∈ X.simpleGL κ)
    (hψ : (L : Matrix κ κ R) = ψ + (ε : ℤ) • ψᴴ) :
    IsSimplyIsometric X ε (fromBlocks ψ 0 0 (-ψ))
      (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) := by
  set W : GL (κ ⊕ κ) R := permutationGL (Equiv.sumComm κ κ) * lowerBlockGL 1 with hW
  have hWm : W ∈ X.simpleGL (κ ⊕ κ) :=
    mul_mem (X.permutationGL_mem_simpleGL _) (X.lowerBlockGL_mem_simpleGL _)
  have hWv : (W : Matrix (κ ⊕ κ) (κ ⊕ κ) R) = fromBlocks 1 1 1 0 := by
    rw [hW, Units.val_mul, permutationGL_coe, ← Matrix.permMatrixHom_apply, coe_lowerBlockGL,
      permMatrixHom_sumComm_mul_fromBlocks]
  have h : (W : Matrix (κ ⊕ κ) (κ ⊕ κ) R) * fromBlocks ψ 0 0 (-ψ) *
      (W : Matrix (κ ⊕ κ) (κ ⊕ κ) R)ᴴ = fromBlocks 0 ψ ψ ψ := by
    rw [hWv, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  refine ((fromBlocks ψ 0 0 (-ψ)).isSimplyIsometric_mul_mul_conjTranspose hWm).symm.trans ?_
  rw [h]
  refine isSimplyIsometric_hyperbolic ?_ hL ?_
  · rw [toBlocks_fromBlocks₁₁]
  · rw [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, hψ]

end TauCeti
