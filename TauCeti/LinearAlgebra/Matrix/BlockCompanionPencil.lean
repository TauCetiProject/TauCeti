/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The block companion linearization of a matrix polynomial

For square matrices `D₀, …, D_ℓ` over a commutative ring, with `ℓ = d + 1`, let
`P(z) = ∑_{j ≤ ℓ} zʲ Dⱼ` (`TauCeti.matrixPolyEval`). Its block companion pencil
`L(z)` (`TauCeti.blockCompanionPencil`) has `ℓ` block rows: the first block row is
`(D₀, …, D_{ℓ-2}, D_{ℓ-1} + z D_ℓ)`, and block row `i ≥ 1` has `-z I` in block column `i - 1`
and `I` in block column `i`. It is linear in `z`, and with `b(z) = (1, z, …, z^{ℓ-1})` it maps
`b(z) ⊗ v` to `e₁ ⊗ P(z) v`.

## Main definitions

* `TauCeti.matrixPolyEval`: the value `∑_{j ≤ d + 1} zʲ Dⱼ` of a matrix polynomial.
* `TauCeti.blockCompanionPencil`: the block companion pencil of `ℓ = d + 1` block rows.
* `TauCeti.kerBlockCompanionPencilEquiv`: the kernel isomorphism `v ↦ b(λ) ⊗ v`.

## Main results

* `TauCeti.blockCompanionPencil_mulVec`: `L(z) (b(z) ⊗ v) = e₁ ⊗ P(z) v`.
* `TauCeti.det_blockCompanionPencil`: `det L(z) = det P(z)` over every commutative ring, with no
  regularity assumption on the leading coefficient.
* `TauCeti.blockCompanionPencil_mulVec_eq_zero_iff`: the kernel of `L(λ)` consists of the
  vectors `b(λ) ⊗ v` with `P(λ) v = 0`.
* `TauCeti.finrank_ker_blockCompanionPencil`: the kernels of `L(λ)` and `P(λ)` have the same
  `Module.finrank`.
* `TauCeti.vecMul_blockCompanionPencil_eq_zero`: a nonzero left null vector of `L(λ)` has a
  nonzero first block, which is a left null vector of `P(λ)`.

## References

* S. Güttel and F. Tisseur, *The nonlinear eigenvalue problem*, Acta Numerica 26 (2017), 1–94,
  (6.18)–(6.20) and Table 6.6, pp. 76–77, and Theorem 6.7, p. 78.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Definition 4.10, p. 182, and
  p. 183.

The definition of the pencil, the determinant identity and the kernel description are adapted
from `NASC/EigenvalueMethods/MatrixPolynomials.lean` (`blockCompanionPencil`,
`det_blockCompanionPencil`, `blockCompanionPencil_mulVec_eq_zero_iff`) in
[lean-NASC](https://github.com/bjbraams/lean-NASC), there for the index type `Fin n`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {n R : Type*}

/-- The value `P(z) = ∑_{j ≤ d + 1} zʲ Dⱼ` at `z` of the matrix polynomial with coefficients
`D₀, …, D_{d+1}`; the coefficients `D j` with `j > d + 1` are ignored. -/
def matrixPolyEval [Semiring R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R) : Matrix n n R :=
  ∑ j ∈ Finset.range (d + 2), z ^ j • D j

/-- The defining formula of `matrixPolyEval`. -/
theorem matrixPolyEval_def [Semiring R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R) :
    matrixPolyEval d D z = ∑ j ∈ Finset.range (d + 2), z ^ j • D j :=
  (rfl)

variable [DecidableEq n]

/-- The block companion pencil at `z` of the matrix polynomial `∑_{j ≤ d + 1} zʲ Dⱼ`, with
`d + 1` block rows indexed by `Fin (d + 1)`: the first block row is
`(D₀, …, D_{d-1}, D_d + z D_{d+1})`, and block row `i ≥ 1` has `-z I` in block column `i - 1`
and `I` in block column `i`. -/
def blockCompanionPencil [Ring R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) R :=
  Matrix.of fun p p' =>
    if (p.1 : ℕ) = 0 then D p'.1 p.2 p'.2 + (if (p'.1 : ℕ) = d then z * D (d + 1) p.2 p'.2 else 0)
    else if p.2 ≠ p'.2 then 0
    else if p.1 = p'.1 then 1
    else if (p.1 : ℕ) = p'.1 + 1 then -z else 0

/-- The entries of the block companion pencil. -/
theorem blockCompanionPencil_apply [Ring R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R)
    (p p' : Fin (d + 1) × n) :
    blockCompanionPencil d D z p p' =
      if (p.1 : ℕ) = 0 then
        D p'.1 p.2 p'.2 + (if (p'.1 : ℕ) = d then z * D (d + 1) p.2 p'.2 else 0)
      else if p.2 ≠ p'.2 then 0
      else if p.1 = p'.1 then 1
      else if (p.1 : ℕ) = p'.1 + 1 then -z else 0 :=
  (rfl)

variable [Fintype n]

/-- The lower block rows of the block companion pencil are the shift equations
`x_{i+1} - z xᵢ`. -/
theorem blockCompanionPencil_mulVec_succ [Ring R] {d : ℕ} (D : ℕ → Matrix n n R) (z : R)
    (x : Fin (d + 1) × n → R) (i : Fin d) (a : n) :
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) = x (i.succ, a) - z * x (i.castSucc, a) := by
  have hentry (j : Fin (d + 1)) :
      (if i.succ = j then (1 : R) else if (i.succ : ℕ) = j + 1 then -z else 0) * x (j, a) =
      (if j = i.succ then x (i.succ, a) else 0) -
        (if j = i.castSucc then z * x (i.castSucc, a) else 0) := by
    have h₁ : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
    have h₂ : (i.succ : ℕ) = j + 1 ↔ j = i.castSucc := by
      simp only [Fin.val_succ, Nat.add_right_cancel_iff, Fin.ext_iff, Fin.val_castSucc, eq_comm]
    by_cases hs : j = i.succ
    · subst j
      simp [h₁]
    · by_cases hc : j = i.castSucc
      · subst j
        simp [h₁, Ne.symm h₁]
      · have heq : (i.succ : ℕ) ≠ j + 1 := fun h ↦ hc (h₂.mp h)
        simp only [ite_eq_right (Ne.symm hs), ite_eq_right heq, ite_eq_right hs,
          ite_eq_right hc, zero_mul, sub_zero]
  calc
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) =
        ∑ j, ((if i.succ = j then 1 else if (i.succ : ℕ) = j + 1 then -z else 0) * x (j, a)) := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a _ (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
      · simp only [blockCompanionPencil_apply, Fin.val_succ, Nat.succ_ne_zero, ite_false,
          ne_eq, not_true_eq_false]
      · intro b _ hb
        simp [blockCompanionPencil_apply, Ne.symm hb]
    _ = _ := by
      simp only [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The first block row of the block companion pencil evaluates the matrix polynomial on
`b(z) ⊗ v`. -/
theorem blockCompanionPencil_mulVec_zero [CommRing R] {d : ℕ} (D : ℕ → Matrix n n R) (z : R)
    (v : n → R) (a : n) :
    (blockCompanionPencil d D z *ᵥ fun p ↦ z ^ (p.1 : ℕ) * v p.2) (0, a) =
      (matrixPolyEval d D z *ᵥ v) a := by
  have hentry (j : Fin (d + 1)) (b : n) :
      blockCompanionPencil d D z (0, a) (j, b) * (z ^ (j : ℕ) * v b) =
      z ^ (j : ℕ) * (D j a b * v b) +
        (if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0) := by
    by_cases hj : j = Fin.last d
    · subst j
      simp only [blockCompanionPencil_apply, Fin.val_zero, ite_true, Fin.val_last, pow_succ]
      ring
    · have hj' : (j : ℕ) ≠ d := by simpa only [Fin.ext_iff, Fin.val_last] using hj
      simp only [blockCompanionPencil_apply, Fin.val_zero, hj', hj, ite_true, ite_false,
        add_zero]
      ring
  calc
    (blockCompanionPencil d D z *ᵥ fun p ↦ z ^ (p.1 : ℕ) * v p.2) (0, a) =
        (∑ j : Fin (d + 1), z ^ (j : ℕ) * (D j *ᵥ v) a) + z ^ (d + 1) * (D (d + 1) *ᵥ v) a := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, hentry, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j : Fin (d + 1) ↦ fun b : n ↦
          if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j * (D j *ᵥ v) a), ← Finset.sum_range_succ,
        matrixPolyEval, sum_mulVec]
      simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- **The pencil on `b(z) ⊗ v`.** The block companion pencil maps `b(z) ⊗ v`, with
`b(z) = (1, z, …, z^d)`, to `e₁ ⊗ P(z) v`. -/
theorem blockCompanionPencil_mulVec [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R)
    (v : n → R) :
    blockCompanionPencil d D z *ᵥ (fun p => z ^ (p.1 : ℕ) * v p.2) =
      fun p => if (p.1 : ℕ) = 0 then (matrixPolyEval d D z *ᵥ v) p.2 else 0 := by
  ext ⟨i, a⟩
  induction i using Fin.cases with
  | zero => simp [blockCompanionPencil_mulVec_zero]
  | succ i =>
    rw [blockCompanionPencil_mulVec_succ, Fin.val_succ, Fin.val_castSucc, pow_succ']
    simp [mul_assoc]

/-- The lower right principal block of the block companion pencil, on the block rows and
columns `1, …, d`, has determinant `1`: it is block lower triangular with identity diagonal
blocks. -/
theorem det_blockCompanionPencil_submatrix_succ [CommRing R] {d : ℕ} (D : ℕ → Matrix n n R)
    (z : R) :
    ((blockCompanionPencil d D z).submatrix (fun i : Fin d × n ↦ (i.1.succ, i.2))
      (fun i : Fin d × n ↦ (i.1.succ, i.2))).det = 1 := by
  set B := (blockCompanionPencil d D z).submatrix (fun i : Fin d × n ↦ (i.1.succ, i.2))
    (fun i : Fin d × n ↦ (i.1.succ, i.2))
  let b (i : Fin d × n) : (Fin d)ᵒᵈ := OrderDual.toDual i.1
  have hB : B.BlockTriangular b := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    have hij : (i : ℕ) < j := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp h)
    have hs : i.succ ≠ j.succ := fun he ↦ by
      have := Fin.val_eq_of_eq he
      simp only [Fin.val_succ] at this
      omega
    have hs' : (i : ℕ) ≠ j + 1 := by omega
    simp [B, blockCompanionPencil_apply, hs, hs']
  rw [hB.det]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  suffices B.toSquareBlock b j = 1 by rw [this, det_one]
  ext i k
  have h : i.val.1 = k.val.1 := OrderDual.toDual_inj.mp (i.property.trans k.property.symm)
  by_cases hik : i = k
  · subst hik
    simp [B, blockCompanionPencil_apply]
  · have hne : i.val.2 ≠ k.val.2 := fun he ↦ hik (Subtype.ext (Prod.ext h he))
    simp [B, blockCompanionPencil_apply, h, hne, hik]

/-- The lower right principal block of the block companion pencil, on the block rows and
columns `1, …, d`, is a unit over every commutative ring. -/
theorem isUnit_blockCompanionPencil_submatrix_succ [CommRing R] {d : ℕ}
    (D : ℕ → Matrix n n R) (z : R) :
    IsUnit ((blockCompanionPencil d D z).submatrix (fun i : Fin d × n ↦ (i.1.succ, i.2))
      (fun i : Fin d × n ↦ (i.1.succ, i.2))) := by
  rw [isUnit_iff_isUnit_det, det_blockCompanionPencil_submatrix_succ]
  exact isUnit_one

/-- **Determinant of the block companion pencil.** Over every commutative ring,
`det L(z) = det P(z)`, with no condition on the leading coefficient `D_{d+1}`. -/
theorem det_blockCompanionPencil [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R) (z : R) :
    (blockCompanionPencil d D z).det = (matrixPolyEval d D z).det := by
  let e : n ⊕ (Fin d × n) ≃ Fin (d + 1) × n :=
    ((Equiv.prodCongrLeft fun _ ↦ finSuccEquiv d).trans optionProdEquiv).symm
  have he₀ (a : n) : e (.inl a) = (0, a) := by simp [e]
  have he₁ (i : Fin d × n) : e (.inr i) = (i.1.succ, i.2) := by simp [e, Prod.map]
  let M := blockCompanionPencil d D z
  let S := M.submatrix e e
  let delta (a : n) : n → R := Pi.single a 1
  let L : Matrix (Fin d × n) n R := Matrix.of fun i a ↦ z ^ (i.1.succ : ℕ) * delta a i.2
  let T : Matrix (n ⊕ (Fin d × n)) (n ⊕ (Fin d × n)) R := fromBlocks 1 0 L 1
  have hT : T.det = 1 := by simp [T]
  -- Strategy: `T` is unit lower triangular, and its first block column is `b(z) ⊗ eₐ`, so by
  -- `blockCompanionPencil_mulVec` the product `S * T` is block upper triangular with diagonal
  -- blocks `P(z)` and the lower right block of `S`, whose determinant is `1`.
  have hcol (i : n ⊕ (Fin d × n)) (a : n) :
      T i (.inl a) = z ^ ((e i).1 : ℕ) * delta a (e i).2 := by
    cases i with
    | inl b =>
      simp only [T, he₀, fromBlocks_apply₁₁, Fin.val_zero,
        pow_zero, one_mul, delta, Pi.single_apply, Matrix.one_apply, eq_comm]
    | inr b =>
      simp only [T, he₁, fromBlocks_apply₂₁, L, Matrix.of_apply]
  have hSTcol (i : n ⊕ (Fin d × n)) (a : n) :
      (S * T) i (.inl a) =
        if ((e i).1 : ℕ) = 0 then (matrixPolyEval d D z *ᵥ delta a) (e i).2 else 0 := by
    refine Eq.trans ?_ (congrFun (blockCompanionPencil_mulVec d D z (delta a)) (e i))
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
    simp only [S, M, Matrix.submatrix_apply, hcol]
  have h₁₁ : (S * T).toBlocks₁₁ = matrixPolyEval d D z := by
    ext a b
    simp [Matrix.toBlocks₁₁, hSTcol, he₀, delta]
  have h₂₁ : (S * T).toBlocks₂₁ = 0 := by
    ext p b
    simp [Matrix.toBlocks₂₁, hSTcol, he₁]
  have h₂₂ : (S * T).toBlocks₂₂ = S.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    simp [T, Matrix.fromBlocks_multiply]
  have hS₂₂ : S.toBlocks₂₂ = M.submatrix (fun i : Fin d × n ↦ (i.1.succ, i.2))
      (fun i : Fin d × n ↦ (i.1.succ, i.2)) := by
    ext i j
    simp [S, Matrix.toBlocks₂₂, he₁]
  have hS : S.toBlocks₂₂.det = 1 := by
    rw [hS₂₂, det_blockCompanionPencil_submatrix_succ]
  rw [← Matrix.det_submatrix_equiv_self e M, ← mul_one S.det, ← hT, ← Matrix.det_mul,
    ← Matrix.fromBlocks_toBlocks (S * T), h₁₁, h₂₁, h₂₂, Matrix.det_fromBlocks_zero₂₁,
    hS, mul_one]

/-- **Kernel of the block companion pencil.** The vectors `x` with `L(λ) x = 0` are exactly the
vectors `b(λ) ⊗ v` with `P(λ) v = 0`, over every commutative ring. -/
theorem blockCompanionPencil_mulVec_eq_zero_iff [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R)
    (lam : R) (x : Fin (d + 1) × n → R) :
    blockCompanionPencil d D lam *ᵥ x = 0 ↔
      ∃ v, matrixPolyEval d D lam *ᵥ v = 0 ∧ x = fun p => lam ^ (p.1 : ℕ) * v p.2 := by
  constructor
  · intro h
    have hlift (i : Fin (d + 1)) (a : n) : x (i, a) = lam ^ (i : ℕ) * x (0, a) := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hrow := congrFun h (i.succ, a)
        rw [blockCompanionPencil_mulVec_succ, Pi.zero_apply, sub_eq_zero] at hrow
        rw [hrow, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
    have hx : x = fun p ↦ lam ^ (p.1 : ℕ) * x (0, p.2) := funext fun p ↦ hlift p.1 p.2
    refine ⟨fun a ↦ x (0, a), funext fun a ↦ ?_, hx⟩
    have hrow := blockCompanionPencil_mulVec_zero (d := d) D lam (fun b ↦ x (0, b)) a
    rw [← hx, h] at hrow
    exact hrow.symm
  · rintro ⟨v, hv, rfl⟩
    rw [blockCompanionPencil_mulVec, hv]
    ext p
    simp

/-- **The kernels of `P(λ)` and `L(λ)` are isomorphic.** The map `v ↦ b(λ) ⊗ v`, with
`b(λ) = (1, λ, …, λ^d)`, is a linear isomorphism from the kernel of `P(λ)` onto the kernel of
`L(λ)`, over every commutative ring. -/
def kerBlockCompanionPencilEquiv [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R) (lam : R) :
    LinearMap.ker (matrixPolyEval d D lam).mulVecLin ≃ₗ[R]
      LinearMap.ker (blockCompanionPencil d D lam).mulVecLin :=
  let f : (n → R) →ₗ[R] (Fin (d + 1) × n → R) :=
    { toFun v p := lam ^ (p.1 : ℕ) * v p.2
      map_add' v w := by ext p; simp [mul_add]
      map_smul' c v := by ext p; simp [mul_left_comm] }
  let g : LinearMap.ker (matrixPolyEval d D lam).mulVecLin →ₗ[R]
      LinearMap.ker (blockCompanionPencil d D lam).mulVecLin :=
    (f.comp (LinearMap.ker _).subtype).codRestrict _ fun v ↦ by
      simp only [LinearMap.mem_ker, mulVecLin_apply, LinearMap.comp_apply,
        Submodule.coe_subtype]
      exact (blockCompanionPencil_mulVec_eq_zero_iff d D lam _).mpr
        ⟨v, LinearMap.mem_ker.mp v.property, rfl⟩
  LinearEquiv.ofBijective g <| by
    refine ⟨fun v w hvw ↦ Subtype.ext (funext fun a ↦ ?_), fun x ↦ ?_⟩
    · simpa [g, f] using congrFun (congrArg Subtype.val hvw) (0, a)
    · obtain ⟨v, hv, hx⟩ :=
        (blockCompanionPencil_mulVec_eq_zero_iff d D lam x).mp
          (LinearMap.mem_ker.mp x.property)
      exact ⟨⟨v, LinearMap.mem_ker.mpr hv⟩, Subtype.ext hx.symm⟩

/-- The isomorphism `kerBlockCompanionPencilEquiv` sends `v` to `b(λ) ⊗ v`. -/
@[simp]
theorem coe_kerBlockCompanionPencilEquiv_apply [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R)
    (lam : R) (v : LinearMap.ker (matrixPolyEval d D lam).mulVecLin) :
    (kerBlockCompanionPencilEquiv d D lam v : Fin (d + 1) × n → R) =
      fun p => lam ^ (p.1 : ℕ) * (v : n → R) p.2 :=
  (rfl)

/-- **Equal geometric multiplicities.** The kernels of `L(λ)` and `P(λ)` have the same
`Module.finrank`, by `kerBlockCompanionPencilEquiv`. -/
theorem finrank_ker_blockCompanionPencil [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R)
    (lam : R) :
    Module.finrank R (LinearMap.ker (blockCompanionPencil d D lam).mulVecLin) =
      Module.finrank R (LinearMap.ker (matrixPolyEval d D lam).mulVecLin) :=
  (kerBlockCompanionPencilEquiv d D lam).finrank_eq.symm

/-- **Left null vectors.** A nonzero left null vector `y` of `L(λ)` has a nonzero first block
`y₀`, and `y₀` is a left null vector of `P(λ)`, over every commutative ring. -/
theorem vecMul_blockCompanionPencil_eq_zero [CommRing R] (d : ℕ) (D : ℕ → Matrix n n R)
    (lam : R) {y : Fin (d + 1) × n → R} (hy : y ≠ 0)
    (h : y ᵥ* blockCompanionPencil d D lam = 0) :
    (fun a => y (0, a)) ≠ 0 ∧ (fun a => y (0, a)) ᵥ* matrixPolyEval d D lam = 0 := by
  -- Pairing with `e₁ ⊗ w` only sees the first block `y₀` of `y`.
  have hfirst (w : n → R) :
      y ⬝ᵥ (fun p : Fin (d + 1) × n ↦ if (p.1 : ℕ) = 0 then w p.2 else 0) =
        (fun a ↦ y (0, a)) ⬝ᵥ w := by
    simp [dotProduct, Fintype.sum_prod_type]
  -- `y₀ ⬝ᵥ P(λ) v = y ⬝ᵥ L(λ) (b(λ) ⊗ v) = (y ᵥ* L(λ)) ⬝ᵥ (b(λ) ⊗ v) = 0` for every `v`.
  have h₂ : (fun a => y (0, a)) ᵥ* matrixPolyEval d D lam = 0 := by
    refine dotProduct_eq_zero _ fun v ↦ ?_
    rw [← dotProduct_mulVec, ← hfirst, ← blockCompanionPencil_mulVec d D lam v,
      dotProduct_mulVec, h, zero_dotProduct]
  refine ⟨fun h0 ↦ hy ?_, h₂⟩
  set B := (blockCompanionPencil d D lam).submatrix (fun i : Fin d × n ↦ (i.1.succ, i.2))
    (fun i : Fin d × n ↦ (i.1.succ, i.2))
  set y' : Fin d × n → R := fun q ↦ y (q.1.succ, q.2)
  have hy' : y' ᵥ* B = 0 := by
    funext q
    -- Column `q.1.succ` of `y ᵥ* L(λ)` splits into the first block row, paired with `y₀ = 0`,
    -- and the lower block rows, which give `(y' ᵥ* B) q`.
    have hsplit : (y ᵥ* blockCompanionPencil d D lam) (q.1.succ, q.2) =
        (fun a ↦ y (0, a)) ⬝ᵥ (fun a ↦ blockCompanionPencil d D lam (0, a) (q.1.succ, q.2)) +
          (y' ᵥ* B) q := by
      simp only [vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, B, y',
        submatrix_apply]
    rw [h, h0, zero_dotProduct, zero_add] at hsplit
    exact hsplit.symm
  have hy'0 : y' = 0 := vecMul_injective_of_isUnit
    (isUnit_blockCompanionPencil_submatrix_succ D lam) (hy'.trans (zero_vecMul B).symm)
  funext ⟨i, a⟩
  induction i using Fin.cases with
  | zero => exact congrFun h0 a
  | succ i => exact congrFun hy'0 (i, a)

end TauCeti
