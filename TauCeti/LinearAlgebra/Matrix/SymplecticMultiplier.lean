/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrices scaling the symplectic form: similitude factors and the rank-two determinant

`Matrix.J l R` is the standard symplectic form on `l ⊕ l`, and `Matrix.symplecticGroup` collects
the matrices preserving it, `Aᵀ * J * A = J`. This file records what happens one step out, when
`A` merely *scales* the form. In every rank it collects the basic facts about the scaling factor
(the similitude factor); in the rank-two case — `l` a singleton — the scaling factor is forced to
be the determinant.

    Aᵀ * J l R * A = A.det • J l R,     and hence     Aᵀ * J l R * A = d • J l R ↔ A.det = d.

The second form, read left to right, is the useful one. A pairing on a rank-two module known to
scale by some quantity under a given endomorphism identifies that quantity as the determinant,
without computing it — and, since only the one endomorphism appears, without any additivity in it.

For larger `l` the corresponding conclusion is `A.det = d ^ Fintype.card l`. When `A` is
invertible and `d` is a unit, it holds in every rank without any Pfaffian: this is
`TauCeti.GSp.det_eq_multiplier_pow`, which factors a similitude through the Siegel cocharacter
and Mathlib's `Matrix.SymplecticGroup.det_eq_one`. For arbitrary `A` and `d` the usual proof goes
through the Pfaffian; there is none in this Mathlib, and the cheap determinant argument yields
only `A.det ^ 2 = (d ^ Fintype.card l) ^ 2`, which is strictly weaker over a general commutative
ring. This file proves the determinant identity for arbitrary `A` only in the rank-two case.

In every rank, the factor `c` in `M J Mᵀ = c • J` is unique when `l` is nonempty, multiplies
under products, and for invertible `M` is also the factor in `Mᵀ J M = c • J`; the block-diagonal
matrix `diag(1, c • 1)` scales `J` by `c`, and a diagonal matrix scales `J` by `c` exactly when
the two entries of each hyperbolic pair multiply to `c`. These are the facts behind the
multiplier of the symplectic similitude group.

## Main results

* `Matrix.smul_J_injective` and `Matrix.eq_of_mul_J_mul_transpose_eq`: for nonempty `l`, the
  factor by which a matrix scales `J` is unique.
* `Matrix.mul_mul_J_mul_transpose_eq_mul_smul`: the scaling factors multiply under products.
* `Matrix.mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one`: a left inverse of a matrix scaling
  `J` by a unit `c` scales `J` by `c⁻¹`.
* `Matrix.map_mul_J_mul_transpose_map_eq_smul`: a ring morphism carries a matrix scaling `J` by
  `c` to one scaling `J` by the image of `c`.
* `Matrix.fromBlocks_one_smul_one_mul_J_mul_transpose`: `diag(1, c • 1)` scales `J` by `c`.
* `Matrix.fromBlocks_smul_one_mul_J_mul_transpose`: the block matrix `g ⊗ 1` of a `2 × 2` matrix `g`
  scales `J` by `det g`.
* `Matrix.diagonal_mul_J_mul_transpose_eq_smul_iff`: a diagonal matrix `diag(x)` scales `J` by
  `c` exactly when `x_{inl i} x_{inr i} = c` for every `i`.
* `Matrix.transpose_mul_J_mul_eq_smul_iff_toBlocks`: `Mᵀ J M = c • J` in terms of the blocks of
  `M`.
* `Matrix.transpose_mul_J_mul_of_mul_J_mul_transpose` and
  `Matrix.GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff`: for an invertible matrix,
  `M J Mᵀ = c • J` and `Mᵀ J M = c • J` are equivalent.
* `Matrix.transpose_mul_J_mul_eq_det_smul`: `Aᵀ J A = det A • J`.
* `Matrix.mul_J_submatrix_mul_transpose_eq_det_smul`: `g J gᵀ = det g • J` for a matrix whose
  indices are identified with `l ⊕ l`.
* `Matrix.transpose_mul_J_mul_eq_smul_iff`: the multiplier is the determinant.
* `Matrix.det_eq_of_symplectic_adjoint_of_mul_eq_smul_one`: the same, from an adjoint `B` with
  `Aᵀ J = J B` and `B A = d • 1`.
* `Matrix.mem_symplecticGroup_iff_det_eq_one`: in rank two the symplectic matrices are the
  matrices of determinant one, `Sp(2, R) = SL(2, R)`.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/WeilPairing/PairingDet.lean`, theorems `transpose_mul_symJ_mul`,
`det_eq_of_symplectic_adjoint` and `det_eq_of_symplectic_scaling`. The last is an implication in
the source and is stated here as an equivalence, the converse being immediate.

The source states them for a matrix of its own,
`symJ : Matrix (Fin 2) (Fin 2) F := !![0, 1; -1, 0]`. That definition is **replaced** by Mathlib's
canonical `Matrix.J`, which the statements here are about, so nothing standing for `symJ` is
added. The two differ by a sign: `Matrix.J l R` is
`fromBlocks 0 (-1) 1 0`, which in rank two reads `!![0, -1; 1, 0]`. The identities are insensitive
to it, both sides being linear in the form.
The source's elliptic-curve reading — the scaling being the Weil pairing's
`e (A S) (A T) = e S T ^ deg A`, and the conclusion `det = deg` — is likewise not reproduced, no
curve occurring in any statement here.
-/

public section

namespace Matrix

section Similitude

variable {l R : Type*} [DecidableEq l] [CommRing R]

/-- For nonempty `l`, the scalar multiples of `J` determine the scalar. -/
theorem smul_J_injective [Nonempty l] : Function.Injective fun c : R ↦ c • J l R := by
  intro c d h
  obtain ⟨i⟩ := ‹Nonempty l›
  simpa [Matrix.J] using congrFun (congrFun h (Sum.inr i)) (Sum.inl i)

variable [Fintype l]

/-- **The similitude factor is unique**: two scalars by which a matrix scales `J` agree. -/
theorem eq_of_mul_J_mul_transpose_eq [Nonempty l] {M : Matrix (l ⊕ l) (l ⊕ l) R} {c d : R}
    (hc : M * J l R * Mᵀ = c • J l R) (hd : M * J l R * Mᵀ = d • J l R) : c = d :=
  smul_J_injective (hc.symm.trans hd)

/-- **Similitudes compose**: if `M` scales `J` by `a` and `N` scales `J` by `b`, then `M * N`
scales `J` by `a * b`. -/
theorem mul_mul_J_mul_transpose_eq_mul_smul {M N : Matrix (l ⊕ l) (l ⊕ l) R} {a b : R}
    (hM : M * J l R * Mᵀ = a • J l R) (hN : N * J l R * Nᵀ = b • J l R) :
    M * N * J l R * (M * N)ᵀ = (a * b) • J l R := by
  calc M * N * J l R * (M * N)ᵀ = M * (N * J l R * Nᵀ) * Mᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = (a * b) • J l R := by
        rw [hN, Matrix.mul_smul, Matrix.smul_mul, hM, smul_smul, mul_comm]

/-- **Inverses of similitudes**: if `N` is a left inverse of `M` and `M` scales `J` by a unit `c`,
then `N` scales `J` by `c⁻¹`. -/
theorem mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one {M N : Matrix (l ⊕ l) (l ⊕ l) R}
    (hNM : N * M = 1) {c : Rˣ} (h : M * J l R * Mᵀ = (c : R) • J l R) :
    N * J l R * Nᵀ = ((c⁻¹ : Rˣ) : R) • J l R := by
  calc N * J l R * Nᵀ = ((c⁻¹ : Rˣ) : R) • (N * ((c : R) • J l R) * Nᵀ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
    _ = ((c⁻¹ : Rˣ) : R) • ((N * M) * J l R * (N * M)ᵀ) := by
        rw [← h]
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = ((c⁻¹ : Rˣ) : R) • J l R := by
        rw [hNM, Matrix.one_mul, transpose_one, Matrix.mul_one]

/-- **Similitudes map to similitudes**: if `M` scales `J` by `c`, then its entrywise image under a
ring morphism `f` scales `J` by `f c`. -/
theorem map_mul_J_mul_transpose_map_eq_smul {S : Type*} [CommRing S] (f : R →+* S)
    {M : Matrix (l ⊕ l) (l ⊕ l) R} {c : R} (h : M * J l R * Mᵀ = c • J l R) :
    M.map f * J l S * (M.map f)ᵀ = f c • J l S := by
  simpa [Matrix.map_mul, Matrix.transpose_map, Matrix.map_smul', map_J] using
    congrArg (Matrix.map · f) h

/-- The block-diagonal matrix `diag(1, c • 1)` scales `J` by `c`. -/
theorem fromBlocks_one_smul_one_mul_J_mul_transpose (c : R) :
    fromBlocks (1 : Matrix l l R) 0 0 (c • 1) * J l R *
        (fromBlocks (1 : Matrix l l R) 0 0 (c • 1))ᵀ = c • J l R := by
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]

/-- **Block-scalar matrices scale `J` by the determinant**: the block matrix `g ⊗ 1` of a `2 × 2`
matrix `g`, which need not be invertible, satisfies `(g ⊗ 1) J (g ⊗ 1)ᵀ = det g • J`. -/
theorem fromBlocks_smul_one_mul_J_mul_transpose (g : Matrix (Fin 2) (Fin 2) R) :
    fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) * J l R *
        (fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1))ᵀ = g.det • J l R := by
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    det_fin_two]
  congr 1 <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> ring

/-- **Diagonal similitudes**: `diag(x) J diag(x)ᵀ = c • J` exactly when the entries `x_{inl i}`
and `x_{inr i}` of each hyperbolic pair multiply to `c`. The entries and the scalar need not be
units. -/
theorem diagonal_mul_J_mul_transpose_eq_smul_iff {x : l ⊕ l → R} {c : R} :
    diagonal x * J l R * (diagonal x)ᵀ = c • J l R ↔
      ∀ i, x (Sum.inl i) * x (Sum.inr i) = c := by
  simp only [diagonal_transpose, ← Matrix.ext_iff, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine ⟨fun h i ↦ by simpa [Matrix.J] using h (Sum.inl i) (Sum.inr i), ?_⟩
  rintro h (a | a) (b | b)
  · simp [Matrix.J]
  · by_cases hab : a = b
    · simp [Matrix.J, hab, ← h b]
    · simp [Matrix.J, hab]
  · by_cases hab : a = b
    · simp [Matrix.J, hab, ← h b, mul_comm]
    · simp [Matrix.J, hab]
  · simp [Matrix.J]

/-- If `N` is a left inverse of `M` and `M J Mᵀ = c • J`, then also `Mᵀ J M = c • J`. -/
theorem transpose_mul_J_mul_of_mul_J_mul_transpose {M N : Matrix (l ⊕ l) (l ⊕ l) R}
    (hNM : N * M = 1) {c : R} (h : M * J l R * Mᵀ = c • J l R) :
    Mᵀ * J l R * M = c • J l R := by
  have h₁ : J l R * Mᵀ = c • (N * J l R) := by
    calc J l R * Mᵀ = N * (M * J l R * Mᵀ) := by
          simp only [← Matrix.mul_assoc, hNM, Matrix.one_mul]
      _ = c • (N * J l R) := by rw [h, Matrix.mul_smul]
  calc Mᵀ * J l R * M = -(J l R * J l R) * Mᵀ * J l R * M := by
        rw [J_squared, neg_neg, Matrix.one_mul]
    _ = -(J l R * (J l R * Mᵀ) * J l R * M) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = c • (J l R * N * (-(J l R * J l R)) * M) := by
        rw [h₁]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
          Matrix.mul_assoc]
    _ = c • J l R := by
        rw [J_squared, neg_neg, Matrix.mul_one, Matrix.mul_assoc, hNM, Matrix.mul_one]

/-- **The block relations of a similitude.** A matrix `M = [[A, B], [C, D]]` satisfies
`Mᵀ J M = c • J` exactly when `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B` and `Aᵀ D - Cᵀ B = c • 1`. For `c = 1`
this is `SymplecticGroup.mem_iff_toBlocks`. -/
theorem transpose_mul_J_mul_eq_smul_iff_toBlocks {M : Matrix (l ⊕ l) (l ⊕ l) R} {c : R} :
    Mᵀ * J l R * M = c • J l R ↔
      M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
        M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = M.toBlocks₂₂ᵀ * M.toBlocks₁₂ ∧
        M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = c • 1 := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  -- The lower-left block of `Mᵀ J M` is the transpose of the upper-right one, up to sign.
  have h₂₁ : Dᵀ * A - Bᵀ * C = (Aᵀ * D - Cᵀ * B)ᵀ := by
    simp [transpose_sub]
  have h₁₂ : Cᵀ * B - Aᵀ * D = -(Aᵀ * D - Cᵀ * B) := (neg_sub _ _).symm
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj,
    Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add,
    add_zero, smul_zero, smul_neg, ← sub_eq_add_neg, sub_eq_zero, h₂₁, h₁₂, neg_inj]
  constructor
  · rintro ⟨h₁, h₂, -, h₄⟩
    exact ⟨h₁.symm, h₄.symm, h₂⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁.symm, h₃, by rw [h₃, transpose_smul, transpose_one], h₂.symm⟩

/-- For an invertible matrix, `M J Mᵀ = c • J` and `Mᵀ J M = c • J` are equivalent, for every
scalar `c`. -/
theorem GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff (M : GL (l ⊕ l) R) (c : R) :
    (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = c • J l R ↔
      (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R) = c • J l R := by
  refine ⟨transpose_mul_J_mul_of_mul_J_mul_transpose (Units.inv_mul M), fun h ↦ ?_⟩
  have hT : ((M⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ *
      (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  simpa only [transpose_transpose] using
    transpose_mul_J_mul_of_mul_J_mul_transpose hT (by simpa only [transpose_transpose] using h)

end Similitude

variable {l R : Type*} [DecidableEq l] [Fintype l] [Unique l] [CommRing R]

/-- **A rank-two matrix scales the standard symplectic form by its determinant.** -/
@[simp]
theorem transpose_mul_J_mul_eq_det_smul (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    Aᵀ * J l R * A = A.det • J l R := by
  ext (i | i) (j | j) <;>
    simp [det_sum_unique A, J, Matrix.mul_apply, Unique.eq_default i, Unique.eq_default j] <;> ring

omit [Fintype l] in
/-- **A `2 × 2` matrix scales the reindexed symplectic form by its determinant**:
`g * J * gᵀ = g.det • J`, for a matrix `g` whose index type `ι` is identified with `l ⊕ l`. -/
theorem mul_J_submatrix_mul_transpose_eq_det_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ l ⊕ l) (g : Matrix ι ι R) :
    g * (J l R).submatrix e e * gᵀ = g.det • (J l R).submatrix e e := by
  have h := transpose_mul_J_mul_eq_det_smul (gᵀ.submatrix e.symm e.symm)
  rw [transpose_submatrix, transpose_transpose, det_submatrix_equiv_self, det_transpose] at h
  have h' := congrArg (fun M ↦ M.submatrix e e) h
  simpa only [← submatrix_mul_equiv _ _ e e e, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id, submatrix_smul, Pi.smul_apply] using h'

/-- **The symplectic multiplier of a rank-two matrix is its determinant.** `A` scales the standard
symplectic form by `d` exactly when `A.det = d`. Only `A` appears: no adjoint, and no additivity
in `A`. -/
theorem transpose_mul_J_mul_eq_smul_iff {A : Matrix (l ⊕ l) (l ⊕ l) R} {d : R} :
    Aᵀ * J l R * A = d • J l R ↔ A.det = d := by
  rw [transpose_mul_J_mul_eq_det_smul]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  simpa [J] using congrFun₂ h (Sum.inr default) (Sum.inl default)

/-- **`Sp(2, R) = SL(2, R)`**: a rank-two matrix is symplectic exactly when its determinant is
one. In higher rank only the forward implication holds (`SymplecticGroup.det_eq_one`). -/
theorem mem_symplecticGroup_iff_det_eq_one {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ A.det = 1 := by
  rw [SymplecticGroup.mem_iff', ← transpose_mul_J_mul_eq_smul_iff, one_smul]

/-- **The determinant from a symplectic adjoint.** If `B` is adjoint to `A` for the form, meaning
`Aᵀ J = J B`, and `B A = d • 1`, then `det A = d`. -/
theorem det_eq_of_symplectic_adjoint_of_mul_eq_smul_one {A B : Matrix (l ⊕ l) (l ⊕ l) R} {d : R}
    (hadj : Aᵀ * J l R = J l R * B) (hBA : B * A = d • (1 : Matrix (l ⊕ l) (l ⊕ l) R)) :
    A.det = d :=
  transpose_mul_J_mul_eq_smul_iff.1 <| by rw [hadj, mul_assoc, hBA, Matrix.mul_smul, mul_one]

end Matrix
