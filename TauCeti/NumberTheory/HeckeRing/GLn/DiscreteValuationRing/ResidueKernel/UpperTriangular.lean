/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Residue.Echelon
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Upper triangular representatives of the single cosets of `GL_n(R) η_j GL_n(R)`

Let `R` be a discrete valuation ring embedded in a field `K`, with residue field `k` and
uniformizer `ϖ` with image `π` in `K`, let `K₀ = GL_n(R)`, and for `0 ≤ j ≤ n` let
`η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`). The left cosets `g K₀` in
`K₀ η_j K₀` correspond to the `j`-dimensional subspaces `U` of `kⁿ`. This file gives a
representative adapted to the Iwasawa decomposition of `GL_n(K)`: the coset of `U` contains `u d`
with `u` upper unitriangular over `R` and `d` diagonal, with entry `π` at the `j` positions of first
nonzero coordinates of vectors of `U`, and `1` elsewhere. So a function on `GL_n(K)` which is
right invariant under `K₀`, and left equivariant for a character of the upper triangular subgroup
trivial on integral unipotent elements, takes on the coset of `U` a value which depends only on the
Schubert cell of `U`.

## Main results

* `HeckeRing.GLn.exists_isCosetSystem_minusculeDiag_upperUnitriangular_mul_diagonal`: the
  representatives `u d` of the left cosets of `K₀` in `K₀ η_j K₀`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford (1995),
  Chapter V, §2.
-/

public section

open Matrix Module IsLocalRing TauCeti

namespace HeckeRing.GLn

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **Upper triangular representatives of the single cosets of `K₀ η_j K₀`.** For `j ≤ n` there are
upper unitriangular matrices `u_U` over `R`, one for each subspace `U` of `kⁿ`, such that the cosets
`u_U d_U K₀`, for `U` of dimension `j`, are distinct with union `K₀ η_j K₀`. Here `d_U` is the
diagonal matrix with entry `π` at the positions of the first nonzero coordinates of vectors of `U`,
that is at the `i` such that `n - 1 - i` is a pivot of `U` for the reversed standard basis, and `1`
elsewhere. -/
theorem exists_isCosetSystem_minusculeDiag_upperUnitriangular_mul_diagonal (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) :
    ∃ u : Submodule (ResidueField R) (Fin n → ResidueField R) → upperUnitriangularGroup (Fin n) R,
      Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
        fun U : {U : Submodule (ResidueField R) (Fin n → ResidueField R) //
            finrank (ResidueField R) U = j} ↦
          GeneralLinearGroup.map (algebraMap R K) (u U) *
            GeneralLinearGroup.diagonal fun i : Fin n ↦
              if i.rev ∈ ((Pi.basisFun (ResidueField R) (Fin n)).reindex
                Fin.revPerm).flagPivots U.val then π else 1 := by
  choose u hu using
    exists_upperUnitriangularGroup_residueKer_diagonal_mul_transpose_eq (n := n) hϖ.not_isUnit
  refine ⟨u, ?_⟩
  set P := ((Pi.basisFun (ResidueField R) (Fin n)).reindex Fin.revPerm).flagPivots
  -- `g U = u_U d_U`; its transpose is the image of an integral matrix with reduction of kernel `U`
  let g (U : Submodule (ResidueField R) (Fin n → ResidueField R)) : GL (Fin n) K :=
    GeneralLinearGroup.map (algebraMap R K) (u U) *
      GeneralLinearGroup.diagonal fun i : Fin n ↦ if i.rev ∈ P U then π else 1
  have h := isCosetSystem_minusculeDiag_transpose_reps hϖ hπ hj
    (fun U ↦ (GeneralLinearGroup.transposeMulEquiv (Fin n) (g U)).unop) fun U _ ↦ by
      let v : GL (Fin n) R := (GeneralLinearGroup.transposeMulEquiv (Fin n) (u U)).unop
      refine ⟨_, ((v⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        diagonal fun i : Fin n ↦ if i.rev ∈ P U then 1 else ϖ, ?_, ?_, hu U⟩
      · rw [GeneralLinearGroup.coe_unop_transposeMulEquiv, Units.val_mul, transpose_mul,
          GeneralLinearGroup.coe_diagonal_apply, diagonal_transpose, Matrix.map_mul,
          diagonal_map (map_zero _), GeneralLinearGroup.val_map_apply, transpose_map]
        congr 2
        funext i
        simp only [P, apply_ite (algebraMap R K), apply_ite Units.val, hπ, map_one, Units.val_one]
      · have hv : ((u U : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ = v :=
          (GeneralLinearGroup.coe_unop_transposeMulEquiv _ (u U : GL (Fin n) R)).symm
        rw [hv, Matrix.mul_assoc, Units.mul_inv_cancel_left, diagonal_mul_diagonal,
          smul_one_eq_diagonal]
        congr 1
        funext i
        split_ifs <;> simp
  simpa only [GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv] using h

end HeckeRing.GLn
