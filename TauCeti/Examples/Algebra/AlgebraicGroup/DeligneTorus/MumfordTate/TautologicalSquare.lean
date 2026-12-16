/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Product

/-!
# The Mumford–Tate group of `H₁ ⊕ H₁` of a CM elliptic curve

For the elliptic curve `ℂ/ℤ[i]`, with complex multiplication by `ℚ(i)`, the real representation
of the Deligne torus `S` on `H₁(ℂ/ℤ[i], ℝ) = ℂ` is the tautological one
(`TauCeti.DeligneTorus.tautologicalComodule`), and its Mumford–Tate group lies in the torus
`Res_{ℚ(i)/ℚ} 𝔾ₘ`, the centralizer of the matrix `J` of multiplication by `i`
(`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule`). This
file treats `H₁ ⊕ H₁`, the representation `ℂ × ℂ` with `S` acting diagonally, in the basis
`(1, i, 1, i)` (`TauCeti.DeligneTorus.squareBasis`). Its Mumford–Tate group is the diagonal copy
of `Res_{ℚ(i)/ℚ} 𝔾ₘ`, not its square. This file checks:

* the Mumford–Tate group lies in `Res_{ℚ(i)/ℚ} GL₂`, the centralizer of `J ⊕ J`, because
  multiplication by `i` on both factors is an endomorphism of the representation, with matrix
  `J ⊕ J`;
* it lies in the block diagonal `{diag(A, A)}`: the swap of the two factors and the projection
  onto the first are endomorphisms of the representation, so `X_{i,j} - X_{i+2,j+2}`, `X_{i,j+2}`
  and `X_{i+2,j}` lie in its ideal. Together with the first item, it lies in the diagonal copy
  `{diag(A, A) : AJ = JA}` of `Res_{ℚ(i)/ℚ} 𝔾ₘ`;
* so it is not the square `Res_{ℚ(i)/ℚ} 𝔾ₘ × Res_{ℚ(i)/ℚ} 𝔾ₘ`, the block-diagonal matrices
  commuting with `J ⊕ J`: the point `diag(1, 1, 2, 2)` of the square does not lie in it.

## Main declarations

All in the namespace `TauCeti.DeligneTorus`:

* `tautologicalSquareComodule`: the representation `ℂ × ℂ` of `S`.
* `centralizerHopfIdeal_mulI_le_mumfordTateHopfIdeal_tautologicalSquareComodule`:
  `MT ⊆ Res_{ℚ(i)/ℚ} GL₂`, the centralizer of `J ⊕ J`.
* `genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`,
  `genericMatrix_castAdd_natAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`,
  `genericMatrix_natAdd_castAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`:
  `MT ⊆ {diag(A, A)}`.
* `not_mumfordTateHopfIdeal_tautologicalSquareComodule_le_ker_blockPoint`:
  `diag(1, 1, 2, 2)`, a point of the square (block-diagonal, and commuting with `J ⊕ J` by
  `blockPoint_commute`), is not in `MT`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, p. 31 (the aside after Definition 2.16).
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- The representation `ℂ × ℂ` of `S`. -/
noncomputable abbrev tautologicalSquareComodule : Comodule ℝ S (ℂ × ℂ) :=
  letI := tautologicalComodule
  Comodule.Prod

attribute [local instance] tautologicalSquareComodule

/-- The basis `((1, 0), (i, 0), (0, 1), (0, i))` of `ℂ × ℂ`, the product of the bases `(1, i)` of
the two factors. -/
noncomputable abbrev squareBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

private theorem finSumFinEquiv_symm_zero : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 :=
  rfl
private theorem finSumFinEquiv_symm_one : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 :=
  rfl
private theorem finSumFinEquiv_symm_two : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 :=
  rfl
private theorem finSumFinEquiv_symm_three : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 :=
  rfl

local notation "hsq" => comoduleDeligneHom (M := ℂ × ℂ) squareBasis

/-- The Mumford–Tate ideal of `H₁ ⊕ H₁` contains the centralizer ideal of the block-swap matrix:
the swap of the two factors is an endomorphism of the representation `ℂ × ℂ`. -/
theorem centralizerHopfIdeal_swap_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    ((LinearMap.snd ℝ ℂ ℂ).prod (LinearMap.fst ℝ ℂ ℂ))
    (Comodule.prodLift Comodule.prodSnd Comodule.prodFst).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- The Mumford–Tate ideal of `H₁ ⊕ H₁` contains the centralizer ideal of `diag(1, 1, 0, 0)`, the
matrix of the projection onto the first factor, an endomorphism of the representation
`ℂ × ℂ`. -/
theorem centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    (LinearMap.inl ℝ ℂ ℂ ∘ₗ LinearMap.fst ℝ ℂ ℂ)
    (Comodule.prodInl.comp Comodule.prodFst).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- **The Mumford–Tate group of `H₁ ⊕ H₁` lies in `Res_{ℚ(i)/ℚ} GL₂`**, the centralizer of
`J ⊕ J`: multiplication by `i` on both factors is an endomorphism of `ℂ × ℂ`, with matrix
`J ⊕ J`. -/
theorem centralizerHopfIdeal_mulI_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  let mulI : Comodule.Hom ℝ S ℂ ℂ :=
    ⟨LinearMap.mulLeft ℝ Complex.I, map_mulLeft_comp_tautologicalComodule_coact Complex.I⟩
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    ((LinearMap.mulLeft ℝ Complex.I ∘ₗ LinearMap.fst ℝ ℂ ℂ).prod
      (LinearMap.mulLeft ℝ Complex.I ∘ₗ LinearMap.snd ℝ ℂ ℂ))
    (Comodule.prodLift (mulI.comp Comodule.prodFst) (mulI.comp Comodule.prodSnd)).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- **The two diagonal blocks agree on the Mumford–Tate group of `H₁ ⊕ H₁`**:
`X_{i,j} - X_{i+2,j+2}` lies in its ideal. -/
theorem genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.castAdd 2 i) (Fin.castAdd 2 j) -
        genericMatrix ℚ 4 (Fin.natAdd 2 i) (Fin.natAdd 2 j) ∈
      mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_swap_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.castAdd 2 i) (Fin.natAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **The upper right block vanishes on the Mumford–Tate group of `H₁ ⊕ H₁`**: `X_{i,j+2}` lies in
its ideal. -/
theorem genericMatrix_castAdd_natAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule
    (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.castAdd 2 i) (Fin.natAdd 2 j) ∈ mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  rw [← HopfIdeal.mem_toIdeal, ← Ideal.neg_mem_iff, HopfIdeal.mem_toIdeal]
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.castAdd 2 i) (Fin.natAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **The lower left block vanishes on the Mumford–Tate group of `H₁ ⊕ H₁`**: `X_{i+2,j}` lies in
its ideal. -/
theorem genericMatrix_natAdd_castAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule
    (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.natAdd 2 i) (Fin.castAdd 2 j) ∈ mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.natAdd 2 i) (Fin.castAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The rational point `diag(1, 1, 2, 2)` of `GL₄`: the pair `(1, 2)` of points of
`Res_{ℚ(i)/ℚ} 𝔾ₘ` in the two diagonal blocks. -/
noncomputable abbrev blockPoint : GL (Fin 4) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 1, 2, 2])
    (by simp [Fin.prod_univ_four])

/-- `diag(1, 1, 2, 2)` commutes with `J ⊕ J`, the matrix of multiplication by `i` on both factors.
Since it is also block-diagonal, it is a point of `Res_{ℚ(i)/ℚ} 𝔾ₘ × Res_{ℚ(i)/ℚ} 𝔾ₘ`. -/
theorem blockPoint_commute :
    Commute (blockPoint : Matrix (Fin 4) (Fin 4) ℚ)
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **The Mumford–Tate group of `H₁ ⊕ H₁` is not the square of the torus.** The point
`diag(1, 1, 2, 2)` of `Res_{ℚ(i)/ℚ} 𝔾ₘ × Res_{ℚ(i)/ℚ} 𝔾ₘ` (block-diagonal, and commuting with
`J ⊕ J` by `blockPoint_commute`) does not lie in the Mumford–Tate group: it takes the value `-1`
on `X₀₀ - X₂₂`, which lies in its ideal. -/
theorem not_mumfordTateHopfIdeal_tautologicalSquareComodule_le_ker_blockPoint :
    ¬ (mumfordTateHopfIdeal hsq).toIdeal ≤
      RingHom.ker ((generalLinearToPoint (R := ℚ) 4 blockPoint).ofConv : _ →+* ℚ) := by
  intro h
  have := h (genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule 0 0)
  rw [RingHom.mem_ker] at this
  norm_num [genericMatrix_apply] at this

end TauCeti.DeligneTorus
