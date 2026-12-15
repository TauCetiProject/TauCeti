/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import TauCeti.Data.Matrix.Block
-- Used in the body of `TauCeti.GSp.blockUpperTriangularOf`: the Levi element `diag(A, (A⁻¹)ᵀ)`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi

/-!
# The Siegel parabolic subgroup of the symplectic similitude group

Write a similitude `γ ∈ GSp(l ⊕ l, R)` in `l × l` blocks as `γ = (A B; C D)`, with multiplier
`c(γ)`. Reading the defining identity `γ J γᵀ = c(γ) • J` block by block gives
`A Dᵀ - B Cᵀ = c(γ) • 1` (`TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_sub`).

The block upper-triangular similitudes, those with `C = 0`, form the **Siegel parabolic subgroup**
(`TauCeti.GSp.siegelParabolic`). On it `A Dᵀ = c(γ) • 1`, and the upper-left block `A` is a group
morphism to `GL l R` (`TauCeti.GSp.upperLeftHom`): the lower-left block vanishes, so
`(γδ)₁₁ = A_γ A_δ`.

The block upper-triangular similitudes **of multiplier one**
(`TauCeti.GSp.siegelParabolicSimilitudeOne`) are the symplectic matrices among them: the Siegel
parabolic subgroup of the symplectic group, read inside the similitude group. Read block by block,
the symplectic condition determines such a similitude `γ = (A B; 0 D)` by its upper-left block `A`
and a symmetric matrix `S`, namely `γ = (A, A S; 0, (A⁻¹)ᵀ)`
(`TauCeti.GSp.blockUpperTriangularOf`, `TauCeti.GSp.exists_eq_blockUpperTriangularOf`). A ring
morphism `R →+* S` carries this similitude to the one attached to the images of `A` and `S`
(`TauCeti.GSp.map_blockUpperTriangularOf`).

## Main definitions

* `TauCeti.GSp.siegelParabolic`: the similitudes with vanishing lower-left block.
* `TauCeti.GSp.upperLeftHom`: the upper-left block, a morphism from the Siegel parabolic to `GL`.
* `TauCeti.GSp.siegelParabolicSimilitudeOne`: the block upper-triangular similitudes of multiplier
  one.
* `TauCeti.GSp.blockUpperTriangularOf`: the similitude `(A, A S; 0, (A⁻¹)ᵀ)`, for `A ∈ GL l R` and
  a symmetric `S`.

## Main results

* `TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_sub`: `A Dᵀ - B Cᵀ = c(γ) • 1`.
* `TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero`: `A Dᵀ = c(γ) • 1` when
  `C = 0`.
* `TauCeti.GSp.mem_siegelParabolicSimilitudeOne_iff`: the membership condition.
* `TauCeti.GSp.coe_blockUpperTriangularOf`, `TauCeti.GSp.mem_GLSymplectic_blockUpperTriangularOf`,
  `TauCeti.GSp.multiplier_blockUpperTriangularOf` and `TauCeti.GSp.map_blockUpperTriangularOf`:
  the API of `blockUpperTriangularOf`, which is block upper-triangular of multiplier one
  (`TauCeti.GSp.blockUpperTriangularOf_mem_siegelParabolicSimilitudeOne`).
* `TauCeti.GSp.exists_eq_blockUpperTriangularOf`: the block form of every block upper-triangular
  similitude of multiplier one.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), §3.1: the block upper-triangular condition defining `Γ₀(pᵐ)`.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type u} [CommRing R] [Nonempty l]

/-! ### The block form of the similitude condition -/

/-- **The block form of the similitude condition**: for a similitude `γ = (A B; C D)` with
multiplier `c`, `A Dᵀ - B Cᵀ = c • 1`. -/
theorem toBlocks₁₁_mul_transpose_toBlocks₂₂_sub (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂ᵀ -
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ᵀ =
      (multiplier l R M : R) • 1 := by
  have h := congrArg Matrix.toBlocks₁₂ (mul_J_mul_transpose M)
  rw [← fromBlocks_toBlocks ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)] at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul,
    toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero,
    smul_neg, Matrix.neg_mul] at h
  rw [← neg_inj, ← h]
  abel

/-- For a block upper-triangular similitude `γ = (A B; 0 D)` with multiplier `c`,
`A Dᵀ = c • 1`. -/
theorem toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero {M : GSp l R}
    (hM : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂ᵀ =
      (multiplier l R M : R) • 1 := by
  simpa [hM] using toBlocks₁₁_mul_transpose_toBlocks₂₂_sub M

/-! ### The Siegel parabolic and its upper-left block -/

variable (l R) in
/-- The **Siegel parabolic subgroup**: the similitudes `(A B; 0 D)` with vanishing lower-left
block. -/
def siegelParabolic : Subgroup (GSp l R) where
  carrier := {M | ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, toBlocks₂₁_mul] at hM hN ⊢
    rw [hM, hN, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, Units.val_one]
    exact toBlocks₂₁_one
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [coe_inv_eq_neg_smul_J_mul_transpose_mul_J,
      ← fromBlocks_toBlocks ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R), hM]
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_neg]

/-- Membership in the Siegel parabolic: the lower-left block vanishes. -/
@[simp]
theorem mem_siegelParabolic_iff {M : GSp l R} :
    M ∈ siegelParabolic l R ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 :=
  Iff.rfl

/-- The upper-left block of an element of the Siegel parabolic is invertible, with inverse the
upper-left block of its inverse. -/
private theorem toBlocks₁₁_mul_toBlocks₁₁_inv (M : siegelParabolic l R) :
    ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁ *
        ((M⁻¹ : siegelParabolic l R) : GSp l R).val.val.toBlocks₁₁ = 1 := by
  rw [← toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero (M⁻¹).property]
  simp only [InvMemClass.coe_inv, Units.mul_inv]
  exact toBlocks₁₁_one

variable (l R) in
/-- The **upper-left block** `A` of an element `(A B; 0 D)` of the Siegel parabolic, as a group
morphism to `GL l R`. -/
def upperLeftHom : siegelParabolic l R →* GL l R where
  toFun M := ⟨((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁,
    ((M⁻¹ : siegelParabolic l R) : GSp l R).val.val.toBlocks₁₁,
    toBlocks₁₁_mul_toBlocks₁₁_inv M, by
      simpa only [inv_inv] using toBlocks₁₁_mul_toBlocks₁₁_inv M⁻¹⟩
  map_one' := Units.ext <| by
    simp only [OneMemClass.coe_one, Units.val_one]
    exact toBlocks₁₁_one
  map_mul' M N := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero N.property

/-- The upper-left block morphism takes an element to its upper-left block. -/
@[simp]
theorem coe_upperLeftHom (M : siegelParabolic l R) :
    (upperLeftHom l R M : Matrix l l R) = ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁ :=
  (rfl)

/-! ### The block upper-triangular similitudes of multiplier one -/

section SiegelParabolicSimilitudeOne

variable (l R) in
/-- The **block upper-triangular similitudes of multiplier one**: the elements of the Siegel
parabolic whose similitude multiplier is `1`. These are the symplectic similitudes `γ = (A B; 0 D)`,
that is, the Siegel parabolic subgroup of the symplectic group, read inside the similitude group. -/
noncomputable def siegelParabolicSimilitudeOne : Subgroup (GSp l R) :=
  siegelParabolic l R ⊓ (multiplier l R).ker

/-- Membership in the block upper-triangular similitudes of multiplier one: the lower-left block
vanishes and the multiplier is `1`. -/
@[simp]
theorem mem_siegelParabolicSimilitudeOne_iff {M : GSp l R} :
    M ∈ siegelParabolicSimilitudeOne l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 ∧
        multiplier l R M = 1 := by
  simp [siegelParabolicSimilitudeOne]

-- The similitude `(A, A S; 0, (A⁻¹)ᵀ)` and its behaviour under ring morphisms do not need the
-- multiplier, hence not `Nonempty l`.
section

variable {T : Type v} [CommRing T]

omit [Nonempty l]

variable (l R) in
/-- The **block upper-triangular similitude** `(A, A S; 0, (A⁻¹)ᵀ)`, attached to an invertible
matrix `A` and a symmetric matrix `S`: the product of the Levi element `diag(A, (A⁻¹)ᵀ)`
(`TauCeti.GLSymplectic.leviHom`) and of the unipotent element `(1 S; 0 1)`. It is symplectic,
hence of multiplier one (`TauCeti.GSp.multiplier_blockUpperTriangularOf`). -/
noncomputable def blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : Sᵀ = S) :
    GSp l R :=
  ⟨GLSymplectic.leviHom A *
      GLSymplectic.ofSymplecticGroup l R
        ⟨fromBlocks 1 S 0 1, SymplecticGroup.fromBlocks_upper_mem_iff.mpr hS⟩,
    GLSymplectic_le_GSp l R (Subgroup.mul_mem _ (GLSymplectic.leviHom A).property
      (GLSymplectic.ofSymplecticGroup_mem l R _))⟩

/-- The matrix underlying the similitude `blockUpperTriangularOf A S` is `(A, A S; 0, (A⁻¹)ᵀ)`. -/
@[simp]
theorem coe_blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : Sᵀ = S) :
    ((blockUpperTriangularOf l R A S hS : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (A : Matrix l l R) ((A : Matrix l l R) * S) 0
        (((A⁻¹ : GL l R) : Matrix l l R)ᵀ) := by
  simp [blockUpperTriangularOf, fromBlocks_multiply]

/-- The similitude `blockUpperTriangularOf A S` is symplectic. -/
theorem mem_GLSymplectic_blockUpperTriangularOf (A : GL l R) (S : Matrix l l R)
    (hS : Sᵀ = S) :
    (blockUpperTriangularOf l R A S hS : GL (l ⊕ l) R) ∈ GLSymplectic l R :=
  Subgroup.mul_mem _ (GLSymplectic.leviHom A).property (GLSymplectic.ofSymplecticGroup_mem l R _)

/-- Reduction along a ring morphism carries `(A, A S; 0, (A⁻¹)ᵀ)` to the block upper-triangular
similitude attached to the reduced matrices. -/
@[simp]
theorem map_blockUpperTriangularOf (f : R →+* T) (A : GL l R) (S : Matrix l l R) (hS : Sᵀ = S) :
    map l f (blockUpperTriangularOf l R A S hS) =
      blockUpperTriangularOf l T (Matrix.GeneralLinearGroup.map f A) (S.map f)
        (by rw [← Matrix.transpose_map, hS]) := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply]
  simp only [coe_blockUpperTriangularOf]
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.GeneralLinearGroup.map_apply]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.map_apply,
    Matrix.GeneralLinearGroup.map_apply, map_mul, map_sum]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
    rw [← Matrix.GeneralLinearGroup.map_inv, Matrix.GeneralLinearGroup.map_apply]

end

/-- The multiplier of `blockUpperTriangularOf A S` is `1`. -/
@[simp]
theorem multiplier_blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : Sᵀ = S) :
    multiplier l R (blockUpperTriangularOf l R A S hS) = 1 :=
  (mem_GLSymplectic_iff _).1 (mem_GLSymplectic_blockUpperTriangularOf A S hS)

/-- `blockUpperTriangularOf A S` is block upper-triangular of multiplier one. -/
theorem blockUpperTriangularOf_mem_siegelParabolicSimilitudeOne (A : GL l R) (S : Matrix l l R)
    (hS : Sᵀ = S) : blockUpperTriangularOf l R A S hS ∈ siegelParabolicSimilitudeOne l R := by
  simp only [mem_siegelParabolicSimilitudeOne_iff, coe_blockUpperTriangularOf,
    toBlocks_fromBlocks₂₁, multiplier_blockUpperTriangularOf, and_self]

/-- **The block form of a block upper-triangular similitude of multiplier one.** Such a similitude
is the product of a Levi element `diag(A, (A⁻¹)ᵀ)` and of a unipotent element `(1 S; 0 1)` with
`S` symmetric: it is `blockUpperTriangularOf A S` for an invertible matrix `A` and a symmetric
matrix `S`. By `TauCeti.GSp.coe_blockUpperTriangularOf`, `A` is then its upper-left block and
`A S` its upper-right block. -/
theorem exists_eq_blockUpperTriangularOf {M : GSp l R}
    (hM : M ∈ siegelParabolicSimilitudeOne l R) :
    ∃ (A : GL l R) (S : Matrix l l R) (hS : Sᵀ = S), M = blockUpperTriangularOf l R A S hS := by
  obtain ⟨hC, hc⟩ := mem_siegelParabolicSimilitudeOne_iff.1 hM
  -- The upper-left block of `M` is invertible: it is the upper-left block in the Siegel parabolic.
  obtain ⟨A, h₁₁⟩ : ∃ A : GL l R, (A : Matrix l l R) =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ :=
    ⟨GSp.upperLeftHom l R ⟨M, mem_siegelParabolic_iff.2 hC⟩, GSp.coe_upperLeftHom _⟩
  -- `M` is symplectic, so `A⁻¹` times its upper-right block is symmetric and its lower-right
  -- block is `(A⁻¹)ᵀ`.
  have hA : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
      ((A⁻¹ : GL l R) : Matrix l l R) = 1 := by
    rw [← h₁₁, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hN' := GLSymplectic.mem_iff_mem_symplecticGroup.1 ((mem_GLSymplectic_iff M).2 hc)
  have hS := SymplecticGroup.isSymm_mul_toBlocks₁₂ hN' hA
  have hD := SymplecticGroup.toBlocks₂₂_eq_add_transpose hN' hA
  simp only [hC, Matrix.zero_mul, zero_add] at hD
  refine ⟨A, ((A⁻¹ : GL l R) : Matrix l l R) *
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂, hS.eq,
    Subtype.ext (Units.ext ?_)⟩
  rw [coe_blockUpperTriangularOf]
  refine (Matrix.fromBlocks_toBlocks
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)).symm.trans ?_
  refine (Matrix.fromBlocks_inj).2 ⟨h₁₁.symm, ?_, hC, hD⟩
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

end SiegelParabolicSimilitudeOne

end GSp

end TauCeti
