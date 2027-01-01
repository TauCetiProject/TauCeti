/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.AdjointGroup
public import TauCeti.Algebra.Lie.IndefiniteUnitary.Adjoint
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# The adjoint representation of `PU(p, q)` and the adjoint group of `𝔰𝔲(p, q)`

The projective complex indefinite unitary group `PU(p, q)` acts by conjugation on the real Lie
algebra `𝔰𝔲(p, q)`. By the polar decomposition, every element of `U(p, q)` is a product of two
exponentials of `𝔲(p, q)`. Removing scalar multiples of the identity changes neither conjugation nor
the class in `PU(p, q)`, and conjugation by `exp X` is `exp (ad X)`. Hence the adjoint action is an
isomorphism `PU(p, q) ≅ Int(𝔰𝔲(p, q))`.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.specialAdjointEquiv`: the isomorphism of
  `PU(p, q)` with the adjoint group of `𝔰𝔲(p, q)`.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_eq_mul_of_val_eq_exp`: every element of
  `U(p, q)` factors as a product of two exponentials.

In the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`:

* `specialAdjoint_eq_normedExp_ad`: conjugation by an exponential of `X ∈ 𝔰𝔲(p, q)` is the
  exponential of `ad X`.
* `range_specialAdjoint`: the image of the adjoint action is the adjoint group.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal LieAlgebra.SpecialLinear Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-! ### Exponential factorization -/

namespace TauCeti.Matrix.indefiniteUnitaryGroup

/-- Every complex indefinite unitary matrix is a product of two exponentials of elements of
its indefinite unitary Lie algebra. -/
theorem exists_eq_mul_of_val_eq_exp (g : indefiniteUnitaryGroup p q ℂ) :
    ∃ k e : indefiniteUnitaryGroup p q ℂ, ∃ L ∈ indefiniteUnitaryLieAlgebra p q,
      ∃ X ∈ indefiniteUnitaryLieAlgebra p q,
        g = k * e ∧
          ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L ∧
          ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp X := by
  obtain ⟨⟨⟨u, v⟩, ⟨X, hXanti⟩⟩, hgx, -⟩ :=
    indefiniteUnitaryGroup.existsUnique_fromBlocksHom_mul_exp g
  dsimp only at hgx
  obtain ⟨L₁, hL₁, he₁, -⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup u.property
  obtain ⟨L₂, hL₂, he₂, -⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup v.property
  let L : Matrix (p ⊕ q) (p ⊕ q) ℂ := fromBlocks L₁ 0 0 L₂
  have hL : L ∈ indefiniteUnitaryLieAlgebra p q := by
    rw [mem_indefiniteUnitaryLieAlgebra_iff, indefiniteDiagonal_eq_fromBlocks]
    simp [L, fromBlocks_conjTranspose, fromBlocks_multiply, hL₁, hL₂,
      fromBlocks_neg]
  let k : indefiniteUnitaryGroup p q ℂ := indefiniteUnitaryGroup.fromBlocksHom p q ℂ (u, v)
  have hk : ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L := by
    rw [indefiniteUnitaryGroup.val_fromBlocksHom]
    simp only [L, Matrix.exp_fromBlocks_diagonal, he₁, he₂]
  have hXh : ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ))ᴴ = X :=
    isHermitian_iff_isSelfAdjoint.mpr X.property
  have hXm : (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q := by
    rw [mem_indefiniteUnitaryLieAlgebra_iff, hXh]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hXanti)
  let e : indefiniteUnitaryGroup p q ℂ := expU ⟨X, indefiniteUnitaryLieAlgebra_def p q ▸ hXm⟩
  have he : ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := coe_expU _
  have hprod : g = k * e := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, he]
    exact hgx
  exact ⟨k, e, L, hL, X, hXm, hprod, hk, he⟩

end TauCeti.Matrix.indefiniteUnitaryGroup

/-! ### The adjoint group -/

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

/-- **Conjugation by an exponential is the exponential of the adjoint derivation.** -/
theorem specialAdjoint_eq_normedExp_ad (g : indefiniteUnitaryGroup p q ℂ)
    (X : specialIndefiniteUnitaryLieAlgebra p q)
    (hg : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)) :
    specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) =
      (LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X).normedExp := by
  refine LieEquiv.ext fun Y ↦ Subtype.ext ?_
  let f : specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℂ :=
    (specialIndefiniteUnitaryLieAlgebra p q).toSubmodule.subtype
  have h := (LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X
    ).linearMap_normedExp_apply_eq_exp f
      (A := TauCeti.Lie.continuousCommutator ℝ (X : Matrix (p ⊕ q) (p ⊕ q) ℂ))
      (fun Z ↦ by
        rw [TauCeti.Lie.continuousCommutator_apply]
        simp only [f, LieDerivation.ad_apply_apply]
        -- The inclusion of a Lie subalgebra sends brackets to brackets of the underlying matrices.
        exact (LieSubalgebra.coe_bracket (x := X) (y := Z)).symm) Y
  rw [TauCeti.Lie.exp_continuousCommutator_apply] at h
  have hf (Z : specialIndefiniteUnitaryLieAlgebra p q) :
      f Z = (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) := rfl
  rw [coe_specialAdjoint_apply,
    ← hf ((LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X).normedExp Y), h,
    innerAut_mk, GeneralLinearGroup.innerAut_apply,
    Matrix.coe_units_inv, hg, Matrix.exp_neg, hf]

-- The exponential step in the proof of `range_specialAdjoint`.
private theorem specialAdjoint_mem_adjointGroup_of_val_eq_exp (g : indefiniteUnitaryGroup p q ℂ)
    {L : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hL : L ∈ indefiniteUnitaryLieAlgebra p q)
    (hg : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L) :
    specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) ∈
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) := by
  -- Remove the scalar part of `L`; its exponential is a scalar that does not affect conjugation.
  obtain ⟨X, c, -, hLc⟩ := exists_eq_add_smul_one_of_mem_indefiniteUnitaryLieAlgebra hL
  let k : indefiniteUnitaryGroup p q ℂ :=
    expU ⟨X, indefiniteUnitaryLieAlgebra_def p q ▸
      specialIndefiniteUnitaryLieAlgebra_le X.property⟩
  have hk : ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := coe_expU _
  let d : ℂ := NormedSpace.exp c
  have hgk : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      d • ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
    have hS : c • (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) = Matrix.scalar (p ⊕ q) c :=
      (Matrix.smul_one_eq_diagonal c).trans (Matrix.scalar_apply c).symm
    have hcomm : Commute (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)
        (c • (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ)) :=
      (Commute.one_right _).smul_right c
    rw [hg, hk, hLc, NormedSpace.exp_add_of_commute hcomm, hS, Matrix.exp_scalar,
      Matrix.mul_smul, Matrix.mul_one]
  have hunit : (g : GL (p ⊕ q) ℂ) =
      (NormedSpace.isUnit_exp c).unit • (k : GL (p ⊕ q) ℂ) := by
    apply Units.ext
    rw [Units.val_smul]
    exact hgk.trans (congrArg (· • ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ))
      (NormedSpace.isUnit_exp c).unit_spec.symm)
  have heq : specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) =
      specialAdjoint p q (k : ProjectiveIndefiniteUnitaryGroup p q ℂ) := by
    refine LieEquiv.ext fun Y ↦ Subtype.ext ?_
    simp only [coe_specialAdjoint_apply, innerAut_mk, hunit,
      GeneralLinearGroup.innerAut_units_smul]
  rw [heq, specialAdjoint_eq_normedExp_ad k X hk]
  exact LieAlgebra.normedExp_ad_mem_adjointGroup X

/-- **The image of the adjoint representation of `PU(p, q)` is the adjoint group of `𝔰𝔲(p, q)`.** -/
@[simp]
theorem range_specialAdjoint :
    (specialAdjoint p q).range =
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    induction γ using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨k, e, L, hL, X, hX, hprod, hk, he⟩ :=
        indefiniteUnitaryGroup.exists_eq_mul_of_val_eq_exp g
      rw [hprod, QuotientGroup.mk_mul, map_mul]
      exact mul_mem (specialAdjoint_mem_adjointGroup_of_val_eq_exp k hL hk)
        (specialAdjoint_mem_adjointGroup_of_val_eq_exp e hX he)
  · rw [LieAlgebra.adjointGroup_le_iff]
    intro X
    let g : indefiniteUnitaryGroup p q ℂ :=
      expU ⟨X,
        indefiniteUnitaryLieAlgebra_def p q ▸ specialIndefiniteUnitaryLieAlgebra_le X.property⟩
    exact ⟨(g : ProjectiveIndefiniteUnitaryGroup p q ℂ),
      specialAdjoint_eq_normedExp_ad g X (coe_expU _)⟩

variable (p q) in
/-- **`PU(p, q)` is isomorphic to the adjoint group of `𝔰𝔲(p, q)`**, through conjugation. -/
def specialAdjointEquiv :
    ProjectiveIndefiniteUnitaryGroup p q ℂ ≃*
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) :=
  (MonoidHom.ofInjective (specialAdjoint_injective (p := p) (q := q))).trans
    (MulEquiv.subgroupCongr range_specialAdjoint)

/-- The isomorphism `PU(p, q) ≅ Int(𝔰𝔲(p, q))` is given by the adjoint representation. -/
@[simp]
theorem coe_specialAdjointEquiv (γ : ProjectiveIndefiniteUnitaryGroup p q ℂ) :
    (specialAdjointEquiv p q γ :
      specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q) =
      specialAdjoint p q γ :=
  (rfl)

/-- The inverse isomorphism sends an inner automorphism to the unique element of `PU(p, q)` acting
by it. -/
@[simp]
theorem specialAdjoint_specialAdjointEquiv_symm
    (φ : LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q)) :
    specialAdjoint p q ((specialAdjointEquiv p q).symm φ) = φ := by
  rw [← coe_specialAdjointEquiv, MulEquiv.apply_symm_apply]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

end
