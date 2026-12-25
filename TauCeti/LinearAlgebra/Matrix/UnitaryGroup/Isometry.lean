/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The unitary group of a matrix as the isometry group of its form

Let `A` be a square matrix over a commutative semiring `R` with an involution `star`, with
sesquilinear form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y` on `n → R`, the form
`Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) A`. An invertible matrix `g` lies in the
unitary group `unitaryGroupOf A` exactly when `x ↦ g *ᵥ x` preserves this form
(`Matrix.mem_unitaryGroupOf_iff_forall_dotProduct`), so `x ↦ g *ᵥ x` identifies `unitaryGroupOf A`
with the isometry group of the form. No assumption on `A` is needed: neither hermitian symmetry
nor nondegeneracy.

## Main definitions

* `Matrix.unitaryGroupOf.equivIsometryGroup`: the isomorphism of `unitaryGroupOf A` with the
  isometry group of the form of `A`.

## Main results

* `Matrix.unitaryGroupOf.equivIsometryGroup_apply`: the isometry of `g ∈ unitaryGroupOf A` is
  `x ↦ g *ᵥ x`; as a linear automorphism it is `TauCeti.matrixLinearEquiv g`
  (`Matrix.unitaryGroupOf.coe_equivIsometryGroup`).
* `Matrix.unitaryGroupOf.coe_equivIsometryGroup_symm`: over a commutative ring, the invertible
  matrix of an isometry `e` is its matrix `(Pi.basisFun R n).toGL e` in the standard basis.
-/

public section

namespace Matrix

namespace unitaryGroupOf

variable {R : Type*} {n : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R] [StarRing R]

/-- **The unitary group of a matrix is the isometry group of its form.** For a square matrix `A`,
`unitaryGroupOf A` is isomorphic to the isometry group of the sesquilinear form
`⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y` of `A`, an element `g` acting on `n → R` by `x ↦ g *ᵥ x`
(`equivIsometryGroup_apply`). It is the restriction of `TauCeti.matrixLinearEquiv`. -/
noncomputable def equivIsometryGroup (A : Matrix n n R) :
    unitaryGroupOf A ≃*
      (Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) A).isometryGroup :=
  (TauCeti.matrixLinearEquiv.subgroupMap (unitaryGroupOf A)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun e ↦ by
      -- `e` is the automorphism of a matrix `g`, which lies in `U(A)` when `e` preserves the form.
      refine (Subgroup.mem_map_equiv (f := TauCeti.matrixLinearEquiv)).trans ?_
      obtain ⟨g, rfl⟩ := TauCeti.matrixLinearEquiv.surjective e
      rw [MulEquiv.symm_apply_apply, mem_unitaryGroupOf_iff_forall_dotProduct,
        LinearMap.mem_isometryGroup_iff]
      simp only [MulEquiv.trans_apply, TauCeti.matrixGeneralLinearEquiv_apply,
        Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]

/-- The isometry of the form of `A` given by `g ∈ unitaryGroupOf A` is `x ↦ g *ᵥ x`. -/
@[simp]
theorem equivIsometryGroup_apply (A : Matrix n n R) (g : unitaryGroupOf A) (x : n → R) :
    (equivIsometryGroup A g : (n → R) ≃ₗ[R] (n → R)) x = ((g : GL n R) : Matrix n n R) *ᵥ x := by
  rw [equivIsometryGroup, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply, MulEquiv.trans_apply,
    TauCeti.matrixGeneralLinearEquiv_apply]

/-- As a linear automorphism, the isometry of the form of `A` given by `g ∈ unitaryGroupOf A` is
`TauCeti.matrixLinearEquiv g`. -/
theorem coe_equivIsometryGroup (A : Matrix n n R) (g : unitaryGroupOf A) :
    (equivIsometryGroup A g : (n → R) ≃ₗ[R] (n → R)) = TauCeti.matrixLinearEquiv (g : GL n R) :=
  LinearEquiv.ext fun x ↦ (equivIsometryGroup_apply A g x).trans
    (TauCeti.matrixGeneralLinearEquiv_apply _ x).symm

end CommSemiring

section CommRing

variable [CommRing R] [StarRing R]

/-- The invertible matrix of an isometry `e` of the form of `A` is its matrix
`(Pi.basisFun R n).toGL e` in the standard basis. -/
@[simp]
theorem coe_equivIsometryGroup_symm (A : Matrix n n R)
    (e : (Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) A).isometryGroup) :
    ((equivIsometryGroup A).symm e : GL n R) = (Pi.basisFun R n).toGL e := by
  refine Units.ext <| Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [Module.Basis.val_toGL_basisFun_mulVec, ← equivIsometryGroup_apply,
    MulEquiv.apply_symm_apply]

end CommRing

end unitaryGroupOf

end Matrix
