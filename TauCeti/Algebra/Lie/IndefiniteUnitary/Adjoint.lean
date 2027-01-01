/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary.Complexification
public import TauCeti.Algebra.Lie.SpecialLinear.Automorphism
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Projective
import TauCeti.LinearAlgebra.Eigenspace.BaseChange

/-!
# The adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)`

The projective complex indefinite unitary group `PU(p, q)` acts by conjugation on the real Lie
algebra `𝔰𝔲(p, q)`. Conjugation on the trace-zero complex matrices `𝔰𝔩` is the unique complex-linear
extension of this real adjoint action, and the adjoint action is faithful.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.specialAdjoint`: the adjoint action of
  `PU(p, q)` on `𝔰𝔲(p, q)`.

## Main results

In the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`:

* `eq_restrictSl_innerAut_of_forall`: conjugation on `𝔰𝔩` is the unique complex-linear extension
  of the adjoint action on `𝔰𝔲(p, q)`.
* `specialAdjoint_injective`: the adjoint representation is faithful.
* `hasEigenvalue_specialAdjoint_iff`: a real number is an eigenvalue of the adjoint action on
  `𝔰𝔲(p, q)` exactly when it is an eigenvalue of conjugation on `𝔰𝔩`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

local notation "𝐉" => indefiniteDiagonal p q ℂ

namespace Matrix

/-! ### Invariance under conjugation -/

/-- Conjugation by `U(p, q)` preserves `𝔲(p, q)`. -/
theorem indefiniteUnitaryGroup.innerAut_mem_indefiniteUnitaryLieAlgebra
    (g : indefiniteUnitaryGroup p q ℂ) {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra p q) :
    GeneralLinearGroup.innerAut (g : GL (p ⊕ q) ℂ) X ∈ indefiniteUnitaryLieAlgebra p q := by
  rw [indefiniteUnitaryLieAlgebra_def] at hX ⊢
  exact Matrix.unitaryGroupOf.innerAut_mem_unitaryLieAlgebraOf g hX

namespace ProjectiveIndefiniteUnitaryGroup

variable (γ : ProjectiveIndefiniteUnitaryGroup p q ℂ)

/-- `𝔲(p, q)` is invariant under conjugation by `PU(p, q)`. -/
theorem innerAut_mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ X ∈ indefiniteUnitaryLieAlgebra p q ↔ X ∈ indefiniteUnitaryLieAlgebra p q := by
  have hpres (δ : ProjectiveIndefiniteUnitaryGroup p q ℂ) {Y : Matrix (p ⊕ q) (p ⊕ q) ℂ}
      (hY : Y ∈ indefiniteUnitaryLieAlgebra p q) :
      innerAut δ Y ∈ indefiniteUnitaryLieAlgebra p q := by
    induction δ using QuotientGroup.induction_on with
    | H g =>
      rw [innerAut_mk]
      exact indefiniteUnitaryGroup.innerAut_mem_indefiniteUnitaryLieAlgebra g hY
  refine ⟨fun h ↦ ?_, hpres γ⟩
  have h' := hpres γ⁻¹ h
  rwa [map_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at h'

/-- `𝔰𝔲(p, q)` is invariant under conjugation by `PU(p, q)`. -/
theorem innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ X ∈ specialIndefiniteUnitaryLieAlgebra p q ↔
      X ∈ specialIndefiniteUnitaryLieAlgebra p q := by
  have htrace : ∀ Z : Matrix (p ⊕ q) (p ⊕ q) ℂ, (innerAut γ Z).trace = Z.trace :=
    AlgHom.trace_apply_matrix (innerAut γ).toAlgHom
  simp only [mem_specialIndefiniteUnitaryLieAlgebra_iff,
    innerAut_mem_indefiniteUnitaryLieAlgebra_iff, htrace]

variable (p q) in
/-- The **adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)`**: the class of `g ∈ U(p, q)` acts
by the Lie automorphism `X ↦ g X g⁻¹`. -/
def specialAdjoint :
    ProjectiveIndefiniteUnitaryGroup p q ℂ →*
      (specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q) where
  toFun γ :=
    { toFun := fun X ↦ ⟨innerAut γ X,
        (innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff γ).mpr X.property⟩
      invFun := fun X ↦ ⟨innerAut γ⁻¹ X,
        (innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff γ⁻¹).mpr X.property⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        dsimp only
        rw [map_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
      right_inv := fun X ↦ by
        apply Subtype.ext
        dsimp only
        rw [map_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      map_add' := fun X Y ↦ Subtype.ext (map_add (innerAut γ) (X : Matrix _ _ ℂ) Y)
      map_smul' := fun r X ↦ Subtype.ext (by
        -- Real scalar multiplication on complex matrices is scalar multiplication by the
        -- corresponding complex number.
        change innerAut γ (r • (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)) =
          r • innerAut γ (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul])
      map_lie' := fun {X Y} ↦ Subtype.ext (by
        simp only [LieSubalgebra.coe_bracket, Ring.lie_def, map_sub, map_mul]) }
  map_one' := by
    ext X
    simp
  map_mul' γ δ := by
    ext X
    simp [LieEquiv.mul_eq_trans]

/-- The adjoint action on `𝔰𝔲(p, q)` is conjugation on the underlying matrices. -/
@[simp]
theorem coe_specialAdjoint_apply (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (specialAdjoint p q γ X : Matrix (p ⊕ q) (p ⊕ q) ℂ) = innerAut γ X :=
  (rfl)

/-- Conjugation on `𝔰𝔩` restricts to the adjoint action on `𝔰𝔲(p, q)`. -/
@[simp]
theorem restrictSl_innerAut_specialIndefiniteUnitaryIncl
    (X : specialIndefiniteUnitaryLieAlgebra p q) :
    AlgEquiv.restrictSl (innerAut γ) (specialIndefiniteUnitaryIncl p q X) =
      specialIndefiniteUnitaryIncl p q (specialAdjoint p q γ X) := by
  apply Subtype.ext
  rw [AlgEquiv.coe_restrictSl_apply, coe_specialIndefiniteUnitaryIncl,
    coe_specialIndefiniteUnitaryIncl, coe_specialAdjoint_apply]

/-- **Conjugation on `𝔰𝔩` is the complexification of the adjoint action on `𝔰𝔲(p, q)`**: it is the
unique complex-linear extension of that action. -/
theorem eq_restrictSl_innerAut_of_forall
    (φ : sl (p ⊕ q) ℂ →ₗ[ℂ] sl (p ⊕ q) ℂ)
    (h : ∀ X : specialIndefiniteUnitaryLieAlgebra p q,
      φ (specialIndefiniteUnitaryIncl p q X) =
        specialIndefiniteUnitaryIncl p q (specialAdjoint p q γ X)) :
    φ = (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap := by
  refine isBaseChange_specialIndefiniteUnitaryIncl.algHom_ext _ _ fun X ↦ ?_
  exact (h X).trans (restrictSl_innerAut_specialIndefiniteUnitaryIncl γ X).symm

/-- **The adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)` is faithful.** -/
theorem specialAdjoint_injective : Function.Injective (specialAdjoint p q) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  have hid : (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap = LinearMap.id :=
    (eq_restrictSl_innerAut_of_forall γ LinearMap.id (by simp [hγ])).symm
  have hr : AlgEquiv.restrictSl (innerAut γ) = AlgEquiv.restrictSl 1 := by
    refine LieEquiv.ext fun X ↦ ?_
    have hX := LinearMap.congr_fun hid X
    simpa using hX
  apply innerAut_injective (p := p) (q := q) (K := ℂ)
  rw [map_one]
  exact AlgEquiv.restrictSl_injective hr

/-! ### Spectra -/

/-- A real number is an eigenvalue of the adjoint action on `𝔰𝔲(p, q)` exactly when it is an
eigenvalue of conjugation on its complexification `𝔰𝔩`. -/
theorem hasEigenvalue_specialAdjoint_iff (μ : ℝ) :
    Module.End.HasEigenvalue (specialAdjoint p q γ).toLinearEquiv.toLinearMap μ ↔
      Module.End.HasEigenvalue
        (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap (μ : ℂ) := by
  exact (isBaseChange_specialIndefiniteUnitaryIncl.hasEigenvalue_algebraMap_iff
    (f := (specialAdjoint p q γ).toLinearEquiv.toLinearMap)
    (φ := (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap)
    (restrictSl_innerAut_specialIndefiniteUnitaryIncl γ) μ).symm

end ProjectiveIndefiniteUnitaryGroup

end Matrix

end TauCeti

end
