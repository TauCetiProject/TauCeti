/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Group.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# The canonical Hilbert basis of `L²(L(Γ), τ)`

The GNS Hilbert space `L²(L(Γ), τ)` of the canonical trace `τ` on the group von Neumann algebra has
the classes `[u_g]` of the left regular unitaries as a Hilbert basis
(`TauCeti.groupVonNeumannGNSHilbertBasis`). The coordinates of the class `[x]` of `x ∈ L(Γ)` in
this basis are the Fourier coefficients of `x`
(`TauCeti.groupVonNeumannGNSHilbertBasis_repr_coe`): the GNS space is identified with `ℓ²(Γ)`
through the unitary `[x] ↦ x δ₁` (`TauCeti.groupVonNeumannGNSEquiv`). Operators on
`L²(L(Γ), τ)` that act diagonally in this basis, such as the `L²` implementers of Fourier
multipliers, are thereby diagonal operators.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §1.3 and §7.1.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

variable (Γ) in
/-- The unitary `[x] ↦ x δ₁` from `L²(L(Γ), τ)` to `ℓ²(Γ)`: the GNS unitary of the cyclic
vector `δ₁`. -/
def groupVonNeumannGNSEquiv :
    (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure Γ) :=
  (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.gnsEquiv
    (groupVonNeumannAlgebra Γ).toStarSubalgebra.subtype.toNonUnitalStarAlgHom
    (L2.countHilbertBasis ℂ Γ 1) (isCyclic_groupVonNeumannAlgebra_one Γ).dense
    fun x ↦ by simp [groupVonNeumannTrace_apply, groupVonNeumannCoeff_def]

/-- The unitary `L²(L(Γ), τ) ≃ ℓ²(Γ)` sends the class of `x ∈ L(Γ)` to `x δ₁`. -/
@[simp]
theorem groupVonNeumannGNSEquiv_apply_coe (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    groupVonNeumannGNSEquiv Γ
        ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS x :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) =
      (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ))
        (L2.countHilbertBasis ℂ Γ 1) :=
  PositiveLinearMap.gnsEquiv_apply_coe _ _ _ _ _ x

/-- The inverse of the unitary `L²(L(Γ), τ) ≃ ℓ²(Γ)` sends `δ_g` to the class of `u_g`. -/
@[simp]
theorem groupVonNeumannGNSEquiv_symm_countHilbertBasis (g : Γ) :
    (groupVonNeumannGNSEquiv Γ).symm (L2.countHilbertBasis ℂ Γ g) =
      ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS
        ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) := by
  rw [LinearIsometryEquiv.symm_apply_eq, groupVonNeumannGNSEquiv_apply_coe]
  simp [Measure.leftRegular_countHilbertBasis]

variable (Γ) in
/-- The **canonical Hilbert basis of `L²(L(Γ), τ)`**: the GNS classes of the left regular
unitaries `u_g` for the canonical trace `τ`. -/
def groupVonNeumannGNSHilbertBasis :
    HilbertBasis Γ ℂ (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS :=
  (L2.countHilbertBasis ℂ Γ).mapₗᵢ (groupVonNeumannGNSEquiv Γ).symm

/-- The canonical Hilbert basis of `L²(L(Γ), τ)` consists of the classes of the left regular
unitaries. -/
@[simp]
theorem groupVonNeumannGNSHilbertBasis_apply (g : Γ) :
    groupVonNeumannGNSHilbertBasis Γ g =
      ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS
        ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) := by
  rw [groupVonNeumannGNSHilbertBasis, HilbertBasis.mapₗᵢ_apply,
    groupVonNeumannGNSEquiv_symm_countHilbertBasis]

/-- The coordinates of the GNS class of `x ∈ L(Γ)` in the canonical Hilbert basis are the Fourier
coefficients of `x`. -/
@[simp]
theorem groupVonNeumannGNSHilbertBasis_repr_coe
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) (g : Γ) :
    (groupVonNeumannGNSHilbertBasis Γ).repr
        ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS x :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) g =
      groupVonNeumannCoeff
        (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g := by
  rw [groupVonNeumannGNSHilbertBasis, HilbertBasis.repr_mapₗᵢ, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, groupVonNeumannGNSEquiv_apply_coe,
    HilbertBasis.repr_apply_apply, groupVonNeumannCoeff_def]

end TauCeti
