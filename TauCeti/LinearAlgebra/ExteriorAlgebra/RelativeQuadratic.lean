/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading

/-!
# The exterior algebra as a relative quadratic quotient

Over a commutative ring, the relative quadratic quotient by the span of the squares
is canonically the exterior algebra. The equivalence identifies the two generator maps
and sends each tensor-length component onto the corresponding exterior power.

## Source

Adapted from the unpublished `DGAInfinity-11.2-Koszulity` formalisation by The Tau Ceti
contributors, version 7, patches 24, 28 and 29
(Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
-/

public section

noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
  [IsScalarTower k kᵐᵒᵖ V]

/-- The relation submodule spanned by the squares of all generators. -/
def scalarSquareRelations : Relations k k V :=
  Submodule.span (k ⊗[k] kᵐᵒᵖ) (Set.range fun x : V ↦ tmul k k x x)

/-- The square relation submodule is the enveloping span of the diagonal tensors. -/
theorem scalarSquareRelations_eq_span : scalarSquareRelations k V =
    Submodule.span (k ⊗[k] kᵐᵒᵖ) (Set.range fun x : V ↦ tmul k k x x) := (rfl)

/-- Each diagonal tensor is in the square relation submodule. -/
theorem scalarSquare_mem (x : V) : tmul k k x x ∈ scalarSquareRelations k V :=
  Submodule.subset_span (Set.mem_range_self x)

local notation "R" => scalarSquareRelations k V
local notation "Q" => RelativeQuadraticAlgebra R

local notation "tm" => tmul k k

/-- A symmetric array of coefficients gives a sum of tensors in the span of squares.
This holds without assuming that 2 is invertible. -/
theorem sum_tmul_mem_scalarSquareRelations {I : Type*} [Fintype I] (c : I → V) (a : I → I → k)
    (hs : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j • tm (c j) (c i) ∈ R := by
  let L := (R).restrictScalars k
  have sq (f : V) : L.mkQ (tm f f) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    exact scalarSquare_mem k V f
  have swap (f g : V) : L.mkQ (tm f g) + L.mkQ (tm g f) = 0 := by
    simpa only [add_tmul, tmul_add, map_add, sq, zero_add, add_zero] using sq (g + f)
  rw [← Submodule.restrictScalars_mem k, ← Submodule.Quotient.mk_eq_zero L,
    ← Submodule.mkQ_apply, map_sum]
  simp only [map_sum, map_smul]
  rw [← Fintype.sum_prod_type (fun t : I × I ↦ a t.1 t.2 • L.mkQ (tm (c t.2) (c t.1)))]
  apply Finset.sum_ninvolution Prod.swap
  · rintro ⟨i, j⟩
    simp only [Prod.swap_prod_mk, hs i j, ← smul_add, swap, smul_zero]
  · rintro ⟨i, j⟩ h he
    have hji : j = i := congrArg Prod.fst he
    subst j
    exact h (by simp [sq])
  · simp
  · simp

/-- The square of each generator vanishes in the square quotient. -/
@[simp]
theorem scalarSquare_ι_sq_zero (x : V) : ι R x * ι R x = 0 := by
  simpa only [eval₂_tmul] using eval₂_base_ι_eq_zero R (scalarSquare_mem k V x)

private def exteriorHom : Q →ₐ[k] ExteriorAlgebra k V := by
  apply liftOfScalars R (ExteriorAlgebra.ι k)
  rw [scalarSquareRelations_eq_span, eval₂_span_eq_zero_iff]
  rintro _ ⟨x, rfl⟩
  simp

private theorem exteriorHom_ι (x : V) : exteriorHom k V (ι R x) = ExteriorAlgebra.ι k x := by
  unfold exteriorHom
  apply liftOfScalars_ι

private def squareHom : ExteriorAlgebra k V →ₐ[k] Q :=
  ExteriorAlgebra.lift k ⟨ι R, scalarSquare_ι_sq_zero k V⟩

/-- The square quotient is the exterior algebra, with the same degree-one generators. -/
def scalarSquareExteriorEquiv : Q ≃ₐ[k] ExteriorAlgebra k V := by
  apply AlgEquiv.ofAlgHom (exteriorHom k V) (squareHom k V)
  · apply ExteriorAlgebra.hom_ext
    ext x
    simp [exteriorHom_ι, squareHom]
  · apply hom_ext R (by simp)
    intro x
    simp [exteriorHom_ι, squareHom]

/-- The equivalence sends each quotient generator to the corresponding exterior generator. -/
@[simp]
theorem scalarSquareExteriorEquiv_ι (x : V) :
    scalarSquareExteriorEquiv k V (ι R x) = ExteriorAlgebra.ι k x := by
  simp [scalarSquareExteriorEquiv, exteriorHom_ι]

/-- The inverse sends each exterior generator to the corresponding quotient generator. -/
@[simp]
theorem scalarSquareExteriorEquiv_symm_ι (x : V) :
    (scalarSquareExteriorEquiv k V).symm (ExteriorAlgebra.ι k x) = ι R x := by
  rw [← scalarSquareExteriorEquiv_ι k V x, AlgEquiv.symm_apply_apply]

/-- Tensor length in the square presentation is exterior degree. -/
theorem map_lengthPiece_scalarSquareExteriorEquiv (n : ℕ) :
    (lengthPiece R n).map (scalarSquareExteriorEquiv k V).toLinearMap = ⋀[k]^n V := by
  have h : (scalarSquareExteriorEquiv k V).toLinearMap.comp (ι R) =
      ExteriorAlgebra.ι k := LinearMap.ext (scalarSquareExteriorEquiv_ι k V)
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h] using
    map_lengthPiece_eq_pow_range R (scalarSquareExteriorEquiv k V).toAlgHom n

end TauCeti.RelativeQuadraticAlgebra
