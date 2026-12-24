/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# Matrix coefficients under corestriction

Corestriction along a coalgebra morphism applies that morphism to each matrix
coefficient. This gives the coordinate formula for restricting a representation
along a morphism of affine group schemes, without requiring a finite basis. The same holds
for any coaction that is equal, rather than definitionally equal, to a corestricted one.

The calculation follows `Comodule.coefficientMatrix_corestrict`, using the same
tensor-product naturality identity for an arbitrary functional and vector.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open TauCeti TauCeti.Comodule

namespace CoalgHom

variable {R C D M : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Corestriction applies the coalgebra morphism to each matrix coefficient. -/
@[simp]
theorem matrixCoefficient_corestrict (f : C →ₗc[R] D) (φ : Module.Dual R M) (m : M) :
    (letI : Comodule R D M := Corestrict f
     matrixCoefficient (C := D) φ m) = f (matrixCoefficient (C := C) φ m) := by
  let : Comodule R D M := Corestrict f
  rw [matrixCoefficient_def, matrixCoefficient_def, corestrict_coact_apply]
  rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  exact LinearMap.congr_fun (CoassocSimps.lid_comp_map φ f.toLinearMap)
    (coact (R := R) (C := C) m)

/-- If the coaction `σ` of `M` over `D` is the coaction over `C` followed by a coalgebra morphism
`f : C → D`, then `f` maps each matrix coefficient over `C` to the one over `D`. -/
theorem matrixCoefficient_eq_of_coact_eq (f : C →ₗc[R] D) {σ : Comodule R D M}
    (h : σ.coact = f.toLinearMap.lTensor M ∘ₗ coact (R := R) (C := C) (M := M))
    (φ : Module.Dual R M) (m : M) :
    (letI := σ; matrixCoefficient (C := D) φ m) = f (matrixCoefficient (C := C) φ m) := by
  -- `σ` is the corestriction of the coaction over `C` along `f`.
  obtain rfl : σ = Corestrict f := Comodule.ext (h.trans (corestrictCoact_eq_lTensor f).symm)
  exact f.matrixCoefficient_corestrict φ m

end CoalgHom

namespace TauCeti.ComoduleCat

universe u v w x

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Every matrix coefficient of a comodule corestricted along `f` lies in the range of `f`. -/
theorem matrixCoefficient_corestrict_mem_range (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C)
    (φ : Module.Dual R ((corestrict f).obj M)) (m : (corestrict f).obj M) :
    matrixCoefficient (C := D) φ m ∈ LinearMap.range f.toLinearMap := by
  -- Read the coefficient with the corestricted comodule structure on the carrier of `M`.
  have key (ψ : Module.Dual R M) (z : M) :
      (letI : Comodule R D M := Corestrict f
       matrixCoefficient (C := D) ψ z) ∈ LinearMap.range f.toLinearMap :=
    ⟨_, (f.matrixCoefficient_corestrict ψ z).symm⟩
  exact key φ m

end TauCeti.ComoduleCat
