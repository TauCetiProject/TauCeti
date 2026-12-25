/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The kernels of the projections of a product

The kernel of the projection from a product `G₁ × G₂` of affine groups to one factor is the other
factor. In coordinates, the kernel Hopf ideal of the inclusion of one tensor factor is the kernel of
the counit projection to the other. This holds over every commutative ring.

## Main results

* `CommHopfAlgCat.mem_kernelHopfIdeal_includeRight_iff`: the kernel of the projection to the right
  factor is the left factor.
* `CommHopfAlgCat.mem_kernelHopfIdeal_includeLeft_iff`: the kernel of the projection to the left
  factor is the right factor.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5.
-/

public section

open TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v

open _root_.CommHopfAlgCat (includeLeft includeRight)
open _root_.TauCeti.Bialgebra.TensorProduct

variable {R : Type u} [CommRing R] (H K : _root_.CommHopfAlgCat.{v} R)

/-- The kernel of the projection from a product to its right factor is the left factor, whose
coordinate map is `projectLeft`. -/
theorem _root_.CommHopfAlgCat.mem_kernelHopfIdeal_includeRight_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeRight H K) ↔ projectLeft x = 0 := by
  -- `lTensor` of the counit is by definition the linear map underlying this algebra map.
  have h : projectLeft x = TensorProduct.rid R H
      (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R K) x) :=
    LinearMap.congr_fun projectLeft_toLinearMap x
  have hi : ((includeRight H K).hom : K →+* H ⊗[R] K) =
      Algebra.TensorProduct.includeRightRingHom := RingHom.ext fun y ↦ by simp
  rw [← HopfIdeal.mem_toIdeal, kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal, hi,
    ← Algebra.TensorProduct.lTensor_ker (A := H) (Bialgebra.counitAlgHom R K)
      Bialgebra.counit_surjective,
    RingHom.mem_ker, h, (TensorProduct.rid R H).map_eq_zero_iff, AlgHom.coe_toRingHom]

/-- The kernel of the projection from a product to its left factor is the right factor, whose
coordinate map is `projectRight`. -/
theorem _root_.CommHopfAlgCat.mem_kernelHopfIdeal_includeLeft_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeLeft H K) ↔ projectRight x = 0 := by
  -- `rTensor` of the counit is by definition the linear map underlying this algebra map.
  have h : projectRight x = TensorProduct.lid R K
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R K) x) :=
    LinearMap.congr_fun projectRight_toLinearMap x
  have hi : ((includeLeft H K).hom : H →+* H ⊗[R] K) =
      Algebra.TensorProduct.includeLeftRingHom := RingHom.ext fun y ↦ by simp
  rw [← HopfIdeal.mem_toIdeal, kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal, hi,
    ← Algebra.TensorProduct.rTensor_ker (S := R) (C := K) (Bialgebra.counitAlgHom R H)
      Bialgebra.counit_surjective,
    RingHom.mem_ker, h, (TensorProduct.lid R K).map_eq_zero_iff, AlgHom.coe_toRingHom]

end TauCeti.CommHopfAlgCat
