/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Contracting the comultiplication with a central point

Let `H` be a commutative bialgebra over a commutative ring `R`. A point `g` of `Spec H` over an
`R`-algebra `A` is an algebra map `H → A`, and applying it to one of the two factors of the
comultiplication gives two linear maps `H → H ⊗ A` and `H → A ⊗ H`. If `g` is central, then they
agree up to exchanging the two factors. For `A = R` they are two linear maps `H → H`, which agree.

## Main results

* `TauCeti.HopfAlgebra.IsCentralPoint.map_comul_eq_comm_map_comul`: a central point restricts the
  comultiplication symmetrically.
* `TauCeti.HopfAlgebra.IsCentralPoint.lid_rTensor_comp_comul`: both contractions of the
  comultiplication with a central point agree.
-/

public section

open TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

/-- **A central point restricts the comultiplication symmetrically.** For a central point `g` over
`A`, applying `g` to the right factor of the comultiplication agrees with applying it to the left
factor, up to exchanging the two factors. This is the coordinate form of `x g = g x` for the
universal point `x`. -/
theorem IsCentralPoint.map_comul_eq_comm_map_comul {A : Type*} [CommRing A] [Algebra R A]
    {g : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g) (x : H) :
    TensorProduct.map LinearMap.id g.ofConv.toLinearMap (Coalgebra.comul x) =
      TensorProduct.comm R A H
        (TensorProduct.map g.ofConv.toLinearMap LinearMap.id (Coalgebra.comul x)) := by
  have h := (isCentralPoint_iff_forall_map_comul_eq g).mp hg x
  rw [← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply] at h
  simpa [LinearMap.rTensor_def, TensorProduct.map_comm] using
    (congrArg (TensorProduct.comm R A H) h).symm

/-- For a central point `g`, both contractions of the comultiplication with `g` agree. This is
the hypothesis of `LinearMap.coactComponentEndOfCentral`. -/
theorem IsCentralPoint.lid_rTensor_comp_comul {g : WithConv (H →ₐ[R] R)} (hg : IsCentralPoint g) :
    (TensorProduct.lid R H).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor H ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
  refine LinearMap.ext fun x ↦ ?_
  simpa [LinearMap.rTensor_def, LinearMap.lTensor_def, LinearMap.tensorComponent_def] using
    (congrArg (TensorProduct.rid R H) (hg.map_comul_eq_comm_map_comul x)).symm

end TauCeti.HopfAlgebra
