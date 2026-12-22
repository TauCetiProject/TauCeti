/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Contracting the comultiplication with a central point

Let `H` be a commutative bialgebra over a commutative ring `R`. An `R`-point `g` of `Spec H` is an
algebra map `H → R`, and applying it to one of the two factors of the comultiplication gives two
linear maps `H → H`. If `g` is central, then they agree.

## Main results

* `TauCeti.HopfAlgebra.IsCentralPoint.lid_rTensor_comp_comul`: both contractions of the
  comultiplication with a central point agree.
-/

public section

open TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

/-- For a central point `g`, both contractions of the comultiplication with `g` agree. This is
the hypothesis of `LinearMap.coactComponentEndOfCentral`. -/
theorem IsCentralPoint.lid_rTensor_comp_comul {g : WithConv (H →ₐ[R] R)} (hg : IsCentralPoint g) :
    (TensorProduct.lid R H).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor H ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
  let m := (Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)).toLinearMap
  have h₁ : g.ofConv.toLinearMap.rTensor H = m :=
    TensorProduct.ext' fun x y ↦ by simp [m]
  have h₂ : LinearMap.tensorComponent g.ofConv.toLinearMap =
      (TensorProduct.lid R H).toLinearMap ∘ₗ m ∘ₗ (TensorProduct.comm R H H).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [m]
  rw [h₁, h₂]
  exact LinearMap.ext fun x ↦
    congrArg (TensorProduct.lid R H) ((isCentralPoint_iff_forall_map_comul_eq g).mp hg x)

end TauCeti.HopfAlgebra
