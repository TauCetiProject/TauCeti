/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

/-!
# Centralizers in the general linear group

Let `L = Spec C` be an affine group over a commutative ring `k`, with `C` projective over `k`, and
let `L → GL_n` be a homomorphism with coordinate map `π`. The centralizer of `L` in `GL_n` is cut
out by linear equations on the matrix of a point.

## Main results

* `TauCeti.GeneralLinear.centralizerHopfIdeal_le_ker_iff_sum_tmul`: a point with matrix `M` lies in
  the centralizer exactly when `M` commutes with the matrix of `π`.
-/

public section

open TensorProduct WithConv

universe u v w

namespace TauCeti.GeneralLinear

open BialgHom

variable {k : Type u} [CommRing k] {n : ℕ} {C : Type w} [CommRing C] [Bialgebra k C]
  [Module.Projective k C]

/-- The linear equations of the centralizer in `GL_n`: a point with matrix `M` centralizes `L`
exactly when `M` commutes with the matrix of `π`, in matrices over `A ⊗[k] C`. -/
theorem centralizerHopfIdeal_le_ker_iff_sum_tmul (π : coordinateHopfAlgebra k n →ₐc[k] C)
    {A : Type v} [CommRing A] [Algebra k A] (a : WithConv (coordinateHopfAlgebra k n →ₐ[k] A)) :
    (centralizerHopfIdeal π).toIdeal ≤
        RingHom.ker (a.ofConv : coordinateHopfAlgebra k n →+* A) ↔
      ∀ i j,
        ∑ l, (pointsMulEquiv n a).val i l ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val l j =
        ∑ l, (pointsMulEquiv n a).val l j ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val i l := by
  have hπ (f : C →ₐ[k] A ⊗[k] C) :
      mapDomain π (toConv f) = AlgHom.mapValue f (toConv π.toAlgHom) := by
    rw [mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv]
  rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π a (AlgHom.id k _)
    Function.injective_id, commute_iff_eq, ← (pointsMulEquiv n).injective.eq_iff, map_mul,
    map_mul, hπ, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue, Units.ext_iff,
    ← Matrix.ext_iff]
  simp [Matrix.mul_apply]

end TauCeti.GeneralLinear
