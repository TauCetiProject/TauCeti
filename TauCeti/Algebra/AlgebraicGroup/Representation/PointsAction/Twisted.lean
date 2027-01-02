/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# The points action composed with a twisted intertwiner

Let `M` be a comodule over a bialgebra `H` over `k`, so that the points `g` of `H` act on the scalar
extensions of `M`, and let `F` be a linear endomorphism of `M`. Let `σ` be an endomorphism of `H`
such that `F` is a morphism from `M` to its twist by `σ`. On points this says that `F g = σ(g) F`.
This file computes with the endomorphisms `g F`: their powers are given by the twisted norms of `g`,
and for a Hopf algebra conjugation by the action of a point `g` takes `x F` to `g x σ(g)⁻¹ F`.

If `M` is the restriction to `G` of a representation of `G ⋊ W`, this applies to the action `F` of
an element `w` of `W`, and `g F` is the action of `(g, w)`.

## Main results

* `TauCeti.Comodule.baseChange_comp_endOfPoint_eq_mapDomain`: the relation `F g = σ(g) F`.
* `TauCeti.Comodule.endOfPoint_comp_baseChange_pow`: the powers of `g F` are given by twisted norms.
* `TauCeti.Comodule.isUnit_endOfPoint_comp_baseChange`: `g F` is invertible if `F` is.
* `TauCeti.Comodule.endOfPoint_mul_mul_mapDomain_inv_comp_baseChange`: twisted conjugation of `x`
  by points is conjugation of `x F` by automorphisms.
* `TauCeti.Comodule.basePointsRepresentation_mul_eq_conj_endOfPoint_comp_baseChange`: for a
  base-valued point `g`, the endomorphism `g F` of `M` in terms of the action on `k ⊗ M`.
-/

public section

open Module TensorProduct WithConv

namespace TauCeti.Comodule

variable {k H M A : Type*} [CommSemiring k] [Semiring H] [AddCommMonoid M] [Module k M]
  [CommSemiring A] [Algebra k A]

section Bialgebra

variable [Bialgebra k H] [Comodule k H M] {σ : H →ₐc[k] H} {F : End k M}
  (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
    corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F)

include hF

/-- On points, a morphism `F` from `M` to its twist by `σ` satisfies `F g = σ(g) F`. -/
theorem baseChange_comp_endOfPoint_eq_mapDomain (g : WithConv (H →ₐ[k] A)) :
    F.baseChange A ∘ₗ endOfPoint M g.ofConv =
      endOfPoint M (σ.mapDomain g).ofConv ∘ₗ F.baseChange A := by
  rw [BialgHom.mapDomain_apply, ofConv_toConv]
  refine baseChange_comp_endOfPoint_of_coact F (σ : H →ₐ[k] H) (fun m ↦ ?_) g.ofConv
  rw [corestrictCoact_eq_lTensor] at hF
  exact LinearMap.congr_fun hF m

/-- If `F g = σ(g) F` on `M` for all points `g`, then `(g F) ^ n` is the action of the twisted norm
`g σ(g) ⋯ σ ^ (n - 1)(g)` composed with `F ^ n`. -/
theorem endOfPoint_comp_baseChange_pow (g : WithConv (H →ₐ[k] A)) (n : ℕ) :
    (endOfPoint M g.ofConv ∘ₗ F.baseChange A) ^ n =
      endOfPoint M (σ.mapDomain.twistedNorm n g).ofConv ∘ₗ (F ^ n).baseChange A := by
  rw [LinearMap.baseChange_pow, ← pointsRepresentation_apply, ← pointsRepresentation_apply,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  refine MonoidHom.map_mul_pow_eq_map_twistedNorm_mul_pow (f := pointsRepresentation M)
    (fun x ↦ ?_) g n
  rw [pointsRepresentation_apply, pointsRepresentation_apply, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp]
  exact baseChange_comp_endOfPoint_eq_mapDomain hF x

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra k H] [Comodule k H M]

/-- If `F` is invertible, then so is the composite `g F` with the action of a point. -/
theorem isUnit_endOfPoint_comp_baseChange {F : End k M} (hF : IsUnit F)
    (g : WithConv (H →ₐ[k] A)) : IsUnit (endOfPoint M g.ofConv ∘ₗ F.baseChange A) := by
  rw [← pointsRepresentation_apply, ← Module.End.mul_eq_comp]
  have h : IsUnit (F.baseChange A) := by
    simpa only [Module.End.baseChangeHom_apply] using hF.map (Module.End.baseChangeHom k A M)
  exact ((Group.isUnit g).map (pointsRepresentation M)).mul h

/-- If `F g = σ(g) F` on `M` for all points `g`, then `g x σ(g)⁻¹ F` is the conjugate of `x F` by
`g`. -/
theorem endOfPoint_mul_mul_mapDomain_inv_comp_baseChange {σ : H →ₐc[k] H} {F : End k M}
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) (g x : WithConv (H →ₐ[k] A)) :
    endOfPoint M (g * x * (σ.mapDomain g)⁻¹).ofConv ∘ₗ F.baseChange A =
      (pointsAction M g).conj (endOfPoint M x.ofConv ∘ₗ F.baseChange A) := by
  have h : endOfPoint M (g * x * (σ.mapDomain g)⁻¹).ofConv ∘ₗ
      endOfPoint M (σ.mapDomain g).ofConv = endOfPoint M (g * x).ofConv := by
    rw [← endOfPoint_convMul, inv_mul_cancel_right]
  rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm, pointsAction_toLinearMap,
    LinearMap.comp_assoc, baseChange_comp_endOfPoint_eq_mapDomain hF, ← LinearMap.comp_assoc, h,
    endOfPoint_convMul, LinearMap.comp_assoc]

/-- The composite of the action of a base-valued point on `M` with an endomorphism `F` is conjugate,
under the canonical equivalence `k ⊗[k] M ≃ₗ[k] M`, to the same composite on the scalar extension of
`M` along the identity. -/
theorem basePointsRepresentation_mul_eq_conj_endOfPoint_comp_baseChange
    (g : WithConv (H →ₐ[k] k)) (F : End k M) : basePointsRepresentation M g * F =
      (TensorProduct.lid k M).conj (endOfPoint M g.ofConv ∘ₗ F.baseChange k) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearEquiv.conj_apply_apply, TensorProduct.lid_symm_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, lid_endOfPoint, TensorProduct.lid_tmul, one_smul, mul_apply_eq_comp]

end HopfAlgebra

end TauCeti.Comodule
