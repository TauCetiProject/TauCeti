/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.RingTheory.Derivation.Basic

/-!
# A connection as a derivation of the coordinate ring of the trivial torsor

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and let
`D` be an `R`-derivation of a commutative `R`-algebra `B`. A connection `D + A` on the trivial
`G`-torsor over `Spec B`, for a tangent vector `A ∈ Lie(G)(B)`, lifts `D` to a derivation of the
coordinate ring `B ⊗[R] H` of the torsor: `D` on the first factor plus the left-invariant vector
field of `A` (`Derivation.torsorDerivation`). For `G = GLₙ` it sends the universal matrix `X` to
`X A`.

A section of the torsor is a `B`-algebra map `B ⊗[R] H → B`, or a point `g ∈ G(B)`. The section
intertwines the lifted derivation with `D`, that is, it is horizontal, exactly when the gauge
transformation `g` carries `D + A` to the trivial connection `D`
(`Derivation.pointGauge_eq_zero_iff_forall_torsorDerivation`).

## Main definitions

* `Derivation.torsorDerivation D A`: the derivation of `B ⊗[R] H` given by the connection `D + A`.

## Main results

* `Derivation.torsorDerivation_tmul_one`, `Derivation.torsorDerivation_one_tmul`: its values on the
  two factors.
* `Derivation.pointGauge_eq_zero_iff_forall_torsorDerivation`: horizontal sections are the gauge
  transformations to the trivial connection.
-/

public section

open TauCeti TensorProduct WithConv

namespace Derivation

section Bialgebra

variable {R H B : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing B] [Algebra R B]
  (D : Derivation R B B) (A : Derivation R H (Bialgebra.CounitAlgebra R H B))

/-- The connection `D + A` as a derivation of the coordinate ring `B ⊗[R] H` of the trivial torsor
over `Spec B`: the derivation `D` of `B` plus the left-invariant field of `A`. -/
noncomputable def torsorDerivation : Derivation R (B ⊗[R] H) (B ⊗[R] H) :=
  ((D.baseChange H).restrictScalars R).conjAlgEquiv (Algebra.TensorProduct.comm R H B) +
    (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv A)).restrictScalars R

/-- The derivation `torsorDerivation D A` lifts `D`. -/
@[simp]
theorem torsorDerivation_tmul_one (b : B) : D.torsorDerivation A (b ⊗ₜ 1) = D b ⊗ₜ 1 := by
  have h : (b ⊗ₜ[R] (1 : H)) = algebraMap B (B ⊗[R] H) b := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  simp only [torsorDerivation, add_apply, conjAlgEquiv_apply, restrictScalars_apply]
  rw [h, map_algebraMap, ← h]
  simp

/-- On the coordinates of the group, `torsorDerivation D A` is the left-invariant field of `A`. -/
@[simp]
theorem torsorDerivation_one_tmul (h : H) :
    D.torsorDerivation A (1 ⊗ₜ h) =
      Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv A) (1 ⊗ₜ h) := by
  simp [torsorDerivation]

/-- On the coordinates of the group, the derivation `torsorDerivation D A` followed by a section `G`
of the trivial torsor is the convolution product `g ⋆ A`, for the point `g ∈ G(B)` given by the
section. -/
theorem apply_torsorDerivation_one_tmul (G : B ⊗[R] H →ₐ[B] B) (h : H) :
    G (D.torsorDerivation A (1 ⊗ₜ h)) =
      (toConv ((G.restrictScalars R).comp Algebra.TensorProduct.includeRight).toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B))).ofConv h := by
  rw [torsorDerivation_one_tmul]
  simp only [Bialgebra.leftInvariantDerivation_apply, TensorProduct.comul_tmul,
    CommSemiring.comul_apply, LinearMap.convMul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
      AlgEquiv.toLinearMap_apply, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply,
      one_mul, _root_.map_smul, smul_eq_mul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, mul_comm]

end Bialgebra

section HopfAlgebra

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  (D : Derivation R B B) (A : Derivation R H (Bialgebra.CounitAlgebra R H B))

/-- **Horizontal sections of the trivial torsor.** The point of `G(B)` given by a section `G`
carries the connection `D + A` to the trivial connection exactly when `G` intertwines the
derivation `torsorDerivation D A` with `D`. -/
theorem pointGauge_eq_zero_iff_forall_torsorDerivation (G : B ⊗[R] H →ₐ[B] B) :
    D.pointGauge (toConv ((G.restrictScalars R).comp Algebra.TensorProduct.includeRight)) A = 0 ↔
      ∀ c, D (G c) = G (D.torsorDerivation A c) := by
  have key : D.pointGauge
      (toConv ((G.restrictScalars R).comp Algebra.TensorProduct.includeRight)) A = 0 ↔
      ∀ h : H, D (G (1 ⊗ₜ h)) = G (D.torsorDerivation A (1 ⊗ₜ h)) := by
    rw [pointGauge_eq_iff, coe_zero_linearMap, LinearMap.comp_zero, toConv_zero, zero_mul, sub_zero,
      ← ofConv_injective.eq_iff, LinearMap.ext_iff]
    refine forall_congr' fun h ↦ ?_
    rw [← D.apply_torsorDerivation_one_tmul]
    simp only [LinearMap.comp_apply, coeFn_coe, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
  refine key.trans ⟨fun hG c ↦ ?_, fun hG h ↦ hG _⟩
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b h =>
    have hb (b : B) : G (b ⊗ₜ 1) = b := by
      simpa [Algebra.TensorProduct.algebraMap_apply] using G.commutes b
    have hbh : b ⊗ₜ[R] h = (b ⊗ₜ 1) * (1 ⊗ₜ h) := by simp
    rw [hbh, map_mul, hb, leibniz, leibniz]
    simp only [torsorDerivation_tmul_one, smul_eq_mul, map_add, map_mul, hG, hb]

end HopfAlgebra

end Derivation
