/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Connected
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.WeilRestriction.Smooth
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.ZariskiDense

/-!
# Zariski density of the real points of the Deligne torus

In the split coordinates of the Deligne torus over `ℂ`, the real points are the pairs
`(z, conj z)` for `z : ℂˣ`. The isomorphism `laurentSplitting` identifies the complexified
coordinate ring `ℂ ⊗[ℝ] S` with the tensor product of two Laurent polynomial rings.

* `eq_zero_of_forall_eval_conj_eq_zero` and `algHom_ext_eval_conj` give density and
  extensionality in Laurent coordinates.
* `eq_zero_of_forall_realPoint_eq_zero` and `algHom_ext_realPoint` give the same results
  directly on `ℂ ⊗[ℝ] S`. In particular a morphism to an affine complex group is determined
  by its restriction to the real points.
-/

public section

noncomputable section

open TauCeti TauCeti.PointTopology
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- The real points are Zariski dense in the complexification of the Deligne torus.
A regular function vanishing on all of them is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero (x : ℂ ⊗[ℝ] S)
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv x = 0) :
    x = 0 := by
  have : ConnectedSpace (PrimeSpectrum S) :=
    (Algebra.WeilRestriction.geometricallyConnectedCommHopfAlgProperty_multiplicativeGroup
      (k := ℝ) (B := ℂ)).connectedSpace
  have hd := HopfIdeal.vanishingIdeal_eq_bot_of_isOpen (K := ℝ) (H := S) (U := ⊤) isOpen_univ
  refine tensor_eq_zero_of_forall_tensorComponent_eq_zero
    (fun f : WithConv (S →ₐ[ℝ] ℝ) ↦ f.ofConv.toLinearMap) ?_ x ?_
  · intro s hs
    rw [← HopfIdeal.mem_bot (R := ℝ), ← hd, HopfIdeal.mem_vanishingIdeal]
    exact fun f ↦ hs f.val
  · intro f
    suffices LinearMap.tensorComponent f.ofConv.toLinearMap x =
        AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv x by
      exact this.trans (h f)
    clear h
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul z s =>
      rw [LinearMap.tensorComponent_tmul, AlgHom.liftEquiv_tmul,
        AlgHom.coe_toLinearMap, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
        AlgHom.comp_apply, Algebra.ofId_apply,
        Algebra.smul_def, smul_eq_mul, mul_comm]

/-- Two `ℂ`-algebra maps to the complexified coordinate ring of the Deligne torus are equal
if their specializations at every real point agree. For commutative `A` this determines an
affine morphism to `Spec A` by its restriction to the real points. -/
theorem algHom_ext_realPoint {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : A →ₐ[ℂ] ℂ ⊗[ℝ] S}
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      (AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv).comp φ =
      (AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv).comp ψ) :
    φ = ψ := by
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_realPoint_eq_zero
  intro f
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h f) a)

local notation "B" => LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ

/-- An element of the tensor product of two Laurent polynomial rings over `ℂ` is zero
if it vanishes at every pair `(z, conj z)` with `z : ℂˣ`. -/
theorem eq_zero_of_forall_eval_conj_eq_zero (a : B)
    (h : ∀ z : ℂˣ, Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z)) a = 0) :
    a = 0 := by
  apply EquivLike.injective laurentSplitting.symm
  rw [map_zero]
  apply eq_zero_of_forall_realPoint_eq_zero
  intro f
  rw [← productMap_comp_laurentSplitting, complexSplitting_real, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, BialgEquiv.coe_toBialgHom, BialgEquiv.apply_symm_apply]
  exact h (realPointsMulEquiv f)

/-- Two `ℂ`-algebra maps to the tensor product of two Laurent polynomial rings are equal
if they agree after evaluation at `(z, conj z)` for every `z : ℂˣ`. -/
theorem algHom_ext_eval_conj {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] B}
    (h : ∀ z : ℂˣ,
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp f =
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp g) :
    f = g := by
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_eval_conj_eq_zero
  intro z
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h z) a)

end TauCeti.DeligneTorus
