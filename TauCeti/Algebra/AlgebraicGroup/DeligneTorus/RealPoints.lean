/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate

/-!
# Zariski density of the real points of the Deligne torus

In the split coordinates of the Deligne torus over `ℂ`, the real points are the pairs
`(z, conj z)` for `z : ℂˣ`. The isomorphism `laurentSplitting` identifies the complexified
coordinate ring `ℂ ⊗[ℝ] S` with the tensor product of two Laurent polynomial rings.

* `vanishingIdeal_top` gives Zariski density of the real points over `ℝ`.
* `eq_zero_of_forall_eval_conj_eq_zero` and `algHom_ext_eval_conj` give density and
  extensionality in Laurent coordinates.
* `eq_zero_of_forall_realPoint_eq_zero` and `algHom_ext_realPoint` give the same results
  directly on `ℂ ⊗[ℝ] S`. In particular a morphism to an affine complex group is determined
  by its restriction to the real points.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- The real points of the Deligne torus are Zariski dense. -/
@[simp]
theorem vanishingIdeal_top :
    HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (S →ₐ[ℝ] ℝ))) = ⊥ :=
  HopfIdeal.vanishingIdeal_top_eq_bot_iff.mpr fun _ hx ↦
    Algebra.WeilRestriction.eq_of_forall_algHom_apply_eq fun f ↦ (hx f).trans (map_zero f).symm

/-- The real points are Zariski dense in the complexification of the Deligne torus.
A regular function vanishing on all of them is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero (x : ℂ ⊗[ℝ] S)
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      (AlgHom.pointsBaseChange ℂ f).ofConv x = 0) :
    x = 0 :=
  HopfIdeal.eq_zero_of_forall_eval_eq_zero_of_vanishingIdeal_eq_bot vanishingIdeal_top x
    fun g _ ↦ h g

/-- Two `ℂ`-algebra maps to the complexified coordinate ring of the Deligne torus are equal
if their specializations at every real point agree. For commutative `A` this determines an
affine morphism to `Spec A` by its restriction to the real points. -/
theorem algHom_ext_realPoint {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : A →ₐ[ℂ] ℂ ⊗[ℝ] S}
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      (AlgHom.pointsBaseChange ℂ f).ofConv.comp φ =
      (AlgHom.pointsBaseChange ℂ f).ofConv.comp ψ) :
    φ = ψ :=
  HopfIdeal.algHom_ext_of_pointsBaseChange_eq vanishingIdeal_top fun g _ ↦ h g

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
  have hf : (AlgHom.pointsBaseChange ℂ f).ofConv =
      AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv := by
    rw [AlgHom.ofConv_pointsBaseChange]
    refine Algebra.TensorProduct.ext' fun s x ↦ ?_
    simp [smul_eq_mul]
  rw [hf, ← productMap_comp_laurentSplitting, complexSplitting_real, AlgHom.comp_apply,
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
