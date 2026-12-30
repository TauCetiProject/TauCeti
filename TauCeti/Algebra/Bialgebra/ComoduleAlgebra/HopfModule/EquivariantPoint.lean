/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.EquivariantPoint
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Fiber.RationalPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

/-!
# The action of equivariant points on an equivariant module

Let `M` be a module over an algebra `A`, and let `W` be a representation of an affine monoid scheme
`G' = Spec H'`. A point `x : H' → A` of `G'` with values in `A` is a function on `X = Spec A` with
values in `G'`, so it acts on `M ⊗ W`: at each point of `X` it acts on `W` through its value there.

Now let `G = Spec H` act on `X`, let `M` be a `G`-equivariant module, and let `G` act on `W` through
a map `p : H' → H`. If the function `x` is equivariant, in the sense of
`TauCeti.ComoduleAlgebra.equivariantPoints`, then its action commutes with the diagonal coaction of
`M ⊗ W`. So it preserves the invariants `(M ⊗ W)^G`. On the fibre of `M ⊗ W` at a rational point `q`
it is the action of the one element `x(q)` of `G'(R)` on `W`.

For the space `X` of the tuples of elements of `G`, or of the cocycles of a group `Γ` with values in
`G`, the group `Γ` gives such equivariant functions: the value of `γ` at a parameter `σ` is `σ(γ)`.
See `TauCeti.crossedCocycleFunctor.mapDomain_mul_extendPoint_mem_equivariantPoints`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.pointAction`: the action of the `A`-points of `Spec H'` on
  `M ⊗[R] W`.

## Main results

* `TauCeti.IsFiberMap.rTensor_pointAction`: on the fibre at `q`, the point `x` acts on `W` through
  its value at `q`.
* `TauCeti.IsRelativeHopfModule.tensorCoact_pointAction_of_mem_equivariantPoints`: an equivariant
  point respects the coaction of `M ⊗[R] W`.
* `TauCeti.IsRelativeHopfModule.pointAction_mem_fixedSubcomodule`: an equivariant point preserves
  the invariants of `M ⊗[R] W`.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact tensorCoact tensorCombine endOfPoint pointsRepresentation
  basePointsRepresentation)
open TensorProduct.AlgebraTensorModule (cancelBaseChange)

section Action

variable {R H' A : Type*} [CommRing R] [Semiring H'] [Bialgebra R H'] [CommRing A] [Algebra R A]
  (M W : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup W] [Module R W] [Comodule R H' W]

/-- The action of the `A`-points `x` of `Spec H'` on `M ⊗[R] W`, for an `A`-module `M` and a
comodule `W` over `H'`: it sends `m ⊗ w` to `∑ x (w₁) • m ⊗ w₀`. It is the action
`TauCeti.Comodule.pointsRepresentation` on the free module `A ⊗[R] W`, tensored with `M`. -/
noncomputable def pointAction : Representation A (WithConv (H' →ₐ[R] A)) (M ⊗[R] W) :=
  ((cancelBaseChange R A A M W).conjRingEquiv.toMonoidHom.comp
    (Module.End.lTensorAlgHom A (A ⊗[R] W) M).toMonoidHom).comp (pointsRepresentation W)

variable {M W}

/-- The action on `M ⊗[R] W` is the action on `A ⊗[R] W`, tensored with `M`. -/
theorem pointAction_cancelBaseChange (x : WithConv (H' →ₐ[R] A)) (z : M ⊗[A] (A ⊗[R] W)) :
    pointAction M W x (cancelBaseChange R A A M W z) =
      cancelBaseChange R A A M W ((endOfPoint W x.ofConv).lTensor M z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m y => simp [pointAction, TensorProduct.liftAux_tmul]

/-- The action on a pure tensor. -/
@[simp]
theorem pointAction_tmul (x : WithConv (H' →ₐ[R] A)) (m : M) (w : W) :
    pointAction M W x (m ⊗ₜ w) =
      cancelBaseChange R A A M W (m ⊗ₜ[A] endOfPoint W x.ofConv (1 ⊗ₜ w)) := by
  simpa using pointAction_cancelBaseChange x (m ⊗ₜ[A] ((1 : A) ⊗ₜ[R] w))

/-- On the free module `A ⊗[R] W`, the action is `TauCeti.Comodule.endOfPoint`. -/
theorem pointAction_self (x : WithConv (H' →ₐ[R] A)) :
    pointAction A W x = endOfPoint W x.ofConv := by
  ext w
  have h (y : A ⊗[R] W) : cancelBaseChange R A A A W (1 ⊗ₜ[A] y) = y := by
    induction y with
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul a w => simp
  simp [h]

/-- **The action on the fibre.** Let `V` be the fibre of `M` at a rational point `q` of `Spec A`.
Then an `A`-point `x` of `Spec H'` acts on the fibre `V ⊗[R] W` of `M ⊗[R] W` through its value
`q ∘ x` at `q`, which acts on `W`. -/
theorem _root_.TauCeti.IsFiberMap.rTensor_pointAction {H' W V : Type*} [Semiring H']
    [HopfAlgebra R H'] [AddCommGroup W] [Module R W] [Comodule R H' W] [AddCommGroup V]
    [Module R V] {q : A →ₐ[R] R} {π : M →ₗ[R] V} (hπ : IsFiberMap q π)
    (x : WithConv (H' →ₐ[R] A)) (z : M ⊗[R] W) :
    π.rTensor W (pointAction M W x z) =
      (basePointsRepresentation W (AlgHom.mapValue q x)).lTensor V (π.rTensor W z) := by
  have h (m : M) (y : A ⊗[R] W) : π.rTensor W (cancelBaseChange R A A M W (m ⊗ₜ[A] y)) =
      π m ⊗ₜ[R] TensorProduct.lid R W (q.toLinearMap.rTensor W y) := by
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul a w => simp [hπ.map_smul, TensorProduct.smul_tmul]
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m w =>
    have hq := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint (V := W) q x.ofConv)
      (1 ⊗ₜ[R] w)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hq
    rw [pointAction_tmul, h, hq, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, Comodule.basePointsRepresentation_apply]
    simp

end Action

section Coaction

variable {R H H' A M W : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  [Semiring H'] [Bialgebra R H'] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Comodule R H M]
  [IsRelativeHopfModule R H A M]
  [AddCommGroup W] [Module R W] [Comodule R H W]

/-- The coaction of `M ⊗[R] W` as a function of the coactions of `M` and of `A ⊗[R] W`. -/
private theorem tensorCoact_cancelBaseChange (m : M) (y : A ⊗[R] W) :
    tensorCoact (R := R) (C := H) (cancelBaseChange R A A M W (m ⊗ₜ[A] y)) =
      ((cancelBaseChange R A A M W).toLinearMap.restrictScalars R ∘ₗ
          TensorProduct.mapOfCompatibleSMul A R R M (A ⊗[R] W)).rTensor H
        (tensorCombine (coact (R := R) (C := H) m ⊗ₜ[R] tensorCoact (R := R) (C := H) y)) := by
  induction y with
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | tmul a w =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Comodule.tensorCoact_tmul,
      Comodule.tensorCoact_tmul, coact_smul_eq_tensorSMul]
    induction coact (R := R) (C := H) a with
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add,
        hx, hx']
    | tmul a h =>
      induction coact (R := R) (C := H) m with
      | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
      | tmul m h' =>
        induction coact (R := R) (C := H) w with
        | add x x' hx hx' => simp only [map_add, TensorProduct.tmul_add, hx, hx']
        | tmul w h'' => simp [mul_left_comm, mul_assoc]

variable [Comodule R H' W]

/-- **An equivariant point respects the coaction of `M ⊗[R] W`.** Here `W` is a comodule over `H'`,
and `H` coacts on `W` through `p : H' → H`, which is the hypothesis `hW`. -/
theorem tensorCoact_pointAction_of_mem_equivariantPoints {p : H' →ₐ[R] H}
    (hW : ∀ w : W, coact (R := R) (C := H) w =
      p.toLinearMap.lTensor W (coact (R := R) (C := H') w))
    {x : WithConv (H' →ₐ[R] A)} (hx : x ∈ ComoduleAlgebra.equivariantPoints p) (z : M ⊗[R] W) :
    tensorCoact (R := R) (C := H) (pointAction M W x z) =
      ((pointAction M W x).restrictScalars R).rTensor H (tensorCoact (R := R) (C := H) z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m w =>
    rw [pointAction_tmul, tensorCoact_cancelBaseChange,
      ComoduleAlgebra.tensorCoact_endOfPoint_of_mem_equivariantPoints hW hx,
      Comodule.tensorCoact_tmul_of_coact_eq_tmul_one (ComoduleAlgebra.coact_one ..),
      Comodule.tensorCoact_tmul]
    induction coact (R := R) (C := H) m with
    | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, hy, hy']
    | tmul m h =>
      induction coact (R := R) (C := H) w with
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul w h' => simp

attribute [local instance] Comodule.tensor in
/-- An equivariant point preserves the invariants of `M ⊗[R] W`. -/
theorem pointAction_mem_fixedSubcomodule {p : H' →ₐ[R] H}
    (hW : ∀ w : W, coact (R := R) (C := H) w =
      p.toLinearMap.lTensor W (coact (R := R) (C := H') w))
    {x : WithConv (H' →ₐ[R] A)} (hx : x ∈ ComoduleAlgebra.equivariantPoints p) {z : M ⊗[R] W}
    (hz : z ∈ Comodule.fixedSubcomodule R H (M ⊗[R] W)) :
    pointAction M W x z ∈ Comodule.fixedSubcomodule R H (M ⊗[R] W) := by
  rw [Comodule.mem_fixedSubcomodule, Comodule.tensor_coact] at hz ⊢
  rw [tensorCoact_pointAction_of_mem_equivariantPoints hW hx, hz, LinearMap.rTensor_tmul,
    LinearMap.restrictScalars_apply]

end Coaction

end TauCeti.IsRelativeHopfModule
