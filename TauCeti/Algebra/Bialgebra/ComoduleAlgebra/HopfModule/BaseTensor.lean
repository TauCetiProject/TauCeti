/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

/-!
# The tensor product of relative Hopf modules over the comodule algebra

Let `H` be a commutative bialgebra and let `A` be a commutative right `H`-comodule algebra. This
file gives the tensor product `M ⊗[A] N` of two relative Hopf modules the diagonal coaction

`m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁`,

and proves that the result is again a relative Hopf module over `A`. Geometrically, this is the
tensor product of two quasi-coherent modules on `Spec A` that are equivariant for `Spec H`.

The coaction is the one of the comodule `M ⊗[R] N` (`TauCeti.Comodule.tensor`), which descends along
the surjection `M ⊗[R] N → M ⊗[A] N`. The comodule laws follow from the surjection.

The associator, the two unit isomorphisms and the symmetry of `A`-modules respect the coactions, and
so does the tensor product of two morphisms. The unit is `A` with its own coaction.

## Main definitions

* `TauCeti.IsRelativeHopfModule.baseTensorCoact`: the diagonal coaction on `M ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.baseTensor`: the comodule structure on `M ⊗[A] N`.

## Main results

* `TauCeti.IsRelativeHopfModule.isRelativeHopfModule_baseTensor`: `M ⊗[A] N` is a relative Hopf
  module.
* `TauCeti.IsRelativeHopfModule.baseTensorCoact_map`: the coaction is natural in both factors.
* `TauCeti.IsRelativeHopfModule.baseTensorCoact_assoc`,
  `TauCeti.IsRelativeHopfModule.coact_lid`, `TauCeti.IsRelativeHopfModule.coact_rid`,
  `TauCeti.IsRelativeHopfModule.baseTensorCoact_comm`: the structure isomorphisms of the tensor
  product of `A`-modules respect the coactions.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §1.7, for the tensor
  product of representations of a groupoid.
-/

public section

open scoped TensorProduct
open TensorProduct (mapOfCompatibleSMul)

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact tensorCombine tensorCoact)

variable {R H A M N P M' N' : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] [Comodule R H M]
  [IsRelativeHopfModule R H A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- The diagonal coaction on `M ⊗[R] N` is balanced over `A` after the passage to `M ⊗[A] N`. -/
private theorem rTensor_tensorCoact_smul (a : A) (m : M) (n : N) :
    (mapOfCompatibleSMul A R R M N).rTensor H
        (tensorCoact (R := R) (C := H) ((a • m) ⊗ₜ[R] n)) =
      (mapOfCompatibleSMul A R R M N).rTensor H
        (tensorCoact (R := R) (C := H) (m ⊗ₜ[R] (a • n))) := by
  simp only [Comodule.tensorCoact_tmul, coact_smul]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
  | tmul a h =>
    induction coact (R := R) (C := H) m with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    | tmul m h' =>
      induction coact (R := R) (C := H) n with
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul n h'' => simp [TensorProduct.smul_tmul, mul_left_comm, mul_assoc]

variable (R H A M N) in
/-- The diagonal coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁` on the tensor product over `A`. -/
noncomputable def baseTensorCoact : M ⊗[A] N →ₗ[R] (M ⊗[A] N) ⊗[R] H where
  __ := TensorProduct.liftAddHom
    { toFun := fun m ↦ ((mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ
        tensorCoact (R := R) (C := H) ∘ₗ TensorProduct.mk R M N m).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun n ↦ by simp
      map_add' := fun m m' ↦ AddMonoidHom.ext fun n ↦ by simp }
    fun a m n ↦ rTensor_tensorCoact_smul a m n
  map_smul' r z := by
    induction z with
    | add z w hz hw => simp_all
    | tmul m n =>
      exact (congrArg _ (TensorProduct.smul_tmul' r m n).symm).trans
        (map_smul ((mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ tensorCoact (R := R) (C := H)) r
          (m ⊗ₜ[R] n))

/-- The coaction on `M ⊗[A] N` is the image of the coaction on `M ⊗[R] N`. -/
theorem baseTensorCoact_comp_mapOfCompatibleSMul :
    baseTensorCoact R H A M N ∘ₗ mapOfCompatibleSMul A R R M N =
      (mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ tensorCoact (R := R) (C := H) :=
  TensorProduct.ext' fun _ _ ↦ (rfl)

/-- The coaction on a pure tensor. -/
theorem baseTensorCoact_tmul (m : M) (n : N) :
    baseTensorCoact R H A M N (m ⊗ₜ n) = (mapOfCompatibleSMul A R R M N).rTensor H
      (tensorCombine (R := R) (coact (R := R) (C := H) m ⊗ₜ coact (R := R) (C := H) n)) :=
  (LinearMap.congr_fun baseTensorCoact_comp_mapOfCompatibleSMul (m ⊗ₜ[R] n)).trans
    (congrArg _ (Comodule.tensorCoact_tmul m n))

variable (R H A M N) in
/-- The comodule structure on `M ⊗[A] N` with the diagonal coaction. Like
`TauCeti.Comodule.tensor`, it is not a global instance. -/
@[expose, implicit_reducible]
noncomputable def baseTensor : Comodule R H (M ⊗[A] N) :=
  letI := Comodule.tensor R H M N
  Comodule.ofSurjective (mapOfCompatibleSMul A R R M N)
    (TensorProduct.mapOfCompatibleSMul_surjective A R R M N) (baseTensorCoact R H A M N)
    baseTensorCoact_comp_mapOfCompatibleSMul

attribute [local instance] baseTensor

/-- The coaction of `TauCeti.IsRelativeHopfModule.baseTensor` is the diagonal coaction. -/
@[simp]
theorem baseTensor_coact :
    coact (R := R) (C := H) (M := M ⊗[A] N) = baseTensorCoact R H A M N :=
  rfl

/-- **The tensor product over `A` of two relative Hopf modules is a relative Hopf module.** -/
theorem isRelativeHopfModule_baseTensor :
    letI := baseTensor R H A M N
    IsRelativeHopfModule R H A (M ⊗[A] N) where
  coact_smul a z := by
    induction z with
    | add z w hz hw => simp only [smul_add, map_add, TensorProduct.tmul_add, hz, hw]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', Comodule.tensorCoact_tmul, baseTensor_coact,
        baseTensorCoact_tmul, baseTensorCoact_tmul, coact_smul, Comodule.tensorCoact_tmul]
      induction coact (R := R) (C := H) a with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul a h =>
        induction coact (R := R) (C := H) m with
        | add x y hx hy =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
        | tmul m h' =>
          induction coact (R := R) (C := H) n with
          | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
          | tmul n h'' => simp [TensorProduct.smul_tmul', mul_assoc]

/-- **The coaction is natural.** The tensor product of two `A`-linear maps that respect the
coactions respects the coactions. -/
theorem baseTensorCoact_map [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    [Comodule R H M'] [IsRelativeHopfModule R H A M'] [AddCommMonoid N'] [Module R N']
    [Module A N'] [IsScalarTower R A N'] [Comodule R H N'] [IsRelativeHopfModule R H A N']
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, coact (R := R) (C := H) (f m) = (f.restrictScalars R).rTensor H (coact m))
    (hg : ∀ n, coact (R := R) (C := H) (g n) = (g.restrictScalars R).rTensor H (coact n))
    (z : M ⊗[A] N) :
    baseTensorCoact R H A M' N' (TensorProduct.map f g z) =
      ((TensorProduct.map f g).restrictScalars R).rTensor H (baseTensorCoact R H A M N z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m n =>
    rw [TensorProduct.map_tmul, baseTensorCoact_tmul, baseTensorCoact_tmul, hf, hg]
    induction coact (R := R) (C := H) m with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul m h =>
      induction coact (R := R) (C := H) n with
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul n h' => simp

/-- The symmetry of the tensor product respects the coactions. -/
theorem baseTensorCoact_comm (z : M ⊗[A] N) :
    baseTensorCoact R H A N M (TensorProduct.comm A M N z) =
      ((TensorProduct.comm A M N).toLinearMap.restrictScalars R).rTensor H
        (baseTensorCoact R H A M N z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m n =>
    rw [TensorProduct.comm_tmul, baseTensorCoact_tmul, baseTensorCoact_tmul]
    induction coact (R := R) (C := H) m with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    | tmul m h =>
      induction coact (R := R) (C := H) n with
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul n h' => simp [mul_comm]

/-- The left unit isomorphism respects the coactions. -/
theorem coact_lid (z : A ⊗[A] N) :
    coact (R := R) (C := H) (TensorProduct.lid A N z) =
      ((TensorProduct.lid A N).toLinearMap.restrictScalars R).rTensor H
        (baseTensorCoact R H A A N z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a n =>
    rw [TensorProduct.lid_tmul, coact_smul, baseTensorCoact_tmul, Comodule.tensorCoact_tmul]
    induction coact (R := R) (C := H) a with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul a h =>
      induction coact (R := R) (C := H) n with
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul n h' => simp

/-- The right unit isomorphism respects the coactions. -/
theorem coact_rid (z : M ⊗[A] A) :
    coact (R := R) (C := H) (TensorProduct.rid A M z) =
      ((TensorProduct.rid A M).toLinearMap.restrictScalars R).rTensor H
        (baseTensorCoact R H A M A z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m a =>
    rw [TensorProduct.rid_tmul, coact_smul, baseTensorCoact_tmul, Comodule.tensorCoact_tmul]
    induction coact (R := R) (C := H) a with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    | tmul a h =>
      induction coact (R := R) (C := H) m with
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul m h' => simp [mul_comm]

section Assoc

variable [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [IsRelativeHopfModule R H A P]

attribute [local instance] isRelativeHopfModule_baseTensor

/-- The associator respects the coactions. -/
theorem baseTensorCoact_assoc (z : (M ⊗[A] N) ⊗[A] P) :
    baseTensorCoact R H A M (N ⊗[A] P) (TensorProduct.assoc A M N P z) =
      ((TensorProduct.assoc A M N P).toLinearMap.restrictScalars R).rTensor H
        (baseTensorCoact R H A (M ⊗[A] N) P z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul z p =>
    induction z with
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
    | tmul m n =>
      rw [TensorProduct.assoc_tmul, baseTensorCoact_tmul, baseTensorCoact_tmul, baseTensor_coact,
        baseTensor_coact, baseTensorCoact_tmul, baseTensorCoact_tmul]
      induction coact (R := R) (C := H) m with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul m h =>
        induction coact (R := R) (C := H) n with
        | add x y hx hy =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
        | tmul n h' =>
          induction coact (R := R) (C := H) p with
          | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
          | tmul p h'' => simp [mul_assoc]

end Assoc

end TauCeti.IsRelativeHopfModule
