/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.Flat.Domain
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tensor squares and base change of a subalgebra over a subring

Let `H` be an algebra over `K`, and `A` an `R`-subalgebra of `H` for an `R`-algebra `K`. This file
compares `A` with `H` for general base changes along `R → K` and for localizations.

## Main declarations

* `Subalgebra.tensorSquareMap`: the canonical map `A ⊗[R] A → H ⊗[K] H`, the `Subalgebra`
  analogue of `Subring.tensorSquareMap`.
* `Subalgebra.tensorSquareMap_injective`: it is injective when `A` is flat over the domain `R`
  and `K`-balanced and `R`-balanced tensors in `H ⊗ H` agree
  (`TensorProduct.CompatibleSMul R K H H`), for instance when `K` is the fraction field of `R`.
* `Subalgebra.isBaseChange_val`: when `A` spans `H` over a localization `K` of `R`, the
  inclusion `A → H` is the base change of `A` to `K`.
* `Subalgebra.tensorCubeMap`: the canonical map `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)`, with
  `Subalgebra.tensorCubeMap_injective` under the hypotheses of `tensorSquareMap_injective`
  and `Subalgebra.tensorCubeMap_assoc_tmul` relating the associators.
* `IsBaseChange.tensorSquareMap`, `IsBaseChange.tensorCubeMap`: when the inclusion `A → H` is a
  base change to `K`, so are these two maps.
  `IsBaseChange.map_algEquiv_tensorTensorTensorComm_one_tmul` compares the tensor square
  of the base-change isomorphism with `tensorSquareMap`.
* `Subalgebra.IsTensorSeparated K A S`: the kernel of the tensor cube of `A` over that of `H`
  vanishes in `S ⊗[R] (A ⊗[R] (A ⊗[R] A))`. Injectivity of `tensorCubeMap K A` suffices for
  every `S` (`Subalgebra.IsTensorSeparated.of_injective`) and is equivalent to the condition
  for `S = R` (`Subalgebra.isTensorSeparated_iff_injective`). This holds when `A` is flat over
  the domain `R` and tensors over `K` and `R` agree, and also when `H` is the base change of
  the flat `A` along an injective `R → K` (`Subalgebra.IsTensorSeparated.of_isBaseChange`).
-/

public section

open scoped TensorProduct

namespace Subalgebra

section Semiring

variable {R K H : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] [Semiring H]
  [Algebra K H] [Algebra R H] [IsScalarTower R K H]

variable (K) in
/-- The canonical map from the tensor square over `R` of an `R`-subalgebra `A` of a `K`-algebra
`H` to the tensor square of `H` over `K`. On pure tensors it applies the inclusion of `A` in both
factors: it is the tensor square of the inclusion of `A`, followed by the quotient map
`H ⊗[R] H → H ⊗[K] H`. -/
noncomputable def tensorSquareMap (A : Subalgebra R H) : A ⊗[R] A →ₐ[R] H ⊗[K] H :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K R R H H).comp
    (Algebra.TensorProduct.map A.val A.val)

/-- The canonical map `A ⊗[R] A → H ⊗[K] H` sends `x ⊗ y` to `x ⊗ y`. -/
@[simp]
theorem tensorSquareMap_tmul (A : Subalgebra R H) (x y : A) :
    tensorSquareMap K A (x ⊗ₜ y) = (x : H) ⊗ₜ[K] (y : H) := by
  simp [tensorSquareMap]

/-- The underlying linear map is the tensor square of the inclusion followed by the quotient. -/
theorem toLinearMap_tensorSquareMap (A : Subalgebra R H) :
    (tensorSquareMap K A).toLinearMap = TensorProduct.mapOfCompatibleSMul K R R H H ∘ₗ
      TensorProduct.map A.val.toLinearMap A.val.toLinearMap :=
  TensorProduct.ext' fun x y ↦ by simp

/-- For `x, y ∈ A`, the tensor `x ⊗ y` lies in the image of `A ⊗[R] A` in `H ⊗[K] H`. -/
theorem tmul_mem_range_tensorSquareMap {A : Subalgebra R H} {x y : H} (hx : x ∈ A) (hy : y ∈ A) :
    x ⊗ₜ[K] y ∈ (tensorSquareMap K A).range :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, tensorSquareMap_tmul A _ _⟩

/-- An `R`-subalgebra `A` of an algebra `H` over a localization `K` of `R` at a submonoid `M`
which spans `H` over `K` has `H` as its localization at `M`: the inclusion `A → H` is the base
change of `A` to `K`. -/
theorem isBaseChange_val (M : Submonoid R) [IsLocalization M K] (A : Subalgebra R H)
    (hspan : Submodule.span K (A : Set H) = ⊤) :
    IsBaseChange K (A.val.toLinearMap : A →ₗ[R] H) :=
  (isLocalizedModule_iff_isBaseChange M K _).mp
    (A.toSubmodule.isLocalizedModule_subtype_of_span_eq_top M hspan)

/-- If the inclusion `A → H` is the base change of `A` to `K`, then `A ⊗[R] A → H ⊗[K] H` is the
base change of `A ⊗[R] A` to `K`. -/
theorem _root_.IsBaseChange.tensorSquareMap {A : Subalgebra R H}
    (hA : IsBaseChange K A.val.toLinearMap) :
    IsBaseChange K (Subalgebra.tensorSquareMap K A).toLinearMap := by
  rw [toLinearMap_tensorSquareMap]
  exact hA.tensorProduct hA

/-- When the inclusion exhibits `H` as the base change of `A` to `K`, the tensor square of
`K ⊗[R] A ≃ H` sends `(1 ⊗ 1) ⊗ t` to the canonical image of `t ∈ A ⊗[R] A` in `H ⊗[K] H`. -/
theorem _root_.IsBaseChange.map_algEquiv_tensorTensorTensorComm_one_tmul {A : Subalgebra R H}
    (hA : IsBaseChange K A.val.toLinearMap) (t : A ⊗[R] A) :
    Algebra.TensorProduct.map hA.algEquiv.toAlgHom hA.algEquiv.toAlgHom
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R K R K K K A A
        (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[R] t)) = tensorSquareMap K A t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | tmul x y => simp

variable (K) in
/-- The canonical map `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` for an `R`-subalgebra `A` of a
`K`-algebra `H`. On pure tensors it applies the inclusion of `A` and `tensorSquareMap`. -/
noncomputable def tensorCubeMap (A : Subalgebra R H) : A ⊗[R] (A ⊗[R] A) →ₗ[R] H ⊗[K] (H ⊗[K] H) :=
  TensorProduct.mapOfCompatibleSMul K R R H (H ⊗[K] H) ∘ₗ
    TensorProduct.map A.val.toLinearMap (tensorSquareMap K A).toLinearMap

/-- The canonical map `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` on pure tensors. -/
@[simp]
theorem tensorCubeMap_tmul (A : Subalgebra R H) (x : A) (t : A ⊗[R] A) :
    tensorCubeMap K A (x ⊗ₜ t) = (x : H) ⊗ₜ[K] tensorSquareMap K A t := by
  rw [tensorCubeMap, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.mapOfCompatibleSMul_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val]

/-- If the inclusion `A → H` is the base change of `A` to `K`, then
`A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` is the base change of `A ⊗[R] (A ⊗[R] A)` to `K`. -/
theorem _root_.IsBaseChange.tensorCubeMap {A : Subalgebra R H}
    (hA : IsBaseChange K A.val.toLinearMap) : IsBaseChange K (Subalgebra.tensorCubeMap K A) :=
  hA.tensorProduct hA.tensorSquareMap

/-- The canonical map `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` intertwines the associators. -/
theorem tensorCubeMap_assoc_tmul (A : Subalgebra R H) (t : A ⊗[R] A) (z : A) :
    tensorCubeMap K A (Algebra.TensorProduct.assoc R R R A A A (t ⊗ₜ z)) =
      TensorProduct.assoc K H H H (tensorSquareMap K A t ⊗ₜ (z : H)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x y => simp

end Semiring

section Ring

variable {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K] [Ring H]
  [Algebra K H] [Algebra R H] [IsScalarTower R K H]

variable (K) in
/-- The kernel of `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` vanishes after base change to `S`. This is
what the Hopf operations of `H` need in order to descend to `S ⊗[R] A`. For `S = R` it says that
the map is injective, and then the comultiplication of `H` restricts to `A` when `A` is stable
under the Hopf operations (`Subalgebra.IsStableUnderHopfOps`). -/
class IsTensorSeparated (A : Subalgebra R H) (S : Type*) [CommRing S] [Algebra R S] : Prop where
  /-- An element of the kernel of `tensorCubeMap` has zero image in the base change. -/
  one_tmul_eq_zero (t : A ⊗[R] (A ⊗[R] A)) : tensorCubeMap K A t = 0 → (1 : S) ⊗ₜ[R] t = 0

/-- Elements of the tensor square of `A` with the same image over `H` have the same image in the
base change. -/
theorem one_tmul_eq_of_tensorSquareMap_eq {A : Subalgebra R H} {S : Type*} [CommRing S]
    [Algebra R S] [IsTensorSeparated K A S] {t u : A ⊗[R] A}
    (h : tensorSquareMap K A t = tensorSquareMap K A u) :
    (1 : S) ⊗ₜ[R] t = 1 ⊗ₜ u := by
  have h1 := IsTensorSeparated.one_tmul_eq_zero (K := K) (S := S) ((1 : A) ⊗ₜ[R] (t - u))
    (by rw [tensorCubeMap_tmul, map_sub, h, sub_self, TensorProduct.tmul_zero])
  -- Multiplying the first two factors is a retraction of `x ↦ 1 ⊗ x`.
  let m : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
    (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap
  have hm (x : A ⊗[R] A) : m (1 ⊗ₜ x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b => simp [m]
  have h3 : (1 : S) ⊗ₜ[R] (t - u) = 0 := by simpa [hm] using congrArg (m.lTensor S) h1
  rwa [TensorProduct.tmul_sub, sub_eq_zero] at h3

/-- For a subalgebra which is tensor separated over `R` itself, the canonical map
`A ⊗[R] A → H ⊗[K] H` is injective. -/
theorem tensorSquareMap_injective_of_isTensorSeparated (A : Subalgebra R H)
    [IsTensorSeparated K A R] : Function.Injective (tensorSquareMap K A) := fun _ _ h ↦
  by simpa using congrArg (TensorProduct.lid R _) (one_tmul_eq_of_tensorSquareMap_eq (S := R) h)

/-- For a subalgebra which is tensor separated over `R` itself, the canonical map
`A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` is injective. -/
theorem tensorCubeMap_injective_of_isTensorSeparated (A : Subalgebra R H)
    [IsTensorSeparated K A R] : Function.Injective (tensorCubeMap K A) :=
  (injective_iff_map_eq_zero (tensorCubeMap K A)).2 fun t ht ↦ by
    simpa using congrArg (TensorProduct.lid R (A ⊗[R] (A ⊗[R] A)))
      (IsTensorSeparated.one_tmul_eq_zero (K := K) (S := R) t ht)

/-- An injective tensor cube map gives tensor separation over any commutative `R`-algebra. -/
theorem IsTensorSeparated.of_injective {A : Subalgebra R H} {S : Type*} [CommRing S]
    [Algebra R S] (h : Function.Injective (tensorCubeMap K A)) : IsTensorSeparated K A S where
  one_tmul_eq_zero t ht := by
    rw [h (ht.trans (map_zero _).symm), TensorProduct.tmul_zero]

/-- Over `R` itself, tensor separation is equivalent to injectivity of the tensor cube map. -/
theorem isTensorSeparated_iff_injective {A : Subalgebra R H} :
    IsTensorSeparated K A R ↔ Function.Injective (tensorCubeMap K A) :=
  ⟨fun _ ↦ tensorCubeMap_injective_of_isTensorSeparated A, IsTensorSeparated.of_injective⟩

/-- A flat subalgebra of which `H` is the base change to `K` is tensor separated, for injective
`algebraMap R K`. The ring `R` can have zero divisors, and `K` need not be a localization of it,
for instance a field extension. -/
theorem IsTensorSeparated.of_isBaseChange [FaithfulSMul R K] {A : Subalgebra R H}
    [Module.Flat R A] (hA : IsBaseChange K A.val.toLinearMap) : IsTensorSeparated K A R :=
  isTensorSeparated_iff_injective.mpr hA.tensorCubeMap.injective_of_flat

section IsDomain

variable [IsDomain R]

/-- For a flat `R`-subalgebra `A` of a `K`-algebra `H` over the domain `R`, the canonical map
`A ⊗[R] A → H ⊗[K] H` is injective as soon as `K`-balanced and `R`-balanced tensors in `H ⊗ H`
agree, for instance when `K` is the fraction field of `R`
(`IsLocalization.tensorProduct_compatibleSMul`). -/
theorem tensorSquareMap_injective [TensorProduct.CompatibleSMul R K H H] (A : Subalgebra R H)
    [Module.Flat R A] : Function.Injective (tensorSquareMap K A) := by
  rw [← AlgHom.coe_toLinearMap, toLinearMap_tensorSquareMap]
  exact TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain
    Subtype.val_injective Subtype.val_injective

/-- For a flat `R`-subalgebra `A` of a `K`-algebra `H` over the domain `R`, the canonical map
`A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` is injective when `K`-balanced and `R`-balanced tensors
agree in `H ⊗ H`, for instance when `K` is the fraction field of `R`. -/
theorem tensorCubeMap_injective [TensorProduct.CompatibleSMul R K H H] (A : Subalgebra R H)
    [Module.Flat R A] : Function.Injective (tensorCubeMap K A) :=
  TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain
    Subtype.val_injective (tensorSquareMap_injective A)

/-- A flat subalgebra over a domain is tensor separated when `K`-balanced and `R`-balanced tensors
agree in `H ⊗ H`. -/
instance [TensorProduct.CompatibleSMul R K H H] (A : Subalgebra R H) [Module.Flat R A] :
    IsTensorSeparated K A R :=
  isTensorSeparated_iff_injective.mpr (tensorCubeMap_injective A)

end IsDomain

end Ring

end Subalgebra
