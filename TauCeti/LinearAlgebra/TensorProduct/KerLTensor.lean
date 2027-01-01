/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# The kernel of a tensored linear map as a function of the coefficients

Let `d : P → Q` be a linear map of modules over a commutative ring `R`. For a coefficient module
`B` consider `κ_d(B) = ker (B ⊗ d : B ⊗ P → B ⊗ Q)`. When `P → Q` is a two-term complex of flat
modules computing the sections of a quasi-coherent sheaf, for instance from a finite affine cover,
`κ_d(B)` is the module of sections of that sheaf with coefficients in `B`. It differs in general
from `B ⊗ ker d`, to which it is compared by Mathlib's `LinearMap.tensorKer`.

This file studies `κ_d(B)` as `B` varies. It is functorial in `B` and, when `P` and `Q` are flat,
left exact. It is unchanged when `d` is first extended to an `R`-algebra `S`, and it commutes with
tensoring by a flat module, in particular with flat base change. If `B` is a module over an
`R`-algebra `S`, then so is `κ_d(B)`, and every statement is `S`-linear. As in
`LinearMap.tensorKer`, the coefficients are the left tensor factor and `κ_d(B)` is the kernel of
`TensorProduct.AlgebraTensorModule.lTensor S B d`.

## Main definitions

* `LinearMap.kerLTensorMap`: the map `κ_d(B) → κ_d(B')` induced by a linear map `B → B'`.
* `LinearMap.kerLTensorSelfEquiv`: `κ_d(R)` is `ker d`.
* `LinearMap.kerLTensorBaseChangeEquiv`: for an `S`-module `N`, the kernel of `S ⊗ d` with
  coefficients in `N` is `κ_d(N)`.
* `LinearMap.tensorKerLTensorEquiv`: for a flat module `N`, `N ⊗ κ_d(B)` is `κ_d(N ⊗ B)`.

## Main results

* `LinearMap.kerLTensorMap_injective`, `LinearMap.exact_kerLTensorMap`: if `P` and `Q` are flat and
  `0 → B → B' → B''` is exact, then `0 → κ_d(B) → κ_d(B') → κ_d(B'')` is exact.
* `LinearMap.kerLTensorMap_comp_tensorKer`: the comparison map `B ⊗ ker d → κ_d(B)` is natural.
-/

public section

noncomputable section

open TensorProduct

namespace LinearMap

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (d : P →ₗ[R] Q)

section Map

variable {S} {B B' B'' : Type*}
  [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']
  [AddCommGroup B''] [Module R B''] [Module S B''] [IsScalarTower R S B'']

/-- The map `ker (B ⊗ d) → ker (B' ⊗ d)` induced by a linear map `u : B → B'` of coefficient
modules, the restriction of `u ⊗ P`. -/
def kerLTensorMap (u : B →ₗ[S] B') :
    ker (AlgebraTensorModule.lTensor S B d) →ₗ[S] ker (AlgebraTensorModule.lTensor S B' d) :=
  (AlgebraTensorModule.rTensor R P u).restrict fun _ hx ↦
    map_mem_ker_of_comp_eq _ (AlgebraTensorModule.rTensor_comp_lTensor_comm u d) hx

@[simp]
theorem coe_kerLTensorMap (u : B →ₗ[S] B') (x : ker (AlgebraTensorModule.lTensor S B d)) :
    (d.kerLTensorMap u x : B' ⊗[R] P) = AlgebraTensorModule.rTensor R P u x :=
  (rfl)

@[simp]
theorem kerLTensorMap_id : d.kerLTensorMap (id : B →ₗ[S] B) = id := by
  ext x
  simp

theorem kerLTensorMap_comp (v : B' →ₗ[S] B'') (u : B →ₗ[S] B') :
    d.kerLTensorMap (v ∘ₗ u) = d.kerLTensorMap v ∘ₗ d.kerLTensorMap u := by
  ext x
  simp [AlgebraTensorModule.rTensor_comp]

@[simp]
theorem kerLTensorMap_zero : d.kerLTensorMap (0 : B →ₗ[S] B') = 0 := by
  ext x
  simp

@[simp]
theorem kerLTensorMap_add (u v : B →ₗ[S] B') :
    d.kerLTensorMap (u + v) = d.kerLTensorMap u + d.kerLTensorMap v := by
  ext x
  simp

@[simp]
theorem kerLTensorMap_smul (s : S) (u : B →ₗ[S] B') :
    d.kerLTensorMap (s • u) = s • d.kerLTensorMap u := by
  have h : AlgebraTensorModule.rTensor R P (s • u) = s • AlgebraTensorModule.rTensor R P u :=
    AlgebraTensorModule.ext fun b p ↦ by simp [smul_tmul']
  ext x
  simp [h]

/-- If `P` is flat, the functor `B ↦ ker (B ⊗ d)` preserves injections. -/
theorem kerLTensorMap_injective [Module.Flat R P] {u : B →ₗ[S] B'} (hu : Function.Injective u) :
    Function.Injective (d.kerLTensorMap u) :=
  have hP : Function.Injective (AlgebraTensorModule.rTensor R P u) :=
    Module.Flat.rTensor_preserves_injective_linearMap (u.restrictScalars R) hu
  injective_restrict hP _

/-- **Left exactness of `B ↦ ker (B ⊗ d)`.** If `d : P → Q` is a linear map of flat modules and
`0 → B → B' → B''` is exact, then `ker (B ⊗ d) → ker (B' ⊗ d) → ker (B'' ⊗ d)` is exact. The first
map is injective by `LinearMap.kerLTensorMap_injective`. -/
theorem exact_kerLTensorMap [Module.Flat R P] [Module.Flat R Q] {u : B →ₗ[S] B'}
    {v : B' →ₗ[S] B''} (hu : Function.Injective u) (huv : Function.Exact u v) :
    Function.Exact (d.kerLTensorMap u) (d.kerLTensorMap v) := by
  have hP : Function.Exact (AlgebraTensorModule.rTensor R P u)
      (AlgebraTensorModule.rTensor R P v) :=
    Module.Flat.rTensor_exact P (f := u.restrictScalars R) (g := v.restrictScalars R) huv
  have hQ : Function.Injective (AlgebraTensorModule.rTensor R Q u) :=
    Module.Flat.rTensor_preserves_injective_linearMap (u.restrictScalars R) hu
  intro x
  rw [Subtype.ext_iff, coe_kerLTensorMap, ZeroMemClass.coe_zero, hP x]
  constructor
  · rintro ⟨y, hy⟩
    have hdy : AlgebraTensorModule.lTensor S B d y = 0 :=
      apply_eq_zero_of_apply_eq (e' := (ker _).subtype) (comp_ker_subtype _)
        (AlgebraTensorModule.rTensor_comp_lTensor_comm u d) hQ (c := x) hy.symm
    exact ⟨⟨y, hdy⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (d.coe_kerLTensorMap u y).symm⟩

/-- The comparison map `B ⊗ ker d → ker (B ⊗ d)` is natural in the coefficient module `B`. -/
theorem kerLTensorMap_comp_tensorKer (u : B →ₗ[S] B') :
    d.kerLTensorMap u ∘ₗ d.tensorKer S B =
      d.tensorKer S B' ∘ₗ AlgebraTensorModule.rTensor R (ker d) u := by
  ext b x
  simp

end Map

/-- With coefficients in the base ring, `ker (R ⊗ d)` is `ker d`. -/
def kerLTensorSelfEquiv : ker (AlgebraTensorModule.lTensor R R d) ≃ₗ[R] ker d :=
  (TensorProduct.lid R P).ofSubmodules _ _ <|
    map_ker_eq_ker_of_comp_eq _ (TensorProduct.lid R P).surjective (TensorProduct.lid R Q).injective
      (by ext; simp)

@[simp]
theorem coe_kerLTensorSelfEquiv (x : ker (AlgebraTensorModule.lTensor R R d)) :
    (d.kerLTensorSelfEquiv x : P) = TensorProduct.lid R P x :=
  (rfl)

@[simp]
theorem coe_kerLTensorSelfEquiv_symm (x : ker d) :
    (d.kerLTensorSelfEquiv.symm x : R ⊗[R] P) = 1 ⊗ₜ (x : P) :=
  (rfl)

section BaseChange

variable (N N' : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

/-- **Extending the map to an algebra does not change the kernels.** For an `R`-algebra `S` and an
`S`-module `N`, the kernel of `N ⊗[S] (S ⊗[R] d)` is the kernel of `N ⊗[R] d`. -/
def kerLTensorBaseChangeEquiv :
    ker (AlgebraTensorModule.lTensor S N (d.baseChange S)) ≃ₗ[S]
      ker (AlgebraTensorModule.lTensor S N d) :=
  (AlgebraTensorModule.cancelBaseChange R S S N P).ofSubmodules _ _ <|
    map_ker_eq_ker_of_comp_eq _ (AlgebraTensorModule.cancelBaseChange R S S N P).surjective
      (AlgebraTensorModule.cancelBaseChange R S S N Q).injective (by ext; simp)

@[simp]
theorem coe_kerLTensorBaseChangeEquiv
    (x : ker (AlgebraTensorModule.lTensor S N (d.baseChange S))) :
    (d.kerLTensorBaseChangeEquiv S N x : N ⊗[R] P) =
      AlgebraTensorModule.cancelBaseChange R S S N P x :=
  (rfl)

@[simp]
theorem coe_kerLTensorBaseChangeEquiv_symm (x : ker (AlgebraTensorModule.lTensor S N d)) :
    ((d.kerLTensorBaseChangeEquiv S N).symm x : N ⊗[S] (S ⊗[R] P)) =
      (AlgebraTensorModule.cancelBaseChange R S S N P).symm x :=
  (rfl)

variable {N N'} in
/-- The identification `LinearMap.kerLTensorBaseChangeEquiv` is natural in the `S`-module of
coefficients. -/
theorem kerLTensorMap_comp_kerLTensorBaseChangeEquiv (u : N →ₗ[S] N') :
    d.kerLTensorMap u ∘ₗ (d.kerLTensorBaseChangeEquiv S N).toLinearMap =
      (d.kerLTensorBaseChangeEquiv S N').toLinearMap ∘ₗ (d.baseChange S).kerLTensorMap u := by
  have h : AlgebraTensorModule.rTensor R P u ∘ₗ
      (AlgebraTensorModule.cancelBaseChange R S S N P).toLinearMap =
        (AlgebraTensorModule.cancelBaseChange R S S N' P).toLinearMap ∘ₗ
          AlgebraTensorModule.rTensor S (S ⊗[R] P) u := by
    ext; simp
  ext x
  simpa using congr($h x)

variable (B : Type*) [AddCommGroup B] [Module R B]

/-- **Kernels commute with flat coefficients.** For a flat module `N`, tensoring the kernel of
`B ⊗ d` with `N` gives the kernel of `(N ⊗ B) ⊗ d`. For `N = S` a flat `R`-algebra this is flat base
change. -/
def tensorKerLTensorEquiv [Module.Flat R N] :
    N ⊗[R] ker (AlgebraTensorModule.lTensor R B d) ≃ₗ[S]
      ker (AlgebraTensorModule.lTensor S (N ⊗[R] B) d) :=
  (tensorKerEquiv S N (AlgebraTensorModule.lTensor R B d)).trans <|
    (AlgebraTensorModule.assoc R R S N B P).symm.ofSubmodules _ _ <|
      map_ker_eq_ker_of_comp_eq _ (AlgebraTensorModule.assoc R R S N B P).symm.surjective
        (AlgebraTensorModule.assoc R R S N B Q).symm.injective (by ext; simp)

@[simp]
theorem coe_tensorKerLTensorEquiv [Module.Flat R N]
    (x : N ⊗[R] ker (AlgebraTensorModule.lTensor R B d)) :
    (d.tensorKerLTensorEquiv S N B x : (N ⊗[R] B) ⊗[R] P) =
      (AlgebraTensorModule.assoc R R S N B P).symm
        ((ker (AlgebraTensorModule.lTensor R B d)).subtype.lTensor N x) :=
  congrArg (AlgebraTensorModule.assoc R R S N B P).symm (tensorKer_coe S N _ x)

variable {B} in
/-- The identification `LinearMap.tensorKerLTensorEquiv` is natural in the coefficients `B`. -/
theorem kerLTensorMap_comp_tensorKerLTensorEquiv [Module.Flat R N] {B' : Type*} [AddCommGroup B']
    [Module R B'] (u : B →ₗ[R] B') :
    d.kerLTensorMap (AlgebraTensorModule.lTensor S N u) ∘ₗ
        (d.tensorKerLTensorEquiv S N B).toLinearMap =
      (d.tensorKerLTensorEquiv S N B').toLinearMap ∘ₗ
        AlgebraTensorModule.lTensor S N (d.kerLTensorMap u) := by
  have h : AlgebraTensorModule.rTensor R P (AlgebraTensorModule.lTensor S N u) ∘ₗ
      (AlgebraTensorModule.assoc R R S N B P).symm.toLinearMap =
        (AlgebraTensorModule.assoc R R S N B' P).symm.toLinearMap ∘ₗ
          AlgebraTensorModule.lTensor S N (AlgebraTensorModule.rTensor R P u) := by
    ext; simp
  ext n x
  simpa using congr($h (n ⊗ₜ x))

end BaseChange

end LinearMap
