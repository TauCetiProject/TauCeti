/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# The kernel of a tensored linear map as a function of the coefficients

Let `d : P → Q` be a linear map of modules over a commutative ring `R`. For a coefficient module
`B` consider `κ_d(B) = ker (B ⊗ d : B ⊗ P → B ⊗ Q)`. For instance, let `F` be a quasi-coherent
sheaf, flat over `R`, on a quasi-compact separated scheme `X` over `R`, and let `P → Q` be the first
two terms of the Čech complex of `F` for a finite affine cover of `X`. These are flat `R`-modules,
and tensoring them with `B` gives the corresponding terms for `F ⊗ B`, so `κ_d(B)` is the module of
sections `Γ(X, F ⊗ B)`. In general `κ_d(B)` differs from `B ⊗ ker d`, to which it is compared by
Mathlib's `LinearMap.tensorKer`.

This file studies `κ_d(B)` as `B` varies. It is functorial in `B` and, when `P` and `Q` are flat,
left exact. It is unchanged when `d` is first extended to an `R`-algebra `S`, and it commutes with
tensoring by a flat module, in particular with flat base change. If `B` is a module over an
`R`-algebra `S`, then so is `κ_d(B)`, and every statement is `S`-linear. As in
`LinearMap.tensorKer`, the coefficients are the left tensor factor and `κ_d(B)` is the kernel of
`TensorProduct.AlgebraTensorModule.lTensor S B d`.

Functoriality, the value at `R` and the extension to an algebra hold for modules over commutative
semirings. The exactness statement and the comparison with `B ⊗ ker d` are over rings.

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

section Semiring

variable {R : Type*} [CommSemiring R]
  {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  (d : P →ₗ[R] Q)

section Map

variable {S : Type*} [Semiring S] [Algebra R S] {B B' B'' : Type*}
  [AddCommMonoid B] [Module R B] [Module S B] [IsScalarTower R S B]
  [AddCommMonoid B'] [Module R B'] [Module S B'] [IsScalarTower R S B']
  [AddCommMonoid B''] [Module R B''] [Module S B''] [IsScalarTower R S B'']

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

/-- If `P` is flat, the functor `B ↦ ker (B ⊗ d)` preserves injections. -/
theorem kerLTensorMap_injective [Module.Flat R P] {u : B →ₗ[S] B'} (hu : Function.Injective u) :
    Function.Injective (d.kerLTensorMap u) :=
  have hP : Function.Injective (AlgebraTensorModule.rTensor R P u) :=
    Module.Flat.rTensor_preserves_injective_linearMap (u.restrictScalars R) hu
  injective_restrict hP _

end Map

@[simp]
theorem kerLTensorMap_smul {S : Type*} [CommSemiring S] [Algebra R S] {B B' : Type*}
    [AddCommMonoid B] [Module R B] [Module S B] [IsScalarTower R S B]
    [AddCommMonoid B'] [Module R B'] [Module S B'] [IsScalarTower R S B'] (s : S) (u : B →ₗ[S] B') :
    d.kerLTensorMap (s • u) = s • d.kerLTensorMap u := by
  have h : AlgebraTensorModule.rTensor R P (s • u) = s • AlgebraTensorModule.rTensor R P u :=
    AlgebraTensorModule.ext fun b p ↦ by simp [smul_tmul']
  ext x
  simp [h]

/-- With coefficients in the base ring, `ker (R ⊗ d)` is `ker d`. -/
def kerLTensorSelfEquiv : ker (AlgebraTensorModule.lTensor R R d) ≃ₗ[R] ker d :=
  kerEquivOfComp (TensorProduct.lid R P) (TensorProduct.lid R Q) (by ext; simp)

@[simp]
theorem coe_kerLTensorSelfEquiv (x : ker (AlgebraTensorModule.lTensor R R d)) :
    (d.kerLTensorSelfEquiv x : P) = TensorProduct.lid R P x :=
  coe_kerEquivOfComp_apply ..

@[simp]
theorem coe_kerLTensorSelfEquiv_symm (x : ker d) :
    (d.kerLTensorSelfEquiv.symm x : R ⊗[R] P) = 1 ⊗ₜ (x : P) :=
  (coe_kerEquivOfComp_symm_apply ..).trans (TensorProduct.lid_symm_apply _)

section BaseChange

variable (S : Type*) [CommSemiring S] [Algebra R S]
  (N N' : Type*) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

/-- **Extending the map to an algebra does not change the kernels.** For an `R`-algebra `S` and an
`S`-module `N`, the kernel of `N ⊗[S] (S ⊗[R] d)` is the kernel of `N ⊗[R] d`. -/
def kerLTensorBaseChangeEquiv :
    ker (AlgebraTensorModule.lTensor S N (d.baseChange S)) ≃ₗ[S]
      ker (AlgebraTensorModule.lTensor S N d) :=
  kerEquivOfComp (AlgebraTensorModule.cancelBaseChange R S S N P)
    (AlgebraTensorModule.cancelBaseChange R S S N Q)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := N) d).symm

@[simp]
theorem coe_kerLTensorBaseChangeEquiv
    (x : ker (AlgebraTensorModule.lTensor S N (d.baseChange S))) :
    (d.kerLTensorBaseChangeEquiv S N x : N ⊗[R] P) =
      AlgebraTensorModule.cancelBaseChange R S S N P x :=
  coe_kerEquivOfComp_apply ..

@[simp]
theorem coe_kerLTensorBaseChangeEquiv_symm (x : ker (AlgebraTensorModule.lTensor S N d)) :
    ((d.kerLTensorBaseChangeEquiv S N).symm x : N ⊗[S] (S ⊗[R] P)) =
      (AlgebraTensorModule.cancelBaseChange R S S N P).symm x :=
  coe_kerEquivOfComp_symm_apply ..

variable {N N'} in
/-- The identification `LinearMap.kerLTensorBaseChangeEquiv` is natural in the `S`-module of
coefficients. -/
theorem kerLTensorMap_comp_kerLTensorBaseChangeEquiv (u : N →ₗ[S] N') :
    d.kerLTensorMap u ∘ₗ (d.kerLTensorBaseChangeEquiv S N).toLinearMap =
      (d.kerLTensorBaseChangeEquiv S N').toLinearMap ∘ₗ (d.baseChange S).kerLTensorMap u := by
  ext x
  simpa using (AlgebraTensorModule.cancelBaseChange_rTensor u x.val).symm

end BaseChange

end Semiring

section Ring

variable {R : Type*} [CommRing R]
  {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (d : P →ₗ[R] Q)

section Exact

variable {S : Type*} [Semiring S] [Algebra R S] {B B' B'' : Type*}
  [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']
  [AddCommGroup B''] [Module R B''] [Module S B''] [IsScalarTower R S B'']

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
  let := Algebra.semiringToRing (A := S) R
  exact hP.restrict_ker hQ (AlgebraTensorModule.rTensor_comp_lTensor_comm u d)
    (AlgebraTensorModule.rTensor_comp_lTensor_comm v d)

end Exact

section TensorKer

variable (S : Type*) [CommRing S] [Algebra R S]

variable {S} in
/-- The comparison map `B ⊗ ker d → ker (B ⊗ d)` is natural in the coefficient module `B`. -/
theorem kerLTensorMap_comp_tensorKer {B B' : Type*}
    [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
    [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B'] (u : B →ₗ[S] B') :
    d.kerLTensorMap u ∘ₗ d.tensorKer S B =
      d.tensorKer S B' ∘ₗ AlgebraTensorModule.rTensor R (ker d) u := by
  ext b x
  simp

variable (N : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  (B : Type*) [AddCommGroup B] [Module R B]

/-- **Kernels commute with flat coefficients.** For a flat module `N`, tensoring the kernel of
`B ⊗ d` with `N` gives the kernel of `(N ⊗ B) ⊗ d`. For `N = S` a flat `R`-algebra this is flat base
change. -/
def tensorKerLTensorEquiv [Module.Flat R N] :
    N ⊗[R] ker (AlgebraTensorModule.lTensor R B d) ≃ₗ[S]
      ker (AlgebraTensorModule.lTensor S (N ⊗[R] B) d) :=
  (tensorKerEquiv S N (AlgebraTensorModule.lTensor R B d)).trans <|
    kerEquivOfComp (AlgebraTensorModule.assoc R R S N B P).symm
      (AlgebraTensorModule.assoc R R S N B Q).symm (by ext; simp)

@[simp]
theorem coe_tensorKerLTensorEquiv [Module.Flat R N]
    (x : N ⊗[R] ker (AlgebraTensorModule.lTensor R B d)) :
    (d.tensorKerLTensorEquiv S N B x : (N ⊗[R] B) ⊗[R] P) =
      (AlgebraTensorModule.assoc R R S N B P).symm
        ((ker (AlgebraTensorModule.lTensor R B d)).subtype.lTensor N x) :=
  (coe_kerEquivOfComp_apply ..).trans <|
    congrArg (AlgebraTensorModule.assoc R R S N B P).symm (tensorKer_coe S N _ x)

@[simp]
theorem lTensor_ker_subtype_tensorKerLTensorEquiv_symm [Module.Flat R N]
    (x : ker (AlgebraTensorModule.lTensor S (N ⊗[R] B) d)) :
    (ker (AlgebraTensorModule.lTensor R B d)).subtype.lTensor N
        ((d.tensorKerLTensorEquiv S N B).symm x) =
      AlgebraTensorModule.assoc R R S N B P x :=
  (lTensor_ker_subtype_tensorKerEquiv_symm S N _ _).trans (coe_kerEquivOfComp_symm_apply ..)

variable {B} in
/-- The identification `LinearMap.tensorKerLTensorEquiv` is natural in the coefficients `B`. -/
theorem kerLTensorMap_comp_tensorKerLTensorEquiv [Module.Flat R N] {B' : Type*} [AddCommGroup B']
    [Module R B'] (u : B →ₗ[R] B') :
    d.kerLTensorMap (AlgebraTensorModule.lTensor S N u) ∘ₗ
        (d.tensorKerLTensorEquiv S N B).toLinearMap =
      (d.tensorKerLTensorEquiv S N B').toLinearMap ∘ₗ
        AlgebraTensorModule.lTensor S N (d.kerLTensorMap u) := by
  ext n x
  -- by definition, the associators linear over `S` and over `R` have the same values
  simpa using! LinearMap.congr_fun (rTensor_lTensor_comp_assoc_symm (x := u)) (n ⊗ₜ x.val)

end TensorKer

end Ring

end LinearMap
