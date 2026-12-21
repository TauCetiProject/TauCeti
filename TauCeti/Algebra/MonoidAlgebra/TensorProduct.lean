/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Ideal
public import TauCeti.Algebra.MonoidAlgebra.Prod

/-!
# Tensor products with monoid algebras

This file records the standard linear identification of a tensor product with a monoid algebra
as a space of finitely supported functions.

It also shows that the formation of the quotient of an additive monoid algebra by a monomial ideal
commutes with base change. For a commutative ring `R`, a commutative additive monoid `M`, every set
`D ⊆ M` (translation-stable or not) and every `R`-algebra `S`, the scalar extension
`S ⊗[R] (R[M] ⧸ (D))` is the quotient `S[M] ⧸ (D)` by the ideal spanned by the same monomials over
`S`.

## Main definitions

* `TauCeti.MonoidAlgebra.tensorEquivFinsupp`: the equivalence
  `k[G] ⊗ W ≃ₗ G →₀ W`.
* `MonoidAlgebra.piTensorEquiv`: the equivalence
  `(P → R[M]) ⊗[R] (Q → R[N]) ≃ₗ[R] (P × Q → R[M × N])` built from `MonoidAlgebra.tensorEquiv`,
  sending `v ⊗ w` to `(x, y) ↦ v x ⊗ w y` (`MonoidAlgebra.piTensorEquiv_tmul`); the
  augmentation of its `(q, q')`-component is computed by
  `MonoidAlgebra.augmentation_piTensorEquiv_apply`.
* `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv`: the base change of the quotient by a monomial
  ideal is the quotient by the same monomial ideal over the new coefficients.

## Main results

* `TauCeti.MonoidAlgebra.tensorEquivFinsupp_single_tmul` and
  `TauCeti.MonoidAlgebra.tensorEquivFinsupp_symm_single`: the equivalence and its inverse on
  generators.
* `MonoidAlgebra.coeff_tensorEquiv_tmul`, with its additive version: under Mathlib's
  `MonoidAlgebra.tensorEquiv R : R[M] ⊗[R] R[N] ≃ₗ[R] R[M × N]`, the coefficient of `x ⊗ y` at
  `(m, n)` is `x(m) y(n)`.
* `MonoidAlgebra.tensorEquiv_tmul`: for monoids `M` and `N`, `x ⊗ y` is the product of the images
  of `x` and `y` under `M → M × N` and `N → M × N`.
* `MonoidAlgebra.augmentation_tensorEquiv_tmul`: the augmentation of `x ⊗ y ∈ R[M × N]` is the
  product of the augmentations of `x` and `y`.
* `MonoidAlgebra.scalarTensorEquiv_one_tmul` and
  `MonoidAlgebra.scalarTensorEquiv_comp_includeRight`, with their additive versions: Mathlib's
  base change `S ⊗[R] R[M] ≃ₐ[S] S[M]`, restricted to `1 ⊗ R[M]`, is the coefficient change
  `R → S`.
* `AddMonoidAlgebra.ext_threefold'`: linear maps out of `M ⊗ (R[G] ⊗ N)` are determined by
  their values on `m ⊗ (single g 1 ⊗ n)`.
* `AddMonoidAlgebra.tmul_single_induction`: a linear property of the elements of `M ⊗ R[G]`, for a
  graded module `M`, may be checked on `m ⊗ single g 1` with `m` homogeneous.
* `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_tmul` and
  `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_symm_mk_single`: the base-change equivalence
  of monomial quotients on pure tensors, and its inverse on classes of monomials.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.MonoidAlgebra

variable {k G W : Type*} [CommSemiring k] [AddCommMonoid W] [Module k W]

variable (k G W) in
/-- The standard identification `k[G] ⊗ W ≃ₗ G →₀ W`, sending `single g r ⊗ₜ w` to
`Finsupp.single g (r • w)`. -/
def tensorEquivFinsupp : _root_.MonoidAlgebra k G ⊗[k] W ≃ₗ[k] G →₀ W := by
  classical
  exact TensorProduct.congr (_root_.MonoidAlgebra.coeffLinearEquiv k) (.refl k W) ≪≫ₗ
    TensorProduct.finsuppScalarLeft k W G

/-- The tensor/Finsupp equivalence sends a pure tensor supported at `g` to a Finsupp supported
at `g`. -/
@[simp]
theorem tensorEquivFinsupp_single_tmul (g : G) (r : k) (w : W) :
    tensorEquivFinsupp k G W (_root_.MonoidAlgebra.single g r ⊗ₜ[k] w) =
      Finsupp.single g (r • w) := by
  simp [tensorEquivFinsupp, TensorProduct.finsuppScalarLeft_apply_tmul]

/-- The inverse of the tensor/Finsupp equivalence sends a Finsupp supported at `g` to a pure
tensor supported at `g`. -/
@[simp]
theorem tensorEquivFinsupp_symm_single (g : G) (w : W) :
    (tensorEquivFinsupp k G W).symm (Finsupp.single g w) =
      _root_.MonoidAlgebra.single g (1 : k) ⊗ₜ[k] w := by
  simp [LinearEquiv.symm_apply_eq]

end TauCeti.MonoidAlgebra

namespace MonoidAlgebra

open TensorProduct

/-- The coefficient of `x ⊗ y ∈ R[M × N]` at `(m, n)` is `x(m) y(n)`. -/
@[to_additive (dont_translate := R)
/-- The coefficient of `x ⊗ y ∈ R[M × N]` at `(m, n)` is `x(m) y(n)`. -/]
theorem coeff_tensorEquiv_tmul {R M N : Type*} [CommSemiring R] (x : MonoidAlgebra R M)
    (y : MonoidAlgebra R N) (g : M × N) :
    (tensorEquiv R (x ⊗ₜ y)).coeff g = x.coeff g.1 * y.coeff g.2 := by
  obtain ⟨m, n⟩ := g
  simp [finsuppTensorFinsupp'_apply_apply]

section Mul

variable {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]

/-- Under `MonoidAlgebra.tensorEquiv`, `x ⊗ y ∈ R[M × N]` is the product of the images of `x` under
`M → M × N` and of `y` under `N → M × N`. -/
theorem tensorEquiv_tmul (x : MonoidAlgebra R M) (y : MonoidAlgebra R N) :
    tensorEquiv R (x ⊗ₜ y) =
      mapDomainRingHom R (MonoidHom.inl M N) x * mapDomainRingHom R (MonoidHom.inr M N) y := by
  induction x using induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_tmul, map_add, h₁, h₂, map_add, add_mul]
  | single m r =>
    induction y using induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [tmul_add, map_add, h₁, h₂, map_add, mul_add]
    | single n s => simp

/-- Under `MonoidAlgebra.tensorEquiv`, the augmentation of `x ⊗ y ∈ R[M × N]` is the product of the
augmentations of `x` and `y`. -/
@[simp]
theorem augmentation_tensorEquiv_tmul (x : MonoidAlgebra R M) (y : MonoidAlgebra R N) :
    augmentation R (M × N) (tensorEquiv R (x ⊗ₜ y)) = augmentation R M x * augmentation R N y := by
  rw [tensorEquiv_tmul, map_mul, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom,
    ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]

end Mul

section Pi

variable (R M N P Q : Type*) [CommSemiring R] [Fintype P] [DecidableEq P] [Fintype Q]
  [DecidableEq Q]

/-- Families of elements of `R[M]` on `P` tensored with families of elements of `R[N]` on `Q` are
the families of elements of `R[M × N]` on `P × Q`: `v ⊗ w ↦ ((x, y) ↦ v x ⊗ w y)`, through
Mathlib's `MonoidAlgebra.tensorEquiv`. -/
def piTensorEquiv :
    (P → MonoidAlgebra R M) ⊗[R] (Q → MonoidAlgebra R N) ≃ₗ[R] (P × Q → MonoidAlgebra R (M × N)) :=
  TensorProduct.piLeft R _ (fun _ : P ↦ MonoidAlgebra R M) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.piRight R R _ _ ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ tensorEquiv R) ≪≫ₗ
    (LinearEquiv.curry R _ P Q).symm

variable {R M N P Q}

/-- `piTensorEquiv` sends `v ⊗ w` to `(x, y) ↦ v x ⊗ w y`, read through `tensorEquiv`. -/
@[simp]
theorem piTensorEquiv_tmul (v : P → MonoidAlgebra R M) (w : Q → MonoidAlgebra R N) (x : P × Q) :
    piTensorEquiv R M N P Q (v ⊗ₜ w) x = tensorEquiv R (v x.1 ⊗ₜ w x.2) := by
  obtain ⟨x, y⟩ := x
  simp [piTensorEquiv, Function.uncurry, TensorProduct.piRightHom_tmul]

/-- Under `piTensorEquiv`, the augmentation of the `(q, q')`-component is the augmentation of the
`q`-component after the augmentation of the `q'`-component of the second factor: on `v ⊗ w` both
are the product of the augmentations of `v q` and `w q'`. -/
theorem augmentation_piTensorEquiv_apply [Monoid M] [Monoid N] (q : P) (q' : Q)
    (z : (P → MonoidAlgebra R M) ⊗[R] (Q → MonoidAlgebra R N)) :
    augmentation R (M × N) (piTensorEquiv R M N P Q z (q, q')) =
      augmentation R M (TensorProduct.rid R _
        ((augmentationLinearMap R N ∘ₗ LinearMap.proj q').lTensor _ z) q) := by
  suffices h : augmentationLinearMap R (M × N) ∘ₗ LinearMap.proj (q, q') ∘ₗ
      (piTensorEquiv R M N P Q).toLinearMap =
      augmentationLinearMap R M ∘ₗ LinearMap.proj q ∘ₗ (TensorProduct.rid R _).toLinearMap ∘ₗ
        (augmentationLinearMap R N ∘ₗ LinearMap.proj q').lTensor _ by
    simpa using LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v w ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_proj,
    Function.eval, piTensorEquiv_tmul, augmentation_tensorEquiv_tmul,
    augmentationLinearMap_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply,
    augmentation_smul]
  exact mul_comm _ _

end Pi

variable {R M : Type*} [CommSemiring R] [CommMonoid M] (S : Type*) [CommSemiring S] [Algebra R S]

/-- Base change of `R[M]` to `S` sends `1 ⊗ p` to the image of `p` under the coefficient change
`R → S`. -/
@[to_additive (dont_translate := R S) scalarTensorEquiv_one_tmul
/-- Base change of `R[M]` to `S` sends `1 ⊗ p` to the image of `p` under the coefficient change
`R → S`. -/]
theorem scalarTensorEquiv_one_tmul (p : MonoidAlgebra R M) :
    scalarTensorEquiv R S (1 ⊗ₜ p) = mapRingHom M (algebraMap R S) p := by
  ext m
  simp

/-- Including `R[M]` into `S ⊗[R] R[M]` and then identifying the result with `S[M]` is the
coefficient change `R → S`. -/
@[to_additive (dont_translate := R S)
/-- Including `R[M]` into `S ⊗[R] R[M]` and then identifying the result with `S[M]` is the
coefficient change `R → S`. -/]
theorem scalarTensorEquiv_comp_includeRight :
    (scalarTensorEquiv R S (M := M) : S ⊗[R] MonoidAlgebra R M →+* MonoidAlgebra S M).comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) : MonoidAlgebra R M →ₐ[R] _) =
      mapRingHom M (algebraMap R S) :=
  RingHom.ext (scalarTensorEquiv_one_tmul S)

end MonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct

variable {R M : Type*} [CommRing R] [AddCommMonoid M] (S : Type*) [CommRing S] [Algebra R S]
  (D : Set M)

/-- The formation of the quotient by a monomial ideal commutes with base change: for every
`R`-algebra `S`, the scalar extension `S ⊗[R] (R[M] ⧸ (D))` is the quotient `S[M] ⧸ (D)` by the
ideal spanned by the same monomials over `S`. -/
def quotientSpanOf'ImageTensorEquiv :
    S ⊗[R] (AddMonoidAlgebra R M ⧸ Ideal.span (of' R M '' D)) ≃ₐ[S]
      AddMonoidAlgebra S M ⧸ Ideal.span (of' S M '' D) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S _ S _).trans <|
    Ideal.quotientEquivAlg _ _ (scalarTensorEquiv R S) <| by
      rw [Ideal.map_map, ← map_mapRingHom_ideal_span_of'_image (algebraMap R S),
        ← scalarTensorEquiv_comp_includeRight]
      rfl

/-- The base-change equivalence of monomial quotients sends `s ⊗ [p]` to the class of `s` times
the image of `p` under the coefficient change `R → S`. -/
@[simp]
theorem quotientSpanOf'ImageTensorEquiv_tmul (s : S) (p : AddMonoidAlgebra R M) :
    quotientSpanOf'ImageTensorEquiv S D (s ⊗ₜ Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (s • mapRingHom M (algebraMap R S) p) := by
  rw [← scalarTensorEquiv_one_tmul]
  simp [quotientSpanOf'ImageTensorEquiv]

/-- The inverse of the base-change equivalence of monomial quotients sends the class of the
monomial `single m s` over `S` to `s ⊗` the class of the monomial `single m 1` over `R`. -/
@[simp]
theorem quotientSpanOf'ImageTensorEquiv_symm_mk_single (m : M) (s : S) :
    (quotientSpanOf'ImageTensorEquiv (R := R) S D).symm (Ideal.Quotient.mk _ (single m s)) =
      s ⊗ₜ Ideal.Quotient.mk (Ideal.span (of' R M '' D)) (single m 1) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanOf'ImageTensorEquiv_tmul]
  simp

end AddMonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct in
/-- Linear maps out of `M ⊗ (R[G] ⊗ N)` agreeing on the vectors `m ⊗ (single g 1 ⊗ n)` are
equal. -/
theorem ext_threefold' {R G M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {φ ψ : M ⊗[R] (AddMonoidAlgebra R G ⊗[R] N) →ₗ[R] P}
    (h : ∀ m g n, φ (m ⊗ₜ (single g 1 ⊗ₜ n)) = ψ (m ⊗ₜ (single g 1 ⊗ₜ n))) : φ = ψ := by
  refine TensorProduct.ext_threefold' fun m a n => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
  | single g c =>
    have hc : single g c = c • single g (1 : R) := by simp
    rw [hc, ← smul_tmul', tmul_smul, map_smul, map_smul, h]

open TensorProduct in
/-- Let `M` be a graded module. A property of the elements of `M ⊗ R[G]` that is stable under sums
and scalars and holds for `m ⊗ single g 1` with `m` homogeneous holds for every element. -/
@[elab_as_elim]
theorem tmul_single_induction {R G M I : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq I] (ℳ : I → Submodule R M) [DirectSum.Decomposition ℳ]
    {P : M ⊗[R] AddMonoidAlgebra R G → Prop} (zero : P 0) (add : ∀ v w, P v → P w → P (v + w))
    (smul : ∀ (c : R) v, P v → P (c • v))
    (tmul_single : ∀ i, ∀ m ∈ ℳ i, ∀ g, P (m ⊗ₜ single g 1)) (v : M ⊗[R] AddMonoidAlgebra R G) :
    P v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => exact add v w hv hw
  | tmul m a =>
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simpa using zero
  | add a b ha hb => simpa only [tmul_add] using add _ _ ha hb
  | single g c =>
  have hc : single g c = c • single g (1 : R) := by simp
  rw [hc, tmul_smul]
  refine smul c _ ?_
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simpa using zero
  | homogeneous m => exact tmul_single _ m m.property g
  | add m n hm hn => simpa only [add_tmul] using add _ _ hm hn

end AddMonoidAlgebra
