/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# Tensor products of comodule algebras

Let `H` be a commutative bialgebra over `R`, and let `A` and `B` be right `H`-comodule algebras.
The diagonal coaction `a ⊗ b ↦ (a₀ ⊗ b₀) ⊗ a₁ b₁` of `TauCeti.Comodule.tensor` on `A ⊗[R] B` is
again multiplicative and unital, so `A ⊗[R] B` is a comodule algebra. Geometrically, if the affine
monoid scheme `Spec H` acts on `Spec A` and on `Spec B`, it acts diagonally on their product.

Commutativity of `H` is what makes the multiplication `H ⊗ H → H`, through which the two
coefficients are combined, an algebra homomorphism.

In particular the fixed vectors of the diagonal coaction form a subalgebra of `A ⊗[R] B`
(`TauCeti.ComoduleAlgebra.coinvariants`): products and powers of invariant tensors are invariant.

For comodules `V` and `W`, the diagonal coaction commutes with the scalar-extension multiplication
`tmulBaseChange` from `(A ⊗ V) × (A ⊗ W)` to `A ⊗ (V ⊗ W)`. This gives the tensor comparison for
the contracted product of `V ⊗ W`.

## Main declarations

* `TauCeti.Comodule.tensorCombine_mul`: the map `(a ⊗ c) ⊗ (b ⊗ d) ↦ (a ⊗ b) ⊗ cd` is
  multiplicative.
* `TauCeti.Comodule.tensorCoact_tmul_of_coact_eq_tmul_one`: the diagonal coaction of `m ⊗ v` for
  a vector `m` fixed by the coaction.
* `TauCeti.Comodule.tensorCoact_one_tmul`: the diagonal coaction of `1 ⊗ v`.
* `TauCeti.Comodule.isRightComoduleAlgebra_tensor`: the diagonal coaction on a tensor product of
  comodule algebras is unital and multiplicative.
* `TauCeti.ComoduleAlgebra.tensor`: the tensor product of two comodule algebras.
* `TauCeti.Comodule.coact_tmulBaseChange`: scalar-extension multiplication respects coactions.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {R : Type u} {H : Type v} {A : Type w} {B : Type x} [CommSemiring R] [CommSemiring H]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

namespace Comodule

/-- Over a commutative algebra `H`, the map `(a ⊗ c) ⊗ (b ⊗ d) ↦ (a ⊗ b) ⊗ cd` combining two
coacted tensor factors is multiplicative. -/
theorem tensorCombine_mul [Algebra R H] (s t : (A ⊗[R] H) ⊗[R] (B ⊗[R] H)) :
    tensorCombine (R := R) (C := H) (M := A) (N := B) (s * t) =
      tensorCombine (R := R) (C := H) (M := A) (N := B) s *
        tensorCombine (R := R) (C := H) (M := A) (N := B) t := by
  have h : (LinearMap.mul R ((A ⊗[R] H) ⊗[R] (B ⊗[R] H))).compr₂
        (tensorCombine (R := R) (C := H) (M := A) (N := B)) =
      (LinearMap.mul R ((A ⊗[R] B) ⊗[R] H)).compl₁₂
        (tensorCombine (R := R) (C := H) (M := A) (N := B))
        (tensorCombine (R := R) (C := H) (M := A) (N := B)) := by
    ext a c b d a' c' b' d'
    simp [mul_mul_mul_comm]
  exact LinearMap.congr_fun₂ h s t

variable [Bialgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H B]

/-- **The tensor product of two comodule algebras is a comodule algebra.** Over a commutative
bialgebra, the diagonal coaction on `A ⊗[R] B` is unital and multiplicative. -/
theorem isRightComoduleAlgebra_tensor : IsRightComoduleAlgebra (tensor R H A B) where
  coact_one := by
    rw [tensor_coact, Algebra.TensorProduct.one_def, tensorCoact_tmul, ComoduleAlgebra.coact_one,
      ComoduleAlgebra.coact_one]
    simp only [Algebra.TensorProduct.one_def, tensorCombine_tmul_tmul, mul_one]
  coact_mul s t := by
    rw [tensor_coact]
    induction s with
    | add s₁ s₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | tmul a b =>
      induction t with
      | add t₁ t₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorCoact_tmul, tensorCoact_tmul,
          tensorCoact_tmul, ComoduleAlgebra.coact_mul, ComoduleAlgebra.coact_mul,
          ← Algebra.TensorProduct.tmul_mul_tmul, tensorCombine_mul]

/-- The coaction of `m ⊗ v` is `(m ⊗ v₀) ⊗ v₁` if `m` is fixed by the coaction. -/
theorem tensorCoact_tmul_of_coact_eq_tmul_one {R H M V : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M] [AddCommMonoid V] [Module R V]
    [Comodule R H V] {m : M} (hm : coact (R := R) (C := H) m = m ⊗ₜ 1) (v : V) :
    tensorCoact (R := R) (C := H) (m ⊗ₜ[R] v) =
      (TensorProduct.mk R M V m).rTensor H (coact (R := R) (C := H) v) := by
  rw [tensorCoact_tmul, hm]
  induction coact (R := R) (C := H) v with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul v h => simp

/-- The coaction of `1 ⊗ v` is the image of the coaction of `v` under `v' ↦ 1 ⊗ v'`. -/
theorem tensorCoact_one_tmul {R H A V : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] [AddCommMonoid V] [Module R V]
    [Comodule R H V] (v : V) :
    tensorCoact (R := R) (C := H) ((1 : A) ⊗ₜ[R] v) =
      (TensorProduct.mk R A V 1).rTensor H (coact (R := R) (C := H) v) :=
  tensorCoact_tmul_of_coact_eq_tmul_one ComoduleAlgebra.coact_one v

end Comodule

namespace ComoduleAlgebra

variable [Bialgebra R H] [ComoduleAlgebra R H A] [ComoduleAlgebra R H B]

variable (R H A B) in
/-- The tensor product of two comodule algebras over a commutative bialgebra, with the diagonal
coaction `a ⊗ b ↦ (a₀ ⊗ b₀) ⊗ a₁ b₁`. Its underlying comodule is `Comodule.tensor R H A B`, and
like that comodule it is deliberately not a global instance. -/
@[expose, implicit_reducible]
noncomputable def tensor : ComoduleAlgebra R H (A ⊗[R] B) where
  toComodule := Comodule.tensor R H A B
  coact_one := Comodule.isRightComoduleAlgebra_tensor.coact_one
  coact_mul := Comodule.isRightComoduleAlgebra_tensor.coact_mul

end ComoduleAlgebra

open scoped TensorProduct

section ScalarExtensionProduct

variable {R H A V W : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W]

open Comodule (coact tensorCombine)
open TensorProduct.AlgebraTensorModule
attribute [local instance] Comodule.tensor

omit [ComoduleAlgebra R H A] [Comodule R H V] [Comodule R H W] in
/-- Scalar-extension multiplication is compatible with the combination of coefficients.
This uses that `H` is commutative. -/
private theorem map_tmulBaseChange_tensorCombine (p q : A ⊗[R] H) (r : V ⊗[R] H) (s : W ⊗[R] H) :
    TensorProduct.map (TensorProduct.lift ((tmulBaseChange R A V W).restrictScalars₁₂ R R))
        LinearMap.id
        (tensorCombine (tensorCombine (p ⊗ₜ[R] r) ⊗ₜ[R] tensorCombine (q ⊗ₜ[R] s))) =
      tensorCombine ((p * q) ⊗ₜ[R] tensorCombine (r ⊗ₜ[R] s)) := by
  induction p with
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, add_mul, map_add, hp, hp']
  | tmul a h =>
    induction q with
    | add q q' hq hq' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, map_add, hq, hq']
    | tmul b h' =>
      induction r with
      | add r r' hr hr' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hr, hr']
      | tmul v k =>
        induction s with
        | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
        | tmul w k' =>
          simp [tmulBaseChange_apply, distribBaseChange_symm_tmul, mul_mul_mul_comm]

/-- Scalar-extension multiplication commutes with the diagonal coaction. -/
theorem Comodule.coact_tmulBaseChange (x : A ⊗[R] V) (y : A ⊗[R] W) :
    coact (R := R) (C := H) (tmulBaseChange R A V W x y) =
      TensorProduct.map (TensorProduct.lift ((tmulBaseChange R A V W).restrictScalars₁₂ R R))
        LinearMap.id
        (tensorCombine (coact (R := R) (C := H) x ⊗ₜ[R] coact (R := R) (C := H) y)) := by
  induction x with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b w =>
      rw [tmulBaseChange_apply, distribBaseChange_symm_tmul]
      simp only [Comodule.tensor_coact, Comodule.tensorCoact_tmul, map_tmulBaseChange_tensorCombine]
      rw [ComoduleAlgebra.coact_mul]

end ScalarExtensionProduct

end TauCeti
