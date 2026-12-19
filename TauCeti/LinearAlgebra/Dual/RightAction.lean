/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The dual of a right module as a left module

For a right module `N` over a semiring `A` whose right action commutes with a base commutative
semiring `k`, the duality `D = Hom_k(-, k)` turns `N` into a *left* `A`-module: a scalar `a` acts on
a functional `φ` by precomposition with multiplication by `a`, `(a • φ) x = φ (x * a)`.
Precomposition reverses composition, which is exactly what exchanges the two sides.

This file records that action as a ring homomorphism. The construction does not use the codomain:
for a `k`-module `E`, `TauCeti.linearMapRightAction` is the left action on `Hom_k(N, E)`, which is
the duality above when `E = k`, and `TauCeti.linearMapOpAction` is the right action on `Hom_k(M, E)`
of a left `A`-module `M`.

On the other side, a semiring `A` with a `k`-module structure commuting with left multiplication
acts on the right of the dual of its left regular module by
`(ψ · c) b = ψ (c * b)`, which Mathlib writes as the domain action `DomMulAct.mk c • ψ`. A map
`A → Module.Dual k A` that is equivariant for the right `A`-actions is determined by its value at
`1`; this is `TauCeti.apply_apply_eq_apply_one_mul`.

## Main definitions

* `TauCeti.linearMapOpAction`: the action of `Aᵐᵒᵖ` on `Hom_k(M, E)` for a left `A`-module `M`, by
  precomposition.
* `TauCeti.linearMapRightAction`: the action of `A` on `Hom_k(N, E)` for a right `A`-module `N`, by
  precomposition.

## Main results

* `TauCeti.faithfulSMul_of_injective_linearMapOpAction`,
  `TauCeti.injective_linearMapOpAction`: the precomposition action on `Hom_k(M, E)` is faithful
  only if `M` is faithful, and if `M` is faithful and the maps `M → E` separate points. The right
  module forms are `TauCeti.faithfulSMul_of_injective_linearMapRightAction` and
  `TauCeti.injective_linearMapRightAction`.
* `TauCeti.apply_apply_eq_apply_one_mul`: a map from `A` to its dual that is equivariant for the
  right `A`-actions is determined by its value at `1`; additivity is not assumed.
* `LinearEquiv.isScalarTower_of_linearMap`: an equivariant identification with `Hom_k(M, E)` for a
  right module `M` gives compatible actions of `k` and `A`.
* `LinearEquiv.isScalarTower_of_dual_regular`: a left `A`-module identified with `Hom_k(A, E)`, with
  action `(a • φ) x = φ (x * a)`, has compatible actions of `k` and `A`.

## Implementation notes

The action is deliberately *not* installed as a `Module A (Module.Dual k N)` instance: the
underlying type of `Module.Dual k N` is a type of linear maps, which already carries the
codomain-scaling `Module` instances of `Mathlib.Algebra.Module.LinearMap.Defs`, and a second
`Module` structure matching every dual would make instance search on those types depend on an
undetermined right-module structure.  A consumer that wants the left module structure on one
particular dual builds it with `Module.compHom`, which pins the right-module structure being
dualized.
-/

public section

namespace TauCeti

universe u v w

section LinearMap

variable (k : Type u) (M : Type w) {A : Type v} (E : Type*) [CommSemiring k] [Semiring A]
  [AddCommMonoid M] [Module k M] [Module A M] [SMulCommClass A k M] [AddCommMonoid E] [Module k E]

/-- The contravariant functor `Hom_k(-, E)` turns a left `A`-module `M` into a right `A`-module: the
scalar `op a` sends a map `φ` to `x ↦ φ (a • x)`. This records that action as a ring homomorphism
from `Aᵐᵒᵖ` to the `k`-linear endomorphisms of `M →ₗ[k] E`. -/
def linearMapOpAction : Aᵐᵒᵖ →+* Module.End k (M →ₗ[k] E) where
  toFun a := (Module.toModuleEnd k M a.unop).lcomp k E
  map_one' := by ext φ x; simp
  map_mul' a b := by ext φ x; simp [mul_smul]
  map_zero' := by ext φ x; simp
  map_add' a b := by ext φ x; simp [add_smul]

@[simp]
theorem linearMapOpAction_apply_apply (a : Aᵐᵒᵖ) (φ : M →ₗ[k] E) (x : M) :
    linearMapOpAction k M E a φ x = φ (a.unop • x) :=
  (rfl)

/-- If `Aᵐᵒᵖ` acts faithfully on `Hom_k(M, E)` by precomposition, then `A` acts faithfully on
`M`. -/
theorem faithfulSMul_of_injective_linearMapOpAction
    (h : Function.Injective (linearMapOpAction k M E (A := A))) : FaithfulSMul A M :=
  ⟨fun {a b} hab ↦ MulOpposite.op_injective <| h <| by ext φ x; simp [hab x]⟩

/-- If the maps `M → E` separate the points of a faithful `A`-module `M`, then `Aᵐᵒᵖ` acts
faithfully on `Hom_k(M, E)` by precomposition. -/
theorem injective_linearMapOpAction [FaithfulSMul A M]
    (hE : ∀ x y : M, (∀ φ : M →ₗ[k] E, φ x = φ y) → x = y) :
    Function.Injective (linearMapOpAction k M E (A := A)) :=
  fun _ _ hab ↦ MulOpposite.unop_injective <| FaithfulSMul.eq_of_smul_eq_smul fun x ↦
    hE _ _ fun φ ↦ by simpa using LinearMap.congr_fun (LinearMap.congr_fun hab φ) x

end LinearMap

section RightModule

variable (k : Type u) (N : Type w) {A : Type v} (E : Type*) [CommSemiring k] [Semiring A]
  [AddCommMonoid N] [Module k N] [Module Aᵐᵒᵖ N] [SMulCommClass Aᵐᵒᵖ k N] [AddCommMonoid E]
  [Module k E]

/-- The contravariant functor `Hom_k(-, E)` turns a right `A`-module `N` into a left `A`-module: the
scalar `a` sends a map `φ` to `x ↦ φ (x * a)`. This records that action as a ring homomorphism from
`A` to the `k`-linear endomorphisms of `N →ₗ[k] E`.

Precomposition reverses composition, which is exactly what makes a *right* action on `N` into a
*left* action on its dual; the hypothesis `SMulCommClass Aᵐᵒᵖ k N` is what makes multiplication by
`a` a `k`-linear endomorphism of `N` in the first place. -/
def linearMapRightAction : A →+* Module.End k (N →ₗ[k] E) :=
  (linearMapOpAction k N E).comp (RingEquiv.opOp A : A →+* Aᵐᵒᵖᵐᵒᵖ)

@[simp]
theorem linearMapRightAction_apply_apply (a : A) (φ : N →ₗ[k] E) (x : N) :
    linearMapRightAction k N E a φ x = φ (MulOpposite.op a • x) :=
  (rfl)

/-- If `A` acts faithfully on `Hom_k(N, E)` by precomposition, then `A` acts faithfully on the
right of `N`. -/
theorem faithfulSMul_of_injective_linearMapRightAction
    (h : Function.Injective (linearMapRightAction k N E (A := A))) : FaithfulSMul Aᵐᵒᵖ N :=
  faithfulSMul_of_injective_linearMapOpAction k N E
    ((Function.Injective.of_comp_iff' _ (RingEquiv.opOp A).bijective).mp h)

/-- If the maps `N → E` separate the points of a faithful right `A`-module `N`, then `A` acts
faithfully on `Hom_k(N, E)` by precomposition. -/
theorem injective_linearMapRightAction [FaithfulSMul Aᵐᵒᵖ N]
    (hE : ∀ x y : N, (∀ φ : N →ₗ[k] E, φ x = φ y) → x = y) :
    Function.Injective (linearMapRightAction k N E (A := A)) :=
  (injective_linearMapOpAction k N E hE).comp (RingEquiv.opOp A).injective

end RightModule

section CommSemiring

variable (k M E : Type*) {A : Type*} [CommSemiring k] [CommSemiring A]
  [AddCommMonoid M] [Module k M] [Module A M] [SMulCommClass A k M]
  [AddCommMonoid E] [Module k E]

/-- Precomposition by a commutative semiring action, recorded as endomorphisms of
`Hom_k(M, E)`. Install the corresponding module action locally with `Module.compHom`. -/
def linearMapTransposeAction : A →+* Module.End k (M →ₗ[k] E) :=
  (linearMapOpAction k M E).comp (RingEquiv.toOpposite A).toRingHom

@[simp]
theorem linearMapTransposeAction_apply_apply (a : A) (φ : M →ₗ[k] E) (m : M) :
    linearMapTransposeAction k M E a φ m = φ (a • m) :=
  (rfl)

/-- The module action installed from `linearMapTransposeAction` acts by precomposition. -/
@[simp]
theorem linearMapTransposeAction_compHom_smul_apply (a : A) (φ : M →ₗ[k] E) (m : M) :
    let : Module A (M →ₗ[k] E) := Module.compHom _ (linearMapTransposeAction k M E)
    (a • φ) m = φ (a • m) := by
  dsimp only
  rw [MulAction.compHom_smul_def (linearMapTransposeAction k M E).toMonoidHom,
    Module.End.smul_def]
  exact linearMapTransposeAction_apply_apply k M E a φ m

end CommSemiring

section DomMulAct

variable {k : Type u} {A : Type v} [CommSemiring k] [Semiring A] [Module k A] [SMulCommClass k A A]

/-- A map from `A` to its dual that is equivariant for the right `A`-actions, using the action
`DomMulAct.mk c • ψ = ψ (c * ·)` on the dual, is determined by its value at `1`. The map need not
be additive. -/
theorem apply_apply_eq_apply_one_mul {e : A → Module.Dual k A}
    (he : ∀ a c : A, e (a * c) = DomMulAct.mk c • e a) (a b : A) : e a b = e 1 (a * b) := by
  simpa using LinearMap.congr_fun (he 1 a) b

end DomMulAct

end TauCeti

/-- The `A`-action on a module identified equivariantly with `Hom_k(M, E)`, for a right module `M`,
commutes with the `k`-action. -/
theorem LinearEquiv.isScalarTower_of_linearMap {k : Type*} {A : Type*} {M : Type*} {N : Type*}
    {E : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid M] [Module Aᵐᵒᵖ M]
    [Module k M] [IsScalarTower k Aᵐᵒᵖ M] [AddCommMonoid N] [Module A N] [Module k N]
    [AddCommMonoid E] [Module k E] (eM : N ≃ₗ[k] (M →ₗ[k] E))
    (heM : ∀ (a : A) (n : N) (m : M), eM (a • n) m = eM n (MulOpposite.op a • m)) :
    IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul fun c n ↦ by
    apply eM.injective
    ext m
    simp [heM, ← MulOpposite.algebraMap_apply]

namespace LinearEquiv

variable {k A Q E : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid Q]
  [Module A Q] [Module k Q] [AddCommMonoid E] [Module k E]

/-- A left `A`-module identified with `Hom_k(A, E)`, with action `(a • φ) x = φ (x * a)`, has
compatible actions of `k` and `A`. -/
theorem isScalarTower_of_dual_regular (e : Q ≃ₗ[k] (A →ₗ[k] E))
    (he : ∀ (a : A) (q : Q) (x : A), e (a • q) x = e q (x * a)) :
    IsScalarTower k A Q :=
  IsScalarTower.of_algebraMap_smul fun c q => e.injective <| LinearMap.ext fun x => by
    simp [he, ← Algebra.commutes, ← Algebra.smul_def]

end LinearEquiv
