/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# The pointwise image of the whole module

For a scalar `a` acting on a module `M` compatibly with the `R`-module structure, the pointwise
image `a • (⊤ : Submodule R M)` consists of the multiples `a • y`
(`Submodule.mem_smul_top_iff_exists`). This is `Submodule.mem_smul_pointwise_iff_exists` for
`⊤`, with the trivial condition `y ∈ ⊤` removed. Multiplication by `a` is a linear map from `M`
onto `a • ⊤` (`TauCeti.smulTopRetraction`).

If such a scalar `a` is regular on `M`, multiplication by `a` identifies `M` with `a • ⊤`
(`Submodule.smulTopEquiv`), so every `R`-basis `b` of `M` gives the basis `a • b` of `a • ⊤`
(`Module.Basis.smulTop`) and `a • ⊤` is free when `M` is (`Submodule.free_smul_top`). For any
scalar `a`, the module `a • ⊤` is finite when `M` is (`Submodule.finite_smul_top`).

## Main results

* `Submodule.mem_smul_top_iff_exists`: `x ∈ a • ⊤` if and only if `x = a • y` for some `y`.
* `TauCeti.smulTopRetraction`: multiplication by any scalar `a` as a linear map `M → a • ⊤`.
* `Submodule.smulTopEquiv`: multiplication by a regular scalar `a` as `M ≃ₗ[R] a • ⊤`. Its
  underlying linear map is `TauCeti.smulTopRetraction a` (`Submodule.smulTopEquiv_toLinearMap`).
* `Module.Basis.smulTop`: the basis `a • b` of `a • ⊤`.
* `Submodule.free_smul_top`, `Submodule.finite_smul_top`: `a • ⊤` is free, resp. finite.
-/

public section

open Pointwise

namespace Submodule

/-- An element `x` lies in the pointwise image `a • ⊤` of the whole module exactly when
`x = a • y` for some `y`. -/
@[simp]
theorem mem_smul_top_iff_exists {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid α] [DistribMulAction α M] [SMulCommClass α R M] {a : α} {x : M} :
    x ∈ a • (⊤ : Submodule R M) ↔ ∃ y, a • y = x := by
  simp only [mem_smul_pointwise_iff_exists, mem_top, true_and]

/-- The pointwise multiple `a • ⊤` of a finite module is finite: it is the image of `M` under
multiplication by `a`. -/
instance finite_smul_top {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid α]
    [DistribMulAction α M] [SMulCommClass α R M] [Module.Finite R M] (a : α) :
    Module.Finite R (a • ⊤ : Submodule R M) := by
  rw [pointwise_smul_def, map_top]
  infer_instance

end Submodule

noncomputable section

namespace TauCeti

variable {S M A : Type*} [Semiring S] [Monoid A] [AddCommMonoid M] [Module S M]
  [DistribMulAction A M] [SMulCommClass A S M]

/-- Multiplication by `e`, as a map from `M` onto the piece `e • M`. For an idempotent `e` it
retracts `M` onto `e • M` (`IsIdempotentElem.smulTopRetraction_comp_subtype`). -/
def smulTopRetraction (e : A) : M →ₗ[S] ↥(e • (⊤ : Submodule S M)) :=
  (DistribSMul.toLinearMap S M e).codRestrict _
    fun x ↦ Submodule.smul_mem_pointwise_smul x e ⊤ trivial

@[simp]
theorem coe_smulTopRetraction_apply (e : A) (x : M) :
    (smulTopRetraction (S := S) e x : M) = e • x :=
  (rfl)

end TauCeti

namespace Submodule

variable {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid α]
  [DistribMulAction α M] [SMulCommClass α R M] {a : α}

/-- Multiplication by a regular scalar `a` as a linear equivalence from `M` onto the pointwise
multiple `a • ⊤` of its top submodule. Since `a • ⊤` is by definition the image of `⊤` under
multiplication by `a`, this is `Submodule.equivMapOfInjective` applied to that map. -/
def smulTopEquiv (ha : IsSMulRegular M a) : M ≃ₗ[R] (a • ⊤ : Submodule R M) :=
  topEquiv.symm.trans (equivMapOfInjective (DistribSMul.toLinearMap R M a) ha ⊤)

@[simp]
theorem coe_smulTopEquiv_apply (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv (R := R) ha x : M) = a • x :=
  (rfl)

/-- The linear map underlying `smulTopEquiv` is multiplication by `a` as a map onto `a • ⊤`, which
is defined for every scalar `a`. -/
theorem smulTopEquiv_toLinearMap (ha : IsSMulRegular M a) :
    (smulTopEquiv (R := R) ha : M →ₗ[R] (a • ⊤ : Submodule R M)) = TauCeti.smulTopRetraction a :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp

@[simp]
theorem smulTopEquiv_symm_apply_mk (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv (R := R) ha).symm ⟨a • x, smul_mem_pointwise_smul x a ⊤ trivial⟩ = x :=
  (smulTopEquiv ha).symm_apply_apply x

/-- The pointwise multiple `a • ⊤` of a free module by a regular scalar `a` is free. -/
theorem free_smul_top [Module.Free R M] (ha : IsSMulRegular M a) :
    Module.Free R (a • ⊤ : Submodule R M) :=
  Module.Free.of_equiv (smulTopEquiv ha)

end Submodule

namespace Module.Basis

variable {α R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid α]
  [DistribMulAction α M] [SMulCommClass α R M] {a : α}

/-- **A basis of a rescaled module.** If `b` is a basis of `M` and the scalar `a` is regular on
`M`, then `a • b` is a basis of the pointwise multiple `a • ⊤` of the top submodule. -/
def smulTop (b : Basis ι R M) (ha : IsSMulRegular M a) : Basis ι R (a • ⊤ : Submodule R M) :=
  b.map (Submodule.smulTopEquiv ha)

@[simp]
theorem coe_smulTop_apply (b : Basis ι R M) (ha : IsSMulRegular M a) (i : ι) :
    (b.smulTop ha i : M) = a • b i :=
  (rfl)

/-- The coordinates of `a • x` in the basis `a • b` are the coordinates of `x` in `b`. -/
@[simp]
theorem repr_smulTop (b : Basis ι R M) (ha : IsSMulRegular M a) (x : M) :
    (b.smulTop ha).repr ⟨a • x, Submodule.smul_mem_pointwise_smul x a ⊤ trivial⟩ = b.repr x := by
  simp [smulTop]

end Module.Basis

end
