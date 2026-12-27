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
`⊤`, with the trivial condition `y ∈ ⊤` removed.

For a module `M` over a commutative semiring `R` and a scalar `a ∈ R` that is regular on `M`,
multiplication by `a` identifies `M` with `a • ⊤` (`Submodule.smulTopEquiv`), so every basis `b`
of `M` gives the basis `a • b` of `a • ⊤` (`Module.Basis.smulTop`) and `a • ⊤` is free when `M`
is (`Submodule.free_smul_top`). For any `a`, the module `a • ⊤` is finite when `M` is
(`Submodule.finite_smul_top`).

## Main results

* `Submodule.mem_smul_top_iff_exists`: `x ∈ a • ⊤` if and only if `x = a • y` for some `y`.
* `Submodule.smulTopEquiv`: multiplication by a regular scalar `a` as `M ≃ₗ[R] a • ⊤`.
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

end Submodule

noncomputable section

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- Multiplication by a regular scalar `a` as a linear equivalence from `M` onto the pointwise
multiple `a • ⊤` of its top submodule. -/
def smulTopEquiv (ha : IsSMulRegular M a) : M ≃ₗ[R] (a • ⊤ : Submodule R M) :=
  LinearEquiv.ofBijective
    { toFun x := ⟨a • x, smul_mem_pointwise_smul x a ⊤ trivial⟩
      map_add' x y := Subtype.ext (smul_add a x y)
      map_smul' c x := Subtype.ext (smul_comm a c x) }
    ⟨fun x y hxy => ha (congrArg Subtype.val hxy), fun ⟨_, hy⟩ => by
      obtain ⟨x, rfl⟩ := mem_smul_top_iff_exists.1 hy
      exact ⟨x, rfl⟩⟩

@[simp]
theorem coe_smulTopEquiv_apply (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv ha x : M) = a • x :=
  (rfl)

@[simp]
theorem smulTopEquiv_symm_apply_mk (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv ha).symm ⟨a • x, smul_mem_pointwise_smul x a ⊤ trivial⟩ = x :=
  (smulTopEquiv ha).symm_apply_apply x

/-- The pointwise multiple `a • ⊤` of a free module by a regular scalar `a` is free. -/
theorem free_smul_top [Module.Free R M] (ha : IsSMulRegular M a) :
    Module.Free R (a • ⊤ : Submodule R M) :=
  Module.Free.of_equiv (smulTopEquiv ha)

/-- The pointwise multiple `a • ⊤` of a finite module is finite, as the image of
multiplication by `a`. -/
instance finite_smul_top [Module.Finite R M] (a : R) : Module.Finite R (a • ⊤ : Submodule R M) :=
  Module.Finite.of_surjective
    ((DistribSMul.toLinearMap R M a).codRestrict _ fun x => smul_mem_pointwise_smul x a ⊤ trivial)
    fun ⟨_, hy⟩ => by
      obtain ⟨x, rfl⟩ := mem_smul_top_iff_exists.1 hy
      exact ⟨x, rfl⟩

end Submodule

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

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
