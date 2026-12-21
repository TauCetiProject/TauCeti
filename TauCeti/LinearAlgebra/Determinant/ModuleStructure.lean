/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# Determinant lines under a change of module structure

The determinant line `det (ker f) ⊗ (det (N ⧸ range f))^*` of a linear map `f : M → N`
(`LinearMap.detLine`) depends on the additive group and module structures of `M` and `N` through
the kernel, the cokernel and the exterior powers built from them. The same map can be read with two
module structures on `M` and `N` that are equal but are not the same term: for a subspace of a
normed space, the additive group structure induced by its norm and the one of a submodule. Their
determinant lines are then the same type up to definitional unfolding, but `LinearMap.detLine` is
an abbreviation, so the elaborator compares the two types by unfolding it rather than by comparing
the structures, and that comparison can be very expensive.

`LinearMap.detLineCongrOfHEq` identifies the two determinant lines from equalities of the
structures and of the maps, checked one at a time. It is the identity once the structures are the
same (`LinearMap.detLineCongrOfHEq_rfl`) and is compatible with inverses and composition
(`LinearMap.detLineCongrOfHEq_symm`, `LinearMap.detLineCongrOfHEq_trans`).

## Main definitions

* `LinearMap.detLineCongrOfHEq`: the identification of the determinant lines of one map read with
  two equal module structures.
-/

public section

noncomputable section

namespace LinearMap

variable {R M N : Type*} [CommRing R] {i₁ i₂ i₃ : AddCommGroup M}
  {m₁ : @Module R M _ i₁.toAddCommMonoid} {m₂ : @Module R M _ i₂.toAddCommMonoid}
  {m₃ : @Module R M _ i₃.toAddCommMonoid} {j₁ j₂ j₃ : AddCommGroup N}
  {n₁ : @Module R N _ j₁.toAddCommMonoid} {n₂ : @Module R N _ j₂.toAddCommMonoid}
  {n₃ : @Module R N _ j₃.toAddCommMonoid}
  {f₁ : @LinearMap R R _ _ (RingHom.id R) M N i₁.toAddCommMonoid j₁.toAddCommMonoid m₁ n₁}
  {f₂ : @LinearMap R R _ _ (RingHom.id R) M N i₂.toAddCommMonoid j₂.toAddCommMonoid m₂ n₂}
  {f₃ : @LinearMap R R _ _ (RingHom.id R) M N i₃.toAddCommMonoid j₃.toAddCommMonoid m₃ n₃}

/-- **The determinant lines of one map under two module structures.** If the additive group and
module structures `(i₁, m₁)` and `(i₂, m₂)` of `M`, and `(j₁, n₁)` and `(j₂, n₂)` of `N`, are equal,
and `f₁` and `f₂` are the same map read with them, then the determinant lines of `f₁` and `f₂` are
identified. The hypotheses compare the structures one at a time; for structures that agree only up
to definitional unfolding each is typically `rfl`, while the determinant lines themselves are
expensive to compare directly. -/
def detLineCongrOfHEq (hM : i₁ = i₂) (hmM : HEq m₁ m₂) (hN : j₁ = j₂) (hmN : HEq n₁ n₂)
    (hf : HEq f₁ f₂) :
    @LinearMap.detLine R _ M N i₁ m₁ j₁ n₁ f₁ ≃ₗ[R] @LinearMap.detLine R _ M N i₂ m₂ j₂ n₂ f₂ := by
  subst hM hN
  cases hmM
  cases hmN
  cases hf
  exact LinearEquiv.refl R _

/-- The inverse of the identification is the identification in the other direction. -/
@[simp]
theorem detLineCongrOfHEq_symm (hM : i₁ = i₂) (hmM : HEq m₁ m₂) (hN : j₁ = j₂) (hmN : HEq n₁ n₂)
    (hf : HEq f₁ f₂) :
    (detLineCongrOfHEq hM hmM hN hmN hf).symm =
      detLineCongrOfHEq hM.symm hmM.symm hN.symm hmN.symm hf.symm := by
  subst hM hN
  cases hmM
  cases hmN
  cases hf
  rfl

/-- Two successive identifications are one identification. -/
@[simp]
theorem detLineCongrOfHEq_trans (hM : i₁ = i₂) (hmM : HEq m₁ m₂) (hN : j₁ = j₂)
    (hmN : HEq n₁ n₂) (hf : HEq f₁ f₂) (hM' : i₂ = i₃) (hmM' : HEq m₂ m₃) (hN' : j₂ = j₃)
    (hmN' : HEq n₂ n₃) (hf' : HEq f₂ f₃) :
    (detLineCongrOfHEq hM hmM hN hmN hf).trans (detLineCongrOfHEq hM' hmM' hN' hmN' hf') =
      detLineCongrOfHEq (hM.trans hM') (hmM.trans hmM') (hN.trans hN') (hmN.trans hmN')
        (hf.trans hf') := by
  subst hM hN hM' hN'
  cases hmM
  cases hmN
  cases hf
  cases hmM'
  cases hmN'
  cases hf'
  rfl

section Instances

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- With the same structures and the same map, the identification is the identity. -/
@[simp]
theorem detLineCongrOfHEq_rfl :
    detLineCongrOfHEq (f₁ := f) (f₂ := f) rfl HEq.rfl rfl HEq.rfl HEq.rfl =
      LinearEquiv.refl R f.detLine :=
  (rfl)

end Instances

end LinearMap
