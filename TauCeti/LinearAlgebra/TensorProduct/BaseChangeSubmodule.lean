/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of linear maps on submodules

Let `A` be an algebra over a commutative semiring `R`. The scalar extension `P.baseChange A` of a
submodule `P` of an `R`-module `M` is the image of `A ⊗ P` in `A ⊗ M`; the map `A ⊗ P → A ⊗ M` need
not be injective.

Let `f : M → M'` be `R`-linear. If `f` maps `P` into `Q`, then `A ⊗ f` maps the scalar extension of
`P` into that of `Q` (`Submodule.baseChange_apply_mem_baseChange`). If an endomorphism `f` of `M`
acts on `P` by a scalar `a`, then `A ⊗ f` acts on the scalar extension of `P` by the image of `a` in
`A` (`Submodule.baseChange_apply_eq_smul`).
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R A M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {P : Submodule R M}

/-- If `f` maps `P` into `Q`, then `A ⊗ f` maps the image of `A ⊗ P` in `A ⊗ M` into the image of
`A ⊗ Q` in `A ⊗ M'`. -/
theorem baseChange_apply_mem_baseChange [Semiring A] [Algebra R A] {f : M →ₗ[R] M'}
    {Q : Submodule R M'} (h : ∀ w ∈ P, f w ∈ Q) {m : A ⊗[R] M} (hm : m ∈ P.baseChange A) :
    f.baseChange A m ∈ Q.baseChange A := by
  have hle := baseChange_mono A (map_le_iff_le_comap.mpr h)
  rw [baseChange_map] at hle
  exact hle (mem_map_of_mem hm)

/-- If `f` acts on `P` by a scalar `a`, then `A ⊗ f` acts on the image of `A ⊗ P` in `A ⊗ M` by the
image of `a` in `A`. -/
theorem baseChange_apply_eq_smul [Semiring A] [Algebra R A] {f : M →ₗ[R] M} (a : R)
    (h : ∀ w ∈ P, f w = a • w) {m : A ⊗[R] M} (hm : m ∈ P.baseChange A) :
    f.baseChange A m = algebraMap R A a • m := by
  rw [baseChange_eq_span] at hm
  induction hm using span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, h w hw, TensorProduct.tmul_smul,
      algebraMap_smul]
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_smul, smul_smul, Algebra.commutes]

end Submodule
