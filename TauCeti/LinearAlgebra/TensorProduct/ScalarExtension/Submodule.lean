/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of linear maps on submodules

Let `A` be an algebra over a commutative semiring `R`. The scalar extension `P.baseChange A` of a
submodule `P` of an `R`-module `M` is the image of `A ⊗ P` in `A ⊗ M`; the map `A ⊗ P → A ⊗ M` need
not be injective.

Let `f : M → M'` be `R`-linear. If `f` maps `P` into `Q`, then `A ⊗ f` maps the scalar extension of
`P` into that of `Q` (`Submodule.baseChange_apply_mem_baseChange`). If an endomorphism `f` of `M`
acts on `P` by a scalar `a`, then `A ⊗ f` acts on the scalar extension of `P` by the image of `a` in
`A` (`Submodule.baseChange_apply_eq_smul`).

Along a surjection `A → B` of `R`-algebras, the elements of `P.baseChange B` lift to elements of
`P.baseChange A` (`Submodule.exists_mem_baseChange_rTensor_eq`).

If `A` is flat over `R`, then `A ⊗ P → A ⊗ M` is injective, so a basis `p` of `P` gives coordinates
on the scalar extension of `P`: each of its elements is `∑ i, q i ⊗ p i` for a unique family `q` of
elements of `A` (`Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange`).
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
  have hle : P.baseChange A ≤ LinearMap.eqLocus (f.baseChange A) (a • LinearMap.id) :=
    baseChange_le_iff_le_comap.mpr fun w hw => by simp [h w hw, TensorProduct.tmul_smul]
  exact (hle hm).trans (algebraMap_smul A a m).symm

/-- **Lifting inside a scalar extension.** Let `φ : A → B` be a surjection of `R`-algebras. Every
element of the image of `B ⊗ P` in `B ⊗ M` is the image under `φ ⊗ M` of an element of the image of
`A ⊗ P` in `A ⊗ M`. -/
theorem exists_mem_baseChange_rTensor_eq {B : Type*} [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] {φ : A →ₐ[R] B} (hφ : Function.Surjective φ) {y : B ⊗[R] M}
    (hy : y ∈ P.baseChange B) : ∃ x ∈ P.baseChange A, φ.toLinearMap.rTensor M x = y := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := φ.toLinearMap.rTensor_surjective P hφ z
  exact ⟨_, ⟨z, rfl⟩, LinearMap.rTensor_baseChange φ z P.subtype⟩

/-- **Coordinates on the scalar extension of a free submodule.** Let `A` be flat over `R` and let
`p` be a basis of `P`. Every element of the scalar extension of `P` in `A ⊗ M` is `∑ i, q i ⊗ p i`
for a unique family `q` of elements of `A`. -/
theorem existsUnique_eq_sum_tmul_of_mem_baseChange [Semiring A] [Algebra R A]
    [Module.Flat R A] {ι : Type*} [Fintype ι] (p : Module.Basis ι R P) {m : A ⊗[R] M}
    (hm : m ∈ P.baseChange A) : ∃! q : ι → A, m = ∑ i, q i ⊗ₜ[R] (p i : M) := by
  have hsum (q : ι → A) : (P.toBaseChange A (∑ i, q i • p.baseChange A i) : A ⊗[R] M) =
      ∑ i, q i ⊗ₜ[R] (p i : M) := by
    simp [TensorProduct.smul_tmul']
  obtain ⟨y, hy⟩ := P.toBaseChange_surjective A ⟨m, hm⟩
  refine ⟨(p.baseChange A).repr y, ?_, fun q hq ↦ ?_⟩
  · dsimp only
    rw [← hsum, (p.baseChange A).sum_repr, hy]
  · have hyq : y = ∑ i, q i • p.baseChange A i :=
      P.toBaseChange_injective A (Subtype.ext (by rw [hsum, hy]; exact hq))
    rw [hyq]
    exact ((p.baseChange A).repr_sum_self q).symm

end Submodule
