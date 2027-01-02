/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.Basic
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# The grading of a PSH-algebra by degree

A PSH-algebra `H` is graded by the degrees of its distinguished basis: `P.basis α` has degree
`P.deg α`. Multiplication preserves this grading, by homogeneity of the structure constants, so
`H` is a graded algebra; comultiplication preserves it too, by self-adjointness; and the degree-`0`
part is `ℤ ∙ 1`. So a PSH-algebra is a connected graded bialgebra.

## Main declarations

* `TauCeti.PSHAlgebra.grading`: the grading of `H` by the degrees of the basis.
* `TauCeti.PSHAlgebra.inner_eq_zero_of_mem_grading_piece`: elements of different degrees are
  orthogonal.
* `TauCeti.PSHAlgebra.mul_mem_grading_piece`: degrees add under multiplication.
* `TauCeti.PSHAlgebra.algebraMap_grading_piece_zero_surjective`: the degree-`0` part is `ℤ ∙ 1`.
* `TauCeti.PSHAlgebra.isHomogeneous_comul`: comultiplication preserves degree.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Definition 3.0.1.
-/

public section

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- The grading of a PSH-algebra by degree: the basis element `P.basis α` has degree `P.deg α`. -/
noncomputable def grading : InternalGrading ℤ H ℕ :=
  InternalGrading.ofBasis P.basis P.deg

/-- An element has degree `n` exactly when every basis element in its support has degree `n`. -/
@[simp]
theorem mem_grading_piece_iff {n : ℕ} {x : H} :
    x ∈ P.grading.piece n ↔ ∀ α, P.basis.repr x α ≠ 0 → P.deg α = n :=
  InternalGrading.mem_ofBasis_piece_iff

/-- The basis element `P.basis α` has degree `P.deg α`. -/
theorem basis_mem_grading_piece (α : Ω) : P.basis α ∈ P.grading.piece (P.deg α) :=
  InternalGrading.basis_mem_ofBasis_piece P.basis P.deg α

/-- A linear map out of a PSH-algebra is homogeneous of degree `q` exactly when it sends each
basis element `P.basis α` into degree `P.deg α + q`. -/
theorem isHomogeneous_grading_iff {M : Type*} [AddCommMonoid M] [Module ℤ M]
    {ℳ : ℕ → Submodule ℤ M} {f : H →ₗ[ℤ] M} {q : ℕ} :
    LinearMap.IsHomogeneous f P.grading.piece ℳ q ↔ ∀ α, f (P.basis α) ∈ ℳ (P.deg α + q) :=
  InternalGrading.isHomogeneous_ofBasis_iff

/-- Elements of different degrees are orthogonal. -/
theorem inner_eq_zero_of_mem_grading_piece {m n : ℕ} {x y : H} (hx : x ∈ P.grading.piece m)
    (hy : y ∈ P.grading.piece n) (hmn : m ≠ n) : P.inner x y = 0 := by
  rw [inner_apply]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Finsupp.mem_support_iff] at hα
  refine mul_eq_zero_of_right _ ?_
  by_contra h
  exact hmn ((P.mem_grading_piece_iff.1 hx α hα).symm.trans (P.mem_grading_piece_iff.1 hy α h))

/-- The unit `1` has degree `0`. -/
theorem one_mem_grading_piece_zero : (1 : H) ∈ P.grading.piece 0 := by
  simpa [P.basis_one] using P.basis_mem_grading_piece P.one

/-- Degrees add under multiplication. -/
theorem mul_mem_grading_piece {m n : ℕ} {x y : H} (hx : x ∈ P.grading.piece m)
    (hy : y ∈ P.grading.piece n) : x * y ∈ P.grading.piece (m + n) := by
  -- Left multiplication by `P.basis β` has degree `P.deg β`, by homogeneity of the structure
  -- constants; hence right multiplication by `y` has degree `n`.
  have hleft (β : Ω) : LinearMap.IsHomogeneous (LinearMap.mulLeft ℤ (P.basis β))
      P.grading.piece P.grading.piece (P.deg β) :=
    P.isHomogeneous_grading_iff.2 fun γ => P.mem_grading_piece_iff.2 fun α hα => by
      rw [LinearMap.mulLeft_apply] at hα
      rw [P.deg_eq_add_of_repr_mul_ne_zero hα, add_comm]
  have hright : LinearMap.IsHomogeneous (LinearMap.mulRight ℤ y) P.grading.piece
      P.grading.piece n :=
    P.isHomogeneous_grading_iff.2 fun β => by
      simpa only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, add_comm n] using
        (hleft β).map_mem hy
  simpa only [LinearMap.mulRight_apply] using hright.map_mem hx

/-- The grading by degree is multiplicative. -/
instance : SetLike.GradedMonoid P.grading.piece where
  one_mem := P.one_mem_grading_piece_zero
  mul_mem _ _ _ _ := P.mul_mem_grading_piece

/-- A PSH-algebra is a graded algebra for the grading by degree. -/
noncomputable instance : GradedAlgebra P.grading.piece :=
  { (inferInstance : SetLike.GradedMonoid P.grading.piece),
    (inferInstance : DirectSum.Decomposition P.grading.piece) with }

/-- The elements of degree `0` are the integer multiples of `1`. -/
theorem algebraMap_grading_piece_zero_surjective :
    Function.Surjective (algebraMap ℤ (P.grading.piece 0)) := by
  rintro ⟨x, hx⟩
  refine ⟨P.basis.repr x P.one, Subtype.ext <| P.basis.repr.injective <| Finsupp.ext fun α => ?_⟩
  rw [SetLike.GradeZero.coe_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, P.repr_one,
    smul_apply, smul_eq_mul]
  obtain rfl | hα := eq_or_ne α P.one
  · simp
  · rw [Finsupp.single_eq_of_ne hα, mul_zero]
    by_contra h
    exact hα (P.eq_one_of_deg_eq_zero (P.mem_grading_piece_iff.1 hx α (Ne.symm h)))

/-- **Comultiplication preserves degree**: `Δ (P.basis γ)` lies in total degree `P.deg γ`
of `H ⊗ H`. This is self-adjointness combined with homogeneity of multiplication. -/
theorem isHomogeneous_comul :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := ℤ) (A := H)) P.grading.piece
      (P.grading.tensorProduct P.grading).piece 0 := by
  refine P.isHomogeneous_grading_iff.2 fun γ => ?_
  rw [add_zero, ← (P.basis.tensorProduct P.basis).linearCombination_repr
    (Coalgebra.comul (R := ℤ) (P.basis γ)), Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun ⟨α, β⟩ hαβ => Submodule.smul_mem _ _ ?_
  rw [Finsupp.mem_support_iff, P.comul_repr] at hαβ
  rw [Module.Basis.tensorProduct_apply, P.deg_eq_add_of_repr_mul_ne_zero hαβ]
  exact InternalGrading.tmul_mem_tensorProduct _ _ (P.basis_mem_grading_piece α)
    (P.basis_mem_grading_piece β)

end PSHAlgebra

end TauCeti
