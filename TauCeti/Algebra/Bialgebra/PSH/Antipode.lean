/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.CanonicalSequence
public import TauCeti.Algebra.HopfAlgebra.ConnectedGraded
public import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# The antipode of a PSH-algebra

A PSH-algebra `H` is graded by the degrees of its distinguished basis: `P.basis α` has degree
`P.deg α`. Multiplication and comultiplication preserve this grading, and the degree-`0` part is
`ℤ ∙ 1`, so `H` is a connected graded bialgebra. Hence the identity of `H` is invertible for the
convolution product, and `H` is a Hopf algebra whose antipode is that convolution inverse. As for
any bialgebra, an antipode is unique when it exists
(`HopfAlgebra.eq_antipode_of_convMul_id_eq_one`), so this is *the* Hopf algebra structure on `H`.

The antipode preserves degree. On the two canonical sequences `x` and `y` over a primitive basis
element it is `S xₙ = (-1)ⁿ yₙ`: both sides solve the triangular system `∑ᵢ₊ⱼ₌ₙ xᵢ wⱼ = ε(xₙ)`,
the antipode by the antipode axiom applied to `Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`, and `(-1)ⁿ yₙ` by the
alternating relation `∑ₖ (-1)ᵏ xₖ yₙ₋ₖ = 0`. For the symmetric functions this is the familiar
`S hₙ = (-1)ⁿ eₙ`.

## Main declarations

* `TauCeti.PSHAlgebra.grading`: the grading of `H` by the degrees of the basis.
* `TauCeti.PSHAlgebra.isHomogeneous_comul`: comultiplication preserves degree.
* `TauCeti.PSHAlgebra.isUnit_toConv_id`: the identity of `H` is a unit for the convolution
  product.
* `TauCeti.PSHAlgebra.hopfAlgebra`: the Hopf algebra structure on a PSH-algebra.
* `TauCeti.PSHAlgebra.antipode_mem_grading_piece`: the antipode preserves degree.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.antipode_basis_apply`: the antipode on the canonical
  sequences.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Definition 3.0.1
  Proposition 1.4.16 (connected graded bialgebras are Hopf algebras), and §2.4 (the antipode of
  the symmetric functions).
-/

public section

open Finset WithConv

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-! ### The grading by degree -/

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

/-! ### The antipode -/

include P in
/-- **The identity of a PSH-algebra is invertible for the convolution product**, as the identity
of any connected graded bialgebra is. -/
theorem isUnit_toConv_id : IsUnit (toConv (LinearMap.id : H →ₗ[ℤ] H)) := by
  -- The convolution criterion for connected graded bialgebras is stated over a ring; a semiring
  -- that is a `ℤ`-algebra is one.
  let : Ring H := Algebra.semiringToRing ℤ
  refine HopfAlgebra.isUnit_toConv_id_of_connected ?_ P.algebraMap_grading_piece_zero_surjective
  rw [InternalGrading.ofDecomposition_piece_eq]
  exact P.isHomogeneous_comul

/-- **A PSH-algebra is a Hopf algebra**: its antipode is the convolution inverse of the identity.
An antipode is unique when it exists (`HopfAlgebra.eq_antipode_of_convMul_id_eq_one`), so this is
the only Hopf algebra structure on the underlying bialgebra. -/
noncomputable abbrev hopfAlgebra : HopfAlgebra ℤ H :=
  .ofConvInverse (↑P.isUnit_toConv_id.unit⁻¹ : WithConv (H →ₗ[ℤ] H)).ofConv
    (by simp only [toConv_ofConv, IsUnit.val_inv_mul])
    (by simp only [toConv_ofConv, IsUnit.mul_val_inv])

end PSHAlgebra

/-! ### PSH-algebras with a Hopf algebra structure -/

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [HopfAlgebra ℤ H] (P : PSHAlgebra H Ω)

/-- **The antipode of a PSH-algebra preserves degree.** -/
theorem antipode_mem_grading_piece {n : ℕ} {x : H} (hx : x ∈ P.grading.piece n) :
    HopfAlgebra.antipode ℤ x ∈ P.grading.piece n := by
  let : Ring H := Algebra.semiringToRing ℤ
  refine HopfAlgebra.antipode_mem ?_ P.algebraMap_grading_piece_zero_surjective hx
  rw [InternalGrading.ofDecomposition_piece_eq]
  exact P.isHomogeneous_comul

/-! ### The antipode on canonical sequences -/

namespace IsCanonicalSequence

variable {P} {ρ : Ω} {x y : ℕ → Ω}

/-- A sequence `w` in `H` is determined by its convolutions `∑ᵢ₊ⱼ₌ₙ xᵢ wⱼ` with a canonical
sequence `x`, since `x₀ = 1`. -/
private theorem eq_of_sum_antidiagonal_mul_eq (hx : P.IsCanonicalSequence ρ x) {w w' : ℕ → H}
    (h : ∀ n, ∑ p ∈ antidiagonal n, P.basis (x p.1) * w p.2 =
      ∑ p ∈ antidiagonal n, P.basis (x p.1) * w' p.2) (n : ℕ) : w n = w' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [hx.apply_zero, P.basis_one] using h 0
    | succ n =>
      -- Splitting off the term `x₀ wₙ₊₁ = wₙ₊₁`, the remaining terms agree by induction.
      have hn := h (n + 1)
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ,
        sum_congr rfl fun p hp => by rw [ih p.2 (by have := mem_antidiagonal.1 hp; omega)]]
        at hn
      simp only [hx.apply_zero, P.basis_one, one_mul] at hn
      let : Ring H := Algebra.semiringToRing ℤ
      exact add_right_cancel hn

/-- **The antipode on the canonical sequences**: if `x` and `y` are the two canonical sequences
over a primitive basis element, the antipode sends `xₙ` to `(-1)ⁿ yₙ`. -/
theorem antipode_basis_apply (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) (n : ℕ) :
    HopfAlgebra.antipode ℤ (P.basis (x n)) = (-1 : ℤ) ^ n • P.basis (y n) := by
  refine hx.eq_of_sum_antidiagonal_mul_eq (w := fun n => HopfAlgebra.antipode ℤ (P.basis (x n)))
    (w' := fun n => (-1 : ℤ) ^ n • P.basis (y n)) (fun n => ?_) n
  -- Both sums are `ε(xₙ)`: for the antipode by the antipode axiom applied to
  -- `Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`, and for `(-1)ʲ yⱼ` by the alternating relation.
  have hS := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℤ) (P.basis (x n))
  simp only [hx.comul_basis_apply hρ n, map_sum, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply] at hS
  rw [hS]
  obtain rfl | hn := eq_or_ne n 0
  · simp [hx.apply_zero, hy.apply_zero, P.basis_one]
  · have hd := (P.isPrimitiveElem_basis_iff.1 hρ).1
    rw [P.counit_basis_of_ne (P.deg_pos_iff.1 (by rw [hx.deg_apply]; positivity)), map_zero,
      ← smul_zero ((-1 : ℤ) ^ n), ← hx.sum_antidiagonal_neg_one_pow_smul_mul_eq_zero hρ hy hxy hn,
      smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_smul_comm, smul_smul, ← mem_antidiagonal.1 hp, pow_add, mul_right_comm, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]

end IsCanonicalSequence

end PSHAlgebra

end TauCeti
