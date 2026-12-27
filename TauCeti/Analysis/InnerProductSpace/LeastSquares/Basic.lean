/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Least-squares solutions

Let `X : E →ₗ[𝕜] F` be a linear map into an inner product space, for instance the design of a
linear model, and let `y : F`. A vector `b : E` is a *least-squares solution* when `X b` is a
point of the range of `X` nearest to `y`, that is `‖y - X b‖ ≤ ‖y - X b'‖` for every `b'`. No
rank condition is imposed on `X`.

The least-squares solutions are the vectors whose residual `y - X b` is orthogonal to the range
of `X`. When the range has an orthogonal projection, they are equivalently the vectors whose
fitted value `X b` is the orthogonal projection of `y` onto the range. When `E` and `F` are
finite-dimensional inner product spaces, they are the solutions of the normal equations
`X† (X b) = X† y`. All solutions differ by elements of the kernel of `X`. A solution exists when
the range has an orthogonal projection. When `E` is also an inner product space and both the
range and the kernel of `X` have orthogonal projections, exactly one solution lies in the
orthogonal complement of the kernel, and that one is the unique least-squares solution of least
norm. When `E` and `F` are finite-dimensional inner product spaces, both orthogonal
projections exist.

## Main definitions

* `LinearMap.IsLeastSquares X y b`: `b` minimizes `‖y - X b‖`.

## Main statements

* `LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range`: `b` is a least-squares solution if
  and only if the residual `y - X b` is orthogonal to the range of `X`.
* `LinearMap.apply_eq_zero_of_apply_mem_orthogonal_range`: a value of `X` orthogonal to the range
  of `X` is zero.
* `LinearMap.IsLeastSquares.apply_eq`: all least-squares solutions have the same fitted value.
* `LinearMap.isLeastSquares_iff_apply_eq_starProjection`: when `range X` has an orthogonal
  projection, `b` is a least-squares solution if and only if `X b` is the orthogonal projection
  of `y` onto the range of `X`.
* `LinearMap.isLeastSquares_iff_adjoint_apply`: when `E` and `F` are finite-dimensional inner
  product spaces, `b` is a least-squares solution if and only if it solves the normal equations
  `X† (X b) = X† y`; `ContinuousLinearMap.isLeastSquares_iff_adjoint_apply` is the same statement
  for a bounded operator between Hilbert spaces.
* `LinearMap.exists_isLeastSquares`: a least-squares solution exists when `range X` has an
  orthogonal projection.
* `LinearMap.IsLeastSquares.isLeastSquares_iff_sub_mem_ker`: the least-squares solutions form
  the coset `b + ker X` of any one of them.
* `LinearMap.existsUnique_isLeastSquares_iff_injective`: when `range X` has an orthogonal
  projection, the solution is unique if and only if `X` is injective.

The remaining statements take `E` to be an inner product space as well.

* `LinearMap.eq_of_mem_orthogonal_ker`, `LinearMap.exists_mem_orthogonal_ker_apply_eq`: for any
  linear map `X` from an inner product space, `X` is injective on `(ker X)ᗮ`, and when `ker X` has
  an orthogonal projection every value of `X` is attained on `(ker X)ᗮ`. These two statements
  need no inner product on the target.

* `LinearMap.IsLeastSquares.eq_of_mem_orthogonal_ker`: at most one least-squares solution lies
  in `(ker X)ᗮ`. This statement needs no orthogonal projection.
* `LinearMap.existsUnique_isLeastSquares_mem_orthogonal_ker`: when `range X` and `ker X` have
  orthogonal projections, exactly one least-squares solution lies in `(ker X)ᗮ`.
* `LinearMap.IsLeastSquares.norm_le_of_mem_orthogonal_ker`,
  `LinearMap.IsLeastSquares.eq_of_norm_le`: a least-squares solution in `(ker X)ᗮ` has the least
  norm, and every least-squares solution of at most its norm is equal to it. These two
  statements need no orthogonal projection.

The value of the least-squares objective itself is in
`TauCeti.Analysis.Optimization.LeastSquares`.

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer (2003), Chapter 3.
-/

public section

open Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]

section Def

variable {R : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [SeminormedAddCommGroup F]
  [Module R F]

/-- `b` is a *least-squares solution* for the linear map `X` and the vector `y`: it minimizes
the residual norm `‖y - X b‖` over the source space. -/
def IsLeastSquares (X : E →ₗ[R] F) (y : F) (b : E) : Prop :=
  ∀ b' : E, ‖y - X b‖ ≤ ‖y - X b'‖

/-- Unfolding lemma for `LinearMap.IsLeastSquares`. -/
theorem isLeastSquares_def {X : E →ₗ[R] F} {y : F} {b : E} :
    X.IsLeastSquares y b ↔ ∀ b' : E, ‖y - X b‖ ≤ ‖y - X b'‖ :=
  Iff.rfl

end Def

section General

variable [AddCommMonoid E] [Module 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {X : E →ₗ[𝕜] F} {y : F} {b b' : E}

/-- `b` is a least-squares solution if and only if the residual `y - X b` is orthogonal to the
range of `X`. -/
theorem isLeastSquares_iff_sub_mem_orthogonal_range :
    X.IsLeastSquares y b ↔ y - X b ∈ (range X)ᗮ := by
  -- The proof follows `ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero`,
  -- which needs a continuous map and complete spaces.
  have hb : BddBelow (Set.range fun w : range X ↦ ‖y - w‖) :=
    ⟨0, by rintro - ⟨_, rfl⟩; positivity⟩
  rw [mem_orthogonal', ← (range X).norm_eq_iInf_iff_inner_eq_zero (mem_range_self X b),
    le_antisymm_iff, and_iff_left (ciInf_le hb ⟨X b, b, rfl⟩), le_ciInf_iff hb]
  simp [isLeastSquares_def]

/-- A value of `X` that is orthogonal to the range of `X` is zero. -/
theorem apply_eq_zero_of_apply_mem_orthogonal_range (h : X b ∈ (range X)ᗮ) : X b = 0 :=
  disjoint_def.mp (range X).orthogonal_disjoint _ (mem_range_self X b) h

/-- All least-squares solutions have the same fitted value. -/
theorem IsLeastSquares.apply_eq (hb : X.IsLeastSquares y b) (hb' : X.IsLeastSquares y b') :
    X b = X b' := by
  have h := sub_mem (isLeastSquares_iff_sub_mem_orthogonal_range.mp hb')
    (isLeastSquares_iff_sub_mem_orthogonal_range.mp hb)
  rw [sub_sub_sub_cancel_left] at h
  exact sub_eq_zero.mp <| disjoint_def.mp (range X).orthogonal_disjoint _
    (sub_mem (mem_range_self X b) (mem_range_self X b')) h

/-- When the range of `X` has an orthogonal projection, `b` is a least-squares solution if and
only if the fitted value `X b` is the orthogonal projection of `y` onto the range of `X`. -/
theorem isLeastSquares_iff_apply_eq_starProjection [(range X).HasOrthogonalProjection] :
    X.IsLeastSquares y b ↔ X b = (range X).starProjection y := by
  rw [isLeastSquares_iff_sub_mem_orthogonal_range]
  refine ⟨fun h ↦ (eq_starProjection_of_mem_orthogonal (mem_range_self X b) h).symm,
    fun h ↦ ?_⟩
  rw [h]
  exact sub_starProjection_mem_orthogonal y

variable (X y) in
/-- A least-squares solution exists when the range has an orthogonal projection, for instance
when the target space is finite-dimensional. -/
theorem exists_isLeastSquares [(range X).HasOrthogonalProjection] :
    ∃ b, X.IsLeastSquares y b := by
  obtain ⟨b, hb⟩ := (range X).starProjection_apply_mem y
  exact ⟨b, isLeastSquares_iff_apply_eq_starProjection.mpr hb⟩

/-- A linear reconstruction from the fitted value suffices to recover a least-squares
solution. This formulation also allows a left inverse other than the usual pseudoinverse. -/
theorem IsLeastSquares.eq_apply_starProjection [(range X).HasOrthogonalProjection]
    (hb : X.IsLeastSquares y b)
    {A : F →ₗ[𝕜] E} (hA : A ∘ₗ X = LinearMap.id) :
    b = A (X.range.starProjection y) := by
  rw [← isLeastSquares_iff_apply_eq_starProjection.mp hb]
  exact (LinearMap.congr_fun hA b).symm

end General

section Kernel

variable [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {X : E →ₗ[𝕜] F} {y : F} {b b' : E}

/-- Given one least-squares solution `b`, the least-squares solutions are exactly the vectors
of the coset `b + ker X`. -/
theorem IsLeastSquares.isLeastSquares_iff_sub_mem_ker (hb : X.IsLeastSquares y b) :
    X.IsLeastSquares y b' ↔ b' - b ∈ ker X := by
  refine ⟨fun hb' ↦ by rw [mem_ker, map_sub, hb'.apply_eq hb, sub_self], fun h ↦ ?_⟩
  rw [mem_ker, map_sub, sub_eq_zero] at h
  rw [isLeastSquares_iff_sub_mem_orthogonal_range, h]
  exact isLeastSquares_iff_sub_mem_orthogonal_range.mp hb

variable (X y) in
/-- When the range of `X` has an orthogonal projection, the least-squares solution is unique if
and only if `X` is injective. -/
theorem existsUnique_isLeastSquares_iff_injective [(range X).HasOrthogonalProjection] :
    (∃! b, X.IsLeastSquares y b) ↔ Function.Injective X := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun ⟨c, hc, huniq⟩ k hk ↦ ?_, fun h ↦ ?_⟩
  · have hkc := huniq (k + c) (hc.isLeastSquares_iff_sub_mem_ker.mpr (by simpa using hk))
    simpa using hkc
  · obtain ⟨b, hb⟩ := X.exists_isLeastSquares y
    exact ⟨b, hb, fun b' hb' ↦ sub_eq_zero.mp (h _ (hb.isLeastSquares_iff_sub_mem_ker.mp hb'))⟩

end Kernel

section Preimage

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {X : E →ₗ[𝕜] F} {u v : E}

/-- A linear map is injective on the orthogonal complement of its kernel: two vectors of
`(ker X)ᗮ` with the same image under `X` are equal. -/
theorem eq_of_mem_orthogonal_ker (hu : u ∈ (ker X)ᗮ) (hv : v ∈ (ker X)ᗮ) (h : X u = X v) :
    u = v :=
  sub_eq_zero.mp <| disjoint_def.mp (ker X).orthogonal_disjoint _
    (by rw [mem_ker, map_sub, h, sub_self]) (sub_mem hu hv)

variable (X) in
/-- When the kernel of `X` has an orthogonal projection, every value `X v` of `X` is also attained
in the orthogonal complement of the kernel, by the component of `v` orthogonal to the kernel. -/
theorem exists_mem_orthogonal_ker_apply_eq [(ker X).HasOrthogonalProjection] (v : E) :
    ∃ u ∈ (ker X)ᗮ, X u = X v := by
  obtain ⟨k, hk, u, hu, rfl⟩ := (ker X).exists_add_mem_mem_orthogonal v
  exact ⟨u, hu, by rw [map_add, mem_ker.1 hk, zero_add]⟩

end Preimage

section MinimalNorm

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] {X : E →ₗ[𝕜] F} {y : F} {b b' : E}

/-- At most one least-squares solution lies in the orthogonal complement of the kernel. -/
theorem IsLeastSquares.eq_of_mem_orthogonal_ker (hb : X.IsLeastSquares y b)
    (hbk : b ∈ (ker X)ᗮ) (hb' : X.IsLeastSquares y b') (hb'k : b' ∈ (ker X)ᗮ) : b = b' :=
  LinearMap.eq_of_mem_orthogonal_ker hbk hb'k (hb.apply_eq hb')

/-- A least-squares solution in the orthogonal complement of the kernel has the least norm
among all least-squares solutions. -/
theorem IsLeastSquares.norm_le_of_mem_orthogonal_ker (hb : X.IsLeastSquares y b)
    (hbk : b ∈ (ker X)ᗮ) (hb' : X.IsLeastSquares y b') : ‖b‖ ≤ ‖b'‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero b (b' - b)
    (inner_left_of_mem_orthogonal (hb.isLeastSquares_iff_sub_mem_ker.mp hb') hbk)
  rw [add_sub_cancel] at h
  rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- A least-squares solution in the orthogonal complement of the kernel is the only
least-squares solution of least norm: every least-squares solution `b'` with `‖b'‖ ≤ ‖b‖` is
equal to `b`. -/
theorem IsLeastSquares.eq_of_norm_le (hb : X.IsLeastSquares y b) (hbk : b ∈ (ker X)ᗮ)
    (hb' : X.IsLeastSquares y b') (hle : ‖b'‖ ≤ ‖b‖) : b' = b := by
  refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) hle ?_
  rw [← sub_add_cancel b' b, inner_add_left,
    inner_right_of_mem_orthogonal (hb.isLeastSquares_iff_sub_mem_ker.mp hb') hbk, zero_add,
    inner_self_eq_norm_sq]

variable (X y) in
/-- When the range and the kernel of `X` have orthogonal projections, exactly one least-squares
solution lies in the orthogonal complement of the kernel. By
`LinearMap.IsLeastSquares.norm_le_of_mem_orthogonal_ker` and
`LinearMap.IsLeastSquares.eq_of_norm_le` it is the unique least-squares solution of least norm. -/
theorem existsUnique_isLeastSquares_mem_orthogonal_ker [(range X).HasOrthogonalProjection]
    [(ker X).HasOrthogonalProjection] :
    ∃! b, X.IsLeastSquares y b ∧ b ∈ (ker X)ᗮ := by
  obtain ⟨b, hb⟩ := X.exists_isLeastSquares y
  have hb₀ : X.IsLeastSquares y (b - (ker X).starProjection b) :=
    hb.isLeastSquares_iff_sub_mem_ker.mpr (by simp)
  exact ⟨_, ⟨hb₀, sub_starProjection_mem_orthogonal b⟩,
    fun c hc ↦ hc.1.eq_of_mem_orthogonal_ker hc.2 hb₀ (sub_starProjection_mem_orthogonal b)⟩

end MinimalNorm

section FiniteDimensional

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {X : E →ₗ[𝕜] F} {y : F} {b : E}

/-- **Normal equations.** For a linear map `X` of any rank between finite-dimensional inner
product spaces, `b` is a least-squares solution if and only if `X† (X b) = X† y`. -/
theorem isLeastSquares_iff_adjoint_apply :
    X.IsLeastSquares y b ↔ X.adjoint (X b) = X.adjoint y := by
  rw [isLeastSquares_iff_sub_mem_orthogonal_range, orthogonal_range, mem_ker, map_sub,
    sub_eq_zero, eq_comm]

/-- For an injective design the inverse of the Gram operator is a left inverse. -/
theorem ringInverse_adjoint_comp_self_comp (hX : Function.Injective X) :
    Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ X.adjoint ∘ₗ X = LinearMap.id := by
  have hu : IsUnit (X.adjoint ∘ₗ X) := by
    rwa [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_adjoint_comp_self, LinearMap.ker_eq_bot]
  exact Ring.inverse_mul_cancel _ hu

/-- The inverse Gram formula gives a least-squares solution for an injective design. -/
theorem isLeastSquares_ringInverse_adjoint (hX : Function.Injective X) (y : F) :
    X.IsLeastSquares y (Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint y)) := by
  rw [isLeastSquares_iff_adjoint_apply]
  have hmul : (X.adjoint ∘ₗ X) * Ring.inverse (X.adjoint ∘ₗ X) = 1 :=
    mul_eq_one_comm.mp (ringInverse_adjoint_comp_self_comp hX)
  exact LinearMap.congr_fun hmul (X.adjoint y)

end FiniteDimensional

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {X : E →L[𝕜] F} {y : F} {b : E}

/-- **Normal equations for a bounded operator.** For a bounded linear map `X` of any rank between
Hilbert spaces, `b` is a least-squares solution if and only if `X† (X b) = X† y`. -/
theorem isLeastSquares_iff_adjoint_apply :
    (X : E →ₗ[𝕜] F).IsLeastSquares y b ↔ adjoint X (X b) = adjoint X y := by
  have h : (LinearMap.range (X : E →ₗ[𝕜] F))ᗮ = LinearMap.ker (adjoint X : F →ₗ[𝕜] E) :=
    X.orthogonal_range
  rw [LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range, h, LinearMap.mem_ker]
  simp only [ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
  exact eq_comm

end ContinuousLinearMap
