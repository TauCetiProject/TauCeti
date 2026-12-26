/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Positivity relative to a vector or a bijection

A vector `b` closer to `a` than `a` is to the origin makes an acute angle with `a`:
`0 < re ⟪a, b⟫` when `‖b - a‖ < ‖a‖` (`TauCeti.re_inner_pos_of_norm_sub_lt`). Correspondingly, a
linear map `L : X → Y` with `0 < re ⟪A v, L v⟫` for every `v ≠ 0`, relative to a linear bijection
`A` onto a finite-dimensional inner product space, is a bijection as well
(`TauCeti.bijective_of_re_inner_pos`). The condition is convex in `L` and is preserved by unitary
changes of the target and by averaging, which is how it is used to show that averages of maps
close to an invariant bijection are bijections.

Relative to the identity, a symmetric endomorphism `T` with `0 < re ⟪T v, v⟫` for every `v ≠ 0` is
positive (`LinearMap.IsSymmetric.isPositive_of_re_inner_pos`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **A vector closer to `a` than the origin makes an acute angle with `a`.** If
`‖b - a‖ < ‖a‖`, then `0 < re ⟪a, b⟫`. -/
theorem re_inner_pos_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {a b : E} (h : ‖b - a‖ < ‖a‖) : 0 < RCLike.re ⟪a, b⟫_𝕜 := by
  have hre : RCLike.re ⟪a, b⟫_𝕜 = ‖a‖ ^ 2 + RCLike.re ⟪a, b - a⟫_𝕜 := by
    rw [inner_sub_right, map_sub, inner_self_eq_norm_sq]
    ring
  have hle : -(‖a‖ * ‖b - a‖) ≤ RCLike.re ⟪a, b - a⟫_𝕜 :=
    (neg_le_neg ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm a (b - a)))).trans
      (neg_abs_le _)
  rw [hre]
  nlinarith [norm_nonneg (b - a), mul_lt_mul_of_pos_left h ((norm_nonneg (b - a)).trans_lt h)]

/-- **Maps positive relative to a bijection are bijective.** Let `A : X → Y` be a linear bijection
onto a finite-dimensional inner product space. A linear map `L : X → Y` with
`0 < re ⟪A v, L v⟫` for every `v ≠ 0` is a bijection. -/
theorem bijective_of_re_inner_pos {X Y : Type*} [AddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] {A L : X →ₗ[𝕜] Y}
    (hA : Function.Bijective A) (hL : ∀ v, v ≠ 0 → 0 < RCLike.re ⟪A v, L v⟫_𝕜) :
    Function.Bijective L := by
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦
    by_contra fun hv0 ↦ by simpa [hv] using hL v hv0
  -- `L ∘ A⁻¹` is an injective endomorphism of a finite-dimensional space, hence onto.
  set e := LinearEquiv.ofBijective A hA
  have hsurj : Function.Surjective (L ∘ₗ e.symm.toLinearMap) :=
    LinearMap.injective_iff_surjective.1 (hinj.comp e.symm.injective)
  exact ⟨hinj, fun y ↦ by obtain ⟨z, hz⟩ := hsurj y; exact ⟨e.symm z, hz⟩⟩

end TauCeti

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **A positive definite symmetric endomorphism is positive.** A symmetric endomorphism `T` with
`0 < re ⟪T v, v⟫` for every `v ≠ 0` is positive. -/
theorem IsSymmetric.isPositive_of_re_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (h : ∀ v, v ≠ 0 → 0 < RCLike.re ⟪T v, v⟫_𝕜) : T.IsPositive :=
  ⟨hT, fun v ↦ (eq_or_ne v 0).elim (fun hv ↦ by simp [hv]) fun hv ↦ (h v hv).le⟩

end LinearMap
