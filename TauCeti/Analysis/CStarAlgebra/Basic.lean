/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Topology.Algebra.Module.Span

/-!
# Norms of units, unitary elements and orthogonal sums in C⋆-rings

In a C⋆-ring, left and right multiplication by a unitary element preserve the norm
(`CStarRing.norm_coe_unitary_mul`, `CStarRing.norm_mul_coe_unitary`), so unitary conjugation
`x ↦ u * x * star u` preserves norms and norms of differences (`CStarRing.norm_unitary_conj`,
`CStarRing.norm_unitary_conj_sub`).

That every unitary element has norm at most one, and that the unitary group of a proper C⋆-ring
is compact, are Mathlib's `CStarRing.norm_le_one_of_mem_unitary` and `isCompact_unitary`.

## Main results

* `IsStarProjection.norm_eq_one`: a nonzero star projection of a C⋆-ring has norm `1`.
* `CStarRing.norm_one_le`: `‖1‖ ≤ 1` in any unital C⋆-ring, including the trivial one, where
  Mathlib's `CStarRing.norm_one` (which needs `Nontrivial`) does not apply.
* `CStarRing.norm_star_mul_sub_one_of_mem_unitary`: for unitary `u`, the distance from
  `star u * x` to `1` equals the distance from `x` to `u`.
* `CStarRing.norm_unitary_conj`: unitary conjugation preserves the norm in a C⋆-ring.
* `CStarRing.norm_unitary_conj_sub`: unitary conjugation preserves the norm of a difference in a
  C⋆-ring.
* `CStarRing.norm_star_mul_mul_sub_star_mul_mul_le`: the conjugates `star u * x * u` and
  `star v * x * v` by unitary elements differ in norm by at most `2 * ‖x‖ * ‖u - v‖`.
* `CStarRing.norm_average_unitary_conj_le`: an average of unitary conjugates is a contraction.
* `CStarRing.norm_inv_norm_sq_smul_star_mul_self`: normalizing `x⋆ x` by `‖x‖ ^ 2` gives an
  element of norm `1`.
* `CStarRing.norm_self_mul_star_mul_self`: `‖a * star a * a‖ = ‖a‖ ^ 3` in a C⋆-ring.
* `CStarRing.norm_add_sq_le_of_star_mul_eq_zero`,
  `CStarRing.norm_sum_sq_le_of_pairwise_star_mul_eq_zero`: the Pythagorean inequality
  `‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2` for `star x * y = 0`, and its version for finite sums.
* `ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self`: the operator norm of
  `E ↦ a * E * a` is `‖a‖ ^ 2` in a C⋆-ring.
* `TauCeti.norm_star_mul_self_sub_one_le`: `‖star a * a - 1‖ ≤ ‖a - 1‖ * (2 + ‖a - 1‖)` in any
  seminormed ring with isometric star.
* `TauCeti.eq_zero_of_mul_eq_zero_of_dense_span`: in a C⋆-ring, an element which annihilates a set
  with dense span is zero.
-/

public section

/-- A nonzero star projection of a C⋆-ring has norm `1`: `‖e‖ = ‖e⋆ e‖ = ‖e‖ ^ 2`. -/
theorem IsStarProjection.norm_eq_one {E : Type*} [NonUnitalNormedRing E] [StarRing E]
    [CStarRing E] {e : E} (he : IsStarProjection e) (h : e ≠ 0) : ‖e‖ = 1 := by
  have h' : ‖e‖ * ‖e‖ = ‖e‖ := by
    rw [← CStarRing.norm_star_mul_self, he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]
  exact (mul_eq_right₀ (norm_ne_zero_iff.mpr h)).mp h'

/-- In a seminormed ring with isometric star, `star a * a` is near `1` when `a` is:
`‖star a * a - 1‖ ≤ ‖a - 1‖ * (2 + ‖a - 1‖)`. -/
theorem TauCeti.norm_star_mul_self_sub_one_le {A : Type*} [SeminormedRing A] [StarRing A]
    [NormedStarGroup A] (a : A) : ‖star a * a - 1‖ ≤ ‖a - 1‖ * (2 + ‖a - 1‖) := by
  have h : star a * a - 1 = star (a - 1) * (a - 1) + star (a - 1) + (a - 1) := by
    rw [star_sub, star_one]
    noncomm_ring
  rw [h]
  calc _ ≤ ‖star (a - 1)‖ * ‖a - 1‖ + ‖star (a - 1)‖ + ‖a - 1‖ :=
        (norm_add₃_le).trans (by gcongr; exact norm_mul_le _ _)
    _ = ‖a - 1‖ * (2 + ‖a - 1‖) := by rw [norm_star]; ring

/-- In a C⋆-ring, an element `a` with `a * s = 0` for all `s` in a set with dense span is zero. -/
theorem TauCeti.eq_zero_of_mul_eq_zero_of_dense_span {R A : Type*} [Semiring R]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [Module R A] [SMulCommClass R A A]
    {S : Set A} (hS : Dense (Submodule.span R S : Set A)) {a : A} (h : ∀ s ∈ S, a * s = 0) :
    a = 0 := by
  have hc : Continuous (LinearMap.mulLeft R a) :=
    (continuous_const_mul a).congr fun x ↦ (LinearMap.mulLeft_apply R a x).symm
  have := hc.apply_mem_of_dense_span hS (p := ⊥) isClosed_singleton
    (fun s hs ↦ by rw [LinearMap.mulLeft_apply, h s hs]; exact zero_mem _) (star a)
  rw [LinearMap.mulLeft_apply, Submodule.mem_bot] at this
  exact mul_star_self_eq_zero.1 this

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- The unit of a C⋆-ring has norm at most `1`; it is `0` in the trivial ring and `1` otherwise. -/
theorem norm_one_le : ‖(1 : E)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (1 : E) 0]
  · exact norm_one.le

/-- For unitary `u`, left multiplication by `star u` takes the distance from `x` to `u` to
the distance from `star u * x` to `1`. -/
theorem norm_star_mul_sub_one_of_mem_unitary {u : E} (hu : u ∈ unitary E) (x : E) :
    ‖star u * x - 1‖ = ‖x - u‖ := by
  rw [← Unitary.star_mul_self_of_mem hu, ← mul_sub]
  exact norm_mem_unitary_mul _ (Unitary.star_mem hu)

/-- Conjugation by a unitary element in a C⋆-ring preserves the norm. -/
@[simp]
theorem norm_unitary_conj (u : unitary E) (x : E) :
    ‖(u : E) * x * star (u : E)‖ = ‖x‖ := by
  rw [← Unitary.coe_star, norm_mul_coe_unitary, norm_coe_unitary_mul]

/-- Conjugation by a unitary element in a C⋆-ring preserves the norm of a difference. -/
@[simp]
theorem norm_unitary_conj_sub (u : unitary E) (x y : E) :
    ‖(u : E) * x * star (u : E) - (u : E) * y * star (u : E)‖ = ‖x - y‖ := by
  rw [← sub_mul, ← mul_sub, norm_unitary_conj]

/-- In a C⋆-ring, the conjugates of `x` by unitary elements `u` and `v` differ in norm by at most
`2 * ‖x‖ * ‖u - v‖`. -/
theorem norm_star_mul_mul_sub_star_mul_mul_le {u v : E} (hu : u ∈ unitary E)
    (hv : v ∈ unitary E) (x : E) :
    ‖star u * x * u - star v * x * v‖ ≤ 2 * ‖x‖ * ‖u - v‖ := by
  have h : star u * x * u - star v * x * v = star (u - v) * x * u + star v * (x * (u - v)) := by
    rw [star_sub]
    noncomm_ring
  rw [h]
  calc _ ≤ ‖star (u - v) * x‖ + ‖x * (u - v)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul_mem_unitary _ hu, norm_mem_unitary_mul _ (Unitary.star_mem hv)]
    _ ≤ ‖u - v‖ * ‖x‖ + ‖x‖ * ‖u - v‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
        · exact norm_mul_le _ _
    _ = 2 * ‖x‖ * ‖u - v‖ := by ring

/-- In a C⋆-ring, an average of unitary conjugates is a contraction: it has norm at most `‖x‖`. -/
theorem norm_average_unitary_conj_le {𝕜 ι : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 E] (x : E)
    (U : ι → unitary E) (s : Finset ι) :
    ‖(s.card : 𝕜)⁻¹ • ∑ i ∈ s, (U i : E) * x * star (U i : E)‖ ≤ ‖x‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hc]
  calc ‖∑ i ∈ s, (U i : E) * x * star (U i : E)‖
      ≤ ∑ i ∈ s, ‖(U i : E) * x * star (U i : E)‖ := norm_sum_le _ _
    _ = s.card * ‖x‖ := by simp only [norm_unitary_conj, Finset.sum_const, nsmul_eq_mul]

/-- Normalizing `x⋆ x` by `‖x‖ ^ 2` gives an element of norm `1`. -/
theorem norm_inv_norm_sq_smul_star_mul_self {R : Type*} [NonUnitalNormedRing R] [StarRing R]
    [CStarRing R] [NormedSpace ℝ R] {x : R} (hx : x ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • (star x * x)‖ = 1 := by
  simp [norm_smul, norm_star_mul_self, ← sq, hx]

/-- **Pythagorean inequality** in a C⋆-ring: if `star x * y = 0`, then
`‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_of_star_mul_eq_zero {R : Type*} [NonUnitalNormedRing R] [StarRing R]
    [CStarRing R] {x y : R} (h : star x * y = 0) : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h' : star y * x = 0 := by simpa using congrArg star h
  have hxy : star (x + y) * (x + y) = star x * x + star y * y := by
    simp [add_mul, mul_add, h, h']
  rw [norm_sq, norm_sq, norm_sq, hxy]
  exact norm_add_le _ _

/-- **Pythagorean inequality** for finite sums in a C⋆-ring: if `star (d i) * d j = 0` for distinct
`i, j ∈ s`, then `‖∑ i ∈ s, d i‖ ^ 2 ≤ ∑ i ∈ s, ‖d i‖ ^ 2`. -/
theorem norm_sum_sq_le_of_pairwise_star_mul_eq_zero {ι R : Type*} [NonUnitalNormedRing R]
    [StarRing R] [CStarRing R] {s : Finset ι} {d : ι → R}
    (hd : (s : Set ι).Pairwise fun i j ↦ star (d i) * d j = 0) :
    ‖∑ i ∈ s, d i‖ ^ 2 ≤ ∑ i ∈ s, ‖d i‖ ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine (norm_add_sq_le_of_star_mul_eq_zero ?_).trans
      (add_le_add_right (ih (hd.mono (by simp))) _)
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj ↦
      hd (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj ha).symm

/-- In a C⋆-ring, `‖a * star a * a‖ = ‖a‖ ^ 3`. -/
theorem norm_self_mul_star_mul_self {R : Type*} [NonUnitalNormedRing R] [StarRing R]
    [CStarRing R] (a : R) : ‖a * star a * a‖ = ‖a‖ ^ 3 := by
  refine le_antisymm ?_ ?_
  · calc ‖a * star a * a‖ ≤ ‖a * star a‖ * ‖a‖ := norm_mul_le _ _
      _ = ‖a‖ ^ 3 := by rw [CStarRing.norm_self_mul_star]; ring
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, zero_pow three_ne_zero]
    exact norm_nonneg _
  have hsa : star (a * star a) = a * star a := by rw [star_mul, star_star]
  refine le_of_mul_le_mul_right ?_ h
  calc ‖a‖ ^ 3 * ‖a‖ = ‖a * star a * star (a * star a)‖ := by
        rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star]; ring
    _ = ‖a * star a * a * star a‖ := by rw [hsa, ← mul_assoc]
    _ ≤ ‖a * star a * a‖ * ‖star a‖ := norm_mul_le _ _
    _ = ‖a * star a * a‖ * ‖a‖ := by rw [norm_star]

open ContinuousLinearMap in
/-- In a C⋆-ring, the operator norm of `E ↦ a * E * a` is `‖a‖ ^ 2`. -/
theorem _root_.ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self {R : Type*}
    [NonUnitalNormedRing R] [StarRing R] [CStarRing R] (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] (a : R) :
    ‖mulLeftRight 𝕜 R a a‖ = ‖a‖ ^ 2 := by
  refine le_antisymm ((opNorm_mulLeftRight_apply_apply_le 𝕜 R a a).trans_eq (sq _).symm) ?_
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, zero_pow two_ne_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h
  calc ‖a‖ ^ 2 * ‖a‖ = ‖mulLeftRight 𝕜 R a a (star a)‖ := by
        rw [mulLeftRight_apply, CStarRing.norm_self_mul_star_mul_self, ← pow_succ]
    _ ≤ ‖mulLeftRight 𝕜 R a a‖ * ‖star a‖ := le_opNorm _ _
    _ = ‖mulLeftRight 𝕜 R a a‖ * ‖a‖ := by rw [norm_star]

end CStarRing
