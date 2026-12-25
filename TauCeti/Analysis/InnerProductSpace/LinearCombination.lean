/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Comparing linear combinations by their Gram kernels

`TauCeti.inner_sum_smul_sum_smul` and `TauCeti.inner_linearCombination_linearCombination`
expand inner products of linear combinations into double sums weighted by the pairwise inner
products. When the two combinations use the same family, these entries form its Gram kernel.
Thus families with the same Gram kernel give the same inner products of linear combinations
for the same finitely supported coefficients (`Finsupp.inner_linearCombination_eq_of_inner_eq`),
and hence the same norms. This comparison applies in seminormed inner product spaces and is
useful for comparing realizations of a positive-definite kernel before constructing an isometry
between their closed spans.

A weighted sum of values `⟪v, x i⟫ + c` of an affine function is `⟪v, ∑ aᵢ xᵢ⟫ + c ∑ aᵢ`
(`TauCeti.sum_mul_inner_add`). Likewise a weighted sum of the slacks `yᵢ (⟪v, xᵢ⟫ + c) - 1` of
labelled constraints is `⟪v, ∑ aᵢ yᵢ xᵢ⟫ + c ∑ aᵢ yᵢ - ∑ aᵢ`
(`TauCeti.sum_mul_mul_inner_add_sub_one`).

In a real inner product space, the squared norm of a linear combination `g = ∑ sᵢ aᵢ` is
`∑ sᵢ ⟪g, aᵢ⟫` (`Finset.norm_sum_smul_sq`). So for nonnegative coefficients, `g` vanishes as soon
as `∑ sᵢ ⟪g, aᵢ⟫² = 0` (`Finset.sum_smul_eq_zero_of_sum_mul_inner_sq_eq_zero`).

For real points `p_k` at a common distance `d` from each other, the Gram kernel acts on
sum-zero coefficient vectors as `d²/2` times the identity
(`TauCeti.inner_sum_smul_sum_smul_of_norm_sub_eq`).
-/

public section

open InnerProductSpace

namespace TauCeti

/-- The squared nonnegative norm is the real self-inner product viewed in `ℝ≥0`. -/
theorem nnNorm_sq_eq_toNNReal_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : ‖x‖₊ ^ 2 = (⟪x, x⟫_ℝ).toNNReal := by
  rw [real_inner_self_eq_norm_sq, Real.toNNReal_pow (norm_nonneg _), norm_toNNReal]

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The inner product of two finite linear combinations is a double sum of pairwise inner
products, with the left coefficients conjugated by `star`. -/
theorem inner_sum_smul_sum_smul (φ : ι → E) (ψ : κ → E) (s : Finset ι) (t : Finset κ)
    (a : ι → 𝕜) (b : κ → 𝕜) :
    ⟪∑ i ∈ s, a i • φ i, ∑ j ∈ t, b j • ψ j⟫_𝕜 =
      ∑ i ∈ s, ∑ j ∈ t, star (a i) * b j * ⟪φ i, ψ j⟫_𝕜 := by
  calc
    ⟪∑ i ∈ s, a i • φ i, ∑ j ∈ t, b j • ψ j⟫_𝕜 =
        ∑ i ∈ s, ∑ j ∈ t, ⟪a i • φ i, b j • ψ j⟫_𝕜 := by
      rw [sum_inner]
      simp only [inner_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_smul_right, inner_smul_left, starRingEnd_apply]
      ac_rfl

/-- A weighted sum of values of the affine function `z ↦ ⟪v, z⟫ + c`: it is the inner product of
`v` with the weighted sum of the points, plus `c` times the sum of the weights. -/
theorem sum_mul_inner_add (s : Finset ι) (a : ι → 𝕜) (x : ι → E) (v : E) (c : 𝕜) :
    ∑ i ∈ s, a i * (⟪v, x i⟫_𝕜 + c) = ⟪v, ∑ i ∈ s, a i • x i⟫_𝕜 + c * ∑ i ∈ s, a i := by
  simp only [mul_add, Finset.sum_add_distrib, inner_sum, inner_smul_right, ← Finset.sum_mul,
    mul_comm c]

/-- A weighted sum of the slacks `y i * (⟪v, x i⟫ + c) - 1` of the labelled affine constraints
`1 ≤ y i * (⟪v, x i⟫ + c)`: it is `⟪v, ∑ i, (a i * y i) • x i⟫ + c * ∑ i, a i * y i - ∑ i, a i`. -/
theorem sum_mul_mul_inner_add_sub_one (s : Finset ι) (a y : ι → 𝕜) (x : ι → E) (v : E) (c : 𝕜) :
    ∑ i ∈ s, a i * (y i * (⟪v, x i⟫_𝕜 + c) - 1) =
      ⟪v, ∑ i ∈ s, (a i * y i) • x i⟫_𝕜 + c * ∑ i ∈ s, a i * y i - ∑ i ∈ s, a i := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc, sum_mul_inner_add]

/-- The inner product of two `Finsupp.linearCombination`s is a double sum over the coefficient
supports, with the left coefficients conjugated by `star`. -/
theorem inner_linearCombination_linearCombination (φ : ι → E) (ψ : κ → E)
    (a : ι →₀ 𝕜) (b : κ →₀ 𝕜) :
    ⟪Finsupp.linearCombination 𝕜 φ a, Finsupp.linearCombination 𝕜 ψ b⟫_𝕜 =
      a.sum (fun i α ↦ b.sum fun j β ↦ star α * β * ⟪φ i, ψ j⟫_𝕜) := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
    inner_sum_smul_sum_smul φ ψ a.support b.support a b

/-- **Gram identity for equally spaced points.** If the points `p_k` are at common distance `d`
from each other, then for coefficient vectors `z`, `w` summing to zero,
`⟪Σ_k z_k p_k, Σ_l w_l p_l⟫ = (d² / 2) Σ_k z_k w_k`: on sum-zero vectors the Gram matrix
`⟪p_k, p_l⟫` acts as `d²/2` times the identity. This specialises Mathlib's
`inner_sum_smul_sum_smul_of_sum_eq_zero`. -/
theorem inner_sum_smul_sum_smul_of_norm_sub_eq {F ι : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] {p : ι → F} {d : ℝ}
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) {z w : ι → ℝ} (hz : ∑ k, z k = 0)
    (hw : ∑ k, w k = 0) :
    ⟪∑ k, z k • p k, ∑ l, w l • p l⟫_ℝ = d ^ 2 / 2 * ∑ k, z k * w k := by
  classical
  have hdist (k l : ι) : ‖p k - p l‖ * ‖p k - p l‖ = d ^ 2 - if k = l then d ^ 2 else 0 := by
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hp k l hkl, hkl, sq]
  rw [inner_sum_smul_sum_smul_of_sum_eq_zero p hz p hw]
  simp_rw [hdist, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp_rw [← Finset.sum_mul, ← Finset.sum_mul_sum, hz, zero_mul]
  ring

end TauCeti

namespace Finsupp

variable {𝕜 α E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Families with equal pairwise inner products give linear combinations with equal inner
products for the same finitely supported coefficients. -/
theorem inner_linearCombination_eq_of_inner_eq (f g : α →₀ 𝕜) {φ : α → E} {ψ : α → F}
    (h : ∀ a b, ⟪φ a, φ b⟫_𝕜 = ⟪ψ a, ψ b⟫_𝕜) :
    ⟪linearCombination 𝕜 φ f, linearCombination 𝕜 φ g⟫_𝕜 =
      ⟪linearCombination 𝕜 ψ f, linearCombination 𝕜 ψ g⟫_𝕜 := by
  simp only [TauCeti.inner_linearCombination_linearCombination, h]

/-- Families with equal pairwise inner products give linear combinations of equal norm
for the same finitely supported coefficients. -/
theorem norm_linearCombination_eq_of_inner_eq (f : α →₀ 𝕜) {φ : α → E} {ψ : α → F}
    (h : ∀ a b, ⟪φ a, φ b⟫_𝕜 = ⟪ψ a, ψ b⟫_𝕜) :
    ‖linearCombination 𝕜 φ f‖ = ‖linearCombination 𝕜 ψ f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    inner_linearCombination_eq_of_inner_eq f f h]

end Finsupp

namespace Finset

variable {ι E : Type*}

/-- The squared norm of a real linear combination `g = ∑ sᵢ aᵢ` is `∑ sᵢ ⟪g, aᵢ⟫`. -/
theorem norm_sum_smul_sq [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (T : Finset ι)
    (a : ι → E) (s : ι → ℝ) :
    ‖∑ i ∈ T, s i • a i‖ ^ 2 = ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  simp only [inner_smul_right]

/-- A real linear combination `g = ∑ sᵢ aᵢ` with nonnegative coefficients vanishes as soon as
`∑ sᵢ ⟪g, aᵢ⟫² = 0`. -/
theorem sum_smul_eq_zero_of_sum_mul_inner_sq_eq_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Finset ι} {a : ι → E} {s : ι → ℝ} (hs : ∀ i ∈ T, 0 ≤ s i)
    (h : ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫_ℝ ^ 2 = 0) : ∑ i ∈ T, s i • a i = 0 := by
  have : ‖∑ i ∈ T, s i • a i‖ ^ 2 = 0 := by
    rw [norm_sum_smul_sq]
    exact sum_eq_zero (mul_eq_zero_of_sum_mul_sq_eq_zero hs h)
  simpa using this

end Finset
