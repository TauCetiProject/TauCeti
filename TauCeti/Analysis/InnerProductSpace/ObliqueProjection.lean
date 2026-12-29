/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Norms of oblique projections

A bounded idempotent operator `P` on an inner product space is an oblique projection: it projects
onto its range along its kernel. If `P` is neither `0` nor `1`, the complementary projection
`1 - P` has the same operator norm, `‖1 - P‖ = ‖P‖` (Kato's identity). In a general normed space
this fails, and only `‖1 - P‖ ≤ 1 + ‖P‖` holds.

The identity is a statement about one pair of vectors at a time. For `a` and `b` nonzero, the
vector `(‖b‖ / ‖a‖) • a + (‖a‖ / ‖b‖) • b` has the norm of `a + b`, because the coefficients of
the cross term `re ⟪a, b⟫` agree. So for any two subspaces `M` and `N` with `M ≠ ⊥`, a bound
`‖m‖ ≤ c * ‖m + n‖` for all `m ∈ M` and `n ∈ N` implies the complementary bound
`‖n‖ ≤ c * ‖m + n‖`. This form needs neither that `M` and `N` span the space nor any completeness,
and it gives the quasi-optimality constant `‖A‖ / α` of Galerkin methods with inf-sup constant
`α` on an inner product space, where the projection onto the discrete space is only defined on a
subspace.

## Main results

* `TauCeti.norm_div_smul_add_div_smul`: for `a, b ≠ 0`,
  `‖(‖b‖ / ‖a‖) • a + (‖a‖ / ‖b‖) • b‖ = ‖a + b‖`.
* `TauCeti.norm_le_mul_norm_add_of_left`: for subspaces `M ≠ ⊥` and `N`, the bound
  `‖m‖ ≤ c * ‖m + n‖` on `M × N` implies `‖n‖ ≤ c * ‖m + n‖` on `M × N`.
* `IsIdempotentElem.norm_sub_apply_le`: for a nonzero idempotent `P`,
  `‖x - P x‖ ≤ ‖P‖ * ‖x‖`.
* `IsIdempotentElem.norm_one_sub`: for an idempotent `P ≠ 0, 1`, `‖1 - P‖ = ‖P‖`.

## References

* T. Kato, *Estimation of iterated matrices, with application to the von Neumann condition*,
  Numer. Math. 2 (1960), 22–29, Lemma 4.
* D. B. Szyld, *The many proofs of an identity on the norm of oblique projections*,
  Numer. Algorithms 42 (2006), 309–323.
* J. Xu and L. Zikatanov, *Some observations on Babuška and Brezzi theories*, Numer. Math. 94
  (2003), 195–202, Lemma 5.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Exchanging the lengths of two nonzero vectors preserves the norm of their sum:
`‖(‖b‖ / ‖a‖) • a + (‖a‖ / ‖b‖) • b‖ = ‖a + b‖`. -/
theorem norm_div_smul_add_div_smul {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖((‖b‖ / ‖a‖ : ℝ) : 𝕜) • a + ((‖a‖ / ‖b‖ : ℝ) : 𝕜) • b‖ = ‖a + b‖ := by
  have : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜), inner_smul_real_left, inner_smul_real_right,
    norm_smul, norm_smul, norm_ofReal, norm_ofReal, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  simp only [real_smul_eq_coe_mul, ← mul_assoc, ← ofReal_mul, re_ofReal_mul]
  field_simp
  ring

/-- **A residual bound using a single test vector.** If `‖z‖ ≤ ‖m‖`,
`β ‖m‖² ≤ Re ⟪m, z⟫` with `β ≤ 1` and `Re ⟪e, z⟫ ≤ δ ‖m‖` with `δ ≥ 0`, then
`β ‖e‖ ≤ ‖e - m‖ + δ`. This version of the length exchange in Kato's principle allows
a nonzero Galerkin residual. -/
theorem mul_norm_le_norm_sub_add_of_inner_le {e m z : E} {β δ : ℝ}
    (hβ : β ≤ 1) (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ ‖m‖)
    (hl : β * ‖m‖ ^ 2 ≤ re ⟪m, z⟫_𝕜) (hr : re ⟪e, z⟫_𝕜 ≤ δ * ‖m‖) :
    β * ‖e‖ ≤ ‖e - m‖ + δ := by
  by_cases hm0 : m = 0
  · rw [hm0, sub_zero]
    exact (mul_le_of_le_one_left (norm_nonneg _) hβ).trans (le_add_of_nonneg_right hδ)
  have hm' := norm_pos_iff.mpr hm0
  rcases le_total ‖e‖ ‖m‖ with hme | hm
  · rcases le_total β 0 with hβ₀ | hβ₀
    · exact (mul_nonpos_of_nonpos_of_nonneg hβ₀ (norm_nonneg _)).trans (by positivity)
    have h := (re_inner_le_norm (𝕜 := 𝕜) (m - e) z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    rw [inner_sub_left, map_sub, norm_sub_rev m e] at h
    apply le_of_mul_le_mul_right _ hm'
    rw [add_mul]
    calc
      β * ‖e‖ * ‖m‖ ≤ β * ‖m‖ ^ 2 := by rw [sq, ← mul_assoc]; gcongr
      _ ≤ re ⟪m, z⟫_𝕜 := hl
      _ ≤ ‖e - m‖ * ‖m‖ + δ * ‖m‖ :=
        (sub_le_iff_le_add.mp h).trans (add_le_add_right hr _)
  have he := hm'.trans_le hm
  let a := ‖e‖ / ‖m‖
  let b := ‖m‖ / ‖e‖
  have hswap : ‖(a : 𝕜) • m - (b : 𝕜) • e‖ = ‖e - m‖ := by
    simpa only [norm_neg, smul_neg, ← sub_eq_add_neg, norm_sub_rev m e, a, b] using
      norm_div_smul_add_div_smul (𝕜 := 𝕜) hm0 (neg_ne_zero.mpr (norm_ne_zero_iff.mp he.ne'))
  have h := (re_inner_le_norm (𝕜 := 𝕜) ((a : 𝕜) • m - (b : 𝕜) • e) z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  simp only [hswap, inner_sub_left, inner_smul_real_left, map_sub, real_smul_eq_coe_mul,
    re_ofReal_mul] at h
  apply le_of_mul_le_mul_right _ hm'
  calc
    β * ‖e‖ * ‖m‖ = a * (β * ‖m‖ ^ 2) := by unfold a; field_simp
    _ ≤ a * re ⟪m, z⟫_𝕜 := mul_le_mul_of_nonneg_left hl (div_nonneg he.le hm'.le)
    _ ≤ ‖e - m‖ * ‖m‖ + b * re ⟪e, z⟫_𝕜 := sub_le_iff_le_add.mp h
    _ ≤ ‖e - m‖ * ‖m‖ + δ * ‖m‖ := by
      gcongr _ + ?_
      exact (mul_le_mul_of_nonneg_left hr (div_nonneg hm'.le he.le)).trans
        (mul_le_of_le_one_left (by positivity) ((div_le_one he).mpr hm))
    _ = (‖e - m‖ + δ) * ‖m‖ := (add_mul _ _ _).symm

/-- **Kato's principle** for a pair of subspaces of an inner product space. If `M ≠ ⊥` and
`‖m‖ ≤ c * ‖m + n‖` for all `m ∈ M` and `n ∈ N`, then also `‖n‖ ≤ c * ‖m + n‖`: the projection
onto `N` along `M`, defined on `M ⊔ N`, has the same bound as the projection onto `M` along `N`. -/
theorem norm_le_mul_norm_add_of_left {M N : Submodule 𝕜 E} (hM : M ≠ ⊥) {c : ℝ}
    (h : ∀ m ∈ M, ∀ n ∈ N, ‖m‖ ≤ c * ‖m + n‖) {m n : E} (hm : m ∈ M) (hn : n ∈ N) :
    ‖n‖ ≤ c * ‖m + n‖ := by
  have hc : 1 ≤ c := by
    obtain ⟨m₀, hm₀, hm₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    have := h m₀ hm₀ 0 N.zero_mem
    rwa [add_zero, le_mul_iff_one_le_left (norm_pos_iff.mpr hm₀0)] at this
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [zero_add]
    exact le_mul_of_one_le_left (norm_nonneg n) hc
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [norm_zero]
    exact mul_nonneg (zero_le_one.trans hc) (norm_nonneg _)
  -- apply the hypothesis to the pair with exchanged lengths
  have := h _ (M.smul_mem ((‖n‖ / ‖m‖ : ℝ) : 𝕜) hm) _ (N.smul_mem ((‖m‖ / ‖n‖ : ℝ) : 𝕜) hn)
  rwa [norm_div_smul_add_div_smul hm0 hn0, norm_smul, norm_ofReal,
    abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hm0)] at this

end TauCeti

namespace IsIdempotentElem

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {P : E →L[𝕜] E}

/-- For a nonzero idempotent operator `P` on an inner product space, the complementary
projection satisfies `‖x - P x‖ ≤ ‖P‖ * ‖x‖`. -/
theorem norm_sub_apply_le (hP : IsIdempotentElem P) (h0 : P ≠ 0) (x : E) :
    ‖x - P x‖ ≤ ‖P‖ * ‖x‖ := by
  have hPP : ∀ y, P (P y) = P y := fun y ↦ congr($(hP.eq) y)
  have hM : LinearMap.range (P : E →ₗ[𝕜] E) ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot]
    exact fun h ↦ h0 (ContinuousLinearMap.coe_injective h)
  have hbound : ∀ m ∈ LinearMap.range (P : E →ₗ[𝕜] E), ∀ n ∈ LinearMap.ker (P : E →ₗ[𝕜] E),
      ‖m‖ ≤ ‖P‖ * ‖m + n‖ := by
    rintro _ ⟨y, rfl⟩ n hn
    have hPn : P n = 0 := LinearMap.mem_ker.mp hn
    calc ‖P y‖ = ‖P (P y + n)‖ := by simp [hPP, hPn]
      _ ≤ ‖P‖ * ‖P y + n‖ := P.le_opNorm _
  have hker : x - P x ∈ LinearMap.ker (P : E →ₗ[𝕜] E) := by simp [hPP]
  simpa using TauCeti.norm_le_mul_norm_add_of_left hM hbound (LinearMap.mem_range_self _ x) hker

/-- For a nonzero idempotent operator `P` on an inner product space, `‖1 - P‖ ≤ ‖P‖`. -/
theorem norm_one_sub_le (hP : IsIdempotentElem P) (h0 : P ≠ 0) : ‖1 - P‖ ≤ ‖P‖ :=
  (1 - P).opNorm_le_bound (norm_nonneg P) (hP.norm_sub_apply_le h0)

/-- **Kato's identity.** An idempotent operator `P ≠ 0, 1` on an inner product space and the
complementary projection `1 - P` have the same norm. -/
theorem norm_one_sub (hP : IsIdempotentElem P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ‖1 - P‖ = ‖P‖ := by
  refine le_antisymm (hP.norm_one_sub_le h0) ?_
  simpa using hP.one_sub.norm_one_sub_le (sub_ne_zero.mpr h1.symm)

end IsIdempotentElem
