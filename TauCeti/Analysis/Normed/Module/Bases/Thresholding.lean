/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Thresholding in an unconditional basis

Let `b` be a basis whose finite coordinate projections have norm at most `K`. Thresholding a vector
`f` keeps the terms of its expansion on a finite set `Λ` of largest coefficients, which gives
`b.proj Λ f`. This file compares the error of thresholding with the error `‖f - g‖` of an arbitrary
linear combination `g` of at most `#Λ` basis vectors, and bounds `‖f - g‖` from below by the
coefficients of `f`.

## Main results

* `GeneralSchauderBasis.norm_sub_proj_le_mul_norm_sub`: thresholding is near-best, with constant
  `1 + K + D * K`, if `‖∑ i ∈ A, a i • b i‖ ≤ D * ‖∑ i ∈ B, a i • b i‖` for all disjoint `A`, `B`
  of the same cardinality such that `‖a i‖ ≤ ‖a j‖` for `i ∈ A` and `j ∈ B`.
* `UnconditionalSchauderBasis.exists_norm_sub_proj_le_iff`: in a Banach space this comparison, for
  some `D`, is also necessary for thresholding to be near-best.
* `GeneralSchauderBasis.mul_le_mul_norm_sub_of_card_add_le`: if `N + n` coefficients of `f` have
  norm at least `M`, then `M * φ N ≤ K * ‖f - g‖` for every linear combination `g` of at most `n`
  basis vectors. Here `φ` is a lower bound for the norms of linear combinations: a sum over `S` with
  coefficients of norm at least `M` has norm at least `M * φ #S`.
* `UnconditionalSchauderBasis.exists_norm_sub_proj_le`: in a Banach space thresholding is near-best
  if, conversely, sums with coefficients of norm at most `M` have norm at most `C * M * φ #S`.

With `φ n = c * n ^ (1 / p)`, `0 < c`, the two bounds on linear combinations are Temlyakov's
`p`-property. The unit vectors of `ℓᵖ` have it, and so do suitable wavelet bases of `Lᵖ(ℝ)`,
`1 < p < ∞`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications 32,
  North-Holland, 2003, Theorem 4.3.1.
* V. N. Temlyakov, *The best m-term approximation and greedy algorithms*, Adv. Comput. Math. 8
  (1998), 249–265.
* S. V. Konyagin and V. N. Temlyakov, *A remark on greedy approximation in Banach spaces*,
  East J. Approx. 5 (1999), 365–379.
-/

public section

open Finset

namespace GeneralSchauderBasis

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {L : SummationFilter β} (b : GeneralSchauderBasis β 𝕜 X L)

/-- The projection of `f` onto a finite set of coordinates is controlled by the distance of `f` from
any linear combination of the other basis vectors. -/
theorem norm_proj_le_mul_norm_sub_of_disjoint {K : ℝ} {S Λ : Finset β} (hK : ‖b.proj S‖ ≤ K)
    (hS : Disjoint S Λ) (a : β → 𝕜) (f : X) :
    ‖b.proj S f‖ ≤ K * ‖f - ∑ i ∈ Λ, a i • b i‖ := by
  simpa only [map_sub, b.proj_sum_of_disjoint a hS, sub_zero] using
    (b.proj S).le_of_opNorm_le hK (f - ∑ i ∈ Λ, a i • b i)

/-- **Thresholding is near-best.** Let the finite coordinate projections of `b` have norm at most
`K`, and let `‖∑ i ∈ A, a i • b i‖ ≤ D * ‖∑ i ∈ B, a i • b i‖` whenever `A` and `B` are disjoint,
have the same cardinality, and satisfy `‖a i‖ ≤ ‖a j‖` for `i ∈ A` and `j ∈ B`. If `Λ` holds `#Λ`
largest coefficients of `f`, then the error of keeping the terms in `Λ` is at most `1 + K + D * K`
times the error of any linear combination of at most `#Λ` basis vectors. -/
theorem norm_sub_proj_le_mul_norm_sub {K D : ℝ}
    (hK : ∀ A : Finset β, ‖b.proj A‖ ≤ K) (hD₀ : 0 ≤ D)
    (hD : ∀ (a : β → 𝕜) (A B : Finset β), Disjoint A B → #A = #B →
      (∀ i ∈ A, ∀ j ∈ B, ‖a i‖ ≤ ‖a j‖) → ‖∑ i ∈ A, a i • b i‖ ≤ D * ‖∑ i ∈ B, a i • b i‖)
    {f : X} {Λ : Finset β} (hΛ : ∀ i ∈ Λ, ∀ j ∉ Λ, ‖b.coord j f‖ ≤ ‖b.coord i f‖)
    {Λ' : Finset β} (hcard : #Λ' ≤ #Λ) (a : β → 𝕜) :
    ‖f - b.proj Λ f‖ ≤ (1 + K + D * K) * ‖f - ∑ i ∈ Λ', a i • b i‖ := by
  classical
  set g := ∑ i ∈ Λ', a i • b i with hg
  -- The coefficients missed by `Λ` are exchanged for as many coefficients missed by `Λ'`.
  obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq (card_sdiff_le_card_sdiff_iff.2 hcard)
  have hBΛ' : Disjoint B Λ' := disjoint_of_subset_left hB sdiff_disjoint
  have hexchange : ‖b.proj (Λ' \ Λ) f‖ ≤ D * (K * ‖f - g‖) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (b.norm_proj_le_mul_norm_sub_of_disjoint (hK B) hBΛ' a f) hD₀)
    simp only [proj_apply]
    exact hD (fun i ↦ b.coord i f) _ _ (hBΛ'.symm.mono_left sdiff_subset) hBcard.symm
      fun i hi j hj ↦ hΛ j (mem_sdiff.1 (hB hj)).1 i (mem_sdiff.1 hi).2
  have hunion : b.proj (Λ ∪ Λ') f = b.proj Λ f + b.proj (Λ' \ Λ) f := by
    simp only [proj_apply]
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  have hsplit : f - b.proj Λ f = (f - g) - b.proj (Λ ∪ Λ') (f - g) + b.proj (Λ' \ Λ) f := by
    rw [map_sub, hg, b.proj_sum_of_subset a subset_union_right, hunion]
    abel
  calc ‖f - b.proj Λ f‖
      ≤ ‖f - g‖ + ‖b.proj (Λ ∪ Λ') (f - g)‖ + ‖b.proj (Λ' \ Λ) f‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ‖f - g‖ + K * ‖f - g‖ + D * (K * ‖f - g‖) := by
        gcongr
        exact (b.proj _).le_of_opNorm_le (hK _) _
    _ = (1 + K + D * K) * ‖f - g‖ := by ring

/-- If thresholding is near-best with constant `C`, then
`‖∑ i ∈ A, a i • b i‖ ≤ C * ‖∑ i ∈ B, a i • b i‖` whenever `#A ≤ #B` and `‖a i‖ ≤ ‖a j‖` for `i ∈ A`
and `j ∈ B`. -/
theorem norm_sum_le_mul_norm_sum_of_norm_sub_proj_le {C : ℝ}
    (hC : ∀ (f : X) (Λ : Finset β), (∀ i ∈ Λ, ∀ j ∉ Λ, ‖b.coord j f‖ ≤ ‖b.coord i f‖) →
      ∀ (Λ' : Finset β) (a : β → 𝕜), #Λ' ≤ #Λ →
        ‖f - b.proj Λ f‖ ≤ C * ‖f - ∑ i ∈ Λ', a i • b i‖)
    {a : β → 𝕜} {A B : Finset β} (hcard : #A ≤ #B) (ha : ∀ i ∈ A, ∀ j ∈ B, ‖a i‖ ≤ ‖a j‖) :
    ‖∑ i ∈ A, a i • b i‖ ≤ C * ‖∑ i ∈ B, a i • b i‖ := by
  classical
  -- Threshold the sum over `A ∪ B` to `B \ A`, and compare with its part on `A \ B`.
  have hA : ∑ i ∈ A ∪ B, a i • b i = ∑ i ∈ A, a i • b i + ∑ i ∈ B \ A, a i • b i := by
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  have hB : ∑ i ∈ A ∪ B, a i • b i = ∑ i ∈ B, a i • b i + ∑ i ∈ A \ B, a i • b i := by
    rw [union_comm, ← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  have h := hC (∑ i ∈ A ∪ B, a i • b i) (B \ A) (fun i hi j hj ↦ ?_) (A \ B) a
    (card_sdiff_le_card_sdiff_iff.2 hcard)
  · rwa [hA, map_add, b.proj_sum_of_disjoint a sdiff_disjoint, b.proj_sum_of_subset a subset_rfl,
      zero_add, add_sub_cancel_right, ← hA, hB, add_sub_cancel_right] at h
  · by_cases hjA : j ∈ A
    · rw [b.coord_sum a (mem_union_left _ hjA),
        b.coord_sum a (mem_union_right _ (mem_sdiff.1 hi).1)]
      exact ha j hjA i (mem_sdiff.1 hi).1
    · have hj' : j ∉ A ∪ B := by grind
      have hzero : b.coord j (∑ i ∈ A ∪ B, a i • b i) = 0 := by
        rw [map_sum]
        exact sum_eq_zero fun i hi ↦ by simp [b.ortho, ne_of_mem_of_not_mem hi hj']
      rw [hzero, norm_zero]
      exact norm_nonneg _

/-- **Lower estimate for the error of `n`-term approximation.** Let the finite coordinate
projections of `b` have norm at most `K`, and let every linear combination over a finite set `S`
with coefficients of norm at least `M` have norm at least `M * φ #S`. If the coefficients of `f` on
`Λ` have norm at least `M`, then `M * φ N ≤ K * ‖f - g‖` for every linear combination `g` over a
set `Λ'` with `#Λ' + N ≤ #Λ`. -/
theorem mul_le_mul_norm_sub_of_card_add_le {K M : ℝ} {φ : ℕ → ℝ}
    (hK : ∀ A : Finset β, ‖b.proj A‖ ≤ K)
    (hφ : ∀ (S : Finset β) (a : β → 𝕜), (∀ i ∈ S, M ≤ ‖a i‖) → M * φ #S ≤ ‖∑ i ∈ S, a i • b i‖)
    {f : X} {Λ Λ' : Finset β} {N : ℕ} (hcard : #Λ' + N ≤ #Λ) (hM : ∀ i ∈ Λ, M ≤ ‖b.coord i f‖)
    (a : β → 𝕜) :
    M * φ N ≤ K * ‖f - ∑ i ∈ Λ', a i • b i‖ := by
  classical
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq (s := Λ \ Λ') (n := N)
    (by have := le_card_sdiff Λ' Λ; lia)
  refine (hφ S (fun i ↦ b.coord i f) fun i hi ↦ hM i (mem_sdiff.1 (hS hi)).1).trans ?_
  rw [← proj_apply]
  exact b.norm_proj_le_mul_norm_sub_of_disjoint (hK S) (disjoint_of_subset_left hS sdiff_disjoint)
    a f

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (b : UnconditionalSchauderBasis β 𝕜 X)

/-- In a Banach space, thresholding in an unconditional basis is near-best if and only if, for some
constant `D`, `‖∑ i ∈ A, a i • b i‖ ≤ D * ‖∑ i ∈ B, a i • b i‖` whenever `A` and `B` are disjoint,
have the same cardinality, and satisfy `‖a i‖ ≤ ‖a j‖` for `i ∈ A` and `j ∈ B`. -/
theorem exists_norm_sub_proj_le_iff :
    (∃ C : ℝ, ∀ (f : X) (Λ : Finset β), (∀ i ∈ Λ, ∀ j ∉ Λ, ‖b.coord j f‖ ≤ ‖b.coord i f‖) →
      ∀ (Λ' : Finset β) (a : β → 𝕜), #Λ' ≤ #Λ →
        ‖f - b.proj Λ f‖ ≤ C * ‖f - ∑ i ∈ Λ', a i • b i‖) ↔
    ∃ D : ℝ, ∀ (a : β → 𝕜) (A B : Finset β), Disjoint A B → #A = #B →
      (∀ i ∈ A, ∀ j ∈ B, ‖a i‖ ≤ ‖a j‖) →
        ‖∑ i ∈ A, a i • b i‖ ≤ D * ‖∑ i ∈ B, a i • b i‖ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun a A B _ hcard ha ↦
      b.norm_sum_le_mul_norm_sum_of_norm_sub_proj_le hC hcard.le ha⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, fun f Λ hΛ Λ' a hcard ↦ b.norm_sub_proj_le_mul_norm_sub b.norm_proj_le_nnNormProjBound
      (le_max_right D 0) (fun a A B hAB hAB' ha ↦ (hD a A B hAB hAB' ha).trans
        (by gcongr; exact le_max_left D 0)) hΛ hcard a⟩

/-- In a Banach space, let `b` be an unconditional basis such that the norm of a linear combination
over `S` is at least `M * φ #S` if its coefficients have norm at least `M`, and at most
`C * M * φ #S` if they have norm at most `M`. Then thresholding is near-best. -/
theorem exists_norm_sub_proj_le {φ : ℕ → ℝ} {C : ℝ}
    (hlow : ∀ (S : Finset β) (a : β → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      M * φ #S ≤ ‖∑ i ∈ S, a i • b i‖)
    (hup : ∀ (S : Finset β) (a : β → 𝕜) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
      ‖∑ i ∈ S, a i • b i‖ ≤ C * M * φ #S) :
    ∃ C' : ℝ, ∀ (f : X) (Λ : Finset β), (∀ i ∈ Λ, ∀ j ∉ Λ, ‖b.coord j f‖ ≤ ‖b.coord i f‖) →
      ∀ (Λ' : Finset β) (a : β → 𝕜), #Λ' ≤ #Λ →
        ‖f - b.proj Λ f‖ ≤ C' * ‖f - ∑ i ∈ Λ', a i • b i‖ := by
  refine b.exists_norm_sub_proj_le_iff.2 ⟨C, fun a A B _ hcard ha ↦ ?_⟩
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp [card_eq_zero.1 hcard]
  -- The smallest norm of a coefficient on `B` separates the coefficients on `A` from those on `B`.
  obtain ⟨j, hj, hmin⟩ := B.exists_min_image (fun i ↦ ‖a i‖) hB
  have hC : 0 ≤ C := by
    by_contra! hneg
    have h := hup {j} 1 1 (by simp)
    have hφ₁ : 0 ≤ φ 1 := by simpa using hlow {j} 0 (-1) (by simp)
    have hpos : 0 < ‖b j‖ := norm_pos_iff.2 (b.linearIndependent.ne_zero j)
    simp only [sum_singleton, Pi.one_apply, one_smul, card_singleton, mul_one] at h
    nlinarith
  calc ‖∑ i ∈ A, a i • b i‖ ≤ C * ‖a j‖ * φ #A := hup A a _ fun i hi ↦ ha i hi j hj
    _ = C * (‖a j‖ * φ #B) := by rw [hcard, mul_assoc]
    _ ≤ C * ‖∑ i ∈ B, a i • b i‖ := by gcongr; exact hlow B a _ hmin

end UnconditionalSchauderBasis
