/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Muirhead
import TauCeti.Analysis.Convex.HardyLittlewoodPolya

/-!
# The equality case of Muirhead's inequality

Let `α ≺ β` be real exponent vectors on a finite index type and let `x` have positive coordinates,
so that `muirheadSum α x ≤ muirheadSum β x` (`TauCeti.Majorizes.muirheadSum_le`). Equality holds
exactly when `α` is a permutation of `β` or all coordinates of `x` are equal.

If all `x i` are equal to `t`, both sides are `(card ι)! t ^ ∑ α`. If `x` is not constant, then
`γ ↦ muirheadSum γ x` is strictly convex on every hyperplane `∑ γ = c`. Indeed, the sum is
`∑_σ exp (L_σ γ)` with the linear forms `L_σ γ = ∑ i, γ i log x (σ i)`, and a vector `v ≠ 0` with
`∑ v = 0` has coordinates `v i ≠ v j`. If `x p ≠ x q`, a permutation `σ` with `σ i = p` and
`σ j = q`, and its composition with the transposition of `i` and `j`, give two values `L_σ v` with
the nonzero difference `(v i - v j) (log x p - log x q)`. By Rado's theorem `α` is a convex
combination of permutations of `β`, all with the same Muirhead sum, and Jensen's inequality is
strict unless `α` is one of them.

## Main statements

* `TauCeti.strictConvexOn_muirheadSum`: for positive nonconstant `x`, the Muirhead sum is strictly
  convex in the exponent on the vectors with a given total.
* `TauCeti.Majorizes.muirheadSum_eq_iff`: the equality case of Muirhead's inequality.
* `TauCeti.Majorizes.muirheadSum_lt_iff`: the strict form of Muirhead's inequality.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Thm 45, p. 45.
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α β x : ι → ℝ}

/-- For positive `x`, the Muirhead sum is a sum of exponentials of linear forms in the exponent. -/
private theorem muirheadSum_eq_sum_exp (hx : ∀ i, 0 < x i) (α : ι → ℝ) :
    muirheadSum α x = ∑ σ : Equiv.Perm ι, exp (∑ i, α i * log (x (σ i))) := by
  simp only [muirheadSum_def, exp_sum, rpow_def_of_pos (hx _), mul_comm]

omit [DecidableEq ι] in
/-- If `x` is positive and not constant, two different exponent vectors with the same total are
separated by one of the linear forms `γ ↦ ∑ i, γ i log x (σ i)`. -/
private theorem exists_sum_mul_log_ne (hx : ∀ i, 0 < x i) (hx' : ∃ p q, x p ≠ x q)
    (hsum : ∑ i, α i = ∑ i, β i) (hne : α ≠ β) :
    ∃ σ : Equiv.Perm ι, ∑ i, α i * log (x (σ i)) ≠ ∑ i, β i * log (x (σ i)) := by
  classical
  obtain ⟨p, q, hpq⟩ := hx'
  -- Two coordinates of `α - β` differ, since its total is `0`.
  obtain ⟨i, j, hij⟩ : ∃ i j, α i - β i ≠ α j - β j := by
    by_contra! hc
    refine hne (funext fun i ↦ sub_eq_zero.1 ?_)
    have : ∑ j, (α j - β j) = Fintype.card ι * (α i - β i) := by
      simp only [hc _ i, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_sub_distrib, hsum, sub_self, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at this
    exact this.resolve_left (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have hne' : i ≠ j := fun h ↦ hij (h ▸ rfl)
  by_contra! hc
  -- A permutation with `σ i = p` and `σ j = q`.
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm ι, σ i = p ∧ σ j = q := by
    have hp : Equiv.swap i p j ≠ p := fun h ↦ hne' <| by
      simpa using ((Equiv.swap i p).injective (h.trans (Equiv.swap_apply_left i p).symm)).symm
    refine ⟨Equiv.swap (Equiv.swap i p j) q * Equiv.swap i p, ?_, by simp⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hp.symm fun h ↦ hpq (h ▸ rfl)]
  have h₁ : ∑ k, (α k - β k) * log (x (σ k)) = 0 := by
    simp only [sub_mul, sum_sub_distrib, hc σ, sub_self]
  have h₂ : ∑ k, (α k - β k) * log (x (σ (Equiv.swap i j k))) = 0 := by
    have := hc (σ * Equiv.swap i j)
    simp only [Equiv.Perm.mul_apply] at this
    simp only [sub_mul, sum_sub_distrib, this, sub_self]
  have h₃ : (α i - β i - (α j - β j)) * (log (x (σ i)) - log (x (σ j))) = 0 := by
    rw [← sub_eq_zero.2 (h₁.trans h₂.symm), ← sum_sub_distrib,
      Fintype.sum_eq_add i j hne' fun k hk ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self],
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  exact mul_ne_zero (sub_ne_zero.2 hij)
    (sub_ne_zero.2 fun h ↦ hpq (log_injOn_pos (hx _) (hx _) h)) h₃

/-- For a positive vector `x` whose coordinates are not all equal, the Muirhead sum
`α ↦ muirheadSum α x` is strictly convex on the exponent vectors with a given total. If
`∏ i, x i = 1`, it is constant along the direction `(1, …, 1)`, so the total has to be fixed. -/
theorem strictConvexOn_muirheadSum (hx : ∀ i, 0 < x i) (hx' : ∃ i j, x i ≠ x j) (c : ℝ) :
    StrictConvexOn ℝ {α : ι → ℝ | ∑ i, α i = c} fun α ↦ muirheadSum α x := by
  refine ⟨convex_hyperplane ⟨fun _ _ ↦ by simp [sum_add_distrib], fun _ _ ↦ by simp [mul_sum]⟩ c,
    fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_sum_mul_log_ne hx hx' (Eq.trans hα (Eq.symm hβ)) hne
  have hlin (τ : Equiv.Perm ι) : ∑ i, (a • α + b • β) i * log (x (τ i)) =
      a • ∑ i, α i * log (x (τ i)) + b • ∑ i, β i * log (x (τ i)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
      mul_assoc]
  simp only [muirheadSum_eq_sum_exp hx, hlin]
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  exact sum_lt_sum
    (fun τ _ ↦ convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab)
    ⟨σ, mem_univ σ, strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hσ ha hb hab⟩

/-- **The equality case of Muirhead's inequality.** Let `α ≺ β` and let `x` have positive
coordinates. Then `muirheadSum α x = muirheadSum β x` if and only if `α` is a permutation of `β` or
all coordinates of `x` are equal. -/
theorem Majorizes.muirheadSum_eq_iff (h : Majorizes α β) (hx : ∀ i, 0 < x i) :
    muirheadSum α x = muirheadSum β x ↔
      (∃ τ : Equiv.Perm ι, β ∘ τ = α) ∨ ∀ i j, x i = x j := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra! hc
    obtain ⟨hne, hx'⟩ := hc
    obtain ⟨κ, _, w, γ, hw₀, hw₁, hγ, hα⟩ :=
      mem_convexHull_iff_exists_fintype.1 ((mem_convexHull_range_comp_perm_iff_majorizes α β).2 h)
    choose τ hτ using hγ
    simp only at hτ
    have hmem (k : κ) : γ k ∈ {γ : ι → ℝ | ∑ i, γ i = ∑ i, β i} := by
      rw [Set.mem_ofPred_eq, ← hτ k]
      exact Equiv.sum_comp (τ k) β
    have hval (k : κ) : muirheadSum (γ k) x = muirheadSum β x := by
      rw [← hτ k, muirheadSum_comp_perm_left]
    have hall := ((strictConvexOn_muirheadSum hx hx' (∑ i, β i)).map_sum_eq_iff_of_nonneg
      (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ hmem k).1 (by
        simp only [hα, hval, ← sum_smul, hw₁, one_smul, heq])
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
    refine hne (τ k) ((hτ k).trans ?_)
    rw [← hα, ← one_smul ℝ (γ k), ← hw₁, sum_smul]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : w l = 0
    · rw [hl, zero_smul, zero_smul]
    · rw [hall (mem_univ k) hk (mem_univ l) hl]
  · rintro (⟨τ, rfl⟩ | hconst)
    · exact muirheadSum_comp_perm_left β x τ
    · obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
      · rw [Subsingleton.elim α β]
      · rw [funext fun j ↦ hconst j i, muirheadSum_const_right α (hx i),
          muirheadSum_const_right β (hx i), h.sum]

/-- **The strict form of Muirhead's inequality.** Let `α ≺ β` and let `x` have positive
coordinates. Then `muirheadSum α x < muirheadSum β x` if and only if `α` is not a permutation of `β`
and the coordinates of `x` are not all equal. -/
theorem Majorizes.muirheadSum_lt_iff (h : Majorizes α β) (hx : ∀ i, 0 < x i) :
    muirheadSum α x < muirheadSum β x ↔
      (∀ τ : Equiv.Perm ι, β ∘ τ ≠ α) ∧ ∃ i j, x i ≠ x j := by
  rw [(h.muirheadSum_le hx).lt_iff_ne, Ne, h.muirheadSum_eq_iff hx]
  push Not
  rfl

end TauCeti
