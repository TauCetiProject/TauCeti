/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Muirhead
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Analysis.Convex.PermutationOrbit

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
    muirheadSum α x = ∑ σ : Equiv.Perm ι, exp (α ⬝ᵥ ((log ∘ x) ∘ σ)) := by
  simp only [muirheadSum_def, dotProduct, Function.comp_apply, exp_sum,
    rpow_def_of_pos (hx _), mul_comm]

/-- For a positive vector `x` whose coordinates are not all equal, the Muirhead sum
`α ↦ muirheadSum α x` is strictly convex on the exponent vectors with a given total. If
`∏ i, x i = 1`, it is constant along the direction `(1, …, 1)`, so the total has to be fixed. -/
theorem strictConvexOn_muirheadSum (hx : ∀ i, 0 < x i) (hx' : ∃ i j, x i ≠ x j) (c : ℝ) :
    StrictConvexOn ℝ {α : ι → ℝ | ∑ i, α i = c} fun α ↦ muirheadSum α x := by
  refine ⟨convex_hyperplane ⟨fun _ _ ↦ by simp [sum_add_distrib], fun _ _ ↦ by simp [mul_sum]⟩ c,
    fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨p, q, hpq⟩ := hx'
  have hw : ∃ i j, (log ∘ x) i ≠ (log ∘ x) j :=
    ⟨p, q, fun h ↦ hpq (log_injOn_pos (hx _) (hx _) h)⟩
  obtain ⟨σ, hσ⟩ := exists_dotProduct_comp_perm_ne hw (Eq.trans hα (Eq.symm hβ)) hne
  simp only [muirheadSum_eq_sum_exp hx, add_dotProduct, smul_dotProduct]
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
    have hall := ((strictConvexOn_muirheadSum hx hx' (∑ i, β i)).map_sum_eq_iff'
      (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ hmem k).1 (by
        simp only [hα, hval, ← sum_smul, hw₁, one_smul, heq])
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
    exact hne (τ k) ((hτ k).trans ((hall k (mem_univ k) hk).trans hα))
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
