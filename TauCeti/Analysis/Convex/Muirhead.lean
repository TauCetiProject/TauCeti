/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.Algebra.Order.BigOperators.Majorization

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Majorization.SchurConvex
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Muirhead's theorem

For real exponent vectors `α β : ι → ℝ` on a finite index type, the *Muirhead symmetric sum*
`muirheadSum α x = ∑_σ ∏ᵢ x (σ i) ^ α i` runs over all permutations `σ` of `ι`. Muirhead's
theorem with its converse states that `α ≺ β` (`TauCeti.Majorizes α β`) exactly when
`muirheadSum α x ≤ muirheadSum β x` for every `x` with positive coordinates.

The exponents are real here; the sources state nonnegative exponents, and the same proof works
because `x` is positive.

* For positive `x`, each term is `exp (∑ i, α i * log (x (σ i)))`, the exponential of a linear
  form in `α`, so `α ↦ muirheadSum α x` is convex (`TauCeti.convexOn_muirheadSum`). It is also
  invariant under permutations of `α`. It is Schur-convex by `QuasiconvexOn.schurConvexOn`.
* Conversely, the constant vectors `x = (t, ..., t)` give `t ^ ∑ α ≤ t ^ ∑ β` for every `t > 0`,
  so the totals agree. For a set `S` of `k` indices on which `α` has its largest sum of `k`
  coordinates, the vector `x` equal to `t ≥ 1` on `S` and to `1` elsewhere gives
  `t ^ maxSubsetSum k α ≤ (card ι)! * t ^ maxSubsetSum k β`, so `maxSubsetSum k α ≤
  maxSubsetSum k β`.

## Main definitions

* `TauCeti.muirheadSum α x`: the Muirhead symmetric sum `∑_σ ∏ᵢ x (σ i) ^ α i`.

## Main statements

* `TauCeti.muirheadSum_eq_sum_exp`: the exponential expansion for positive coordinates.
* `TauCeti.convexOn_muirheadSum`: for positive `x`, the Muirhead sum is convex in the exponent.
* `TauCeti.Majorizes.muirheadSum_le`: Muirhead's inequality.
* `TauCeti.majorizes_iff_forall_muirheadSum_le`: Muirhead's theorem, with its converse.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Thm 45, p. 45.
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 4.B.5, p. 159, and 3.G.2.e, p. 125.
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Muirhead symmetric sum `∑_σ ∏ᵢ x_{σ i} ^ αᵢ`. For a vector `x` with a coordinate `x i ≤ 0`
the terms take the values of `Real.rpow`. The convexity and majorization theorems below assume
positive coordinates; the zero-exponent and permutation identities hold for every `x`. -/
noncomputable def muirheadSum (α x : ι → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm ι, ∏ i, x (σ i) ^ α i

/-- The defining formula of `muirheadSum`. -/
theorem muirheadSum_def (α x : ι → ℝ) :
    muirheadSum α x = ∑ σ : Equiv.Perm ι, ∏ i, x (σ i) ^ α i := by
  rw [muirheadSum]

/-- The Muirhead sum is the permanent of the matrix with entries `x j ^ α i`. -/
theorem muirheadSum_eq_permanent (α x : ι → ℝ) :
    muirheadSum α x = Matrix.permanent (Matrix.of fun j i ↦ x j ^ α i) := by
  simp [muirheadSum_def, Matrix.permanent]

/-- For positive `x`, the Muirhead sum is a sum of exponentials of linear forms in the exponent. -/
theorem muirheadSum_eq_sum_exp {x : ι → ℝ} (hx : ∀ i, 0 < x i) (α : ι → ℝ) :
    muirheadSum α x = ∑ σ : Equiv.Perm ι, exp (α ⬝ᵥ ((log ∘ x) ∘ σ)) := by
  simp only [muirheadSum_def, dotProduct, Function.comp_apply, exp_sum,
    rpow_def_of_pos (hx _), mul_comm]

/-- The Muirhead sum with the zero exponent counts the permutations. -/
@[simp]
theorem muirheadSum_zero_left (x : ι → ℝ) : muirheadSum 0 x = (Fintype.card ι).factorial := by
  simp [muirheadSum_def, Fintype.card_perm]

/-- The Muirhead sum is invariant under permutations of the exponent. -/
@[simp]
theorem muirheadSum_comp_perm_left (α x : ι → ℝ) (τ : Equiv.Perm ι) :
    muirheadSum (α ∘ τ) x = muirheadSum α x := by
  -- `Matrix.permanent_permute_rows` permutes the second index of `Matrix.submatrix`: Mathlib
  -- names the rows and columns of the permanent lemmas the other way round from `submatrix`.
  rw [muirheadSum_eq_permanent, muirheadSum_eq_permanent,
    ← Matrix.permanent_permute_rows τ (Matrix.of fun j i ↦ x j ^ α i)]
  exact congrArg Matrix.permanent (Matrix.ext fun _ _ ↦ by simp [Matrix.submatrix_apply])

/-- The Muirhead sum is invariant under permutations of the variables. -/
@[simp]
theorem muirheadSum_comp_perm_right (α x : ι → ℝ) (τ : Equiv.Perm ι) :
    muirheadSum α (x ∘ τ) = muirheadSum α x := by
  -- `Matrix.permanent_permute_cols` permutes the first index of `Matrix.submatrix`: Mathlib
  -- names the rows and columns of the permanent lemmas the other way round from `submatrix`.
  rw [muirheadSum_eq_permanent, muirheadSum_eq_permanent,
    ← Matrix.permanent_permute_cols τ (Matrix.of fun j i ↦ x j ^ α i)]
  exact congrArg Matrix.permanent (Matrix.ext fun _ _ ↦ by simp [Matrix.submatrix_apply])

/-- The Muirhead sum of a constant positive vector. -/
theorem muirheadSum_const_right (α : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    muirheadSum α (fun _ ↦ t) = (Fintype.card ι).factorial * t ^ ∑ i, α i := by
  simp [muirheadSum_def, ← rpow_sum_of_pos ht, Fintype.card_perm]

/-- For a positive vector `x`, the Muirhead sum `α ↦ muirheadSum α x` is convex. -/
theorem convexOn_muirheadSum {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ConvexOn ℝ Set.univ fun α ↦ muirheadSum α x := by
  simp only [muirheadSum_eq_sum_exp hx]
  refine convexOn_sum convex_univ fun σ _ ↦ ?_
  refine (convexOn_exp.comp_linearMap
    (Fintype.linearCombination ℝ ((log ∘ x) ∘ σ))).congr fun α _ ↦ ?_
  simp [Fintype.linearCombination_apply, dotProduct]

/-- **Muirhead's inequality.** If `α ≺ β`, then `muirheadSum α x ≤ muirheadSum β x` for every
vector `x` with positive coordinates. -/
theorem Majorizes.muirheadSum_le {α β : ι → ℝ} (h : Majorizes α β) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : muirheadSum α x ≤ muirheadSum β x :=
  ((convexOn_muirheadSum hx).quasiconvexOn.schurConvexOn (fun _ _ _ ↦ Set.mem_univ _)
    fun α _ τ ↦ muirheadSum_comp_perm_left α x τ).apply_le (Set.mem_univ _) (Set.mem_univ _) h

/-- If the Muirhead sums of `α` and `β` compare at every positive vector, then the totals of
`α` and `β` agree. -/
private theorem sum_eq_of_forall_muirheadSum_le {α β : ι → ℝ}
    (h : ∀ x : ι → ℝ, (∀ i, 0 < x i) → muirheadSum α x ≤ muirheadSum β x) :
    ∑ i, α i = ∑ i, β i := by
  have hpow {t : ℝ} (ht : 0 < t) : t ^ ∑ i, α i ≤ 1 * t ^ ∑ i, β i := by
    have := h (fun _ ↦ t) fun _ ↦ ht
    rw [muirheadSum_const_right _ ht, muirheadSum_const_right _ ht] at this
    rw [one_mul]
    exact le_of_mul_le_mul_left this (by positivity)
  exact le_antisymm (le_of_forall_rpow_le_mul_rpow fun n ↦ hpow (by positivity))
    (le_of_forall_mem_Ioc_rpow_le_mul_rpow one_pos fun t ht ↦ hpow ht.1)

/-- If the Muirhead sums of `α` and `β` compare at every positive vector, then every largest
sum of `k` coordinates of `α` is at most that of `β`. -/
private theorem maxSubsetSum_le_of_forall_muirheadSum_le {α β : ι → ℝ}
    (h : ∀ x : ι → ℝ, (∀ i, 0 < x i) → muirheadSum α x ≤ muirheadSum β x)
    (k : Fin (Fintype.card ι)) : maxSubsetSum k α ≤ maxSubsetSum k β := by
  obtain ⟨S, hS, hSα⟩ := exists_sum_eq_maxSubsetSum k α
  refine le_of_forall_rpow_le_mul_rpow (C := (Fintype.card ι).factorial) fun n ↦ ?_
  set t : ℝ := (n : ℝ) + 1
  have ht : 1 ≤ t := by simp [t]
  have hpos : 0 < t := by positivity
  have hle := h (fun j ↦ if j ∈ S then t else 1) fun j ↦ by split_ifs <;> positivity
  -- At this vector, the term of `σ` in the Muirhead sum of `γ` is `t ^ ∑ j ∈ S, γ (σ⁻¹ j)`.
  have hterm (γ : ι → ℝ) (σ : Equiv.Perm ι) :
      ∏ i, (if σ i ∈ S then t else 1) ^ γ i = t ^ ∑ j ∈ S, (γ ∘ ⇑σ⁻¹) j := by
    rw [rpow_sum_of_pos hpos, ← Fintype.prod_ite_mem S]
    exact Fintype.prod_equiv σ _ _ fun i ↦ by split_ifs <;> simp
  simp only [muirheadSum_def, hterm] at hle
  calc t ^ maxSubsetSum k α = t ^ ∑ j ∈ S, (α ∘ ⇑(1 : Equiv.Perm ι)⁻¹) j := by
        rw [← hSα]
        simp
    _ ≤ ∑ σ : Equiv.Perm ι, t ^ ∑ j ∈ S, (α ∘ ⇑σ⁻¹) j :=
        single_le_sum (f := fun σ : Equiv.Perm ι ↦ t ^ ∑ j ∈ S, (α ∘ ⇑σ⁻¹) j)
          (fun σ _ ↦ (rpow_pos_of_pos hpos _).le) (mem_univ 1)
    _ ≤ ∑ σ : Equiv.Perm ι, t ^ ∑ j ∈ S, (β ∘ ⇑σ⁻¹) j := hle
    _ ≤ ∑ _σ : Equiv.Perm ι, t ^ maxSubsetSum k β := by
        refine sum_le_sum fun σ _ ↦ rpow_le_rpow_of_exponent_le ht ?_
        rw [← maxSubsetSum_comp_perm σ⁻¹]
        exact sum_le_maxSubsetSum hS
    _ = (Fintype.card ι).factorial * t ^ maxSubsetSum k β := by
        simp [Fintype.card_perm]

/-- **Muirhead's theorem**, with its converse: `α ≺ β` exactly when
`muirheadSum α x ≤ muirheadSum β x` for every vector `x` with positive coordinates. -/
theorem majorizes_iff_forall_muirheadSum_le (α β : ι → ℝ) :
    Majorizes α β ↔ ∀ x : ι → ℝ, (∀ i, 0 < x i) → muirheadSum α x ≤ muirheadSum β x :=
  ⟨fun h _ hx ↦ h.muirheadSum_le hx, fun h ↦
    ⟨sum_eq_of_forall_muirheadSum_le h, maxSubsetSum_le_of_forall_muirheadSum_le h⟩⟩

end TauCeti
