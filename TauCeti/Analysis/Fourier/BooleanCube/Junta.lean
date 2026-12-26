/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import TauCeti.Algebra.Order.BigOperators.Expect

/-!
# Influential coordinates and approximation by juntas on the Boolean cube

A function on the cube `ι → ZMod 2` is a *junta* on a set `J` of coordinates when it depends only
on the coordinates in `J`. Friedgut's junta theorem says that a sign-valued function of small
total influence is close to a sign-valued junta on the few coordinates of large influence. This
file contains its spectral and combinatorial ingredients, which do not involve
hypercontractivity.

The *influential set* `influentialSet ε k f` consists of the coordinates `i` with
`ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 2 * influence i f`. Since the influences add up to the total
influence, there are at most `9 ^ k * totalInfluence f ^ 3 / ε ^ 2` of them when `ε ≠ 0`.
Taking square roots gives a threshold for the coordinates outside the influential set.

For `0 ≤ ρ ≤ 1`, the Walsh weight of `f` on the sets of size at most `k` that are not contained in
a set `J`, multiplied by `ρ ^ (k - 1)`, is at most the sum of the noise stabilities at `ρ` of the
derivatives `cubeDeriv i f` in the directions `i ∉ J`: such a set contains at least one
coordinate outside `J`. Combined with the hypercontractive bound
`noiseStability ρ (cubeDeriv i f) ≤ influence i f ^ (2 / (1 + ρ))` for a sign-valued `f`
(O'Donnell, Corollary 9.25), this bounds the weight outside the influential set.

Rounding to a sign the part of the Walsh expansion of a sign-valued `f` carried by the sets
`S ⊆ J` with `#S ≤ k` gives a sign-valued junta on `J`. It differs from `f` on a fraction of the
cube at most the Walsh weight of `f` on the other sets, which is at most the weight of the sets of
size at most `k` not contained in `J` plus `totalInfluence f / (k + 1)`.

## Main definitions

* `TauCeti.influentialSet ε k f`: the coordinates `i` with
  `ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 2 * influence i f`.

## Main results

* `TauCeti.notMem_influentialSet_iff`: for `ε ≥ 0`, a coordinate `i` lies outside the influential
  set exactly when `3 ^ k * totalInfluence f * Real.sqrt (influence i f) < ε`.
* `TauCeti.card_influentialSet_mul_sq_le`:
  `#(influentialSet ε k f) * ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 3`.
* `TauCeti.pow_mul_sum_sq_walshCoeff_le_sum_noiseStability_cubeDeriv`: for `0 ≤ ρ ≤ 1`, the weight
  of the sets of size at most `k` not contained in `J`, times `ρ ^ (k - 1)`, is at most
  `∑ i ∈ Jᶜ, noiseStability ρ (cubeDeriv i f)`.
* `TauCeti.exists_dependsOn_dens_ne_le_sum_sq_walshCoeff`: a sign-valued `f` agrees with a
  sign-valued junta on `J` outside a fraction of the cube at most the Walsh weight of `f` on the
  sets `S` that do not satisfy both `S ⊆ J` and `#S ≤ k`.
* `TauCeti.exists_dependsOn_dens_ne_le_sum_sq_walshCoeff_add`: the same fraction is at most the
  weight of the sets of size at most `k` not contained in `J` plus `totalInfluence f / (k + 1)`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 9.6: Theorem 9.28, Friedgut's Junta Theorem and its proof.
* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), 27–35.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The influential set -/

/-- The **influential set** of `f` with parameters `ε` and `k`: the coordinates `i` whose influence
is at least `ε ^ 2 / (9 ^ k * totalInfluence f ^ 2)`. The threshold is written without division,
so that for `ε ≠ 0` a function of total influence `0` has no influential coordinate. -/
noncomputable def influentialSet (ε : ℝ) (k : ℕ) (f : (ι → ZMod 2) → ℝ) : Finset ι :=
  {i | ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 2 * influence i f}

@[simp] lemma mem_influentialSet {ε : ℝ} {k : ℕ} {f : (ι → ZMod 2) → ℝ} {i : ι} :
    i ∈ influentialSet ε k f ↔ ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 2 * influence i f := by
  simp [influentialSet]

/-- For `ε ≥ 0`, the square-root form of the threshold for a coordinate outside the influential
set. It requires no division by the total influence. -/
theorem notMem_influentialSet_iff {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} {f : (ι → ZMod 2) → ℝ}
    {i : ι} : i ∉ influentialSet ε k f ↔
      3 ^ k * totalInfluence f * Real.sqrt (influence i f) < ε := by
  have hI := totalInfluence_nonneg f
  rw [mem_influentialSet, not_le, ← sq_lt_sq₀ (by positivity) hε, mul_pow, mul_pow,
    pow_right_comm, Real.sq_sqrt (influence_nonneg i f), (by norm_num : (3 : ℝ) ^ 2 = 9)]

/-- For `ε ≠ 0` there are at most `9 ^ k * totalInfluence f ^ 3 / ε ^ 2` influential coordinates,
in the form `#(influentialSet ε k f) * ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 3`. -/
theorem card_influentialSet_mul_sq_le (ε : ℝ) (k : ℕ) (f : (ι → ZMod 2) → ℝ) :
    #(influentialSet ε k f) * ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 3 :=
  calc (#(influentialSet ε k f) : ℝ) * ε ^ 2
      ≤ ∑ i ∈ influentialSet ε k f, 9 ^ k * totalInfluence f ^ 2 * influence i f := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun _ hi ↦ mem_influentialSet.1 hi
    _ ≤ ∑ i, 9 ^ k * totalInfluence f ^ 2 * influence i f :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
          mul_nonneg (by positivity) (influence_nonneg i f)
    _ = 9 ^ k * totalInfluence f ^ 3 := by
        rw [← mul_sum, ← totalInfluence_def]
        ring

/-! ### The weight of the sets not contained in `J` -/

/-- For `0 ≤ ρ ≤ 1`, the Walsh weight of `f` on the sets of size at most `k` that are not contained
in `J`, multiplied by `ρ ^ (k - 1)`, is at most the sum of the noise stabilities at `ρ` of the
derivatives of `f` in the directions outside `J`. -/
theorem pow_mul_sum_sq_walshCoeff_le_sum_noiseStability_cubeDeriv {ρ : ℝ} (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (k : ℕ) (J : Finset ι) (f : (ι → ZMod 2) → ℝ) :
    ρ ^ (k - 1) * ∑ S with #S ≤ k ∧ ¬S ⊆ J, walshCoeff f S ^ 2 ≤
      ∑ i ∈ Jᶜ, noiseStability ρ (cubeDeriv i f) := by
  rw [sum_noiseStability_cubeDeriv_eq_sum_card_inter, mul_sum]
  refine (sum_le_sum fun S hS ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
  obtain ⟨hk, hJ⟩ := (mem_filter.1 hS).2
  -- `S` has a coordinate outside `J`, and `ρ ^ (k - 1) ≤ ρ ^ (#S - 1)` because `#S ≤ k`.
  have hcard : (1 : ℝ) ≤ #(S ∩ Jᶜ) := by
    obtain ⟨i, hiS, hiJ⟩ := not_subset.1 hJ
    exact_mod_cast card_pos.2 ⟨i, mem_inter.2 ⟨hiS, mem_compl.2 hiJ⟩⟩
  have hpow : ρ ^ (k - 1) ≤ ρ ^ (#S - 1) := pow_le_pow_of_le_one h₀ h₁ (by omega)
  calc ρ ^ (k - 1) * walshCoeff f S ^ 2 ≤ 1 * ρ ^ (#S - 1) * walshCoeff f S ^ 2 := by
        rw [one_mul]
        gcongr
    _ ≤ _ := by gcongr

/-! ### Approximation by a junta -/

/-- **Approximation by a sign-valued junta.** Rounding to a sign the part of the Walsh expansion
of a sign-valued `f` carried by the sets `S ⊆ J` with `#S ≤ k` gives a sign-valued function that
depends only on the coordinates in `J` and differs from `f` on a fraction of the cube at most the
Walsh weight of `f` on the other sets. -/
theorem exists_dependsOn_dens_ne_le_sum_sq_walshCoeff {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (J : Finset ι) (k : ℕ) :
    ∃ h : (ι → ZMod 2) → ℝ, (∀ x, h x = 1 ∨ h x = -1) ∧ DependsOn h (J : Set ι) ∧
      (({x | f x ≠ h x} : Finset (ι → ZMod 2)).dens : ℝ) ≤
        ∑ S with ¬(S ⊆ J ∧ #S ≤ k), walshCoeff f S ^ 2 := by
  set g : (ι → ZMod 2) → ℝ := fun x ↦ ∑ S with S ⊆ J ∧ #S ≤ k, walsh S x • walshCoeff f S
  refine ⟨fun x ↦ if 0 ≤ g x then 1 else -1, fun x ↦ by by_cases h : 0 ≤ g x <;> simp [h],
    fun x y hxy ↦ ?_,
    (dens_ne_ite_le_expect_sq_sub hf).trans_eq ?_⟩
  · -- Each `walsh S` with `S ⊆ J` depends only on the coordinates in `J`.
    have hg : g x = g y := sum_congr rfl fun S hS ↦ by
      rw [dependsOn_walsh S fun i hi ↦ hxy i ((mem_filter.1 hS).2.1 hi)]
    simp only [hg]
  · -- By Parseval's identity, the mean square of `f - g` is the weight of `f` off the sets of `g`.
    have hcoeff (S : Finset ι) :
        walshCoeff g S = if S ⊆ J ∧ #S ≤ k then walshCoeff f S else 0 := by
      simp only [g]
      rw [walshCoeff_sum_walsh_smul_finset _ fun T ↦ T]
      simp
    rw [sum_filter]
    refine (expect_sq_eq_sum_sq_walshCoeff (f - g)).trans <| sum_congr rfl fun S _ ↦ ?_
    rw [walshCoeff_sub, hcoeff]
    split_ifs <;> simp

/-- **Approximation by a sign-valued junta.** A sign-valued `f` differs from some sign-valued
function that depends only on the coordinates in `J` on a fraction of the cube at most the Walsh
weight of `f` on the sets of size at most `k` not contained in `J`, plus
`totalInfluence f / (k + 1)`. -/
theorem exists_dependsOn_dens_ne_le_sum_sq_walshCoeff_add {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (J : Finset ι) (k : ℕ) :
    ∃ h : (ι → ZMod 2) → ℝ, (∀ x, h x = 1 ∨ h x = -1) ∧ DependsOn h (J : Set ι) ∧
      (({x | f x ≠ h x} : Finset (ι → ZMod 2)).dens : ℝ) ≤
        ∑ S with #S ≤ k ∧ ¬S ⊆ J, walshCoeff f S ^ 2 + totalInfluence f / (k + 1) := by
  obtain ⟨h, hh, hJ, hle⟩ := exists_dependsOn_dens_ne_le_sum_sq_walshCoeff hf J k
  refine ⟨h, hh, hJ, hle.trans ?_⟩
  calc ∑ S with ¬(S ⊆ J ∧ #S ≤ k), walshCoeff f S ^ 2
      = ∑ S with #S ≤ k ∧ ¬S ⊆ J, walshCoeff f S ^ 2 + ∑ S with k < #S, walshCoeff f S ^ 2 := by
        -- A set fails `S ⊆ J ∧ #S ≤ k` exactly when it is small and not contained in `J`, or
        -- large.
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun S _ ↦ ?_
        rcases le_or_gt #S k with hk | hk <;> by_cases hJS : S ⊆ J <;> simp [hJS, hk, hk.not_gt]
    _ ≤ _ := (add_le_add_iff_left _).2 (sum_lt_card_sq_walshCoeff_le_totalInfluence_div k f)

end TauCeti
