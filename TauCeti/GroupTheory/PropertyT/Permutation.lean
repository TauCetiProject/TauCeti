/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PropertyT.KazhdanPair
public import TauCeti.RepresentationTheory.Continuous.Unitary.Permutation
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation

/-!
# Kazhdan pairs and permutation actions on finite sets

Let `Λ` be a normal subgroup of a group `Γ` with a Kazhdan pair `(S, δ)`, `δ ≥ 0`, and let `Γ` act
on a finite set `X` so that `Λ` acts transitively. Then every real function `f` on `X` satisfies
the Poincaré inequality

  `δ² ∑ₓ (f x - a)² ≤ ∑_{s ∈ S} ∑ₓ (f (s • x) - f x)²`,

where `a` is the mean of `f`. The constant `δ` depends only on `(Γ, Λ, S)`, not on `X`, so the
inequality is uniform over all such finite actions. This is how relative property (T) produces
families of expanders, such as the Margulis graphs on `ℤ/m × ℤ/m`.

The proof applies the quantitative form of the Kazhdan pair
(`Subgroup.IsKazhdanPair.exists_mem_invariants_norm_sub_lt`) to `f` in the permutation
representation of `Γ` on `ℓ²(X)`. Since `Λ` acts transitively, its invariant vectors are the
constants, and the mean is the constant closest to `f`.

## Main results

* `Subgroup.IsKazhdanPair.sq_mul_sum_sq_sub_mean_le`: the Poincaré inequality above.
* `Finset.sum_sq_sub_mean_le_sum_norm_sq`: the mean of a real family also minimizes the sum of
  squared distances to complex constants, as used to compare `f` with the nearest invariant vector.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 3.3.1 and the proof of Proposition 3.3.5.
-/

public section

namespace Finset

/-- The mean of a real family also minimizes the sum of squared distances to complex constants,
even for an empty set. -/
theorem sum_sq_sub_mean_le_sum_norm_sq {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ℂ) :
    (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ≤ ∑ i ∈ s, ‖(t i : ℂ) - c‖ ^ 2 := by
  refine (sum_sq_sub_mean_le s t c.re).trans (sum_le_sum fun i _ ↦ ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  nlinarith [sq_nonneg c.im]

end Finset

namespace Subgroup

universe u v

open ContRepresentation Finset

variable {X : Type u} [Fintype X] {Γ : Type v} [Group Γ]

/-- **The Poincaré inequality of a Kazhdan pair.** Let `(S, δ)` with `δ ≥ 0` be a Kazhdan pair
for a normal subgroup `Λ` of `Γ`, for representations in the universe of `X`, and let `Γ` act on
the finite set `X` through `π` so that `Λ` acts transitively. Then every real function `f` on `X`
satisfies `δ² ∑ₓ (f x - a)² ≤ ∑_{s ∈ S} ∑ₓ (f (π s x) - f x)²`, where `a` is the mean of `f`. -/
theorem IsKazhdanPair.sq_mul_sum_sq_sub_mean_le {Λ : Subgroup Γ} [Λ.Normal] {S : Finset Γ}
    {δ : ℝ} (hK : Λ.IsKazhdanPair.{u} S δ) (hδ : 0 ≤ δ) (π : Γ →* Equiv.Perm X)
    (hπ : ∀ x y, ∃ g ∈ Λ, π g x = y) (f : X → ℝ) :
    δ ^ 2 * ∑ x, (f x - (∑ y, f y) / Fintype.card X) ^ 2 ≤
      ∑ s ∈ S, ∑ x, (f (π s x) - f x) ^ 2 := by
  set D := ∑ x, (f x - (∑ y, f y) / Fintype.card X) ^ 2
  have hR : 0 ≤ ∑ s ∈ S, ∑ x, (f (π s x) - f x) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases (sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ D).eq_or_lt with h0 | hD
  · rwa [show D = 0 from h0.symm, mul_zero]
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    simp at hD
  by_contra! hlt
  let ξ : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ (f x : ℂ)
  -- If the elements of `S` moved `ξ` by less than `δ √D`, then `ξ` would lie within `√D` of a
  -- `Λ`-invariant vector, which is constant since `Λ` acts transitively.
  have hmove (s : Γ) (hs : s ∈ S) : ‖ofPerm ℂ π s ξ - ξ‖ < δ * √D := by
    have hnorm : ‖ofPerm ℂ π s ξ - ξ‖ ^ 2 = ∑ x, (f (π s x) - f x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (π s)]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [PiLp.sub_apply, ofPerm_apply, Equiv.symm_apply_apply, ξ, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hnorm, mul_pow, Real.sq_sqrt hD.le]
    exact (single_le_sum (fun s _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg (f (π s _) - f _)) hs).trans_lt
      hlt
  obtain ⟨η, hη, hclose⟩ :=
    hK.exists_mem_invariants_norm_sub_lt (isUnitary_ofPerm π) (Real.sqrt_pos.2 hD) hmove
  have hconst (x : X) : η x = η x₀ := by
    obtain ⟨g, hg, rfl⟩ := hπ x₀ x
    simpa using (congrArg (· (π g x₀)) ((mem_invariants_restrict).1 hη g hg)).symm
  have hlt' : ‖ξ - η‖ ^ 2 < D := by
    calc ‖ξ - η‖ ^ 2 < √D ^ 2 := by gcongr
      _ = D := Real.sq_sqrt hD.le
  rw [EuclideanSpace.norm_sq_eq] at hlt'
  simp only [PiLp.sub_apply, hconst, ξ] at hlt'
  exact (card_univ (α := X) ▸ sum_sq_sub_mean_le_sum_norm_sq univ f (η x₀)).not_gt hlt'

end Subgroup
