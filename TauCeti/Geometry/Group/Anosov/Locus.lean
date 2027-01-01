/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Anosov

/-!
# Basic facts about the Anosov locus

This file records two general facts about the `k`-Anosov locus of
`HigherTeichmullerTheoryDictionary` §4.4:

* every representation of a finite group is `k`-Anosov;
* for an infinite group with a finite generating family, every `k`-Anosov representation has
  infinite image, so in particular the trivial representation is not `k`-Anosov.

## Main results

* `TauCeti.Group.Generators.isKAnosov_of_finite`: for finite `Γ`, every representation is
  `k`-Anosov.
* `TauCeti.Group.Generators.not_isKAnosov_of_finite_range`: for infinite `Γ` with a finite
  generating family, a representation with finite image is not `k`-Anosov.
* `TauCeti.Group.Generators.infinite_range_of_isKAnosov`: for infinite `Γ` with a finite
  generating family, `k`-Anosov representations have infinite image.
* `TauCeti.Group.Generators.not_isKAnosov_one_of_infinite`: the trivial representation is not
  `k`-Anosov.
-/

public section

namespace Group.Generators

open Matrix Matrix.GeneralLinearGroup

variable {𝕜 n Γ ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- Every representation of a finite group is `k`-Anosov: the word length is bounded on a finite
group and the gap is nonnegative. -/
theorem isKAnosov_of_finite [Finite Γ] (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜)
    (k : ℕ) : S.IsKAnosov k ρ := by
  have hfin : (Set.range fun γ : Γ ↦ S.wordLength γ).Finite :=
    by simpa only [Set.image_univ] using
      (Set.finite_univ (α := Γ)).image (fun γ : Γ ↦ S.wordLength γ)
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine isKAnosov_iff.2 ⟨1, one_pos, (M : ℝ), Nat.cast_nonneg M, fun γ ↦ ?_⟩
  have hle : (S.wordLength γ : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM (show S.wordLength γ ∈ Set.range (fun γ : Γ ↦ S.wordLength γ) from
      ⟨γ, rfl⟩)
  have hgap : 0 ≤ singularValueGap k (ρ γ) := singularValueGap_nonneg k (ρ γ)
  linarith

/-- For an infinite group with a finite generating family, a representation with finite image is
not `k`-Anosov: bounded gaps would bound the word length, contradicting infinitude. -/
theorem not_isKAnosov_of_finite_range [Infinite Γ] [Finite ι]
    (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜) (k : ℕ)
    (hfin : (Set.range ρ).Finite) : ¬ S.IsKAnosov k ρ := by
  intro h
  obtain ⟨c, hc, C, _hC, hle⟩ := isKAnosov_iff.1 h
  obtain ⟨M, hM⟩ := (hfin.image fun g ↦ singularValueGap k g).bddAbove
  let M' : ℝ := max M 0
  have hM' : ∀ γ : Γ, singularValueGap k (ρ γ) ≤ M' := fun γ ↦
    le_trans (hM (show singularValueGap k (ρ γ) ∈
      (fun g ↦ singularValueGap k g) '' Set.range ρ from ⟨ρ γ, ⟨γ, rfl⟩, rfl⟩))
      (le_max_left _ _)
  let B : ℝ := (M' + C) / c
  have hbound : ∀ γ : Γ, (S.wordLength γ : ℝ) ≤ B := by
    intro γ
    have hγ := hle γ
    have hgap := hM' γ
    have hmul : c * (S.wordLength γ : ℝ) ≤ M' + C := by linarith
    rw [le_div_iff₀ hc]
    simpa [mul_comm] using hmul
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hN' : ∀ γ : Γ, S.wordLength γ ≤ N := by
    intro γ
    have hγ : (S.wordLength γ : ℝ) ≤ (N : ℝ) := (hbound γ).trans hN
    exact_mod_cast hγ
  have hΓfinite : (Set.univ : Set Γ).Finite := by
    refine (S.finite_setOf_wordLength_le N).subset ?_
    intro γ _
    exact hN' γ
  exact (Set.infinite_univ (α := Γ)) hΓfinite

/-- For an infinite group with a finite generating family, a `k`-Anosov representation has
infinite image. -/
theorem infinite_range_of_isKAnosov [Infinite Γ] [Finite ι]
    (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜) (k : ℕ) (h : S.IsKAnosov k ρ) :
    (Set.range ρ).Infinite := by
  intro hfin
  exact not_isKAnosov_of_finite_range S ρ k hfin h

/-- The trivial representation of an infinite group with a finite generating family is not
`k`-Anosov. -/
theorem not_isKAnosov_one_of_infinite [Infinite Γ] [Finite ι]
    (S : Group.Generators Γ ι) (k : ℕ) :
    ¬ S.IsKAnosov k (1 : Γ →* GL n 𝕜) := by
  apply not_isKAnosov_of_finite_range S (1 : Γ →* GL n 𝕜) k
  have hrange : Set.range (1 : Γ →* GL n 𝕜) = {1} := by
    ext g
    simp
  rw [hrange]
  exact Set.finite_singleton 1

end Group.Generators

end
