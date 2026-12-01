/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.LegendreTwist
import TauCeti.NumberTheory.DirichletCharacter.LFunction.FiniteFamily.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Principal
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.TwistDecomposition

/-!
# Uniform real-zero gaps for dyadic hosts

The real primitive characters whose conductors divide a dyadic host level have only four
possible types: a bounded-conductor quadratic character, or one of its three nontrivial
combinations of auxiliary Legendre twists. Real-axis zero-free bounds for the three twists
therefore give a common real-zero gap, uniform in the layer and the auxiliary primes.

This is the real-zero reduction of Levent Alpöge's `UpperTheory.Top.RealBox` in
`Development/AutomorphicArithmetic/CharacterBoxes/PairGood.lean` of the
[published formalization][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

namespace TauCeti.PrimitiveDirichletCharacter

/-- Fix the base level `m` and take distinct odd auxiliary primes `q`, `d` prime to `m`.
If the three nontrivial auxiliary twists of every quadratic primitive character of conductor
dividing `8 * m` have no real zeros in `(1 - c, 1)`, then every quadratic primitive character
of conductor dividing `2 ^ k * m * q * d` is zero-free on `(1 - min δ c, 1)`. The base gap
`δ ∈ (0, 1/2]` is independent of `q`, `d`, `k`, and `c`. In particular this applies to real
characters of hosts at level `lcm (2 ^ k) m * q * d`. -/
theorem exists_real_zero_gap_of_auxiliary_twists (m : ℕ) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ {q d : ℕ} (hq : q.Prime) (hd : d.Prime),
        (2 * m).Coprime q → (2 * m * q).Coprime d → ∀ {c : ℝ},
        (∀ (ρ : PrimitiveDirichletCharacter), (ρ.level : ℕ) ∣ 8 * m → ρ.character.IsQuadratic →
          ∀ β ∈ Set.Ioo (1 - c) 1,
            (ρ.legendreTwist hq).character.LFunction (β : ℂ) ≠ 0 ∧
            (ρ.legendreTwist hd).character.LFunction (β : ℂ) ≠ 0 ∧
            ((ρ.legendreTwist hq).legendreTwist hd).character.LFunction (β : ℂ) ≠ 0) →
        ∀ (k : ℕ) (χ : PrimitiveDirichletCharacter),
          (χ.level : ℕ) ∣ 2 ^ k * m * q * d → χ.character.IsQuadratic →
          ∀ β ∈ Set.Ioo (1 - min δ c) 1, χ.character.LFunction (β : ℂ) ≠ 0 := by
  obtain ⟨r, hr, hgap⟩ := TauCeti.DirichletCharacter.exists_pos_real_zero_gap (8 * m)
  refine ⟨min r (1 / 2), ⟨lt_min hr (by norm_num), min_le_right ..⟩, ?_⟩
  intro q d hq hd hqm hdm c hbox k χ hχlevel hχ β hβ
  have hm₀ : m ≠ 0 := by
    rintro rfl
    exact hq.ne_one (by simpa using hqm)
  let : NeZero m := ⟨hm₀⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact d.Prime := ⟨hd⟩
  have hq' : (2 ^ k * m).Coprime q := by
    obtain ⟨h₂, hm⟩ := Nat.coprime_mul_iff_left.mp hqm
    exact (h₂.pow_left _).mul_left hm
  have hd' : (2 ^ k * m * q).Coprime d := by
    obtain ⟨h₂m, hq⟩ := Nat.coprime_mul_iff_left.mp hdm
    obtain ⟨h₂, hm⟩ := Nat.coprime_mul_iff_left.mp h₂m
    exact ((h₂.pow_left _).mul_left hm).mul_left hq
  obtain ⟨ρ, hρlevel, hρ, hcases⟩ :=
    DirichletCharacter.exists_primitive_legendreTwist_of_isQuadratic hq' hd'
      (hχ.changeLevel hχlevel)
  simp only [of_changeLevel, of_character] at hcases
  have hβr : 1 - r < β := by
    linarith [hβ.1, min_le_left r (1 / 2), min_le_left (min r (1 / 2)) c]
  have hβ₀ : 0 < β := by
    linarith [hβ.1, min_le_right r (1 / 2), min_le_left (min r (1 / 2)) c]
  have hβc : β ∈ Set.Ioo (1 - c) 1 :=
    ⟨lt_of_le_of_lt (by linarith [min_le_right (min r (1 / 2)) c]) hβ.1, hβ.2⟩
  have hqtw := legendreTwist_of ρ.character hq
  rw [of_character] at hqtw
  rcases hcases with h | h | h | h
  · rw [h]
    intro hz
    have hβ₁ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.2.ne
    have hne := ρ.character.ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal hβ₀
      ((DirichletCharacter.meromorphicOrderAt_LFunction_pos_iff ρ.character).mpr
        ⟨hz, Or.inl hβ₁⟩)
    have hlevel := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 8) (NeZero.pos m)) hρlevel
    linarith [hgap ρ.level hlevel ρ.character hne β hβ.2 hz]
  · rw [h, ← hqtw]
    exact (hbox ρ hρlevel hρ β hβc).1
  · have hdtw := legendreTwist_of ρ.character hd
    rw [of_character] at hdtw
    rw [h, ← hdtw]
    exact (hbox ρ hρlevel hρ β hβc).2.1
  · have hdtw := legendreTwist_of (ρ.character.legendreTwist q) hd
    rw [h, ← hdtw, ← hqtw]
    exact (hbox ρ hρlevel hρ β hβc).2.2

end TauCeti.PrimitiveDirichletCharacter
