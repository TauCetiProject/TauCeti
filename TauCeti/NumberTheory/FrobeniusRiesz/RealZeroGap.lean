/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.FiniteFamily.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.TwistDecomposition
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Real-zero gaps from auxiliary twists

In the cyclotomic levels containing a dyadic host, a larger dyadic layer does not require
checking more real characters at the base level. A common zero-free interval for the three
nonempty auxiliary twists of the characters of conductor dividing `8 * m` controls the
exceptional-zero term for every real character of the host. The interval for untwisted
characters comes from the fixed base level alone.

This is the real-zero argument of Levent Alpöge's `UpperTheory.Top.RealBox` in
`Development/AutomorphicArithmetic/CharacterBoxes/PairGood.lean` of the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005),
using the decomposition `DirichletCharacter.exists_primitive_legendreTwist_of_isQuadratic`.
-/

public section

open DirichletCharacter Set
open scoped ComplexOrder

namespace TauCeti

/-- Fix the base level `m`. There is a gap `δ > 0`, depending only on `m`, with the
following property. If the three nonempty auxiliary twists of each primitive quadratic
character of conductor dividing `8 * m` have no real zeros in `(1 - c, 1)`, then every
primitive quadratic character of conductor dividing `2 ^ k * m * q * d` is zero-free
on `(1 - min δ c, 1)`. In particular the untwisted gap does not shrink as `k` grows or
the coprime auxiliary primes `q`, `d` vary. -/
theorem exists_pos_real_zero_gap_of_legendreTwists (m : ℕ) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∀ {k q d : ℕ} [Fact q.Prime] [Fact d.Prime],
        (2 ^ k * m).Coprime q → (2 ^ k * m * q).Coprime d →
        ∀ {c : ℝ},
          (∀ ρ : PrimitiveDirichletCharacter, (ρ.level : ℕ) ∣ 8 * m → ρ.character.IsQuadratic →
            ∀ β ∈ Ioo (1 - c) 1,
              (PrimitiveDirichletCharacter.of (ρ.character.legendreTwist q)).character.LFunction
                (β : ℂ) ≠ 0 ∧
              (PrimitiveDirichletCharacter.of (ρ.character.legendreTwist d)).character.LFunction
                (β : ℂ) ≠ 0 ∧
              LFunction (PrimitiveDirichletCharacter.of
                ((ρ.character.legendreTwist q).legendreTwist d)).character (β : ℂ) ≠ 0) →
          ∀ χ : PrimitiveDirichletCharacter, (χ.level : ℕ) ∣ 2 ^ k * m * q * d →
            χ.character.IsQuadratic →
            ∀ β ∈ Ioo (1 - min δ c) 1, χ.character.LFunction (β : ℂ) ≠ 0 := by
  obtain ⟨r, hr, hbase⟩ := DirichletCharacter.exists_pos_real_zero_gap (8 * m)
  let δ := min r (1 / 2)
  have hδr : δ ≤ r := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, ⟨lt_min hr (by norm_num), hδhalf⟩, ?_⟩
  intro k q d hqPrime hdPrime hq hd c htwists χ hlevel hχ β hβ
  have hm : m ≠ 0 := by
    rintro rfl
    have : q = 1 := (Nat.coprime_zero_left q).mp (by simpa using hq)
    exact hqPrime.out.ne_one this
  let : NeZero m := ⟨hm⟩
  let : NeZero (2 ^ k * m * q * d) :=
    ⟨by positivity [Nat.pos_of_ne_zero hm, hqPrime.out.pos, hdPrime.out.pos]⟩
  have hχ' := (isQuadratic_changeLevel_iff hlevel).mpr hχ
  obtain ⟨ρ, hρlevel, hρ, heq⟩ := exists_primitive_legendreTwist_of_isQuadratic hq hd hχ'
  rw [PrimitiveDirichletCharacter.of_changeLevel, PrimitiveDirichletCharacter.of_character] at heq
  rcases heq with rfl | heq
  · have hβδ : 1 - δ < β := (sub_le_sub_left (min_le_left δ c) 1).trans_lt hβ.1
    by_cases hχ₁ : χ = 1
    · have hβ₀ : 0 < β := by linarith
      rw [hχ₁, PrimitiveDirichletCharacter.LFunction_character_one]
      exact (riemannZeta_lt_zero hβ₀ hβ.2).ne
    · intro hz
      have hgap := hbase χ.level (Nat.le_of_dvd (by positivity) hρlevel) χ.character
        (mt (χ.character_eq_one_iff).mp hχ₁) β hβ.2 hz
      linarith
  · have hβc : β ∈ Ioo (1 - c) 1 :=
      ⟨(sub_le_sub_left (min_le_right δ c) 1).trans_lt hβ.1, hβ.2⟩
    obtain ⟨hq', hd', hqd'⟩ := htwists ρ hρlevel hρ β hβc
    rcases heq with h | h | h <;> rw [h]
    · exact hq'
    · exact hd'
    · exact hqd'

end TauCeti
