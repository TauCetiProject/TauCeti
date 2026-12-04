/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Legendre twists of primitive Dirichlet characters

Twist a character by a prime Legendre symbol and return to its conductor. This operation
is involutive even when the prime divides the original conductor. When the prime is odd
and coprime to the original conductor, the twist of a primitive character is primitive at
the product level, so the conductor is multiplied by that prime. The twist prime can then
be read from the conductor alone if it is larger than every prime factor of the original
conductor.

The primitive source of a twist does not depend on the level at which the twist is formed:
multiplying by the Legendre character lifted to the current level gives the same primitive
character as the twist at the product level, even when the prime divides that level.

To select two primes successively, the second selection must test both the original
family and its first twists. Adjoining the first twists gives a family with twice as many
members when the first prime is odd and coprime to all base conductors. A second twist
of the enlarged family tests exactly the two desired cases involving the second prime.
The two-stage choice is used in Levent Alpöge's Dirichlet GRH formalization
(<https://github.com/leanprover-community/riemann-hypothesis>),
`Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean` (`UpperTheory.Top.GChi`).
-/

public section

namespace DirichletCharacter

/-- The Legendre twist of a primitive character by a coprime odd prime is primitive. -/
theorem IsPrimitive.legendreTwist {N p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hp : p ≠ 2) (hc : N.Coprime p) :
    (χ.legendreTwist p).IsPrimitive := by
  have hp' := (Fact.out : p.Prime)
  have : NeZero N := ⟨fun h ↦ hp'.ne_one (by simpa [h] using hc)⟩
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) hp'.ne_zero⟩
  have hχ' : (χ.changeLevel (dvd_mul_right N p)).conductor = N := by
    rw [conductor_changeLevel, (isPrimitive_def χ).mp hχ]
  have hquad := conductor_changeLevel_quadraticChar (R := ℂ) (by norm_num) hp (dvd_mul_left p N)
  rw [isPrimitive_def, legendreTwist_def, conductor_mul_of_coprime (by rwa [hχ', hquad]), hχ',
    hquad]

/-- Twisting at the current level by a lifted Legendre character gives the same primitive
source as the twist at the product level, even when the levels are not coprime. -/
@[simp]
theorem of_mul_changeLevel_quadraticChar {N p : ℕ} [NeZero N] [Fact p.Prime]
    (χ : DirichletCharacter ℂ N) (hp : p ∣ N) :
    TauCeti.PrimitiveDirichletCharacter.of
        (χ * changeLevel hp ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))) =
      TauCeti.PrimitiveDirichletCharacter.of (χ.legendreTwist p) := by
  rw [← TauCeti.PrimitiveDirichletCharacter.of_changeLevel (dvd_mul_right N p), map_mul,
    ← changeLevel_trans, legendreTwist_def]

end DirichletCharacter

open DirichletCharacter

namespace TauCeti.PrimitiveDirichletCharacter

/-- Twist by the Legendre character of `p` and take the primitive inducing character. -/
noncomputable def legendreTwist (ψ : PrimitiveDirichletCharacter) {p : ℕ} (hp : p.Prime) :
    PrimitiveDirichletCharacter :=
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  of (ψ.character.legendreTwist p)

/-- Twisting after passing to the primitive source gives the same primitive twist as twisting
at the original level. -/
@[simp] theorem legendreTwist_of {N p : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hp : p.Prime) : (of χ).legendreTwist hp =
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero p := ⟨hp.ne_zero⟩
      of (χ.legendreTwist p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  unfold legendreTwist
  rw [← of_changeLevel (Nat.mul_dvd_mul_right (level_of_dvd χ) p),
    ← DirichletCharacter.legendreTwist_changeLevel (level_of_dvd χ), changeLevel_character_of]

/-- At an odd prime coprime to the conductor, the conductor of the primitive twist is the
product of the original conductor and the prime. -/
theorem level_legendreTwist (ψ : PrimitiveDirichletCharacter) {p : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (hc : (ψ.level : ℕ).Coprime p) :
    ((ψ.legendreTwist hp).level : ℕ) = (ψ.level : ℕ) * p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let χ := changeLevel (dvd_mul_right (ψ.level : ℕ) p) ψ.character
  let η := changeLevel (dvd_mul_left p (ψ.level : ℕ))
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
  have hχ : χ.conductor = ψ.level := by simp [χ, conductor_changeLevel]
  have hη : η.conductor = p := conductor_changeLevel_quadraticChar (by simp) hp₂ _
  rw [legendreTwist, level_of, DirichletCharacter.legendreTwist_def]
  have hcop : χ.conductor.Coprime η.conductor := by simpa only [hχ, hη] using hc
  exact (conductor_mul_of_coprime hcop).trans (by rw [hχ, hη])

/-- Twisting twice by the same prime gives back the original primitive character. -/
@[simp] theorem legendreTwist_legendreTwist (ψ : PrimitiveDirichletCharacter) {p : ℕ}
    (hp : p.Prime) : (ψ.legendreTwist hp).legendreTwist hp = ψ := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let η := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hη : η * η = 1 := by
    simpa only [pow_two] using ((quadraticChar_isQuadratic (ZMod p)).comp
      (Int.castRingHom ℂ)).sq_eq_one
  -- At the raised level, both twists use the same character, so their product is principal.
  have htwist : (ψ.character.legendreTwist p).legendreTwist p =
      changeLevel (dvd_mul_right _ p |>.trans (dvd_mul_right _ p)) ψ.character := by
    simp only [DirichletCharacter.legendreTwist_def, map_mul, ← changeLevel_trans, mul_assoc]
    have h : p ∣ (ψ.level : ℕ) * p * p := dvd_mul_left _ _
    have hcancel : changeLevel h η * changeLevel h η = 1 := by rw [← map_mul, hη, map_one]
    rw [hcancel, mul_one]
  calc
    (ψ.legendreTwist hp).legendreTwist hp = of ((ψ.character.legendreTwist p).legendreTwist p) :=
      legendreTwist_of (ψ.character.legendreTwist p) hp
    _ = ψ := by rw [htwist, of_changeLevel, of_character]

/-- Twisting by the Legendre character of a fixed prime is an involution. -/
theorem legendreTwist_involutive {p : ℕ} (hp : p.Prime) :
    Function.Involutive (fun ψ : PrimitiveDirichletCharacter ↦ ψ.legendreTwist hp) :=
  fun ψ ↦ ψ.legendreTwist_legendreTwist hp

/-- Twisting by the Legendre character of a fixed prime is injective. -/
theorem legendreTwist_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun ψ : PrimitiveDirichletCharacter ↦ ψ.legendreTwist hp) :=
  (legendreTwist_involutive hp).injective

/-- On integers prime to the product level, the primitive twist evaluates as the product of
the original character and the Legendre symbol. -/
theorem legendreTwist_apply_natCast_of_coprime (ψ : PrimitiveDirichletCharacter) {p n : ℕ}
    (hp : p.Prime) (hn : n.Coprime ((ψ.level : ℕ) * p)) :
    (ψ.legendreTwist hp).character n = ψ.character n * (jacobiSym n p : ℂ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn' : IsCoprime (n : ℤ) ((ψ.level : ℕ) * p : ℕ) := Int.isCoprime_iff_gcd_eq_one.mpr hn
  have h := (ψ.character.legendreTwist p).primitiveCharacter_apply_of_isCoprime hn'
  push_cast at h
  rw [legendreTwist, character_of_apply_natCast, h,
    DirichletCharacter.legendreTwist_apply_natCast, jacobiSym.legendreSym.to_jacobiSym]

/-- At an odd prime coprime to the conductor, the primitive twist has the expected
coefficients on all indices, including the nonunits of the product level. -/
theorem legendreTwist_apply_natCast (ψ : PrimitiveDirichletCharacter) {p : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (hc : (ψ.level : ℕ).Coprime p) (n : ℕ) :
    (ψ.legendreTwist hp).character n = ψ.character n * (jacobiSym n p : ℂ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let χ := ψ.character.legendreTwist p
  have hχ := ψ.level_legendreTwist hp hp₂ hc
  rw [legendreTwist, level_of] at hχ
  have hdiv : (ψ.level : ℕ) * p / χ.conductor = 1 := by
    rw [hχ, Nat.div_self (Nat.mul_pos ψ.level.pos hp.pos)]
  have hval : χ n = χ.primitiveCharacter n := by
    simpa only [hdiv, ite_eq_left (Nat.coprime_one_right n)] using
      natCast_eq_ite_coprime_primitiveCharacter χ n
  rw [legendreTwist, character_of_apply_natCast, ← hval,
    DirichletCharacter.legendreTwist_apply_natCast, jacobiSym.legendreSym.to_jacobiSym]

/-- At an odd prime coprime to the conductor, the L-function of the primitive twist is that of
the unbundled Legendre twist of its base character. -/
theorem LFunction_character_legendreTwist (ψ : PrimitiveDirichletCharacter) {p : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hc : (ψ.level : ℕ).Coprime p) :
    (ψ.legendreTwist hp).character.LFunction =
      let : Fact p.Prime := ⟨hp⟩
      (ψ.character.legendreTwist p).LFunction := by
  let : Fact p.Prime := ⟨hp⟩
  have h : ψ.legendreTwist hp = ⟨⟨(ψ.level : ℕ) * p, Nat.mul_pos ψ.level.pos hp.pos⟩,
      ψ.character.legendreTwist p, ψ.isPrimitive.legendreTwist hp₂ hc⟩ :=
    of_eq_iff.2 ⟨dvd_rfl, changeLevel_self _⟩
  rw [h]
  rfl

/-- The twist by an odd prime coprime to and at least as large as every prime factor of the
original conductor has that prime as the greatest prime factor of its conductor. -/
theorem maxPrimeFac_level_legendreTwist (ψ : PrimitiveDirichletCharacter) {p : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hc : (ψ.level : ℕ).Coprime p)
    (hmax : (ψ.level : ℕ).maxPrimeFac ≤ p) :
    ((ψ.legendreTwist hp).level : ℕ).maxPrimeFac = p := by
  rw [ψ.level_legendreTwist hp hp₂ hc, Nat.maxPrimeFac_mul ψ.level.ne_zero hp.ne_zero,
    hp.maxPrimeFac_eq_self, max_eq_right hmax]

end TauCeti.PrimitiveDirichletCharacter

namespace Finset

open TauCeti

/-- Enlarge a primitive character family by adjoining the primitive Legendre twists of all
its members. This is the family to test when selecting a second twisting prime. -/
noncomputable def adjoinLegendreTwists (S : Finset PrimitiveDirichletCharacter) {p : ℕ}
    (hp : p.Prime) : Finset PrimitiveDirichletCharacter := by
  classical
  exact S ∪ S.image (fun ψ ↦ ψ.legendreTwist hp)

/-- An enlarged family contains precisely the original members and their first twists. -/
@[simp] theorem mem_adjoinLegendreTwists {S : Finset PrimitiveDirichletCharacter} {p : ℕ}
    (hp : p.Prime) {χ : PrimitiveDirichletCharacter} :
    χ ∈ S.adjoinLegendreTwists hp ↔ χ ∈ S ∨ ∃ ψ ∈ S, ψ.legendreTwist hp = χ := by
  classical
  simp [adjoinLegendreTwists]

/-- Adjoining first twists at an odd prime coprime to all the original conductors doubles
the cardinality: the two parts are distinguished by divisibility of the conductor. -/
theorem card_adjoinLegendreTwists {S : Finset PrimitiveDirichletCharacter} {p : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hc : ∀ ψ ∈ S, (ψ.level : ℕ).Coprime p) :
    (S.adjoinLegendreTwists hp).card = 2 * S.card := by
  classical
  have hdisj : Disjoint S (S.image (fun ψ ↦ ψ.legendreTwist hp)) := by
    refine Finset.disjoint_left.mpr fun χ hχ hmem ↦ ?_
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.mp hmem
    exact (hp.coprime_iff_not_dvd.mp (hc _ hχ).symm) (by
      rw [ψ.level_legendreTwist hp hp₂ (hc ψ hψ)]
      exact dvd_mul_left _ _)
  rw [adjoinLegendreTwists, card_union_of_disjoint hdisj, card_image_of_injective _
    (PrimitiveDirichletCharacter.legendreTwist_injective hp), two_mul]

/-- When the original conductors are at most `N`, every conductor of the enlarged family
is at most `N * p`. A cutoff `F ≥ N * p` therefore works for the second selection. -/
theorem level_le_mul_of_mem_adjoinLegendreTwists {S : Finset PrimitiveDirichletCharacter}
    {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : ∀ ψ ∈ S, (ψ.level : ℝ) ≤ N)
    {χ : PrimitiveDirichletCharacter} (hχ : χ ∈ S.adjoinLegendreTwists hp) :
    (χ.level : ℝ) ≤ N * p := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases (mem_adjoinLegendreTwists hp).mp hχ with hχ | ⟨ψ, hψ, rfl⟩
  · exact (hN χ hχ).trans (le_mul_of_one_le_right ((by positivity : 0 ≤ (χ.level : ℝ)).trans
      (hN χ hχ)) hp₁)
  · let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have hle := Nat.le_of_dvd (Nat.mul_pos ψ.level.pos hp.pos)
      (PrimitiveDirichletCharacter.level_of_dvd (ψ.character.legendreTwist p))
    exact (by exact_mod_cast hle : ((ψ.legendreTwist hp).level : ℝ) ≤ (ψ.level : ℝ) * p).trans
      (mul_le_mul_of_nonneg_right (hN ψ hψ) (Nat.cast_nonneg p))

/-- Testing every `d`-twist of the enlarged family is equivalent to testing the `d`-twist
and the iterated `p,d`-twist of each original member. The first-stage test of the `p`-twists
is separate and may use a different box height. -/
theorem forall_mem_adjoinLegendreTwists_iff {S : Finset PrimitiveDirichletCharacter}
    {p d : ℕ} (hp : p.Prime) (hd : d.Prime) (Good : PrimitiveDirichletCharacter → Prop) :
    (∀ χ ∈ S.adjoinLegendreTwists hp, Good (χ.legendreTwist hd)) ↔
      ∀ ψ ∈ S, Good (ψ.legendreTwist hd) ∧ Good ((ψ.legendreTwist hp).legendreTwist hd) := by
  classical
  simp only [adjoinLegendreTwists, Finset.forall_mem_union, Finset.forall_mem_image, imp_and,
    forall_and]

end Finset
