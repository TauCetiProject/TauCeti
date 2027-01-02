/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Basic facts about Dirichlet characters

A nonprincipal character has sum zero over a full period of natural-number representatives.

Facts about when a Dirichlet character `χ` mod `N` factors through a divisor of `N`, stated for
characters valued in any `CommMonoidWithZero`, which is the generality of
`DirichletCharacter.factorsThrough_iff_ker_unitsMap` and of the conductor.

If `χ` does not factor through `d ∣ N`, then knowing a unit's reduction modulo `d` does not
determine its character value: every unit has a partner in the same fibre of `ZMod.unitsMap` on
which `χ` takes a different value. This is the form the level-lowering argument for the
conductor theorem consumes.

If the lift of `χ` to a multiple level factors through `d`, then `χ` itself factors through
`gcd (N, d)`: `changeLevel` preserves the conductor, which then divides both. This is how a
factorisation found at an auxiliary level is brought back to the level of `χ`; the arithmetic
case the descent uses is `d = L N / p` with `p ∣ N` coprime to `L`, where the gcd is `N / p`.

## Main results

* `DirichletCharacter.sum_range_eq_zero_of_ne_one`: cancellation over a full period.
* `DirichletCharacter.three_le_level_of_ne_one`: any nonprincipal character at a nonzero level has
  level at least `3`.
* `DirichletCharacter.exists_alt_unit_in_coset_with_char_separation`: character separation within
  a fibre of the reduction map.
* `DirichletCharacter.factorsThrough_of_pow_eq_one_of_forall_exists_pow_eq`: a character modulo
  `N ≠ 0` of order dividing `n` factors through `d ∣ N` if every unit that is `1` modulo `d` is an
  `n`-th power, and `DirichletCharacter.factorsThrough_of_pow_eq_one_of_primeFactors_subset`: for
  every `N`, zero included, a character modulo `N` of order dividing `n` factors through `d ∣ N` if
  `N.primeFactors ⊆ d.primeFactors` and `n` is coprime to `N / d`.
* `DirichletCharacter.sum_mul_apply_sub_eq_zero_of_isPrimitive`: if `χ ψ` is primitive, then the
  convolution `∑_x χ(x) ψ(t - x)` vanishes at every nonunit `t`.
* `DirichletCharacter.factorsThrough_gcd_of_changeLevel_factorsThrough`: a factorisation of the
  lift to a multiple level through `d` descends to a factorisation of `χ` through `gcd (N, d)`,
  and `DirichletCharacter.factorsThrough_div_of_changeLevel_factorsThrough`: its arithmetic
  specialisation, from `L N / p` to `N / p`.
* `DirichletCharacter.factorsThrough_div_iff_factorization_conductor_lt`: for a prime `p ∣ N`,
  `χ` factors through `N / p` exactly when `v_p(cond χ) < v_p(N)`.
* `DirichletCharacter.exists_eq_comp_unitsMap_of_factorsThrough`: a factorisation of
  `MulChar.ofUnitHom χ` through `d`, read back on unit homomorphisms as `χ = χ₀ ∘ unitsMap`.
* `DirichletCharacter.changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap`,
  `DirichletCharacter.eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq`,
  `DirichletCharacter.conductor_dvd_and_eq_changeLevel_primitiveCharacter_toUnitHom`:
  a unit homomorphism modulo `M ∣ N` pulling back to `χ` modulo `N`, when the conductor of
  `MulChar.ofUnitHom χ` divides `M` (which follows automatically from the pullback when `N ≠ 0`),
  is uniquely the raise of the primitive character of `χ` to level `M`, together with the
  level-zero conductor helper `DirichletCharacter.eq_zero_of_conductor_dvd_of_level_eq_zero` and the
  trivial-character specialisation
  `DirichletCharacter.changeLevel_primitiveCharacter_ofUnitHom_one_toUnitHom`.
* `DirichletCharacter.factorsThroughEquiv`: the characters at level `N` factoring through
  `d ∣ N` correspond to the characters modulo `d`.
* `DirichletCharacter.changeLevel_apply_unitsMap`: evaluate a lifted character at a unit by
  reducing the unit to the original level.
* `DirichletCharacter.changeLevel_ringHomComp`: raising the level commutes with a change of
  coefficient ring.
* `DirichletCharacter.changeLevel_natCast_of_coprime`: changing the level preserves the values
  at naturals prime to the new level, and
  `DirichletCharacter.changeLevel_ringHomComp_intCast_apply`: the value of a lifted integer-valued
  character at an integer prime to the new level, and
  `DirichletCharacter.changeLevel_ringHomComp_pow_intCast_apply`: the same for its powers.
* `DirichletCharacter.changeLevel_natCast`: the raised character is `χ` at the naturals prime to
  the new level and `0` at the others, and
  `DirichletCharacter.changeLevel_natCast_eq_ite_coprime_div`: the same with the coprimality to
  `n / d` in place of `n`, and `DirichletCharacter.changeLevel_mul_prime_natCast`: raising the
  level by a prime `p` kills the values at the multiples of `p` and keeps the others.
* `DirichletCharacter.apply_intCast_eq_of_forall_isCoprime`: characters of equal levels agreeing
  at the integers prime to the level agree at every integer.
* `DirichletCharacter.eq_changeLevel_iff_forall_isCoprime`,
  `DirichletCharacter.forall_isCoprime_changeLevel_apply_eq_iff`: a character modulo `N` is the
  lift of a character modulo `d ∣ N` iff they agree at integers prime to `N`, and agreement on
  coprime integers is invariant under lifting `N` to a nonzero multiple `M`.
* `DirichletCharacter.one_natCast`: the trivial character modulo `N` is `1` at the natural numbers
  prime to `N` and `0` at the others.
* `DirichletCharacter.apply_eq_one_of_conductor_dvd`: a character is `1` at every integer prime
  to its level and congruent to `1` modulo a multiple of its conductor.
* `DirichletCharacter.changeLevel_conductor_dvd_level_injective`,
  `DirichletCharacter.primitiveCharacter_pow_eq_one_iff`: lifting along `χ.conductor ∣ N` is
  injective at every level `N` (including `0`), so the primitive character of `χ` has order
  dividing `n` if and only if `χ` does.
* `DirichletCharacter.conductor_dvd_iff_forall_odd`: conversely, the conductor divides `d`, which
  need not divide the level, as soon as the character is `1` at every *odd* natural number prime
  to the level and congruent to `1` modulo `d`. This is how a divisibility of the conductor is
  read off the values of the Kronecker symbol at odd arguments.
* `DirichletCharacter.changeLevel_mul`: raising the levels of the factors raises their common-level
  product; `DirichletCharacter.changeLevel_mul_eq_mul_changeLevel` expresses this at any common
  multiple of the two levels. `DirichletCharacter.changeLevel_trans_mul_toUnitHom` reads raising
  a product through an intermediate level on unit homomorphisms, and
  `DirichletCharacter.coe_toUnitHom_changeLevel_mul_changeLevel` evaluates the raised product,
  as a hom on units, at `p` prime to the level.
* `DirichletCharacter.mul_apply_neg_one`: the common-level product multiplies the values at `-1`.
* `DirichletCharacter.changeLevel_apply_neg_one`,
  `DirichletCharacter.primitiveCharacter_apply_neg_one`, `DirichletCharacter.even_changeLevel_iff`:
  changing the level and passing to the primitive character preserve the value at `-1`, hence
  parity.
* `DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply`: a primitivity
  criterion at a prime-power level, obtained by comparing values on congruent units, and its
  specialisations `DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three` and
  `DirichletCharacter.conductor_eq_eight_of_apply_one_ne_apply_five`.
* `DirichletCharacter.ext_of_level_four`, `DirichletCharacter.ext_of_level_eight`: a character of
  level four is determined by its value at `3`, and one of level eight by its values at `3`
  and `5`.
* `DirichletCharacter.sq_eq_one_of_level_eight`, `DirichletCharacter.inv_eq_self_of_level_eight`:
  every unit modulo eight squares to one, so every character of level eight has order dividing two
  and is its own inverse.
* `DirichletCharacter.subsingleton_of_le_two`: at the levels `1` and `2` there is only one
  character.
* `DirichletCharacter.ne_one_of_mul_eq_one_right`: if `χ ≠ 1` and `χ.mul ψ = 1` for `ψ` of nonzero
  level, then `ψ ≠ 1`.
* `DirichletCharacter.changeLevel_ofUnitHom_pow_eq_one_iff`: a power of the zero extension of a
  unit homomorphism `χ`, raised to a nonzero level, is trivial exactly when that power of `χ` is.

## Provenance

Adapted from the AINTLIB `LeanModularForms` project (Chris Birkbeck,
`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `2baa76f74`, file
`projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean`, declaration
`exists_alt_unit_in_coset_with_char_separation` (:656). The source reaches it through an
intermediate shift form (`exists_kernel_unit_with_char_shift`, :646) and a separate
non-factorisation witness (`exists_unit_of_not_factorsThrough`, :542); each is a one-line
consequence of the other, so only this form is ported and the extraction is done inline.

`factorsThrough_div_of_changeLevel_factorsThrough` is extracted from the same project at commit
`eb9621e7bcb0ce220ad53983ec45d987cb5b9002`, file
`projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/InductiveStep.lean`: the
conductor step inside the proof of `miyake_4_6_8_factor_dichotomy`, which the source carries as
the private lemmas `conductor_dvd_of_factorsThrough`, `factorsThrough_of_conductor_dvd` and
`conductor_changeLevel` specialised to `L N / p`. Here those three are Mathlib's
`conductor_dvd_of_mem_conductorSet`, `mem_conductorSet_iff_conductor_dvd` and
`conductor_changeLevel`, so what is ported is the arithmetic of the descent — the conductor
divides `gcd (N, L N / p) = N / p` — stated once for characters valued in any
`CommMonoidWithZero`.
-/

public section

namespace DirichletCharacter

/-- On a unit, a Dirichlet character lifted to a multiple level takes its value at the reduction
of that unit to the original level. -/
theorem changeLevel_apply_unitsMap {R : Type*} [CommMonoidWithZero R] {M N : ℕ}
    (χ : DirichletCharacter R M) (hMN : M ∣ N) (a : (ZMod N)ˣ) :
    changeLevel hMN χ a = χ (ZMod.unitsMap hMN a) := by
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]

/-- Raising between positive powers of the same base evaluates by reduction on every residue. -/
theorem changeLevel_apply_castHom {R : Type*} [CommMonoidWithZero R] {p m n : ℕ}
    [NeZero m] (χ : DirichletCharacter R (p ^ m)) (h : m ≤ n) (b : ZMod (p ^ n)) :
    χ.changeLevel (pow_dvd_pow p h) b = χ (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [changeLevel_apply_unitsMap, ZMod.unitsMap_val, ZMod.castHom_apply]
  · rw [MulChar.map_nonunit _ hb, MulChar.map_nonunit]
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
    simp only [map_intCast, ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow,
      IsCoprime.pow_left_iff hm, IsCoprime.pow_left_iff (hm.trans_le h)] at hb ⊢
    exact hb

/-- At an even level, a Dirichlet character vanishes on even residue classes. -/
theorem apply_eq_zero_of_even {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (χ : DirichletCharacter R N) (hN : _root_.Even N) {a : ZMod N} (ha : _root_.Even a) :
    χ a = 0 := by
  let f := ZMod.castHom (even_iff_two_dvd.mp hN) (ZMod 2)
  have hf : f a = 0 := by
    obtain ⟨b, rfl⟩ := ha
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [map_add, ← two_mul, h2, zero_mul]
  exact χ.map_nonunit fun hu ↦ not_isUnit_zero (hf ▸ hu.map f)

/-- A nonprincipal Dirichlet character sums to zero over a full period. This weakens the target
assumptions of Mathlib's `MulChar.sum_eq_zero_of_ne_one` to any commutative semiring in which
nonzero factors cancel, via `MulChar.sum_eq_zero_of_ne_one_of_isRightCancelMulZero`. -/
theorem sum_range_eq_zero_of_ne_one {R : Type*} [CommSemiring R] [IsCancelMulZero R] {N : ℕ}
    (χ : DirichletCharacter R N) (hχ : χ ≠ 1) :
    ∑ n ∈ Finset.range N, χ n = 0 := by
  obtain rfl | _ := eq_zero_or_neZero N
  · simp
  rw [← ZMod.sum_val_eq_sum_range (fun n : ℕ ↦ χ n)]
  simpa only [ZMod.natCast_zmod_val] using MulChar.sum_eq_zero_of_ne_one_of_isRightCancelMulZero hχ

/-- A character which factors through `d` takes the same value on level-units congruent modulo
`d`. -/
theorem apply_eq_apply_of_factorsThrough {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (chi : DirichletCharacter R N) (hfac : chi.FactorsThrough d) {a b : ℤ}
    (ha : IsCoprime a N) (hb : IsCoprime b N) (hab : a % d = b % d) :
    chi a = chi b := by
  obtain ⟨hd, psi, rfl⟩ := hfac
  rw [changeLevel_eq_cast_of_dvd' psi hd ha, changeLevel_eq_cast_of_dvd' psi hd hb]
  exact congrArg psi ((ZMod.intCast_eq_intCast_iff' a b d).2 hab)

/-- **A primitivity criterion at a prime-power level.** A character of level `p ^ k` taking
different values on two level-units congruent modulo `p ^ (k - 1)` cannot factor through a proper
divisor of its level, so its conductor is the full level `p ^ k`. -/
theorem conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply {R : Type*} [CommMonoidWithZero R]
    {p k : ℕ} (hp : p.Prime) (chi : DirichletCharacter R (p ^ k)) {a b : ℤ}
    (ha : IsCoprime a (p ^ k : ℕ)) (hb : IsCoprime b (p ^ k : ℕ))
    (hab : a % (p ^ (k - 1) : ℕ) = b % (p ^ (k - 1) : ℕ)) (hdist : chi a ≠ chi b) :
    chi.conductor = p ^ k := by
  obtain ⟨j, hjk, hc⟩ := (Nat.dvd_prime_pow hp).mp chi.conductor_dvd_level
  rcases hjk.lt_or_eq with hlt | rfl
  · -- A smaller conductor divides `p ^ (k - 1)`, so `a` and `b` are congruent modulo it.
    have hdvd : chi.conductor ∣ p ^ (k - 1) := hc ▸ pow_dvd_pow p (by omega)
    exact absurd (apply_eq_apply_of_factorsThrough _ (factorsThrough_conductor chi) ha hb
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdvd) hab)) hdist
  · exact hc

/-- A character of level four which distinguishes `1` and `3` is primitive. -/
theorem conductor_eq_four_of_apply_one_ne_apply_three {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 4) (hdist : chi (1 : ℤ) ≠ chi (3 : ℤ)) :
    chi.conductor = 4 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 2) Nat.prime_two chi
    isCoprime_one_left ⟨-1, 1, by norm_num⟩ (by norm_num) hdist

/-- A character of level eight which distinguishes `1` and `5` is primitive. -/
theorem conductor_eq_eight_of_apply_one_ne_apply_five {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 8) (hdist : chi (1 : ℤ) ≠ chi (5 : ℤ)) :
    chi.conductor = 8 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 3) Nat.prime_two chi
    isCoprime_one_left ⟨5, -3, by norm_num⟩ (by norm_num) hdist

/-- Two characters of level four agreeing at `3` are equal. -/
theorem ext_of_level_four {R : Type*} [CommMonoidWithZero R] {χ ψ : DirichletCharacter R 4}
    (h3 : χ 3 = ψ 3) : χ = ψ := by
  refine MulChar.ext fun u ↦ ?_
  rcases (by decide : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3) u with h | h <;>
    rw [h]
  · simp
  · exact h3

/-- Two characters of level eight agreeing at `3` and at `5` are equal. -/
theorem ext_of_level_eight {R : Type*} [CommMonoidWithZero R]
    {χ ψ : DirichletCharacter R 8} (h3 : χ 3 = ψ 3) (h5 : χ 5 = ψ 5) :
    χ = ψ := by
  refine MulChar.ext fun u ↦ ?_
  rcases (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
    (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 3 * 5) u with h | h | h | h <;> rw [h]
  · simp
  · exact h3
  · exact h5
  · rw [map_mul, map_mul, h3, h5]

/-- Every Dirichlet character of level eight has order dividing two, because every unit
modulo eight squares to one. -/
@[simp]
theorem sq_eq_one_of_level_eight {R : Type*} [CommMonoidWithZero R]
    (χ : DirichletCharacter R 8) : χ ^ 2 = 1 := by
  refine MulChar.ext fun u ↦ ?_
  rw [MulChar.pow_apply_coe, ← map_pow, MulChar.one_apply_coe, ← Units.val_pow_eq_pow_val,
    (by decide : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1) u, Units.val_one, map_one]

/-- Every Dirichlet character of level eight is its own inverse. -/
@[simp]
theorem inv_eq_self_of_level_eight {R : Type*} [CommMonoidWithZero R]
    (χ : DirichletCharacter R 8) : χ⁻¹ = χ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, sq_eq_one_of_level_eight])

/-- Two characters of level eight multiply to the principal character exactly when they are
equal. -/
@[simp]
theorem mul_eq_one_iff_eq_of_level_eight {R : Type*} [CommMonoidWithZero R]
    {ψ ρ : DirichletCharacter R 8} : ψ * ρ = 1 ↔ ψ = ρ := by
  rw [mul_eq_one_iff_eq_inv, inv_eq_self_of_level_eight]

/-- At the levels `1` and `2` there is only one Dirichlet character, since `(ℤ/nℤ)ˣ` is trivial
there. -/
theorem subsingleton_of_le_two {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n] (hn : n ≤ 2) :
    Subsingleton (DirichletCharacter R n) := by
  have : Subsingleton (ZMod n)ˣ := by
    obtain rfl | rfl : n = 1 ∨ n = 2 := by have := NeZero.ne n; omega
    all_goals infer_instance
  exact ⟨fun χ ψ ↦ MulChar.ext fun u ↦ by rw [Subsingleton.elim u 1]; simp⟩

/-- Any nonprincipal Dirichlet character at a nonzero level has level at least `3`, since
`(ZMod 1)ˣ` and `(ZMod 2)ˣ` are trivial. -/
theorem three_le_level_of_ne_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) : 3 ≤ N := by
  by_contra! h
  exact hχ ((subsingleton_of_le_two (by omega)).elim χ 1)

/-- **Character separation within a coset.** If `χ` does not factor through `d ∣ N`, then every
unit `u` has a partner `u'` with the same reduction modulo `d` but a different character value —
so the character cannot be read off the reduction alone. -/
theorem exists_alt_unit_in_coset_with_char_separation {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    [NeZero N] {d : ℕ} (hd : d ∣ N) {χ : DirichletCharacter R N}
    (h_not_fac : ¬ χ.FactorsThrough d) (u : (ZMod N)ˣ) :
    ∃ u' : (ZMod N)ˣ,
      ZMod.unitsMap hd u' = ZMod.unitsMap hd u ∧ χ.toUnitHom u' ≠ χ.toUnitHom u := by
  rw [factorsThrough_iff_ker_unitsMap hd] at h_not_fac
  obtain ⟨v, hv_ker, hv_chi⟩ := not_le_iff_exists_mem_notMem.mp h_not_fac
  have hv_ker' : ZMod.unitsMap hd v = 1 := MonoidHom.mem_ker.mp hv_ker
  have hv_chi' : χ.toUnitHom v ≠ 1 := hv_chi ∘ MonoidHom.mem_ker.mpr
  exact ⟨u * v, by rw [map_mul, hv_ker', mul_one],
    by rw [map_mul, Ne, mul_eq_left]; exact hv_chi'⟩

/-- **Descent along a reduction whose kernel consists of `n`-th powers.** Let `d ∣ N` with `N ≠ 0`,
and let every unit modulo `N` that is `1` modulo `d` be the `n`-th power of a unit. Then every
character modulo `N` with trivial `n`-th power factors through `d`. -/
theorem factorsThrough_of_pow_eq_one_of_forall_exists_pow_eq {R : Type*} [CommMonoidWithZero R]
    {N d n : ℕ} [NeZero N] (hd : d ∣ N) {χ : DirichletCharacter R N} (hχ : χ ^ n = 1)
    (h : ∀ u : (ZMod N)ˣ, ZMod.unitsMap hd u = 1 → ∃ v : (ZMod N)ˣ, v ^ n = u) :
    χ.FactorsThrough d := by
  refine (factorsThrough_iff_ker_unitsMap hd).mpr fun u hu ↦ ?_
  obtain ⟨v, rfl⟩ := h u (MonoidHom.mem_ker.mp hu)
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [MulChar.coe_toUnitHom, Units.val_one, Units.val_pow_eq_pow_val]
  exact MulChar.apply_pow_eq_one_of_pow_eq_one hχ v.isUnit

/-- **Descent of a character of order prime to `N / d`.** Let `d ∣ N` with
`N.primeFactors ⊆ d.primeFactors`, and let `n` be coprime to `N / d`. Then every character modulo
`N` with trivial `n`-th power factors through `d`: the units that are `1` modulo `d` are `n`-th
powers. For `N = 0` the inclusion is automatic, `n = 1`, and the character is trivial. -/
theorem factorsThrough_of_pow_eq_one_of_primeFactors_subset {R : Type*} [CommMonoidWithZero R]
    {N d n : ℕ} (hd : d ∣ N) (hs : N.primeFactors ⊆ d.primeFactors) (hn : n.Coprime (N / d))
    {χ : DirichletCharacter R N} (hχ : χ ^ n = 1) : χ.FactorsThrough d := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl := (Nat.coprime_zero_right n).1 (by rwa [Nat.zero_div] at hn)
    rw [pow_one] at hχ
    exact ⟨hd, 1, by rw [hχ, changeLevel_one]⟩
  have : NeZero N := ⟨hN⟩
  exact factorsThrough_of_pow_eq_one_of_forall_exists_pow_eq hd hχ fun u hu ↦
    (ZMod.existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset hs hn hu).exists.imp
      fun _ hv ↦ hv.2

/-- If `χ ψ` is primitive, then the convolution `∑_x χ(x) ψ(t - x)` vanishes at every nonunit
`t`. The values lie in any commutative semiring in which nonzero factors cancel. -/
theorem sum_mul_apply_sub_eq_zero_of_isPrimitive {R : Type*} [CommSemiring R]
    [IsCancelMulZero R] {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter R N}
    (h : (χ * ψ).IsPrimitive) {t : ZMod N} (ht : ¬IsUnit t) : ∑ x, χ x * ψ (t - x) = 0 := by
  -- A unit `u ≡ 1` modulo `N / gcd(t, N)` fixes `t`, so the convolution at `t` is `(χ ψ)(u)`
  -- times itself, and primitivity gives such a `u` with `(χ ψ)(u) ≠ 1`.
  set g := t.val.gcd N
  have hg : g ∣ N := Nat.gcd_dvd_right _ _
  have hd : N / g ∣ N := Nat.div_dvd_of_dvd hg
  have hg1 : 1 < g := by
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
    have hg1 : g ≠ 1 := fun h1 ↦ ht <| by
      rw [← ZMod.natCast_zmod_val t]
      exact (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_iff_gcd_eq_one.mpr h1)
    omega
  -- The conductor `N` of `χ ψ` does not divide `N / g`, a positive number less than `N`.
  have hnf : ¬(χ * ψ).FactorsThrough (N / g) := fun hf ↦ by
    have hdvd := conductor_dvd_of_mem_conductorSet _ ((mem_conductorSet_iff _).mpr hf)
    rw [(isPrimitive_def _).mp h] at hdvd
    exact (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hg) (by omega)).ne'
      (Nat.eq_zero_of_dvd_of_lt hdvd (Nat.div_lt_self (NeZero.pos N) hg1))
  obtain ⟨u, hu1, hχψu1⟩ := exists_alt_unit_in_coset_with_char_separation hd hnf 1
  have hu : u ∈ (ZMod.unitsMap hd).ker := MonoidHom.mem_ker.2 (hu1.trans (map_one _))
  rw [map_one] at hχψu1
  have hχψu : (χ * ψ) (u : ZMod N) ≠ 1 := fun h ↦
    hχψu1 (Units.ext (by rw [MulChar.coe_toUnitHom, h, Units.val_one]))
  -- The convolution at `t = u t` is `(χ ψ)(u)` times the convolution at `t`.
  refine eq_zero_of_mul_eq_self_left hχψu ?_
  rw [← MulChar.sum_mul_apply_mul_sub_eq, ZMod.unit_mul_eq_self_of_mem_ker_unitsMap hu]

/-- **A factorisation found at a multiple level descends to the gcd.** If the lift of `ψ` mod `N`
to a multiple level `M` factors through `d`, then `ψ` factors through `gcd (N, d)`:
`changeLevel` preserves the conductor, which then divides both the level `N` and `d`. -/
theorem factorsThrough_gcd_of_changeLevel_factorsThrough {R : Type*} [CommMonoidWithZero R]
    {N M d : ℕ} [NeZero M] (hNM : N ∣ M) {ψ : DirichletCharacter R N}
    (hfac : (changeLevel hNM ψ).FactorsThrough d) : ψ.FactorsThrough (Nat.gcd N d) := by
  have : NeZero N := ⟨fun hN ↦ NeZero.ne M (Nat.eq_zero_of_zero_dvd (hN ▸ hNM))⟩
  have hc : ψ.conductor ∣ d := by
    have := conductor_dvd_of_mem_conductorSet _ hfac
    rwa [conductor_changeLevel] at this
  exact (mem_conductorSet_iff_conductor_dvd _ (Nat.gcd_dvd_left N d)).mpr
    (Nat.dvd_gcd ψ.conductor_dvd_level hc)

/-- **A factorisation found at an auxiliary level descends.** If the lift of `ψ` mod `N` to level
`L N` factors through `L N / p`, for `p ∣ N` coprime to `L`, then `ψ` factors through `N / p`.
This is `factorsThrough_gcd_of_changeLevel_factorsThrough` at the gcd
`gcd (N, L N / p) = gcd (p, L) · (N / p) = N / p`. -/
theorem factorsThrough_div_of_changeLevel_factorsThrough {R : Type*} [CommMonoidWithZero R]
    {N p L : ℕ} (hpN : p ∣ N) (hpL : Nat.Coprime p L)
    {ψ : DirichletCharacter R N}
    (hfac : (changeLevel (Nat.dvd_mul_left N L) ψ).FactorsThrough (L * N / p)) :
    ψ.FactorsThrough (N / p) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using FactorsThrough.same_level ψ
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [Nat.coprime_zero_right] at hpL
    subst hpL
    simpa using FactorsThrough.same_level ψ
  have : NeZero (L * N) := ⟨(Nat.mul_pos hL hN).ne'⟩
  have hgcd : Nat.gcd N (L * N / p) = N / p := by
    rw [Nat.mul_div_assoc L hpN]
    calc Nat.gcd N (L * (N / p)) = Nat.gcd (p * (N / p)) (L * (N / p)) := by
          rw [Nat.mul_div_cancel' hpN]
      _ = Nat.gcd p L * (N / p) := Nat.gcd_mul_right p (N / p) L
      _ = N / p := by rw [hpL.gcd_eq_one, one_mul]
  rw [← hgcd]
  exact factorsThrough_gcd_of_changeLevel_factorsThrough _ hfac

/-- **A factorisation, read on unit homomorphisms.** If the Dirichlet character
`MulChar.ofUnitHom χ` factors through `d ∣ N`, the unit homomorphism `χ` is itself a composition
`χ₀ ∘ ZMod.unitsMap` with a unit homomorphism modulo `d` — the form in which a lowered
nebentypus is consumed, by the descent lemmas of `Newforms/Descent` and by the Main Lemma's
induction. -/
theorem exists_eq_comp_unitsMap_of_factorsThrough {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (hd : d ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    (hfac : FactorsThrough (MulChar.ofUnitHom χ : DirichletCharacter R N) d) :
    ∃ χ₀ : (ZMod d)ˣ →* Rˣ, χ = χ₀.comp (ZMod.unitsMap hd) := by
  refine ⟨hfac.χ₀.toUnitHom, ?_⟩
  have h := congrArg MulChar.toUnitHom hfac.eq_changeLevel
  rw [changeLevel_toUnitHom] at h
  simpa using h

/-- Raising the primitive character of `MulChar.ofUnitHom χ` to an intermediate divisor `M ∣ N`
divisible by its conductor and pulling back along `ZMod.unitsMap` recovers `χ`. -/
theorem changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ} (hMN : M ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    ((changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom).comp
        (ZMod.unitsMap hMN) = χ := by
  rw [← changeLevel_toUnitHom, ← changeLevel_trans, changeLevel_primitiveCharacter,
    MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]

/-- If a Dirichlet character of level `0` has conductor dividing `M`, then `M = 0`, since its
conductor is `0`. -/
theorem eq_zero_of_conductor_dvd_of_level_eq_zero {R : Type*} [CommMonoidWithZero R] {N M : ℕ}
    (χ : DirichletCharacter R N) (hN : N = 0) (h : χ.conductor ∣ M) : M = 0 :=
  Nat.eq_zero_of_zero_dvd ((conductor_eq_zero_iff_level_eq_zero (χ := χ)).mpr hN ▸ h)

/-- At an intermediate divisor `M ∣ N` divisible by the conductor of `MulChar.ofUnitHom χ`, a unit
homomorphism `ψ` modulo `M` that pulls back to `χ` modulo `N` equals the raise of the primitive
character of `χ` to level `M`. -/
theorem eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ} (hMN : M ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    {ψ : (ZMod M)ˣ →* Rˣ} (hψ : ψ.comp (ZMod.unitsMap hMN) = χ)
    (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    ψ = (changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom := by
  have hsurj : Function.Surjective (ZMod.unitsMap hMN) := by
    obtain rfl | _ := eq_zero_or_neZero N
    · obtain rfl := eq_zero_of_conductor_dvd_of_level_eq_zero (MulChar.ofUnitHom χ) rfl hc
      simpa only [ZMod.unitsMap_self, MonoidHom.coe_id] using Function.surjective_id
    · exact ZMod.unitsMap_surjective hMN
  exact (MonoidHom.cancel_right hsurj).mp <| by
    rw [hψ, changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap hMN hc]

/-- If a unit homomorphism `ψ` modulo `M ∣ N` (`N ≠ 0`) pulls back to `χ` modulo `N`, then the
conductor of `MulChar.ofUnitHom χ` divides `M` and `ψ` is the raise of the primitive character of
`χ` to level `M`. -/
theorem conductor_dvd_and_eq_changeLevel_primitiveCharacter_toUnitHom
    {R : Type*} [CommMonoidWithZero R] {N M : ℕ} [NeZero N] (hMN : M ∣ N)
    {χ : (ZMod N)ˣ →* Rˣ} {ψ : (ZMod M)ˣ →* Rˣ} (hψ : ψ.comp (ZMod.unitsMap hMN) = χ) :
    ∃ hc : conductor (MulChar.ofUnitHom χ) ∣ M,
      ψ = (changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom := by
  have hc : conductor (MulChar.ofUnitHom χ) ∣ M :=
    conductor_dvd_of_mem_conductorSet _ <| by
      simpa only [mem_conductorSet_iff, changeLevel_def, MulChar.toUnitHom_eq,
        MulChar.ofUnitHom_eq, Equiv.apply_symm_apply, ← hψ] using
        changeLevel_factorsThrough (MulChar.ofUnitHom ψ) hMN
  exact ⟨hc, eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq hMN hψ hc⟩

/-- Raising the primitive character of the trivial unit homomorphism `1` to any level `M`
divisible by its conductor gives the trivial unit homomorphism `1`. -/
theorem changeLevel_primitiveCharacter_ofUnitHom_one_toUnitHom {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ}
    (hdvd : conductor (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* Rˣ)) ∣ M) :
    (changeLevel hdvd (primitiveCharacter (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* Rˣ)))).toUnitHom =
      1 := by
  revert hdvd
  rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_one]
  intro hdvd
  obtain rfl | _ := eq_zero_or_neZero N
  · obtain rfl := (1 : DirichletCharacter R 0).eq_zero_of_conductor_dvd_of_level_eq_zero rfl hdvd
    rw [changeLevel_primitiveCharacter, MulChar.toUnitHom_one]
  · rw [primitiveCharacter_one, changeLevel_one, MulChar.toUnitHom_one]

/-- **Characters factoring through a divisor.** For `d ∣ N`, the Dirichlet characters at level
`N` which factor through `d` are exactly the raises of the characters modulo `d`:
`FactorsThrough.χ₀` and `changeLevel` are inverse bijections. -/
noncomputable def factorsThroughEquiv {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    [NeZero N] (h : d ∣ N) :
    {χ : DirichletCharacter R N // χ.FactorsThrough d} ≃ DirichletCharacter R d where
  toFun χ := χ.property.χ₀
  invFun ψ := ⟨changeLevel h ψ, changeLevel_factorsThrough ψ h⟩
  left_inv χ := Subtype.ext χ.property.eq_changeLevel.symm
  right_inv ψ := (changeLevel_injective h (changeLevel_factorsThrough ψ h).eq_changeLevel).symm

/-- `factorsThroughEquiv` sends a character to the character modulo `d` it factors through. -/
@[simp]
theorem factorsThroughEquiv_apply {R : Type*} [CommMonoidWithZero R] {N d : ℕ} [NeZero N]
    (h : d ∣ N) (χ : {χ : DirichletCharacter R N // χ.FactorsThrough d}) :
    factorsThroughEquiv h χ = χ.property.χ₀ :=
  (rfl)

/-- The inverse of `factorsThroughEquiv` raises a character modulo `d` to level `N`. -/
@[simp]
theorem coe_factorsThroughEquiv_symm_apply {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    [NeZero N] (h : d ∣ N) (ψ : DirichletCharacter R d) :
    ((factorsThroughEquiv h).symm ψ : DirichletCharacter R N) = changeLevel h ψ :=
  (rfl)

/-- For a prime `p ∣ N`, a character modulo `N` is defined modulo `N / p` exactly when the
exponent of `p` in its conductor is smaller than the exponent of `p` in `N`. -/
theorem factorsThrough_div_iff_factorization_conductor_lt {R : Type*} [CommMonoidWithZero R]
    {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (χ : DirichletCharacter R N) :
    χ.FactorsThrough (N / p) ↔ χ.conductor.factorization p < N.factorization p := by
  have hNp : N / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos).ne'
  have hle := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero (NeZero.ne N)).mpr
    χ.conductor_dvd_level
  have hpos := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
  rw [← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd χ (Nat.div_dvd_of_dvd hpN),
    ← Nat.factorization_le_iff_dvd χ.conductor_ne_zero hNp, Nat.factorization_div hpN,
    hp.factorization, Finsupp.le_def]
  refine ⟨fun h ↦ ?_, fun h q ↦ ?_⟩
  · have := h p
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
    omega
  · rcases eq_or_ne q p with rfl | hq
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simpa [Finsupp.single_eq_of_ne hq] using hle q

/-- Raising the level of a Dirichlet character does not change its value at a natural number
prime to the new level. -/
theorem changeLevel_natCast_of_coprime {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) {m : ℕ} (hm : m.Coprime n) : changeLevel h χ m = χ m := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := (m : ℤ)) (Nat.isCoprime_iff_coprime.mpr hm)

/-- Raising the level of a Dirichlet character commutes with changing its coefficient ring. -/
theorem changeLevel_ringHomComp {R R' : Type*} [CommRing R] [CommRing R'] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) (f : R →+* R') :
    changeLevel h (χ.ringHomComp f) = (changeLevel h χ).ringHomComp f := by
  ext u
  simp [changeLevel_eq_cast_of_dvd]

/-- The value of a Dirichlet character raised from level `d` to level `n` at a natural number:
`χ m` when `m` is prime to `n`, and `0` otherwise. -/
theorem changeLevel_natCast {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) (m : ℕ) :
    changeLevel h χ m = if m.Coprime n then χ m else 0 := by
  split_ifs with hm
  · exact changeLevel_natCast_of_coprime h χ hm
  · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m n).mp hm)

/-- The value of a Dirichlet character raised from level `d` to level `n` at a natural number:
`χ m` when `m` is prime to `n / d`, and `0` otherwise. -/
theorem changeLevel_natCast_eq_ite_coprime_div {R : Type*} [CommMonoidWithZero R] {d n : ℕ}
    (h : d ∣ n) (χ : DirichletCharacter R d) (m : ℕ) :
    changeLevel h χ m = if m.Coprime (n / d) then χ m else 0 := by
  -- At `m` prime to `n / d` but not to `n`, `m` is not prime to `d`, so `χ m = 0` already.
  rw [changeLevel_natCast]
  split_ifs with hmn hm hm
  · rfl
  · exact absurd (hmn.coprime_dvd_right (Nat.div_dvd_of_dvd h)) hm
  · refine (χ.map_nonunit fun hu ↦ hmn ?_).symm
    rw [← Nat.mul_div_cancel' h]
    exact Nat.Coprime.mul_right ((ZMod.isUnit_iff_coprime m d).mp hu) hm
  · rfl

/-- Raising the level of a Dirichlet character from `M` to `M * p`, for a prime `p`, kills its
values at the multiples of `p` and keeps the others: the new character is `0` at `n` when
`p ∣ n` and `χ n` otherwise. When `p ∣ M` nothing changes, `χ` already vanishing at the multiples
of `p`. -/
theorem changeLevel_mul_prime_natCast {R : Type*} [CommMonoidWithZero R] {M p : ℕ}
    (hp : p.Prime) (χ : DirichletCharacter R M) (n : ℕ) :
    changeLevel (dvd_mul_right M p) χ n = if p ∣ n then 0 else χ n := by
  have hnp : n.Coprime p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  by_cases hpn : p ∣ n
  · simp [changeLevel_natCast, Nat.coprime_mul_iff_right, hnp, hpn]
  · by_cases hnM : n.Coprime M
    · simp [changeLevel_natCast, Nat.coprime_mul_iff_right, hnp, hpn, hnM]
    · simpa [changeLevel_natCast, Nat.coprime_mul_iff_right, hpn, hnM] using
        (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n M).mp hnM)).symm

/-- The value of a lifted integer-valued character at an integer coprime to the level. -/
theorem changeLevel_ringHomComp_intCast_apply {R : Type*} [CommRing R] {d N : ℕ} (h : d ∣ N)
    (ψ : DirichletCharacter ℤ d) {n : ℤ} (hn : IsCoprime n N) :
    changeLevel h (ψ.ringHomComp (Int.castRingHom R)) n = ψ n := by
  rw [changeLevel_eq_cast_of_dvd' _ h hn, MulChar.ringHomComp_apply, eq_intCast]

/-- The powers of a lifted integer-valued character at an integer coprime to the level: the
value of the `m`-th power is the `m`-th power of the original value. -/
theorem changeLevel_ringHomComp_pow_intCast_apply {R : Type*} [CommRing R] {d N : ℕ}
    (h : d ∣ N) (ψ : DirichletCharacter ℤ d) (m : ℕ) {n : ℤ} (hn : IsCoprime n N) :
    (changeLevel h (ψ.ringHomComp (Int.castRingHom R)) ^ m) n = (ψ n : R) ^ m := by
  rw [← ZMod.coe_unitOfIsCoprime _ hn, MulChar.pow_apply_coe, ZMod.coe_unitOfIsCoprime,
    changeLevel_ringHomComp_intCast_apply h ψ hn]

/-- Two Dirichlet characters of equal levels that agree at the integers prime to the level agree
at every integer, since both vanish at the others. The levels are equal natural numbers, not
necessarily the same expression, so characters indexed by different formulas for one level can be
compared. -/
theorem apply_intCast_eq_of_forall_isCoprime {R : Type*} [CommMonoidWithZero R] {N M : ℕ}
    {χ : DirichletCharacter R N} {ψ : DirichletCharacter R M} (hNM : N = M)
    (h : ∀ n : ℤ, IsCoprime n N → χ n = ψ n) (n : ℤ) : χ n = ψ n := by
  by_cases hn : IsCoprime n N
  · exact h n hn
  · subst hNM
    rw [χ.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]),
      ψ.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm])]

/-- A Dirichlet character modulo `N` is the lift of a character modulo `d ∣ N` if and only if they
agree at every integer coprime to `N`. -/
theorem eq_changeLevel_iff_forall_isCoprime {R : Type*} [CommMonoidWithZero R] {d N : ℕ}
    (h : d ∣ N) (χ : DirichletCharacter R N) (ψ : DirichletCharacter R d) :
    χ = changeLevel h ψ ↔ ∀ n : ℤ, IsCoprime n N → χ n = ψ n := by
  refine ⟨fun hχ n hn ↦ hχ ▸ changeLevel_eq_cast_of_dvd' ψ h hn, fun hval ↦ MulChar.ext fun u ↦ ?_⟩
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (u : ZMod N)
  have hcop : IsCoprime n N := by
    rw [isCoprime_comm, ← ZMod.isUnit_intCast_iff_isCoprime, hn]
    exact u.isUnit
  rw [← hn, changeLevel_eq_cast_of_dvd' ψ h hcop, hval n hcop]

/-- For `d ∣ N ∣ M` with `M ≠ 0`, a character `χ` modulo `N` agrees with a character `ψ` modulo `d`
at every integer coprime to `N` if and only if its lift to level `M` agrees with `ψ` at every
integer coprime to `M`. -/
theorem forall_isCoprime_changeLevel_apply_eq_iff {R : Type*} [CommMonoidWithZero R]
    {d N M : ℕ} [NeZero M] (hd : d ∣ N) (h : N ∣ M)
    (χ : DirichletCharacter R N) (ψ : DirichletCharacter R d) :
    (∀ n : ℤ, IsCoprime n M → changeLevel h χ n = ψ n) ↔
      (∀ n : ℤ, IsCoprime n N → χ n = ψ n) := by
  rw [← eq_changeLevel_iff_forall_isCoprime (hd.trans h),
    ← eq_changeLevel_iff_forall_isCoprime hd,
    changeLevel_trans _ hd h, (changeLevel_injective h).eq_iff]

/-- **The trivial character at a natural number.** The trivial character modulo `N` is `1` at the
natural numbers prime to `N` and `0` at the others. -/
theorem one_natCast {R : Type*} [CommMonoidWithZero R] {N : ℕ} (n : ℕ) :
    (1 : DirichletCharacter R N) n = if n.Coprime N then 1 else 0 := by
  split_ifs with hn
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hn)
  · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n N).mp hn)

/-- The product character at the least common multiple of the levels is the pointwise product
on natural numbers, including the nonunits. -/
@[simp] theorem mul_natCast {R : Type*} [CommMonoidWithZero R] {M N : ℕ}
    (χ : DirichletCharacter R M) (ψ : DirichletCharacter R N) (n : ℕ) :
    χ.mul ψ n = χ n * ψ n := by
  by_cases hn : n.Coprime (Nat.lcm M N)
  · rw [DirichletCharacter.mul, MulChar.mul_apply,
      changeLevel_natCast_of_coprime _ _ hn, changeLevel_natCast_of_coprime _ _ hn]
  · have hzero : χ.mul ψ n = 0 :=
      (χ.mul ψ).map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
    rw [hzero]
    have hbad : ¬ n.Coprime M ∨ ¬ n.Coprime N := by
      by_contra! h
      exact hn ((h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul M N))
    rcases hbad with h | h
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

/-- **A character is trivial modulo a multiple of its conductor.** If the conductor of `χ`
divides `d`, then `χ a = 1` for every integer `a` prime to the level with `a ≡ 1 (mod d)`. The
divisor `d` need not divide the level. -/
theorem apply_eq_one_of_conductor_dvd {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (χ : DirichletCharacter R N) (hd : χ.conductor ∣ d) {a : ℤ} (ha : IsCoprime a N)
    (had : a ≡ 1 [ZMOD d]) : χ a = 1 := by
  rw [← primitiveCharacter_apply_of_isCoprime χ ha,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (had.of_dvd (Int.natCast_dvd_natCast.mpr hd)),
    Int.cast_one, map_one]

/-- Lifting along `χ.conductor ∣ N` is injective at every level `N`, including `N = 0` where
`χ.conductor = 0` and `changeLevel` is the identity. -/
theorem changeLevel_conductor_dvd_level_injective {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (χ : DirichletCharacter R N) :
    Function.Injective (changeLevel (R := R) χ.conductor_dvd_level) := by
  obtain rfl | _ := eq_zero_or_neZero N
  · exact fun ψ₁ ψ₂ h ↦ by
      have aux {d : ℕ} (hd : d ∣ 0) (hd0 : d = 0) {φ₁ φ₂ : DirichletCharacter R d}
          (hφ : changeLevel hd φ₁ = changeLevel hd φ₂) : φ₁ = φ₂ := by
        subst hd0
        simpa only [changeLevel_self] using hφ
      exact aux χ.conductor_dvd_level (conductor_eq_zero_iff_level_eq_zero.mpr rfl) h
  · exact changeLevel_injective χ.conductor_dvd_level

/-- The primitive character of a Dirichlet character has order dividing `n` if and only if the
character itself has order dividing `n`. -/
@[simp]
theorem primitiveCharacter_pow_eq_one_iff {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (χ : DirichletCharacter R N) (n : ℕ) :
    χ.primitiveCharacter ^ n = 1 ↔ χ ^ n = 1 := by
  rw [← χ.changeLevel_conductor_dvd_level_injective.eq_iff, map_pow,
    changeLevel_primitiveCharacter, map_one]

/-- **The conductor, read on odd representatives.** The conductor of `χ` divides `d` exactly
when `χ a = 1` for every odd natural number `a` prime to the level `N` with `a ≡ 1 (mod d)`.
The divisor `d` need not divide `N`. Testing only odd `a` is what makes the criterion usable for
the Kronecker symbol, which agrees with the Jacobi symbol only at odd arguments. -/
theorem conductor_dvd_iff_forall_odd {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) {d : ℕ} :
    χ.conductor ∣ d ↔ ∀ a : ℕ, _root_.Odd a → a.Coprime N → a ≡ 1 [MOD d] → χ a = 1 := by
  refine ⟨fun hd a _ haN had ↦ ?_, fun h ↦ ?_⟩
  · simpa using χ.apply_eq_one_of_conductor_dvd hd (Nat.isCoprime_iff_coprime.mpr haN)
      (Int.natCast_modEq_iff.mpr had)
  rcases eq_or_ne d 0 with rfl | hd
  · exact dvd_zero _
  -- The factorisation through `d` is found at the level `N * d`, where every unit congruent to
  -- `1` modulo `d` is the class of an odd natural number; it descends to `χ` because
  -- `changeLevel` preserves the conductor.
  have : NeZero (N * d) := ⟨mul_ne_zero (NeZero.ne N) hd⟩
  have hfac : (changeLevel (dvd_mul_right N d) χ).FactorsThrough d := by
    refine (factorsThrough_iff_ker_unitsMap (dvd_mul_left d N)).mpr fun u hu ↦ ?_
    obtain ⟨a, ha, hao, rfl⟩ := ZMod.exists_odd_unitOfCoprime_eq u
    have had : a ≡ 1 [MOD d] := by
      simpa [Units.ext_iff, ← ZMod.natCast_eq_natCast_iff] using hu
    simpa [Units.ext_iff, changeLevel_natCast_of_coprime _ _ ha] using
      h a hao (ha.coprime_dvd_right (dvd_mul_right N d)) had
  simpa [conductor_changeLevel] using conductor_dvd_of_mem_conductorSet _ hfac

/-- Forming the product at raised levels agrees with raising the original common-level product. -/
theorem changeLevel_mul {R : Type*} [CommMonoidWithZero R] {m n m' n' : ℕ}
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n) (hm : m ∣ m') (hn : n ∣ n') :
    (χ.mul ψ).changeLevel (Nat.lcm_dvd (hm.trans (Nat.dvd_lcm_left m' n'))
      (hn.trans (Nat.dvd_lcm_right m' n'))) = (χ.changeLevel hm).mul (ψ.changeLevel hn) := by
  simp only [DirichletCharacter.mul, MonoidHom.map_mul, ← changeLevel_trans]

/-- At a common multiple of the two levels, raising the common-level product agrees with
multiplying the two raised characters. -/
theorem changeLevel_mul_eq_mul_changeLevel {R : Type*} [CommMonoidWithZero R] {m n k : ℕ}
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n) (hm : m ∣ k) (hn : n ∣ k) :
    (χ.mul ψ).changeLevel (Nat.lcm_dvd hm hn) = χ.changeLevel hm * ψ.changeLevel hn := by
  simp only [DirichletCharacter.mul, MonoidHom.map_mul, ← changeLevel_trans]

/-- **Raising a product through an intermediate level.** If `a ∣ m`, `b ∣ m` and `m ∣ n`, the
product of `χ₁` and `χ₂` raised directly to level `n` is, on units, their product raised to
level `m` composed with the reduction `(ZMod n)ˣ → (ZMod m)ˣ`. -/
theorem changeLevel_trans_mul_toUnitHom {R : Type*} [CommMonoidWithZero R] {a b m n : ℕ}
    (χ₁ : DirichletCharacter R a) (χ₂ : DirichletCharacter R b) (h₁ : a ∣ m) (h₂ : b ∣ m)
    (h : m ∣ n) :
    (changeLevel (h₁.trans h) χ₁ * changeLevel (h₂.trans h) χ₂).toUnitHom =
      (changeLevel h₁ χ₁ * changeLevel h₂ χ₂).toUnitHom.comp (ZMod.unitsMap h) := by
  rw [changeLevel_trans χ₁ h₁ h, changeLevel_trans χ₂ h₂ h, ← map_mul, changeLevel_toUnitHom]

/-- At `p` prime to a common multiple `N` of the levels, the product `ψ φ` of two Dirichlet
characters raised to level `N`, as a hom on units, takes the value `ψ(p) φ(p)`. -/
theorem coe_toUnitHom_changeLevel_mul_changeLevel {R : Type*} [CommMonoidWithZero R]
    {u v N p : ℕ} (psi : DirichletCharacter R u) (phi : DirichletCharacter R v) (hu : u ∣ N)
    (hv : v ∣ N) (hp : p.Coprime N) :
    (((psi.changeLevel hu * phi.changeLevel hv).toUnitHom (ZMod.unitOfCoprime p hp) : Rˣ) : R) =
      psi p * phi p := by
  rw [MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime, MulChar.mul_apply,
    changeLevel_natCast_of_coprime hu psi hp, changeLevel_natCast_of_coprime hv phi hp]

/-- Raising the level of a Dirichlet character does not change its value at `-1`. -/
@[simp]
theorem changeLevel_apply_neg_one {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) : changeLevel h χ (-1) = χ (-1) := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := -1) (IsCoprime.neg_left isCoprime_one_left)

/-- The common-level product takes the product of the two values at `−1`, the unit testing
parity. -/
@[simp] theorem mul_apply_neg_one {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n) :
    (χ.mul ψ) (-1) = χ (-1) * ψ (-1) := by
  simp only [DirichletCharacter.mul, MulChar.mul_apply, changeLevel_apply_neg_one]

/-- Passing to the primitive character of a Dirichlet character does not change its value at
`-1`. -/
@[simp]
theorem primitiveCharacter_apply_neg_one {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    (χ : DirichletCharacter R n) : χ.primitiveCharacter (-1) = χ (-1) := by
  simpa using primitiveCharacter_apply_of_isCoprime χ (a := -1)
    (IsCoprime.neg_left isCoprime_one_left)

/-- **Changing the level preserves parity**: the value at `-1` of a Dirichlet character is the
value at `-1` of its lift to any multiple level. -/
@[simp]
theorem even_changeLevel_iff {S : Type*} [CommRing S] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter S d) : (changeLevel h χ).Even ↔ χ.Even := by
  rw [Even, Even, changeLevel_apply_neg_one]

/-- An odd Dirichlet character is nonprincipal when `2 ≠ 0` in the coefficient ring. -/
theorem Odd.ne_one {S : Type*} [CommRing S] [NeZero (2 : S)] {n : ℕ}
    {χ : DirichletCharacter S n} (hχ : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  exact hχ.not_even _ even_one

/-- If `χ` is nonprincipal and `χ.mul ψ = 1` for `ψ` of nonzero level `N`, then `ψ` is
nonprincipal. -/
theorem ne_one_of_mul_eq_one_right {R : Type*} [CommMonoidWithZero R] {M N : ℕ} [NeZero N]
    {χ : DirichletCharacter R M} {ψ : DirichletCharacter R N}
    (hχ : χ ≠ 1) (hχψ : χ.mul ψ = 1) : ψ ≠ 1 := by
  rintro rfl
  rcases eq_or_ne M 0 with rfl | hM
  · have h := congrArg (changeLevel (dvd_zero _)) hχψ
    simp only [DirichletCharacter.mul, map_one, mul_one, ← changeLevel_trans, changeLevel_self] at h
    exact hχ h
  · have : NeZero (M.lcm N) := ⟨Nat.lcm_ne_zero hM (NeZero.ne N)⟩
    rw [DirichletCharacter.mul, map_one, mul_one, changeLevel_eq_one_iff] at hχψ
    exact hχ hχψ

/-- A power of the zero extension of a unit homomorphism `χ : (ZMod N)ˣ →* Rˣ`, raised to a
nonzero level `Q`, is trivial exactly when the same power of `χ` is trivial. -/
theorem changeLevel_ofUnitHom_pow_eq_one_iff {R : Type*} [CommMonoidWithZero R] {N Q : ℕ}
    [NeZero Q] (hN : N ∣ Q) {χ : (ZMod N)ˣ →* Rˣ} {n : ℕ} :
    changeLevel hN (MulChar.ofUnitHom χ) ^ n = 1 ↔ χ ^ n = 1 := by
  rw [← map_pow, changeLevel_eq_one_iff, MulChar.ofUnitHom_eq,
    ← MulChar.mulEquivToUnitHom_symm_apply, ← map_pow, MulEquiv.map_eq_one_iff]

end DirichletCharacter
