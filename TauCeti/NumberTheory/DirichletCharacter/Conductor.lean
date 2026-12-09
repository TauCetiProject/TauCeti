/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Dirichlet character conductors

Inversion preserves primitivity, and a primitive character is trivial exactly at level one;
accordingly `χ.primitiveCharacter = 1 ↔ χ = 1`, while `χ.primitiveCharacter` vanishes at every
prime dividing `χ.conductor`. Writing `n = p ^ k * m` with `p` prime and `¬ p ∣ m`, a character
modulo `n` factors through `m` iff `p` does not divide its conductor; at prime-power level `p ^ k`,
`p ∣ χ.conductor ↔ χ ≠ 1`, so every nonprincipal character of prime level is primitive.

An injective change of coefficient ring preserves factorization through a lower level, hence the
conductor and primitivity of a Dirichlet character. The conductor of a product of Dirichlet
characters with pairwise coprime conductors is the product of their conductors. A character can be
cancelled by multiplying by a character of a prescribed level exactly when its conductor divides
that level. If twisting `χ` by `ψ` makes it factor through a level `m` coprime to the conductor of
`ψ`, the conductor of `χ` splits as its part dividing `m` times the conductor of `ψ`.

For characters `χ` modulo `n` and `ψ` modulo `m` of different levels, Mathlib's
`DirichletCharacter.mul` is their product `χψ` at the common modulus `lcm(n, m)`. Since `χ` is
`χψ · ψ⁻¹` there, the conductor of `χ` divides the lcm of the conductors of `χψ` and `ψ`. So at a
level `L` divisible by `m²`, the conditions `m · cond(χ) ∣ L` and `m · cond(χψ) ∣ L` agree: they
are the two forms in which the level of the twist of a modular form of nebentypus `χ` by `ψ` can
be written (Atkin–Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*, Invent. Math.
48 (1978), Theorem 3.1).

## Main results

* `DirichletCharacter.instNeZeroConductor`: `NeZero χ.conductor` when `[NeZero n]`.
* `DirichletCharacter.IsPrimitive.eq_one_iff`, `DirichletCharacter.primitiveCharacter_eq_one_iff`:
  a primitive character at nonzero level is principal iff the level is `1`, and
  `χ.primitiveCharacter = 1 ↔ χ = 1`.
* `DirichletCharacter.three_le_conductor_of_ne_one`, `DirichletCharacter.conductor_le_level`: a
  nonprincipal character at a nonzero level has conductor at least `3`, and the conductor is at
  most a nonzero level.
* `DirichletCharacter.primitiveCharacter_apply_prime_eq_zero`: `χ.primitiveCharacter p = 0` when
  `p` is prime and `p ∣ χ.conductor`.
* `DirichletCharacter.natCast_eq_ite_coprime_primitiveCharacter`: `χ m = χ.primitiveCharacter m`
  for `m` prime to `n / χ.conductor`, and `χ m = 0` otherwise.
* `DirichletCharacter.factorsThrough_iff_not_dvd_conductor`: for `n = p ^ k * m` with `p` prime and
  `¬ p ∣ m`, `χ.FactorsThrough m ↔ ¬ p ∣ χ.conductor`.
* `DirichletCharacter.dvd_conductor_iff_ne_one_of_prime_pow`: for `χ` modulo `p ^ k`,
  `p ∣ χ.conductor ↔ χ ≠ 1`.
* `DirichletCharacter.isPrimitive_of_ne_one_of_prime`: every nonprincipal character modulo a prime
  `p` is primitive.
* `DirichletCharacter.conductor_ringHomComp`, `DirichletCharacter.isPrimitive_ringHomComp_iff`:
  injective ring homomorphisms preserve conductor and primitivity.
* `DirichletCharacter.conductor_mul_of_coprime`,
  `DirichletCharacter.conductor_prod_of_pairwise_coprime`: multiplicativity of conductors across
  coprime products.
* `DirichletCharacter.exists_mul_eq_one_iff_conductor_dvd`: a character can be cancelled at a
  prescribed level iff its conductor divides that level.
* `DirichletCharacter.conductor_eq_gcd_mul_of_mul_factorsThrough`: if `χ * ψ` factors through a
  level `m` coprime to `ψ.conductor`, then `χ.conductor = χ.conductor.gcd m * ψ.conductor`.
* `DirichletCharacter.conductor_mul_eq_mul_of_coprime`,
  `DirichletCharacter.IsPrimitive.mul_of_coprime`: the same conductor law for the common-level
  product, and primitivity of that product for primitive characters of coprime levels.
* `DirichletCharacter.conductor_dvd_lcm_conductor_mul`: `cond(χ) ∣ lcm(cond(χψ), cond(ψ))` for
  the product `χψ` of characters of different levels at their common modulus.
* `DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd`: for `m² ∣ L`,
  `m · cond(χ) ∣ L` if and only if `m · cond(χψ) ∣ L`.
* `DirichletCharacter.mul_conductor_mul_dvd`: `m · cond(χψ) ∣ n m²`.

For the latter fact in quadratic twisting, see Davenport, *Multiplicative Number Theory*,
3rd ed., Chapter 9, and `New.isPrimitive_quadTwist` in `grh-lean`, `Lib/Analytic/QuadraticTwist`
(revision `72fead1`).
-/

public section

namespace DirichletCharacter

/-- The conductor of a Dirichlet character of nonzero level is nonzero. -/
instance instNeZeroConductor {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]
    (χ : DirichletCharacter R n) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- A primitive character is principal exactly when its level is one. -/
theorem IsPrimitive.eq_one_iff {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : χ.IsPrimitive) : χ = 1 ↔ n = 1 := by
  rw [eq_one_iff_conductor_eq_one, (isPrimitive_def _).mp hχ]

/-- The primitive character associated to `χ` is principal if and only if `χ` is principal. -/
@[simp]
theorem primitiveCharacter_eq_one_iff {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    (χ : DirichletCharacter R n) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  simpa only [pow_one] using primitiveCharacter_pow_eq_one_iff χ 1

/-- Any nonprincipal Dirichlet character at a nonzero level has conductor at least `3`. -/
theorem three_le_conductor_of_ne_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) : 3 ≤ χ.conductor :=
  three_le_level_of_ne_one ((primitiveCharacter_eq_one_iff χ).not.mpr hχ)

/-- The conductor of a Dirichlet character at a nonzero level is at most the level. -/
theorem conductor_le_level {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) : χ.conductor ≤ N :=
  Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level

/-- The primitive character associated to `χ` vanishes at every prime dividing `χ.conductor`. -/
theorem primitiveCharacter_apply_prime_eq_zero {R : Type*} [CommMonoidWithZero R] {n p : ℕ}
    (χ : DirichletCharacter R n) (hp : p.Prime) (h : p ∣ χ.conductor) :
    χ.primitiveCharacter p = 0 :=
  χ.primitiveCharacter.map_nonunit fun hu ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp hu h

/-- A Dirichlet character modulo `n` takes the value of its primitive character at a natural
number `m` prime to `n / χ.conductor`, and the value `0` at the others. -/
theorem natCast_eq_ite_coprime_primitiveCharacter {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    (χ : DirichletCharacter R n) (m : ℕ) :
    χ m = if m.Coprime (n / χ.conductor) then χ.primitiveCharacter m else 0 := by
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact changeLevel_natCast_eq_ite_coprime_div _ _ m

/-- **Factoring through the prime-to-`p` part of the level.** If `n = p ^ k * m` with `p` prime and
`¬ p ∣ m`, a Dirichlet character `χ` modulo `n` factors through `m` if and only if `p` does not
divide its conductor. -/
theorem factorsThrough_iff_not_dvd_conductor {R : Type*} [CommMonoidWithZero R] {n p k m : ℕ}
    (hp : p.Prime) (hn : n = p ^ k * m) (hm : ¬ p ∣ m) (χ : DirichletCharacter R n) :
    χ.FactorsThrough m ↔ ¬ p ∣ χ.conductor := by
  have := NeZero.of_not_dvd_right hm
  have : NeZero n := ⟨hn ▸ mul_ne_zero (pow_ne_zero k hp.ne_zero) (NeZero.ne m)⟩
  have hmn : m ∣ n := ⟨p ^ k, by rw [hn, mul_comm]⟩
  rw [← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd χ hmn]
  exact ⟨fun hdvd hpc ↦ hm (hpc.trans hdvd), fun hnpc ↦
    ((hp.coprime_iff_not_dvd.mpr hnpc).pow_left k).symm.dvd_of_dvd_mul_left
      (hn ▸ χ.conductor_dvd_level)⟩

/-- **Prime-power conductor dichotomy.** For a prime `p` and a character `χ` modulo `p ^ k`, the
prime `p` divides `χ.conductor` if and only if `χ` is nonprincipal. -/
theorem dvd_conductor_iff_ne_one_of_prime_pow {R : Type*} [CommMonoidWithZero R] {p k : ℕ}
    (hp : p.Prime) (χ : DirichletCharacter R (p ^ k)) :
    p ∣ χ.conductor ↔ χ ≠ 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  rw [Ne, eq_one_iff_conductor_eq_one, hj]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [hp.not_dvd_one]
  · exact ⟨fun _ ↦ (one_lt_pow₀ hp.one_lt hj0).ne', fun _ ↦ dvd_pow_self p hj0⟩

/-- Every nonprincipal Dirichlet character of prime level is primitive. -/
theorem isPrimitive_of_ne_one_of_prime {R : Type*} [CommMonoidWithZero R] {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter R p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp'
  · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hχ
  · exact hp'

/-! ### Injective changes of the coefficient ring -/

/-- Factoring a Dirichlet character through a lower level is unchanged by an injective change of
coefficient ring. -/
theorem factorsThrough_ringHomComp_iff {R R' : Type*} [CommRing R] [CommRing R']
    {n d : ℕ} [NeZero n] (χ : DirichletCharacter R n) (f : R →+* R')
    (hf : Function.Injective f) :
    FactorsThrough (χ.ringHomComp f) d ↔ FactorsThrough χ d := by
  by_cases hd : d ∣ n
  · rw [factorsThrough_iff_ker_unitsMap hd, factorsThrough_iff_ker_unitsMap hd]
    suffices (χ.ringHomComp f).toUnitHom.ker = χ.toUnitHom.ker by rw [this]
    ext u
    simp [Units.ext_iff, hf.eq_iff' (map_one f)]
  · exact iff_of_false (mt FactorsThrough.dvd hd) (mt FactorsThrough.dvd hd)

/-- An injective change of coefficient ring preserves the conductor of a Dirichlet character. -/
theorem conductor_ringHomComp {R R' : Type*} [CommRing R] [CommRing R']
    {n : ℕ} (χ : DirichletCharacter R n) (f : R →+* R')
    (hf : Function.Injective f) : conductor (χ.ringHomComp f) = conductor χ := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp only [conductor_eq_zero_iff_level_eq_zero.mpr]
  exact congrArg sInf (Set.ext fun _ ↦ factorsThrough_ringHomComp_iff χ f hf)

/-- An injective change of coefficient ring preserves primitivity of a Dirichlet character. -/
theorem isPrimitive_ringHomComp_iff {R R' : Type*} [CommRing R] [CommRing R']
    {n : ℕ} (χ : DirichletCharacter R n) (f : R →+* R')
    (hf : Function.Injective f) : IsPrimitive (χ.ringHomComp f) ↔ IsPrimitive χ := by
  rw [isPrimitive_def, isPrimitive_def, conductor_ringHomComp χ f hf]

/-! ### Products with coprime conductors -/

/-- The conductor of a product of two Dirichlet characters with coprime conductors is the product
of their conductors. -/
theorem conductor_mul_of_coprime {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    {χ ψ : DirichletCharacter R N} (hcop : χ.conductor.Coprime ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  -- Each factor's conductor divides that of the product, since `χ = (χ * ψ) * ψ⁻¹`.
  have key {χ ψ : DirichletCharacter R N} (h : χ.conductor.Coprime ψ.conductor) :
      χ.conductor ∣ (χ * ψ).conductor := by
    refine h.dvd_of_dvd_mul_right ?_
    simpa only [mul_inv_cancel_right, conductor_inv] using
      (conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  refine Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor χ ψ).trans (Nat.lcm_dvd_mul _ _)) ?_
  exact hcop.mul_dvd_of_dvd_of_dvd (key hcop) (mul_comm ψ χ ▸ key hcop.symm)

/-- The conductor of the common-level product is the product of the conductors when the latter
are coprime. The ambient levels themselves need not be coprime. -/
theorem conductor_mul_eq_mul_of_coprime {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n)
    (h : χ.conductor.Coprime ψ.conductor) : (χ.mul ψ).conductor = χ.conductor * ψ.conductor := by
  obtain rfl | hm := eq_zero_or_neZero m
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  obtain rfl | hn := eq_zero_or_neZero n
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  have : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero hm.ne hn.ne⟩
  have hc : (χ.changeLevel (Nat.dvd_lcm_left m n)).conductor.Coprime
      (ψ.changeLevel (Nat.dvd_lcm_right m n)).conductor := by
    simpa only [conductor_changeLevel] using h
  simpa only [DirichletCharacter.mul, conductor_changeLevel] using conductor_mul_of_coprime hc

/-- Primitive characters of coprime levels have primitive common-level product. -/
theorem IsPrimitive.mul_of_coprime {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    {χ : DirichletCharacter R m} {ψ : DirichletCharacter R n}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (h : m.Coprime n) : (χ.mul ψ).IsPrimitive := by
  rw [isPrimitive_def] at hχ hψ ⊢
  have hc : χ.conductor.Coprime ψ.conductor := by simpa only [hχ, hψ] using h
  rw [conductor_mul_eq_mul_of_coprime χ ψ hc, hχ, hψ, h.lcm_eq_mul]

/-- The conductor of a finite product of Dirichlet characters with pairwise coprime conductors is
the product of their conductors, provided the index set is nonempty or the level is nonzero. -/
theorem conductor_prod_of_pairwise_coprime {R ι : Type*} [CommMonoidWithZero R]
    {N : ℕ} {s : Finset ι} {χ : ι → DirichletCharacter R N}
    (hcop : (s : Set ι).Pairwise fun i j ↦ (χ i).conductor.Coprime (χ j).conductor)
    (hlevel : s.Nonempty ∨ N ≠ 0) :
    (∏ i ∈ s, χ i).conductor = ∏ i ∈ s, (χ i).conductor := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : NeZero N := ⟨hlevel.resolve_left (by simp)⟩
    simp [conductor_one]
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    have ih := ih (hcop.mono (by simp)) (Or.inl hsne)
    have hc : (χ i).conductor.Coprime (∏ j ∈ s, (χ j).conductor) :=
      Nat.Coprime.prod_right fun j hj ↦ hcop (by simp) (by simp [hj])
        (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.prod_insert hi, conductor_mul_of_coprime (ih ▸ hc), ih, Finset.prod_insert hi]

/-- There is a character modulo `q` whose product with `ψ` is principal at the least common
multiple of the levels if and only if `ψ` has conductor dividing `q`. -/
theorem exists_mul_eq_one_iff_conductor_dvd {R : Type*} [CommMonoidWithZero R]
    {d q : ℕ} [NeZero d] (ψ : DirichletCharacter R d) :
    (∃ χ : DirichletCharacter R q, χ.mul ψ = 1) ↔ ψ.conductor ∣ q := by
  obtain rfl | _ := eq_zero_or_neZero q
  · refine iff_of_true ?_ (dvd_zero _)
    refine ⟨(changeLevel (dvd_zero d) ψ)⁻¹, ?_⟩
    simp only [DirichletCharacter.mul, map_inv, ← changeLevel_trans, inv_mul_cancel]
  constructor
  · rintro ⟨χ, h⟩
    rw [DirichletCharacter.mul] at h
    have heq := eq_inv_of_mul_eq_one_right h
    rw [← map_inv] at heq
    rw [← conductor_changeLevel ψ (Nat.dvd_lcm_right q d), heq,
      conductor_changeLevel, conductor_inv]
    exact χ.conductor_dvd_level
  · intro h
    refine ⟨(changeLevel h) ψ.primitiveCharacter⁻¹, ?_⟩
    have hlevel : changeLevel (Nat.dvd_lcm_right q d) ψ =
        changeLevel (h.trans (Nat.dvd_lcm_left q d)) ψ.primitiveCharacter := by
      rw [changeLevel_trans ψ.primitiveCharacter ψ.conductor_dvd_level,
        changeLevel_primitiveCharacter]
    rw [DirichletCharacter.mul, ← changeLevel_trans, map_inv, ← hlevel, inv_mul_cancel]

/-- If the twist `χ * ψ` factors through a level `m` that is coprime to the conductor of `ψ`, then
the conductor of `χ` is its greatest common divisor with `m` times the conductor of `ψ`. -/
theorem conductor_eq_gcd_mul_of_mul_factorsThrough {R : Type*} [CommMonoidWithZero R] {N m : ℕ}
    (χ ψ : DirichletCharacter R N) (h : m.Coprime ψ.conductor) (hχ : (χ * ψ).FactorsThrough m) :
    χ.conductor = χ.conductor.gcd m * ψ.conductor := by
  obtain rfl | _ := eq_zero_or_neZero N
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  have hθ : (χ * ψ).conductor ∣ m := (χ * ψ).conductor_dvd_of_mem_conductorSet hχ
  have hcond : χ.conductor = (χ * ψ).conductor * ψ.conductor := by
    have hcop : (χ * ψ).conductor.Coprime ψ⁻¹.conductor := by
      rw [conductor_inv]
      exact h.coprime_dvd_left hθ
    rw [← conductor_inv ψ, ← conductor_mul_of_coprime hcop, mul_inv_cancel_right]
  rw [hcond, mul_comm (χ * ψ).conductor,
    Nat.gcd_mul_of_coprime_of_dvd h.symm hθ, mul_comm]

/-- **The conductor of a factor of a product.** The conductor of `χ` divides the lcm of the
conductors of the product `χψ` at the common modulus (`DirichletCharacter.mul`) and of `ψ`, since
there `χ = χψ · ψ⁻¹`. -/
theorem conductor_dvd_lcm_conductor_mul {R : Type*} [CommMonoidWithZero R] {n m : ℕ}
    (χ : DirichletCharacter R n) (ψ : DirichletCharacter R m) :
    χ.conductor ∣ (χ.mul ψ).conductor.lcm ψ.conductor := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  obtain rfl | _ := eq_zero_or_neZero m
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  have : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  have h := conductor_mul_dvd_lcm_conductor (χ.mul ψ) (changeLevel (n.dvd_lcm_right m) ψ)⁻¹
  rwa [DirichletCharacter.mul, mul_inv_cancel_right, conductor_changeLevel, conductor_inv,
    conductor_changeLevel] at h

/-- **The two forms of the level of Atkin–Li agree.** At a level `L` divisible by `m²`,
`m · cond(χ) ∣ L` if and only if `m · cond(χψ) ∣ L`, with `χψ` the product at the common modulus:
`χ` and `χψ` differ by `ψ`, whose conductor divides `m`. -/
theorem mul_conductor_dvd_iff_mul_conductor_mul_dvd {R : Type*} [CommMonoidWithZero R] {n m : ℕ}
    (χ : DirichletCharacter R n) (ψ : DirichletCharacter R m) {L : ℕ} (hL : m * m ∣ L) :
    m * χ.conductor ∣ L ↔ m * (χ.mul ψ).conductor ∣ L := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  obtain rfl | _ := eq_zero_or_neZero m
  · simp
  -- `a ∣ lcm(b, cond(ψ))` and `m b ∣ L` give `m a ∣ lcm(m b, m²) ∣ L`, as `cond(ψ) ∣ m`
  have key {a b : ℕ} (h : a ∣ b.lcm ψ.conductor) (hb : m * b ∣ L) : m * a ∣ L := by
    refine (mul_dvd_mul_left m (h.trans (Nat.lcm_dvd (Nat.dvd_lcm_left b m)
      (ψ.conductor_dvd_level.trans (Nat.dvd_lcm_right b m))))).trans ?_
    rw [← Nat.lcm_mul_left]
    exact Nat.lcm_dvd hb hL
  have : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  refine ⟨key ?_, key (conductor_dvd_lcm_conductor_mul χ ψ)⟩
  have h := conductor_mul_dvd_lcm_conductor (changeLevel (n.dvd_lcm_left m) χ)
    (changeLevel (n.dvd_lcm_right m) ψ)
  rwa [conductor_changeLevel, conductor_changeLevel] at h

/-- `m · cond(χψ) ∣ n m²` for the product `χψ` at the common modulus, since the conductor of `χψ`
divides `lcm(n, m) ∣ n m`: the level `n m²` satisfies the condition of Atkin–Li for all `χ`, `ψ`. -/
theorem mul_conductor_mul_dvd {R : Type*} [CommMonoidWithZero R] {n m : ℕ}
    (χ : DirichletCharacter R n) (ψ : DirichletCharacter R m) :
    m * (χ.mul ψ).conductor ∣ n * m * m := by
  have h := mul_dvd_mul_left m ((χ.mul ψ).conductor_dvd_level.trans (Nat.lcm_dvd_mul n m))
  rwa [mul_comm m (n * m)] at h

end DirichletCharacter
