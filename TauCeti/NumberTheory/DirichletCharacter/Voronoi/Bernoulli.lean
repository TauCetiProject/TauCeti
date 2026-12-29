/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Bernoulli.Progression
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.Progression
import TauCeti.NumberTheory.MulChar.Basic

/-!
# The twisted Voronoi congruence at a multiple of the character level

The floor sum at level `N * m`, weighted by a character at level `N`, is congruent after scaling
modulo `m` to a Bernoulli sum at level `N`. The sum on the Bernoulli side uses the integral values
from the Bernoulli group determinant. To prove the congruence in rings with torsion, it suffices to
cancel `m` in the integral group ring of `(ZMod N)ˣ` and specialize its character.

At level `N = 1` and modulo a prime `m = p > e + 2`, the factor `(e + 2)! / P_{e+2}` is prime to
`p` and cancels, which gives the classical Voronoi congruence for `B_{e+1}` in `ZMod p`.

The factorial normalization is that of `New.OddPart.voronoi_congruence_bernoulli` in
`grh/src/Lib/Cyclotomic/Voronoi.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`. The untwisted congruence is classical; see Ireland and
Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.

## Main results

* `DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`: the twisted Voronoi
  congruence at level `N * m`.
* `TauCeti.pow_succ_sub_one_mul_primorialBernoulli_eq_mul_floor_sum`: Voronoi's congruence for
  `B_{e+1}` modulo a prime `p > e + 2`.
-/

public section

open Finset Nat TauCeti
open scoped MonoidAlgebra

namespace DirichletCharacter

/-- Before cancellation, the two expressions scaled by `m` agree modulo `m²`. -/
private theorem sq_dvd_mul_sum_primorialBernoulli_sub_floor_sum
    {R : Type*} [CommRing R] {N m c : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) (hc : c.Coprime (N * m)) (e : ℕ) :
    (m : R) ^ 2 ∣ (m : R) *
      ((χ c * c ^ (e + 1) - 1) * (((e + 2)! / primorial (e + 2) : ℕ) : R) *
        (∑ u : (ZMod N)ˣ, χ u * (primorialBernoulli N (e + 1) u : R)) -
      ((e + 2)! : R) * (e + 1) * χ c * c ^ e * N *
        ∑ t ∈ range (N * m), χ t * (t : R) ^ e * (c * t / (N * m) : ℕ)) := by
  let d : ℕ := (e + 2)! / primorial (e + 2)
  have hd : d * primorial (e + 2) = (e + 2)! :=
    Nat.div_mul_cancel ((Nat.primorial_dvd_lcmUpto _).trans (Nat.lcmUpto_dvd_factorial _))
  have hper : Function.Periodic (fun t : ℕ ↦ χ t) N := by
    intro t
    simp [Nat.cast_add]
  have hβ (a : ℕ) (ha : a < N) : ((d * primorialBernoulli N (e + 1) (a : ZMod N) : ℤ) : ℚ) =
      (e + 2)! * (N : ℚ) ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N) := by
    push_cast
    rw [intCast_primorialBernoulli, ZMod.val_natCast_of_lt ha, ← mul_assoc, ← mul_assoc,
      ← Nat.cast_mul, hd]
  have hB := sq_dvd_factorial_mul_sum_range_mul_pow_sub_bernoulli (e + 1) m hper hβ
  simp_rw [Int.cast_mul, Int.cast_natCast, mul_left_comm (χ _) (d : R), ← mul_sum] at hB
  rw [← ZMod.sum_val_eq_sum_range
    (fun a ↦ χ (a : ZMod N) * (primorialBernoulli N (e + 1) (a : ZMod N) : R))] at hB
  simp only [ZMod.natCast_zmod_val, χ.sum_mul_eq_sum_units] at hB
  obtain ⟨b, hb⟩ := hB
  obtain ⟨p, hp⟩ := χ.sq_dvd_mul_sum_pow_sub_floor_sum (dvd_mul_right N m) hc e
  push_cast at hp
  -- The two congruences have the same power sum, so it cancels in their difference.
  refine ⟨((e + 2)! : R) * (N : R) ^ 2 * p - (χ c * c ^ (e + 1) - 1) * b, ?_⟩
  linear_combination ((e + 2)! : R) * hp - (χ c * c ^ (e + 1) - 1) * hb

/-- **Twisted Voronoi congruence.** For `c` prime to `N * m`, the Bernoulli sum
`∑ᵤ χ(u) (e+2)! N^(e+1) B_(e+1)(⟨u⟩/N)` times `χ(c)c^(e+1) − 1` is congruent modulo `m` to
`(e+2)! (e+1) χ(c)c^e N` times the floor sum `∑_{t < N*m} χ(t)t^e ⌊ct/(Nm)⌋`. Both sums
use the original character at level `N`. No torsion-freeness of the coefficient ring is needed. -/
theorem dvd_mul_sum_primorialBernoulli_sub_floor_sum
    {R : Type*} [CommRing R] {N m c : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) (hc : c.Coprime (N * m)) (e : ℕ) :
    (m : R) ∣
      (χ c * c ^ (e + 1) - 1) * (((e + 2)! / primorial (e + 2) : ℕ) : R) *
        (∑ u : (ZMod N)ˣ, χ u * (primorialBernoulli N (e + 1) u : R)) -
      ((e + 2)! : R) * (e + 1) * χ c * c ^ e * N *
        ∑ t ∈ range (N * m), χ t * (t : R) ^ e * (c * t / (N * m) : ℕ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hc' : c = 1 := by simpa using hc
    simp [hc']
  let U := (ZMod N)ˣ
  let ψ : DirichletCharacter ℤ[U] N := MulChar.ofUnitHom (MonoidAlgebra.of ℤ U).toHomUnits
  let f : ℤ[U] →ₐ[ℤ] R := MonoidAlgebra.lift ℤ R U
    ((χ : ZMod N →* R).comp (Units.coeHom (ZMod N)))
  have hψ (x : ZMod N) : f (ψ x) = χ x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simpa only [ψ, f, MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits, MonoidAlgebra.lift_of]
        using MulChar.coe_comp_coeHom_apply χ u
    · simp [MulChar.map_nonunit _ hx]
  obtain ⟨z, hz⟩ := sq_dvd_mul_sum_primorialBernoulli_sub_floor_sum ψ hc e
  -- Cancel `m` before specializing to a ring where its image might be a zero divisor.
  refine ⟨f z, ?_⟩
  rw [pow_two, mul_assoc (m : ℤ[U]) (m : ℤ[U]) z] at hz
  have heq := (isRegular_natCast_of_ne_zero (S := ℤ[U]) hm).left hz
  simpa only [map_natCast, map_add, map_sub, map_mul, map_one, map_pow, map_sum, map_intCast, hψ]
    using congrArg f heq

end DirichletCharacter

namespace TauCeti

/-- **Voronoi's congruence modulo a prime.** For a prime `p > e + 2` and `b` prime to `p`, the
integer `β = P_{e+2} B_{e+1}`, where `P_{e+2} = primorial (e + 2)`, satisfies
`(b^(e+1) - 1) β = P_{e+2} (e + 1) b^e ∑_a ⌊b a₀ / p⌋ a^e` in `ZMod p`, the sum running over the
units `a` modulo `p` with representatives `a₀ ∈ [0, p)`. This is the level-one case of
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`, after cancelling the factor
`(e + 2)! / P_{e+2}`, which is prime to `p`. -/
theorem pow_succ_sub_one_mul_primorialBernoulli_eq_mul_floor_sum {p : ℕ} [Fact p.Prime] {e : ℕ}
    (hep : e + 3 ≤ p) {b : ℕ} (hb : b.Coprime p) :
    ((b : ZMod p) ^ (e + 1) - 1) * (primorialBernoulli 1 (e + 1) 0 : ZMod p) =
      ((primorial (e + 2) * (e + 1) : ℕ) : ZMod p) * (b : ZMod p) ^ e *
        ∑ a : (ZMod p)ˣ, ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e := by
  have hp : p.Prime := Fact.out
  -- Voronoi's congruence at level `N = 1` modulo `m = p`, for the trivial character.
  have h := DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum
    (1 : DirichletCharacter (ZMod p) 1) (m := p) (c := b) (by simpa using hb) e
  have hχ (x : ZMod 1) : (1 : DirichletCharacter (ZMod p) 1) x = 1 := by
    rw [Subsingleton.elim x 1, map_one]
  simp only [hχ, one_mul, mul_one, Nat.cast_one, ZMod.natCast_self, zero_dvd_iff,
    Finset.univ_unique, Finset.sum_singleton, Subsingleton.elim ((default : (ZMod 1)ˣ) : ZMod 1) 0]
    at h
  -- The floor sum over `range p` is the sum over the units modulo `p`.
  have hF : ∑ t ∈ range p, (t : ZMod p) ^ e * ((b * t / p : ℕ) : ZMod p) =
      ∑ a : (ZMod p)ˣ, ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e := by
    rw [← ZMod.sum_val_eq_sum_range fun t ↦ (t : ZMod p) ^ e * ((b * t / p : ℕ) : ZMod p),
      Fintype.sum_eq_add_sum_units]
    simp [mul_comm]
  rw [hF] at h
  -- Cancel `d = (e + 2)! / P_{e+2}`, which is prime to `p`, from `(e + 2)! = d P_{e+2}`.
  set d := (e + 2)! / primorial (e + 2)
  have hPd : primorial (e + 2) ∣ (e + 2)! :=
    (Nat.primorial_dvd_lcmUpto _).trans (Nat.lcmUpto_dvd_factorial _)
  have hfac : (((e + 2)! : ℕ) : ZMod p) = d * primorial (e + 2) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hPd]
  have hd : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ ((Nat.Prime.dvd_factorial hp).not.2 (by omega)) (h.trans (Nat.div_dvd_of_dvd hPd))
  refine mul_left_cancel₀ hd ?_
  push_cast at h hfac ⊢
  linear_combination h + (e + 1) * (b : ZMod p) ^ e * (∑ a : (ZMod p)ˣ,
    ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e) * hfac

end TauCeti
