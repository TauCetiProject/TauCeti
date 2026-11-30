/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.MulChar.Basic

/-!
# Quadratic Dirichlet characters under level changes and products, and at a prime level

Being quadratic is preserved by lifting a Dirichlet character to a multiple of its level, and
reflected by it when the target level is nonzero. Together with the fact that a product of
quadratic multiplicative characters is quadratic (`MulChar.IsQuadratic.mul`, in
`TauCeti.NumberTheory.MulChar.Basic`), this shows that the product `χ.mul ψ` of characters of
different levels, taken at their common level, is quadratic.

At a prime level `p`, a nonprincipal quadratic character takes the value `-1` at some unit, which
is then a nonsquare; since the product of two nonsquares is a square, it takes the value `-1` at
every nonsquare, and so it is the Legendre character `quadraticChar (ZMod p)`. For odd `p`, with
values in a nontrivial ring of characteristic other than `2`, the Legendre character is
nonprincipal, so its lift to any nonzero multiple of `p` has conductor `p`. (At `p = 2` the
Legendre character is principal and has conductor `1`.)

A complex Dirichlet character whose values are all real is quadratic, since its values at units
have absolute value one.

## Main results

* `MulChar.IsQuadratic.changeLevel`: lifting a quadratic Dirichlet character to a multiple of its
  level leaves it quadratic.
* `DirichletCharacter.isQuadratic_changeLevel_iff`: at a nonzero target level, a lifted
  character is quadratic exactly when the original character is quadratic.
* `DirichletCharacter.isQuadratic_mul`: the common-level product of two quadratic characters is
  quadratic.
* `DirichletCharacter.isQuadratic_mul_iff_right`: for quadratic `χ` of nonzero level, `χ.mul ψ` is
  quadratic if and only if `ψ` is quadratic.
* `MulChar.IsQuadratic.primitiveCharacter`: at a nonzero level, the primitive character of a
  quadratic character is quadratic.
* `DirichletCharacter.isQuadratic_iff_eq_one_or_eq_quadraticChar`: at a prime level, the quadratic
  characters are the principal one and the Legendre character.
* `DirichletCharacter.isPrimitive_quadraticChar`: the Legendre character of odd prime level is
  primitive, by the prime-level criterion in `TauCeti.NumberTheory.DirichletCharacter.Conductor`.
* `DirichletCharacter.quadraticChar_apply_intCast` and `DirichletCharacter.even_quadraticChar_iff`:
  integer evaluations are given by `legendreSym`, and at odd prime level the character is even
  exactly when the prime is `1` modulo `4`.
* `DirichletCharacter.conductor_changeLevel_quadraticChar`: for odd `p`, with values in a
  nontrivial ring of characteristic other than `2`, the Legendre character lifted to a nonzero
  multiple of `p` has conductor `p`.
* `DirichletCharacter.isQuadratic_of_forall_im_eq_zero`: a complex Dirichlet character with real
  values is quadratic.

## References

H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
Cambridge University Press, 2007, §9.3, pp. 295–296.
-/

public section

/-- Lifting a quadratic Dirichlet character to a multiple of its level leaves it quadratic. -/
theorem MulChar.IsQuadratic.changeLevel {R : Type*} [CommRing R]
    {n m : ℕ} {χ : DirichletCharacter R n} (hχ : χ.IsQuadratic) (h : n ∣ m) :
    (DirichletCharacter.changeLevel h χ).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    exact hχ _
  · exact Or.inl (MulChar.map_nonunit _ ha)

namespace DirichletCharacter

/-- Every character modulo eight over a commutative ring without zero divisors is quadratic. -/
theorem isQuadratic_of_level_eight {R : Type*} [CommRing R] [NoZeroDivisors R]
    (χ : DirichletCharacter R 8) : χ.IsQuadratic := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact fun _ ↦ Or.inl (Subsingleton.elim _ _)
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  ext u
  rw [MulChar.pow_apply_coe, ← map_pow, (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) ^ 2 = 1) u,
    map_one, MulChar.one_apply_coe]

/-- Lifting to a nonzero multiple of the level preserves and reflects being quadratic. -/
@[simp]
theorem isQuadratic_changeLevel_iff {R : Type*} [CommRing R]
    {n m : ℕ} [NeZero m] {χ : DirichletCharacter R n} (h : n ∣ m) :
    (changeLevel h χ).IsQuadratic ↔ χ.IsQuadratic := by
  refine ⟨?_, fun hχ ↦ hχ.changeLevel h⟩
  intro hχ a
  by_cases ha : IsUnit a
  · obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective h ha.unit
    have hv := hχ (u : ZMod m)
    rw [changeLevel_eq_cast_of_dvd] at hv
    rw [← ha.unit_spec, ← hu, ZMod.unitsMap_val]
    exact hv
  · exact Or.inl (MulChar.map_nonunit χ ha)

/-- The product of two quadratic characters, taken at the least common multiple of their levels,
is quadratic. -/
theorem isQuadratic_mul {R : Type*} [CommRing R] {n m : ℕ} {χ : DirichletCharacter R n}
    {ψ : DirichletCharacter R m} (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) :
    (χ.mul ψ).IsQuadratic := by
  rw [DirichletCharacter.mul]
  exact (hχ.changeLevel _).mul (hψ.changeLevel _)

/-- For a quadratic character `χ` of nonzero level `M`, the common-level product `χ.mul ψ` is
quadratic if and only if `ψ` is quadratic. -/
theorem isQuadratic_mul_iff_right {R : Type*} [CommRing R] {M N : ℕ} [NeZero M]
    {χ : DirichletCharacter R M} {ψ : DirichletCharacter R N} (hχ : χ.IsQuadratic) :
    (χ.mul ψ).IsQuadratic ↔ ψ.IsQuadratic := by
  refine ⟨fun hχψ ↦ ?_, isQuadratic_mul hχ⟩
  rw [DirichletCharacter.mul] at hχψ
  have hlift : (changeLevel (Nat.dvd_lcm_right M N) ψ).IsQuadratic := by
    rw [← inv_mul_cancel_left (changeLevel (Nat.dvd_lcm_left M N) χ)
      (changeLevel (Nat.dvd_lcm_right M N) ψ), (hχ.changeLevel _).inv]
    exact (hχ.changeLevel _).mul hχψ
  rcases eq_or_ne N 0 with rfl | hN
  · simpa [← changeLevel_trans] using hlift.changeLevel (dvd_zero (M.lcm 0))
  · have : NeZero (M.lcm N) := ⟨Nat.lcm_ne_zero (NeZero.ne M) hN⟩
    exact (isQuadratic_changeLevel_iff (Nat.dvd_lcm_right M N)).mp hlift

/-- The primitive character of a quadratic Dirichlet character at a nonzero level is quadratic:
its values at units are values of `χ` at units lifting them. -/
theorem _root_.MulChar.IsQuadratic.primitiveCharacter {R : Type*} [CommRing R] {N : ℕ}
    [NeZero N] {χ : DirichletCharacter R N} (hχ : χ.IsQuadratic) :
    χ.primitiveCharacter.IsQuadratic := by
  rw [← isQuadratic_changeLevel_iff χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  exact hχ

section Prime

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- The Legendre character modulo an odd prime `p` is primitive. See Bennett–Siksek, §6,
proof of Proposition 6.1. -/
theorem isPrimitive_quadraticChar (hp2 : p ≠ 2) : IsPrimitive (quadraticChar (ZMod p)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  exact isPrimitive_of_ne_one_of_prime (Fact.out : p.Prime) (quadraticChar_ne_one hchar)

/-- On an integer `a`, the Legendre character modulo a prime `p` equals `legendreSym p a`. -/
@[simp]
theorem quadraticChar_apply_intCast (a : ℤ) :
    quadraticChar (ZMod p) (a : ZMod p) = legendreSym p a := rfl

/-- For an odd prime `p`, the Legendre character modulo `p` is even exactly when `p` is `1`
modulo `4`, by the supplementary law `legendreSym.at_neg_one`. -/
theorem even_quadraticChar_iff (hp2 : p ≠ 2) : Even (quadraticChar (ZMod p)) ↔ p % 4 = 1 := by
  have hcast : ((-1 : ℤ) : ZMod p) = -1 := by simp only [Int.cast_neg, Int.cast_one]
  have hp : p.Prime := Fact.out
  have hmod : p % 4 = 1 ∨ p % 4 = 3 :=
    Nat.odd_mod_four_iff.mp (hp.eq_two_or_odd.resolve_left hp2)
  rw [Even, ← hcast, quadraticChar_apply_intCast, legendreSym.at_neg_one hp2]
  rcases hmod with h | h
  · simp only [ZMod.χ₄_nat_one_mod_four h, h]
  · rw [ZMod.χ₄_nat_three_mod_four h, h]
    decide

/-- **The quadratic characters at a prime level.** A quadratic Dirichlet character modulo a prime
`p` is either principal or the Legendre character `quadraticChar (ZMod p)`, with values pushed to
`R`. -/
theorem isQuadratic_iff_eq_one_or_eq_quadraticChar (ψ : DirichletCharacter R p) :
    ψ.IsQuadratic ↔
      ψ = 1 ∨ ψ = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) := by
  refine ⟨fun hψ ↦ or_iff_not_imp_left.mpr fun h1 ↦ ?_, ?_⟩
  · -- `ψ` is `1` at every square unit.
    have hsq (x : (ZMod p)ˣ) (hx : IsSquare (x : ZMod p)) : ψ x = 1 := by
      obtain ⟨s, hs⟩ := hx
      have hs' : IsUnit s := isUnit_of_mul_isUnit_left (hs ▸ x.isUnit)
      rw [hs, map_mul, ← sq, ← MulChar.pow_apply' ψ two_ne_zero, hψ.sq_eq_one,
        MulChar.one_apply hs']
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp h1
    have hu' : ψ u = -1 := by
      rcases hψ u with h | h | h
      · have : Subsingleton R := subsingleton_of_zero_eq_one
          (isUnit_zero_iff.mp (h ▸ u.isUnit.map ψ))
        exact absurd (Subsingleton.elim _ _) hu
      · exact absurd h hu
      · exact h
    have hun : ¬IsSquare (u : ZMod p) := fun h ↦ hu (hsq u h)
    refine MulChar.ext fun x ↦ ?_
    rw [MulChar.ringHomComp_apply, eq_intCast]
    by_cases hx : IsSquare (x : ZMod p)
    · rw [hsq x hx, (quadraticChar_one_iff_isSquare x.ne_zero).mpr hx, Int.cast_one]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hx]
      have hxu : ψ ↑(x * u) = 1 := by
        refine hsq _ ((quadraticChar_one_iff_isSquare (x * u).ne_zero).mp ?_)
        rw [Units.val_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
          quadraticChar_neg_one_iff_not_isSquare.mpr hun]
        norm_num
      rw [Units.val_mul, map_mul, hu'] at hxu
      push_cast
      linear_combination -hxu
  · rintro (rfl | rfl)
    · exact MulChar.isQuadratic_one
    · exact quadraticChar_isQuadratic _ |>.comp _

/-- For an odd prime `p`, the Legendre character with values in a nontrivial ring `R` of
characteristic other than `2` is not principal. -/
theorem quadraticChar_ringHomComp_ne_one [Nontrivial R] (hR : ringChar R ≠ 2) (hp2 : p ≠ 2) :
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
  rw [MulChar.ringHomComp_apply, ha, map_neg, map_one]
  exact mt neg_one_eq_one_iff.mp hR

/-- For an odd prime `p`, the Legendre character with values in a nontrivial ring `R` of
characteristic other than `2`, lifted to any nonzero multiple `N` of `p`, has conductor `p`. -/
theorem conductor_changeLevel_quadraticChar [Nontrivial R] (hR : ringChar R ≠ 2) (hp2 : p ≠ 2)
    {N : ℕ} [NeZero N] (h : p ∣ N) :
    (changeLevel h ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R))).conductor = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [conductor_changeLevel]
  refine ((Nat.dvd_prime hp).mp (conductor_dvd_level _)).resolve_left fun h1 ↦ ?_
  exact quadraticChar_ringHomComp_ne_one hR hp2 (eq_one_iff_conductor_eq_one.mpr h1)

end Prime

/-- **A real character is quadratic.** A Dirichlet character with complex values whose values are
all real is quadratic: its values at units have absolute value one. -/
theorem isQuadratic_of_forall_im_eq_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hχ : ∀ a, (χ a).im = 0) : χ.IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · have hnorm : |(χ a).re| = 1 := by
      rw [Complex.abs_re_eq_norm.mpr (hχ a), ← ha.unit_spec]
      exact χ.unit_norm_eq_one ha.unit
    have hre : χ a = ((χ a).re : ℂ) := Complex.ext rfl (by simp [hχ a])
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with h | h
    · exact Or.inr (Or.inl (by rw [hre, h, Complex.ofReal_one]))
    · exact Or.inr (Or.inr (by rw [hre, h, Complex.ofReal_neg, Complex.ofReal_one]))
  · exact Or.inl (MulChar.map_nonunit χ ha)

end DirichletCharacter
