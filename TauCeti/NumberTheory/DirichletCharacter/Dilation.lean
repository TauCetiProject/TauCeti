/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
import TauCeti.NumberTheory.Divisors
import TauCeti.Data.Nat.GCD
import TauCeti.Data.ZMod.Divisibility
import Mathlib.GroupTheory.Schreier

/-!
# Dilated primitive characters span the periodic functions

For a character χ modulo m and m d dividing N, its dilation has value χ(n/d) on multiples
of d and zero elsewhere. For positive N and a field containing enough roots of unity for
the exponent of (ZMod N)ˣ, these dilations of primitive χ span all functions modulo N.
In a divisor sum, dilating the two factors by d and e raises the index by d e. The
divisibility constraint here keeps track of the resulting level.

On each gcd class, character orthogonality gives an expansion in dilations of arbitrary
characters. Möbius inversion expresses each induced character through its primitive character, as in
the reduction to the conductor in Montgomery and Vaughan, *Multiplicative Number Theory I*,
§9.4.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

namespace DirichletCharacter

variable {R : Type*} {m d N : ℕ}

section Dilation

variable [CommMonoidWithZero R] (χ : DirichletCharacter R m)

/-- The dilation of χ by d using x.val, the least nonnegative representative for
positive N and the absolute value for N = 0.
For positive N divisible by m d this is independent of the representative. -/
def dilate (N d : ℕ) (x : ZMod N) : R :=
  if d ∣ x.val then χ (x.val / d : ℕ) else 0

/-- Evaluate the dilation using x.val, the least nonnegative representative for N > 0
and the absolute value for N = 0. -/
lemma dilate_apply (N d : ℕ) (x : ZMod N) :
    χ.dilate N d x = if d ∣ x.val then χ (x.val / d : ℕ) else 0 := (rfl)

/-- At the original level, dilation by one recovers the character. -/
@[simp]
theorem dilate_one [NeZero m] : χ.dilate m 1 = χ := by
  funext x
  simp [dilate_apply]

variable [NeZero N]

/-- The dilation on an arbitrary integer representative. -/
theorem dilate_intCast (h : m * d ∣ N) (n : ℤ) :
    χ.dilate N d n = if (d : ℤ) ∣ n then χ (n / d : ℤ) else 0 := by
  simp only [dilate_apply, ZMod.dvd_val_intCast_iff (dvd_of_mul_left_dvd h),
    ZMod.natCast_val_div_eq_intCast_div h]

omit [NeZero N] in
/-- The dilation on natural numbers, including zero. -/
theorem dilate_natCast (h : m * d ∣ N) (n : ℕ) :
    χ.dilate N d n = if d ∣ n then χ (n / d : ℕ) else 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [dilate_apply, ZMod.val_natCast]
  have : NeZero N := ⟨hN⟩
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast, ← Int.natCast_div] using
    χ.dilate_intCast h n

/-- Dilation preserves the parity of a character. -/
theorem dilate_neg (h : m * d ∣ N) (x : ZMod N) :
    χ.dilate N d (-x) = χ (-1) * χ.dilate N d x := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_neg, dilate_intCast _ h, dilate_intCast _ h]
  simp only [Int.dvd_neg]
  split_ifs with hn
  · rw [Int.neg_ediv_of_dvd hn, Int.cast_neg, ← neg_one_mul ((n / d : ℤ) : ZMod m), map_mul]
  · rw [mul_zero]

end Dilation

/-- Sieving out the extra primes of an induced character gives a sum of further dilations.
The coefficient of the e-th term is μ(e) χ(e). -/
theorem dilate_changeLevel [CommRing R] {u : ℕ} (χ : DirichletCharacter R u)
    (hu : u ∣ m) [NeZero m] (N d : ℕ) :
    (changeLevel hu χ).dilate N d =
      ∑ e ∈ (m / u).divisors, ((μ e : R) * χ e) • χ.dilate N (d * e) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dilate_apply]
  by_cases hd : d ∣ x.val
  · rw [ite_eq_left hd, changeLevel_natCast_eq_ite_coprime_div]
    have hr := (Nat.div_ne_zero_iff_of_dvd hu).mpr
      ⟨NeZero.ne m, ne_zero_of_dvd_ne_zero (NeZero.ne m) hu⟩
    calc
      _ = (∑ e ∈ (m / u).divisors with e ∣ x.val / d, (μ e : R)) * χ (x.val / d : ℕ) := by
        rw [ArithmeticFunction.sum_divisors_filter_dvd_moebius hr]
        simp
      _ = _ := by
        rw [sum_filter, sum_mul]
        refine sum_congr rfl fun e _ ↦ ?_
        simp only [← Nat.dvd_div_iff_mul_dvd hd, ← Nat.div_div_eq_div_mul]
        split_ifs with he
        · rw [mul_assoc, ← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' he]
        · simp
  · simp [hd, fun e ↦ mt (dvd_of_mul_right_dvd (c := x.val) (b := e)) hd]

/-- In a divisor sum weighted by the r-th power of the second factor, dilation by d and e
raises the index by d e and scales the value by e to the power r. -/
theorem sum_dilate_mul_dilate [CommSemiring R] {u v e M : ℕ}
    (ψ : DirichletCharacter R u) (φ : DirichletCharacter R v)
    (hd : u * d ∣ M) (he : v * e ∣ N) (r n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal, ψ.dilate M d p.1 * φ.dilate N e p.2 * (p.2 : R) ^ r =
      if d * e ∣ n then (e : R) ^ r * twistedDivisorSum r ψ φ (n / (d * e)) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [dilate_natCast _ hd, dilate_natCast _ he, ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ← ite_and, ← sum_filter]
  split_ifs with h
  · have hde := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn h)
    rw [Nat.sum_divisorsAntidiagonal_filter_dvd h
      (fun a b ↦ ψ (a / d : ℕ) * φ (b / e : ℕ) * (b : R) ^ r)]
    simp only [Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hde),
      Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_left hde)]
    rw [Nat.sum_divisorsAntidiagonal' (fun a b ↦ ψ a * φ b * (↑(e * b) : R) ^ r),
      twistedDivisorSum_apply, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Nat.cast_mul, mul_pow, mul_left_comm]
  · refine sum_eq_zero fun p hp ↦ False.elim (h ?_)
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    exact (Nat.mul_dvd_mul hx hy).trans (Nat.mem_divisorsAntidiagonal.mp hp).1.dvd

/-- The odd divisor sums of a product of dilated characters are the raised twisted
divisor sums scaled by one minus the product of the two parity signs. -/
theorem oddDivisorSumLinearMap_vecMulVec_dilate [CommRing R] {u v e M : ℕ}
    [NeZero M] [NeZero N] (ψ : DirichletCharacter R u) (φ : DirichletCharacter R v)
    (hd : u * d ∣ M) (he : v * e ∣ N) :
    TauCeti.oddDivisorSumLinearMap R M N (Matrix.vecMulVec (ψ.dilate M d) (φ.dilate N e)) =
      (1 - ψ (-1) * φ (-1)) • fun n : ℕ+ ↦
        if d * e ∣ (n : ℕ) then twistedDivisorSum 0 ψ φ (n / (d * e)) else 0 := by
  funext n
  have hs := ψ.sum_dilate_mul_dilate φ hd he 0 n
  simp only [pow_zero, mul_one, one_mul] at hs
  rw [TauCeti.oddDivisorSumLinearMap_apply, Pi.smul_apply, smul_eq_mul, ← hs, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, ψ.dilate_neg hd, φ.dilate_neg he]
  ring

variable [CommRing R] [IsDomain R] [NeZero N]

/-- For g = gcd(a,N), the indicator of a scaled by the totient of N/g is a sum of
characters modulo N/g dilated by g, weighted by their values at the inverse of a/g.
This includes the zero class, for which the character modulus is one. -/
theorem _root_.ZMod.totient_smul_single_eq_sum_dilate (a : ZMod N)
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod (N / a.val.gcd N))ˣ)] :
    let g := a.val.gcd N
    let M := N / g
    (M.totient : R) • (Pi.single a 1 : ZMod N → R) =
      ∑ χ : DirichletCharacter R M, χ ((↑(a.val / g) : ZMod M)⁻¹) • χ.dilate N g := by
  intro g M
  have hg : g ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne N)
  have ha : g ∣ a.val := Nat.gcd_dvd_left _ _
  have hN : g ∣ N := Nat.gcd_dvd_right _ _
  have hu : IsUnit (↑(a.val / g) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg))
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, dilate_apply, Pi.single_apply]
  by_cases hx : g ∣ x.val
  · simp only [hx, ↓reduceIte, sum_char_inv_mul_char_eq R hu]
    have he : (↑(a.val / g) : ZMod M) = ↑(x.val / g) ↔ a = x := by
      rw [ZMod.natCast_eq_natCast_iff, ← Nat.ModEq.mul_left_cancel_iff' hg,
        Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hN,
        ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp [he, eq_comm]
  · have hxa : x ≠ a := fun h ↦ hx (h.symm ▸ ha)
    simp [hx, hxa]

/-- In a domain with enough roots of unity for the exponent of the units modulo M,
the totient of positive M has nonzero image. -/
theorem _root_.Nat.cast_totient_ne_zero_of_hasEnoughRootsOfUnity (M : ℕ) [NeZero M]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod M)ˣ)] : (M.totient : R) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R (Monoid.exponent (ZMod M)ˣ)
  have hcard := card_dvd_exponent_pow_rank (ZMod M)ˣ
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
  exact ne_zero_of_dvd_ne_zero (by rw [map_pow]; exact pow_ne_zero _ hζ.neZero'.out)
    (map_dvd (Nat.castRingHom R) hcard)

/-- For positive N and a field K with enough roots of unity for the exponent of (ZMod N)ˣ,
every K-valued function modulo N is a linear combination of dilated primitive characters
with conductor times dilation dividing N. -/
theorem span_dilate_eq_top {K : Type*} [Field K]
    [HasEnoughRootsOfUnity K (Monoid.exponent (ZMod N)ˣ)] :
    Submodule.span K {f : ZMod N → K | ∃ m d : ℕ, m * d ∣ N ∧
      ∃ χ : DirichletCharacter K m, χ.IsPrimitive ∧ f = χ.dilate N d} = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [pi_eq_sum_univ' f]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
  let g := a.val.gcd N
  let M := N / g
  have hM : M * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd : M ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have := HasEnoughRootsOfUnity.of_dvd K
    (MonoidHom.exponent_dvd (ZMod.unitsMap_surjective hd))
  have ht := Nat.cast_totient_ne_zero_of_hasEnoughRootsOfUnity (R := K) M
  refine (Submodule.smul_mem_iff _ ht).mp ?_
  rw [ZMod.totient_smul_single_eq_sum_dilate]
  refine Submodule.sum_mem _ fun χ _ ↦ Submodule.smul_mem _ _ ?_
  have he := χ.primitiveCharacter.dilate_changeLevel χ.conductor_dvd_level N g
  rw [changeLevel_primitiveCharacter] at he
  rw [he]
  refine Submodule.sum_mem _ fun e he ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, ?_, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, rfl⟩)
  have hd := (Nat.dvd_div_iff_mul_dvd χ.conductor_dvd_level).mp (Nat.dvd_of_mem_divisors he)
  rw [mul_comm g, ← mul_assoc]
  exact (Nat.mul_dvd_mul_right hd g).trans hM.dvd

end DirichletCharacter
