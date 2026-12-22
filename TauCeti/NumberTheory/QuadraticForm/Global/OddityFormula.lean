/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Excess
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula

/-!
# The oddity formula for diagonal forms over `ℚ`

For a nonzero rational number `a`, the oddity formula of Conway and Sloane for the rank-one form
`⟨a⟩` reads

`o(a) ≡ sign(a) + ∑_{p odd} e_p(a)  (mod 8)`,

where `o(a)` is the oddity of `a` in `ℚ_2` (`TauCeti.padicTwoOddity`) and `e_p(a)` is its
`p`-excess in `ℚ_p` (`TauCeti.padicExcess`); only the odd primes dividing the numerator or the
denominator of `a` contribute. For example `⟨3⟩` has oddity `3 = 1 + 2`, its `3`-excess being
`2`, and `⟨-1⟩` has oddity `7 ≡ -1`.

The proof is Hilbert's product formula
(`TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one`). Collect the formula into
the defect `D(a) = (sign(a) - 1) + (1 - o(a)) + ∑_{p odd} e_p(a)`. At every place the defect of
multiplicativity of the local term is four times the indicator of `(a, b)_v = -1`
(`TauCeti.padicExcess_mul`, `TauCeti.padicTwoOddity_mul`, and the sign rule at the real place), so
`D(ab) - D(a) - D(b)` is four times the number of places where `(a, b)_v = -1`, which is even by
the product formula. Hence `D` is a homomorphism `ℚˣ → ZMod 8`, and it vanishes on its generators
`-1`, `2` and the odd primes, where it is computed directly.

Summed over the weights of a diagonal form `⟨a₁, …, aₙ⟩` over `ℚ`, it is the oddity formula

`∑ᵢ o(aᵢ) ≡ ∑ᵢ sign(aᵢ) + ∑_{p odd} ∑ᵢ e_p(aᵢ)  (mod 8)`

for the form: `∑ᵢ sign(aᵢ)` is its signature, and the sums `∑ᵢ o(aᵢ)` and `∑ᵢ e_p(aᵢ)` are its
oddity and its `p`-excess, which do not depend on the diagonalization over `ℚ_2` or `ℚ_p`
(`TauCeti.sum_padicTwoOddity_eq_of_equivalent`, `TauCeti.sum_padicExcess_eq_of_equivalent`). The
odd primes may be restricted to any finite set outside which the excess of the form vanishes. For
the rational form of a nondegenerate integral lattice, the odd primes dividing its determinant
form such a set, since at any other odd prime the lattice is unimodular and has a diagonal basis
of units.

## Main results

* `TauCeti.padicTwoOddity_eq_sign_add_sum_padicExcess`: the oddity formula for `⟨a⟩`, `a ∈ ℚˣ`,
  summing the odd excesses over any finite set of primes containing the odd primes at which `a`
  has nonzero valuation.
* `TauCeti.sum_padicTwoOddity_eq_sum_sign_add_sum_sum_padicExcess`: the oddity formula for a
  diagonal form `⟨a₁, …, aₙ⟩` over `ℚ`, summing the excesses over any finite set of odd primes
  outside which the excess of the form vanishes.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §5 and
  §7.7 (the oddity formula).
* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §2, Theorem 3 (Hilbert's product formula).
-/

public section

namespace TauCeti

open Finset

/-- The image of `a ∈ ℚˣ` in `ℚ_pˣ`. -/
private noncomputable abbrev toPadicUnits (p : ℕ) [Fact p.Prime] : ℚˣ →* ℚ_[p]ˣ :=
  Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom

/-- The image of `a ∈ ℚˣ` in `ℝˣ`. -/
private noncomputable abbrev toRealUnits : ℚˣ →* ℝˣ :=
  Units.map (algebraMap ℚ ℝ).toMonoidHom

/-- The prime `2`, as an element of `Nat.Primes`. -/
private def primeTwo : Nat.Primes :=
  ⟨2, Nat.prime_two⟩

/-- Four times the indicator of the sign `-1`; it turns products of signs into sums. -/
private def signBit (h : ℤˣ) : ZMod 8 :=
  if h = -1 then 4 else 0

private theorem signBit_mul (x y : ℤˣ) : signBit (x * y) = signBit x + signBit y := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    decide

private theorem signBit_add_self (x : ℤˣ) : signBit x + signBit x = 0 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> decide

private theorem signBit_prod {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    signBit (∏ i ∈ s, f i) = ∑ i ∈ s, signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, signBit_mul, ih]

/-- `S` contains every odd prime at which `a` has nonzero valuation. -/
private def Covers (S : Finset Nat.Primes) (a : ℚ) : Prop :=
  ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → padicValRat p a ≠ 0 → p ∈ S

private theorem Covers.mono {S T : Finset Nat.Primes} {a : ℚ} (h : Covers S a) (hST : S ⊆ T) :
    Covers T a :=
  fun p hp ha ↦ hST (h p hp ha)

/-- A set covering a product `a b` of natural numbers with `b ≠ 0` covers `a`, as the
valuations of natural numbers are nonnegative. -/
private theorem Covers.of_natCast_mul_left {S : Finset Nat.Primes} {a b : ℕ} (hb0 : (b : ℚ) ≠ 0)
    (h : Covers S ((a * b : ℕ) : ℚ)) : Covers S a := by
  intro p hp hva
  have ha0 : (a : ℚ) ≠ 0 := fun h0 ↦ hva (by rw [h0, padicValRat.zero])
  refine h p hp ?_
  have := zero_le_padicValRat_of_nat (p := p) a
  have := zero_le_padicValRat_of_nat (p := p) b
  rw [Nat.cast_mul, padicValRat.mul ha0 hb0]
  omega

private theorem Covers.mul {S : Finset Nat.Primes} {a b : ℚ} (ha : Covers S a) (hb : Covers S b) :
    Covers S (a * b) := by
  intro p hp hab
  -- A zero factor makes the product `0`, whose valuation is `0`.
  rcases eq_or_ne a 0 with rfl | ha0
  · simp at hab
  rcases eq_or_ne b 0 with rfl | hb0
  · simp at hab
  rw [padicValRat.mul ha0 hb0] at hab
  by_cases hva : padicValRat p a = 0
  · exact hb p hp (by simpa [hva] using hab)
  · exact ha p hp hva

/-- Outside a set covering `a`, the odd excess of `a` vanishes. -/
private theorem padicExcess_toPadicUnits_eq_zero {p : Nat.Primes} {a : ℚˣ}
    (hv : padicValRat p (a : ℚ) = 0) : padicExcess p (toPadicUnits p a) = 0 :=
  padicExcess_eq_zero_of_even_valuation (by simp [hv])

/-- The sign term `sign(a) - 1` of the defect: `0` for positive and `6 = -2` for negative `a`. -/
private def realTerm (a : ℚˣ) : ZMod 8 :=
  if 0 < (a : ℚ) then 0 else 6

/-- The real place: `sign(ab) - 1 = (sign(a) - 1) + (sign(b) - 1) + 4 [(a, b)_∞ = -1]`. -/
private theorem realTerm_mul (a b : ℚˣ) :
    realTerm (a * b) = realTerm a + realTerm b +
      signBit (hilbertSymbol (toRealUnits a) (toRealUnits b)) := by
  have hcast (x : ℚˣ) : ((toRealUnits x : ℝˣ) : ℝ) = ((x : ℚ) : ℝ) := by
    simp [toRealUnits]
  simp only [signBit, hilbertSymbol_real, hcast, Rat.cast_lt_zero]
  rcases (a.ne_zero).lt_or_gt with ha | ha <;> rcases (b.ne_zero).lt_or_gt with hb | hb
  · simp only [realTerm, Units.val_mul, mul_pos_of_neg_of_neg ha hb, ↓reduceIte, ha.not_gt,
      hb.not_gt, ha, hb, and_self]
    decide
  · simp [realTerm, ha, hb, ha.not_gt, hb.not_gt]
  · simp [realTerm, ha, hb, ha.not_gt, hb.not_gt]
  · simp [realTerm, ha, hb, ha.not_gt, hb.not_gt, mul_pos ha hb]

/-- The defect of the oddity formula, with the odd excesses summed over `S`. -/
private noncomputable def defect (S : Finset Nat.Primes) (a : ℚˣ) : ZMod 8 :=
  realTerm a + (1 - padicTwoOddity (toPadicUnits 2 a)) +
    ∑ p ∈ S, padicExcess p (toPadicUnits p a)

/-- The defect does not depend on the set covering `a`. -/
private theorem defect_eq_of_subset {S T : Finset Nat.Primes} {a : ℚˣ} (h : Covers S a)
    (hT : ∀ p ∈ T, (p : ℕ) ≠ 2) (hST : S ⊆ T) : defect S a = defect T a := by
  rw [defect, defect, sum_subset hST fun p hpT hpS ↦
    padicExcess_toPadicUnits_eq_zero (by_contra fun hv ↦ hpS (h p (hT p hpT) hv))]

/-- At an odd prime where `a` and `b` are units, the Hilbert symbol `(a, b)_p` is `1`. -/
private theorem hilbertSymbol_toPadicUnits_eq_one {p : Nat.Primes} (hp : (p : ℕ) ≠ 2)
    {a b : ℚˣ} (ha : padicValRat p (a : ℚ) = 0) (hb : padicValRat p (b : ℚ) = 0) :
    hilbertSymbol (toPadicUnits p a) (toPadicUnits p b) = 1 := by
  -- Both are `p ^ 0` times their unit parts, so Serre's formula gives `1`.
  have hunit {x : ℚˣ} (hx : padicValRat p (x : ℚ) = 0) : (toPadicUnits p x : ℚ_[p]) =
      (p : ℚ_[p]) ^ (0 : ℤ) * (padicUnitPart p (toPadicUnits p x) : ℤ_[p]) := by
    simp [hx]
  rw [Padic.hilbertSymbol_formula_of_ne_two hp (hunit ha) (hunit hb)]
  simp

/-- **The defect is multiplicative.** This is where Hilbert's product formula enters: the local
defects of multiplicativity are the signs `(a, b)_v`, whose product over all places is `1`. -/
private theorem defect_mul {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2) {a b : ℚˣ}
    (ha : Covers S a) (hb : Covers S b) : defect S (a * b) = defect S a + defect S b := by
  classical
  have h2S : primeTwo ∉ S := fun h ↦ hS _ h rfl
  -- The product formula, with the finite places collected over `insert 2 S`.
  have hpf := finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one a b
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert primeTwo S) fun p hp ↦ by
    by_contra hpS
    have hp2 : (p : ℕ) ≠ 2 := fun h ↦ hpS (mem_insert.mpr (Or.inl (Subtype.ext h)))
    have hpS' : p ∉ S := fun h ↦ hpS (mem_insert_of_mem h)
    exact hp (hilbertSymbol_toPadicUnits_eq_one hp2
      (by_contra fun hv ↦ hpS' (ha p hp2 hv)) (by_contra fun hv ↦ hpS' (hb p hp2 hv))),
    prod_insert h2S] at hpf
  -- Read additively: the signs `(a, b)_v = -1` occur at an even number of places.
  have hsum := congrArg signBit hpf
  rw [signBit_mul, signBit_mul, signBit_prod] at hsum
  -- The term at `primeTwo` is the dyadic symbol of `a` and `b`, as `(primeTwo : ℕ)` is `2`.
  have htwo : signBit (hilbertSymbol (toPadicUnits (primeTwo : ℕ) a)
      (toPadicUnits (primeTwo : ℕ) b)) =
      signBit (hilbertSymbol (toPadicUnits 2 a) (toPadicUnits 2 b)) := rfl
  have hone : signBit 1 = 0 := by decide
  rw [htwo, hone] at hsum
  -- Expand each local term of the defect of `ab`.
  have hodd : ∑ p ∈ S, padicExcess p (toPadicUnits p (a * b)) =
      ∑ p ∈ S, padicExcess p (toPadicUnits p a) + ∑ p ∈ S, padicExcess p (toPadicUnits p b) +
        ∑ p ∈ S, signBit (hilbertSymbol (toPadicUnits p a) (toPadicUnits p b)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [map_mul, padicExcess_mul (hS p hp), signBit]
  have hdyadic : padicTwoOddity (toPadicUnits 2 (a * b)) = padicTwoOddity (toPadicUnits 2 a) +
      padicTwoOddity (toPadicUnits 2 b) - 1 +
        signBit (hilbertSymbol (toPadicUnits 2 a) (toPadicUnits 2 b)) := by
    rw [map_mul, padicTwoOddity_mul, signBit]
  rw [defect, defect, defect, realTerm_mul, hodd, hdyadic]
  linear_combination hsum -
    signBit_add_self (hilbertSymbol (toPadicUnits 2 a) (toPadicUnits 2 b))

/-! ### The defect on the generators of `ℚˣ` -/

/-- The defect of `-1` vanishes: `⟨-1⟩` has oddity `-1` and no odd excess. -/
private theorem defect_neg_one (S : Finset Nat.Primes) : defect S (-1) = 0 := by
  have h2 : padicTwoOddity (toPadicUnits 2 (-1)) = -1 := by
    rw [padicTwoOddity_of_eq_two_pow_mul_intCast 0 (m := -1) (by decide) (by simp)]
    simp
  rw [defect, h2, sum_eq_zero fun p _ ↦ padicExcess_toPadicUnits_eq_zero (by simp), realTerm,
    ite_eq_right (by norm_num)]
  decide

/-- The defect of a prime `q`, odd or not, vanishes. -/
private theorem defect_prime {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2) (q : ℕ)
    (hq : q.Prime) (hqS : Covers S q) :
    defect S (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)) = 0 := by
  have hpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have : Fact q.Prime := ⟨hq⟩
  -- Away from `q`, the image of `q` in `ℚ_p` is a unit.
  have hv {p : Nat.Primes} (hpq : (p : ℕ) ≠ q) : padicValRat p (q : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_primes hpq, Nat.cast_zero]
  rcases eq_or_ne q 2 with rfl | hq2
  · -- `⟨2⟩` has oddity `1`, and is a unit at every odd prime.
    have h2 : padicTwoOddity (toPadicUnits 2 (Units.mk0 ((2 : ℕ) : ℚ)
        (Nat.cast_ne_zero.mpr hq.ne_zero))) = 1 := by
      rw [padicTwoOddity_of_eq_two_pow_mul_intCast 1 (m := 1) odd_one (by simp)]
      simp
    rw [defect, h2, sum_eq_zero fun p hp ↦ padicExcess_toPadicUnits_eq_zero
      (hv (hS p hp))]
    simp [realTerm]
  · -- `⟨q⟩` has oddity `q` and `q`-excess `q - 1`, and no other excess.
    let q' : Nat.Primes := ⟨q, hq⟩
    have hqS' : q' ∈ S := hqS q' hq2 (by
      simp [q', padicValRat.of_nat, Nat.multiplicity_self hq.one_lt])
    have h2 : padicTwoOddity (toPadicUnits 2 (Units.mk0 (q : ℚ)
        (Nat.cast_ne_zero.mpr hq.ne_zero))) = q := by
      rw [padicTwoOddity_of_eq_two_pow_mul_intCast 0 (m := q) (hq.odd_of_ne_two hq2).natCast
        (by simp)]
      simp
    have hq' : padicExcess (q' : ℕ) (toPadicUnits (q' : ℕ) (Units.mk0 (q : ℚ)
        (Nat.cast_ne_zero.mpr hq.ne_zero))) = q - 1 := by
      rw [padicExcess_of_eq_pow_mul hq2 1 (u := 1) (by simp [q'])]
      simp
    rw [defect, h2, sum_eq_single_of_mem q' hqS' fun p _ hpq ↦ ?_, hq']
    · simp [realTerm, hpos]
    · exact padicExcess_toPadicUnits_eq_zero (hv fun h ↦ hpq (Subtype.ext h))

/-- The defect of a nonzero natural number vanishes. -/
private theorem defect_natCast {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2) (n : ℕ)
    (hn : (n : ℚ) ≠ 0) (hnS : Covers S n) : defect S (Units.mk0 (n : ℚ) hn) = 0 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one =>
    have hc : Covers S ((1 : ℚˣ) : ℚ) := by simpa using hnS
    have h := defect_mul hS hc hc
    rw [mul_one] at h
    rw [show Units.mk0 ((1 : ℕ) : ℚ) hn = 1 from Units.ext (by simp)]
    exact left_eq_add.mp h
  | prime q hq => exact defect_prime hS q hq hnS
  | mul a b iha ihb =>
    have ha0 : (a : ℚ) ≠ 0 := fun h ↦ hn (by rw [Nat.cast_mul, h, zero_mul])
    have hb0 : (b : ℚ) ≠ 0 := fun h ↦ hn (by rw [Nat.cast_mul, h, mul_zero])
    have hca : Covers S a := hnS.of_natCast_mul_left hb0
    have hcb : Covers S b := Covers.of_natCast_mul_left ha0 (by rwa [mul_comm])
    rw [show Units.mk0 ((a * b : ℕ) : ℚ) hn = Units.mk0 (a : ℚ) ha0 * Units.mk0 (b : ℚ) hb0 from
      Units.ext (by simp), defect_mul hS hca hcb, iha ha0 hca, ihb hb0 hcb, add_zero]

/-- The defect of a nonzero integer vanishes. -/
private theorem defect_intCast {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2) (m : ℤ)
    (hm : (m : ℚ) ≠ 0) (hmS : Covers S m) : defect S (Units.mk0 (m : ℚ) hm) = 0 := by
  have hn : ((m.natAbs : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Int.natAbs_ne_zero]
    exact_mod_cast hm
  have hnS : Covers S (m.natAbs : ℕ) := by
    intro p hp hv
    refine hmS p hp ?_
    rcases Int.natAbs_eq m with h | h
    · rw [h, Int.cast_natCast]
      exact hv
    · rw [h, Int.cast_neg, Int.cast_natCast, padicValRat.neg]
      exact hv
  rcases Int.natAbs_eq m with h | h
  · rw [show Units.mk0 (m : ℚ) hm = Units.mk0 ((m.natAbs : ℕ) : ℚ) hn from
      Units.ext (by rw [Units.val_mk0, Units.val_mk0, h, Int.natAbs_natCast, Int.cast_natCast])]
    exact defect_natCast hS _ hn hnS
  · have hc : Covers S ((-1 : ℚˣ) : ℚ) := fun p _ hv ↦ absurd (by simp) hv
    have hcast : (m : ℚ) = -((m.natAbs : ℕ) : ℚ) := by exact_mod_cast h
    rw [show Units.mk0 (m : ℚ) hm = -1 * Units.mk0 ((m.natAbs : ℕ) : ℚ) hn from
      Units.ext (by rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0,
        Units.val_mk0, hcast, neg_one_mul]),
      defect_mul hS hc (by simpa using hnS), defect_neg_one, defect_natCast hS _ hn hnS,
      add_zero]

/-- **The defect vanishes on `ℚˣ`.** -/
private theorem defect_eq_zero {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2) (a : ℚˣ)
    (haS : Covers S a) : defect S a = 0 := by
  classical
  -- Enlarge `S` by the odd primes dividing the denominator `d` of `a`; write `a d = n`.
  set d := (a : ℚ).den
  set n := (a : ℚ).num
  let T : Finset Nat.Primes := S ∪ (d.primeFactors.subtype Nat.Prime).filter fun p ↦ (p : ℕ) ≠ 2
  have hT : ∀ p ∈ T, (p : ℕ) ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact (mem_filter.mp hp).2
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a : ℚ).den_ne_zero
  have hdT : Covers T d := by
    intro p hp hv
    refine mem_union_right _ (mem_filter.mpr ⟨mem_subtype.mpr ?_, hp⟩)
    refine Nat.mem_primeFactors.mpr ⟨p.property, ?_, (a : ℚ).den_ne_zero⟩
    by_contra hpd
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hpd, Nat.cast_zero] at hv
    exact hv rfl
  have haT : Covers T a := haS.mono subset_union_left
  have hnd : (n : ℚ) = (a : ℚ) * d := (Rat.mul_den_eq_num (a : ℚ)).symm
  have hn0 : (n : ℚ) ≠ 0 := by
    rw [hnd]
    exact mul_ne_zero a.ne_zero hd0
  have hnT : Covers T n := by
    rw [hnd]
    exact Covers.mul haT hdT
  have h := defect_intCast hT n hn0 hnT
  rw [show Units.mk0 (n : ℚ) hn0 = a * Units.mk0 (d : ℚ) hd0 from Units.ext (by simp [hnd]),
    defect_mul hT haT (by simpa using hdT), defect_natCast hT d hd0 hdT, add_zero] at h
  rw [defect_eq_of_subset haS hT subset_union_left, h]

/-- **The oddity formula for rank-one forms over `ℚ`.** For `a ∈ ℚˣ` and a finite set `S` of odd
primes containing every odd prime `p` with `v_p(a) ≠ 0`, the oddity of `a` in `ℚ_2` is the sign
of `a` plus the sum over `p ∈ S` of the `p`-excesses of `a`, modulo eight. -/
theorem padicTwoOddity_eq_sign_add_sum_padicExcess (a : ℚˣ) {S : Finset Nat.Primes}
    (hS : ∀ p ∈ S, (p : ℕ) ≠ 2)
    (haS : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → padicValRat p (a : ℚ) ≠ 0 → p ∈ S) :
    padicTwoOddity (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom a) =
      (SignType.sign (a : ℚ) : ZMod 8) +
        ∑ p ∈ S, padicExcess p (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a) := by
  have h := defect_eq_zero hS a haS
  rw [defect, realTerm] at h
  rcases (a.ne_zero).lt_or_gt with ha | ha
  · rw [ite_eq_right ha.not_gt] at h
    rw [sign_neg ha, SignType.coe_neg_one]
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination -h + h8
  · rw [ite_eq_left ha] at h
    rw [sign_pos ha, SignType.coe_one]
    linear_combination -h

/-- Every `a ∈ ℚˣ` has nonzero valuation at only finitely many odd primes. -/
private theorem exists_finset_covers (a : ℚˣ) :
    ∃ T : Finset Nat.Primes, (∀ p ∈ T, (p : ℕ) ≠ 2) ∧ Covers T a := by
  -- Such a prime divides the numerator or the denominator of `a`.
  have hfin : {p : Nat.Primes | (p : ℕ) ≠ 2 ∧ padicValRat p (a : ℚ) ≠ 0}.Finite := by
    refine ((((a : ℚ).num.natAbs * (a : ℚ).den).primeFactors.finite_toSet).preimage
      Subtype.val_injective.injOn).subset fun p ⟨_, hv⟩ ↦ ?_
    have hn : (a : ℚ).num.natAbs * (a : ℚ).den ≠ 0 :=
      mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) (a : ℚ).den_ne_zero
    refine Nat.mem_primeFactors.mpr ⟨p.prop, ?_, hn⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact hv ((padicValRat.eq_zero_iff a.ne_zero).mpr ⟨fun h ↦ hdvd (dvd_mul_of_dvd_left h _),
      fun h ↦ hdvd (dvd_mul_of_dvd_right h _)⟩)
  exact ⟨hfin.toFinset, fun p hp ↦ (hfin.mem_toFinset.mp hp).1,
    fun p hp hv ↦ hfin.mem_toFinset.mpr ⟨hp, hv⟩⟩

/-- **The oddity formula for diagonal forms over `ℚ`.** For a diagonal form `⟨w i⟩` with weights
`w i ∈ ℚˣ` and a finite set `S` of odd primes outside which its `p`-excess `∑ᵢ e_p(w i)`
vanishes, the oddity `∑ᵢ o(w i)` of the form in `ℚ_2` is its signature `∑ᵢ sign(w i)` plus the
sum over `p ∈ S` of its `p`-excesses, modulo eight. -/
theorem sum_padicTwoOddity_eq_sum_sign_add_sum_sum_padicExcess {ι : Type*} [Fintype ι]
    (w : ι → ℚˣ) {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2)
    (hw : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → p ∉ S →
      ∑ i, padicExcess p (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (w i)) = 0) :
    ∑ i, padicTwoOddity (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (w i)) =
      ∑ i, (SignType.sign (w i : ℚ) : ZMod 8) +
        ∑ p ∈ S, ∑ i, padicExcess p (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (w i)) := by
  classical
  -- Enlarge `S` by the odd primes at which some weight has nonzero valuation.
  choose T hT2 hTw using fun i ↦ exists_finset_covers (w i)
  have hT'2 : ∀ p ∈ S ∪ univ.biUnion T, (p : ℕ) ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hS p hp
    · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
      exact hT2 i p hi
  -- Sum the rank-one formulas, then drop the primes outside `S`, where the excess vanishes.
  have h i := padicTwoOddity_eq_sign_add_sum_padicExcess (w i) hT'2
    fun p hp hv ↦ mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hTw i p hp hv⟩)
  rw [sum_congr rfl fun i _ ↦ h i, sum_add_distrib, sum_comm,
    ← sum_subset subset_union_left fun p hp hpS ↦ hw p (hT'2 p hp) hpS]

end TauCeti
