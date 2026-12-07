/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Divisibility read off congruences modulo `n`

Facts about integers read off congruences in `ZMod n`, and divisibility inside the ring `ZMod n`
itself.

A linear congruence with unit coefficient is solvable: if `b` is a unit modulo `n`, then some
residue `j : ZMod n` satisfies `n ∣ a - j.val * b` over `ℤ`. The solution is `j = a b⁻¹`, and it
is returned as a residue class together with its canonical representative `j.val`, which is the
form a coset representative indexed by `Fin n` needs.

`ZMod.exists_dvd_sub_val_mul` was extracted from
`TauCeti/NumberTheory/ModularForms/CongruenceSubgroups.lean`, where it was private; that index
calculation was ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean`, Chris Birkbeck, Apache-2.0). The lemma is
consumed there and in `HeckeRing/GL2/Gamma1/CoprimeCosets.lean`.

`ZMod.natCast_dvd_val_sub_of_unitsMap_eq` is adapted from the same project (Chris Birkbeck,
`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `2baa76f74`, file
`projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean`, declaration
`natCast_val_sub_dvd_of_unitsMap_eq` (:665). Three departures from the source: it is stated for an
arbitrary divisor `d ∣ N` rather than only for the reduction modulo `N / l`, which is all its
proof uses, it drops the source's nonzero-modulus hypothesis `[NeZero N]` (so it covers `N = 0`),
and the name places the divisibility in Mathlib's operand order.

## Main definitions

* `ZMod.unitsEquivPi`: the Chinese remainder isomorphism for units,
  `(ℤ/n)ˣ ≃* Π p ∣ n, (ℤ/p ^ v_p(n))ˣ`.

## Main results

* `ZMod.natCast_eq_neg_of_dvd_add`: if `n ∣ b + b'`, then `b' = -b` in `ZMod n`.
* `ZMod.dvd_val_intCast_iff`: divisibility of an integer by a divisor of the modulus can be read
  off the representative of its residue.
* `ZMod.natCast_dvd_iff_dvd_val`: for a divisor `d` of the modulus, divisibility by `d` in
  `ZMod n` can be read off the canonical representative.
* `ZMod.natCast_dvd_intCast_iff`: for a divisor `d` of the modulus, the residue of an integer is
  divisible by `d` in `ZMod n` exactly when the integer is.
* `ZMod.natCast_val_div_eq_intCast_div`: division of a residue representative agrees with
  division of the original integer modulo the corresponding divisor of the residue modulus.
* `ZMod.exists_dvd_sub_val_mul`: the congruence `j b ≡ a (mod n)` has a solution `j : ZMod n`
  whenever `b` is a unit modulo `n`.
* `ZMod.natCast_dvd_val_sub_of_unitsMap_eq`: two units with the same image under `ZMod.unitsMap`
  along `d ∣ N` have `ZMod.val`s congruent modulo `d`, as integers.
* `ZMod.intCast_lcm_eq_of_eq_of_eq`: one residue modulo `lcm a b` from the residues modulo `a`
  and `b` — the Chinese remainder theorem for a single integer.
* `ZMod.natCast_natAbs_eq_of_mul_nonneg`: congruent integers with nonnegative product have
  congruent absolute values.
* `ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd`: a residue modulo `n` is determined by its
  reductions modulo the prime powers dividing `n`.
* `ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd`: the same for units, through
  `ZMod.unitsMap`.
* `ZMod.equivPi_apply`: the components of Mathlib's Chinese remainder isomorphism `ZMod.equivPi`
  are the reductions modulo the prime powers exactly dividing `n`.
* `ZMod.unitsEquivPi_apply`, `ZMod.unitsMap_unitsEquivPi_symm`: the same for `ZMod.unitsEquivPi`.
* `ZMod.dvd_of_forall_mul_eq_zero`: divisibility inside `ZMod n` from annihilators: if every `r`
  with `r d = 0` has `r x = 0`, then `d ∣ x`.
-/

public section

namespace ZMod

/-- If `n ∣ b + b'`, then `b' = -b` in `ZMod n`. -/
theorem natCast_eq_neg_of_dvd_add {n b b' : ℕ} (h : n ∣ b + b') : (b' : ZMod n) = -b := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact h

/-- Divisibility of an integer `x` by a divisor `d` of the modulus `N` can be read off the
representative of its residue modulo `N`. -/
theorem dvd_val_intCast_iff {N d : ℕ} (hd : d ∣ N) (x : ℤ) :
    d ∣ (x : ZMod N).val ↔ (d : ℤ) ∣ x := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact Int.natCast_dvd.symm
  · have : NeZero N := ⟨hN⟩
    rw [← Int.natCast_dvd_natCast, ZMod.val_intCast, Int.emod_def,
      dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)]

/-- For a divisor `d` of the modulus `n`, a residue is divisible by `d` in `ZMod n` exactly when
its canonical representative `ZMod.val` is divisible by `d`. -/
theorem natCast_dvd_iff_dvd_val {n d : ℕ} (hd : d ∣ n) (x : ZMod n) :
    (d : ZMod n) ∣ x ↔ d ∣ x.val := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `ZMod 0` is `ℤ` by definition, with its ring structure and casts, and `ZMod.val` at
    -- modulus `0` is `Int.natAbs`; Mathlib states no lemma for this case, so `change` exposes it.
    change (d : ℤ) ∣ (show ℤ from x) ↔ d ∣ (show ℤ from x).natAbs
    exact Int.natCast_dvd
  have : NeZero n := ⟨hn⟩
  constructor
  · rintro ⟨y, rfl⟩
    rw [val_mul, val_natCast, Nat.dvd_mod_iff hd]
    exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hd).mpr dvd_rfl) _
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← natCast_zmod_val x, hk, Nat.cast_mul]⟩

/-- For a divisor `d` of the modulus `n`, the residue of an integer `z` is divisible by `d` in
`ZMod n` exactly when `d` divides `z`. -/
theorem natCast_dvd_intCast_iff {n d : ℕ} (hd : d ∣ n) (z : ℤ) :
    (d : ZMod n) ∣ (z : ZMod n) ↔ (d : ℤ) ∣ z := by
  rw [natCast_dvd_iff_dvd_val hd, dvd_val_intCast_iff hd]

/-- Dividing a residue representative by `d` agrees modulo `m` with dividing the original
integer, when `m * d` divides the residue modulus. -/
theorem natCast_val_div_eq_intCast_div {N m d : ℕ} [NeZero N] (hmd : m * d ∣ N) (x : ℤ) :
    (((x : ZMod N).val / d : ℕ) : ZMod m) = ((x / d : ℤ) : ZMod m) := by
  have hd0 : (d : ℤ) ≠ 0 := by
    intro hzero
    have hd0 : d = 0 := by exact_mod_cast hzero
    exact NeZero.ne N (by simpa [hd0] using hmd)
  have hmd' : (m : ℤ) * d ∣ N := by exact_mod_cast hmd
  obtain ⟨k, hk⟩ : (m : ℤ) * d ∣ ((x : ZMod N).val : ℤ) - x :=
    hmd'.trans ((intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp))
  have hval : ((x : ZMod N).val : ℤ) = x + d * (m * k) := by linarith
  rw [← Int.cast_natCast, Int.natCast_div, hval, Int.add_mul_ediv_left _ _ hd0,
    intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by ring⟩

/-- **A linear congruence with unit coefficient is solvable.** If `b` is a unit modulo `n`, then
`n ∣ a - j.val * b` for some `j : ZMod n`, namely `j = a b⁻¹`. -/
lemma exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ)
    (hb : IsUnit ((b : ℤ) : ZMod n)) : ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨(a : ZMod n) * ↑u⁻¹, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  -- the coerced product collapses: `↑b = ↑u` by `hu`, and `u⁻¹ * u = 1` in the units
  have hunit : (↑u⁻¹ * ((b : ℤ) : ZMod n) : ZMod n) = 1 := by rw [← hu, Units.inv_mul]
  rw [hunit, mul_one, sub_self]

/-- **From equal reductions to an integer congruence.** Two units with the same image under the
reduction `(ZMod N)ˣ → (ZMod d)ˣ` along `d ∣ N` have `ZMod.val`s congruent modulo `d`, as integers
(canonical representatives when `N ≠ 0`, absolute values when `N = 0`). This is the bridge from
unit bookkeeping to statements about integer matrix entries. -/
theorem natCast_dvd_val_sub_of_unitsMap_eq {N : ℕ} {d : ℕ} (hd : d ∣ N)
    (u u' : (ZMod N)ˣ) (h_eq : unitsMap hd u = unitsMap hd u') :
    (d : ℤ) ∣ (((u : ZMod N).val : ℤ) - ((u' : ZMod N).val : ℤ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- `ZMod 0 = ℤ`, where `val` is `Int.natAbs`: both units have `val = 1`
    simp [ZMod.val_unit'.mp u.isUnit, ZMod.val_unit'.mp u'.isUnit]
  have : NeZero N := ⟨hN⟩
  have h_cast : castHom hd (ZMod d) (u : ZMod N) = castHom hd (ZMod d) (u' : ZMod N) := by
    have hh := congr_arg Units.val h_eq
    rwa [unitsMap_val, unitsMap_val] at hh
  rw [← intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [natCast_val (u' : ZMod N), natCast_val (u : ZMod N),
    ← castHom_apply (h := hd) (u' : ZMod N), ← castHom_apply (h := hd) (u : ZMod N), h_cast]

/-- **One residue modulo a least common multiple** from the residues modulo the two moduli: the
Chinese remainder theorem `Int.modEq_and_modEq_iff_modEq_lcm`, read in `ZMod`. -/
theorem intCast_lcm_eq_of_eq_of_eq {a b : ℕ} {x y : ℤ} (ha : (x : ZMod a) = y)
    (hb : (x : ZMod b) = y) : (x : ZMod (Nat.lcm a b)) = y := by
  rw [ZMod.intCast_eq_intCast_iff] at ha hb ⊢
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨ha, hb⟩

/-- **Congruent integers with nonnegative product have congruent absolute values.** If
`z * w ≥ 0` and `z ≡ w` modulo `m`, then `|z| ≡ |w|` modulo `m`. -/
theorem natCast_natAbs_eq_of_mul_nonneg {m : ℕ} {z w : ℤ} (hzw : 0 ≤ z * w)
    (h : (z : ZMod m) = w) : (z.natAbs : ZMod m) = w.natAbs := by
  rcases hzw.lt_or_eq with hzw | hzw
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hzw with ⟨hz, hw⟩ | ⟨hz, hw⟩ <;>
      simp [← Int.cast_natCast (R := ZMod m), abs_of_pos, abs_of_neg, hz, hw, h]
  -- if one of them vanishes, both are divisible by `m`, and so are their absolute values
  rcases mul_eq_zero.mp hzw.symm with rfl | rfl
  · rw [Int.cast_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [Int.natAbs_zero, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd.mp h
  · rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [Int.natAbs_zero, Nat.cast_zero, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd.mp h

/-- **A residue is determined by its reductions modulo prime powers.** Two residues modulo `n`
whose reductions modulo every prime power `p ^ k` dividing `n` agree are equal: the Chinese
remainder theorem in its uniqueness form, along the prime factorization of `n`, when `n ≠ 0`.
For `n = 0`, it says that an integer is determined by its reductions modulo all prime powers. -/
theorem eq_of_forall_cast_eq_of_prime_pow_dvd {n : ℕ} {x y : ZMod n}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → p ^ k ∣ n → (cast x : ZMod (p ^ k)) = cast y) : x = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- over `ℤ`, a difference divisible by arbitrarily large powers of `2` vanishes
    obtain ⟨x, rfl⟩ : ∃ z : ℤ, (z : ZMod 0) = x := ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ z : ℤ, (z : ZMod 0) = y := ⟨y, rfl⟩
    have h2 : ∀ k : ℕ, k ≠ 0 → (x : ZMod (2 ^ k)) = y := fun k hk ↦
      h 2 k Nat.prime_two hk (dvd_zero _)
    suffices x = y by rw [this]
    refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (m := (2 : ℤ) ^ ((x - y).natAbs + 1)) ?_ ?_)
    · exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using (h2 _ (by omega)).symm)
    · rw [Int.abs_eq_natAbs, pow_succ]
      have : (x - y).natAbs < 2 ^ (x - y).natAbs := Nat.lt_two_pow_self
      have : ((x - y).natAbs : ℤ) < 2 ^ (x - y).natAbs := by exact_mod_cast this
      omega
  have : NeZero n := ⟨hn⟩
  -- The difference is the cast of its value, which `n` divides because every prime power
  -- dividing `n` does.
  rw [← sub_eq_zero, ← natCast_zmod_val (x - y), natCast_eq_zero_iff]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [← natCast_eq_zero_iff, natCast_val, cast_sub hpk, h p k hp hk hpk, sub_self]

/-- **A unit is determined by its reductions modulo prime powers.** Two units modulo `n` whose
images under `ZMod.unitsMap` agree for every prime power `p ^ k` dividing `n` are equal. -/
theorem units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd {n : ℕ} {u v : (ZMod n)ˣ}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → (hpk : p ^ k ∣ n) → unitsMap hpk u = unitsMap hpk v) :
    u = v :=
  Units.ext <| eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦
    congr_arg Units.val (h p k hp hk hpk)

/-- The component at `p` of the Chinese remainder isomorphism `ZMod.equivPi` is reduction modulo
`p ^ n.factorization p`. -/
@[simp]
theorem equivPi_apply (n : ℕ) (hn : n ≠ 0) (x : ZMod n) (p : n.primeFactors) :
    equivPi n hn x p = castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x :=
  RingHom.congr_fun
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (equivPi n hn).toRingHom)
      (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) x

/-- **The Chinese remainder theorem for units**: `(ℤ/n)ˣ` is the product of the unit groups
modulo the prime powers exactly dividing `n`. -/
noncomputable def unitsEquivPi {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ :=
  (Units.mapEquiv (equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

/-- The component at `p` of `ZMod.unitsEquivPi` is reduction modulo `p ^ v_p(n)`. -/
@[simp]
theorem unitsEquivPi_apply {n : ℕ} (hn : n ≠ 0) (u : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsEquivPi hn u p = unitsMap (Nat.ordProj_dvd n p) u := by
  ext
  simp [unitsEquivPi, MulEquiv.piUnits, unitsMap_def]

/-- The unit of `ℤ/n` with components `v` reduces to `v p` modulo `p ^ v_p(n)`. -/
@[simp]
theorem unitsMap_unitsEquivPi_symm {n : ℕ} (hn : n ≠ 0)
    (v : Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ) (p : n.primeFactors) :
    unitsMap (Nat.ordProj_dvd n p) ((unitsEquivPi hn).symm v) = v p := by
  rw [← unitsEquivPi_apply hn, MulEquiv.apply_symm_apply]

/-- **Divisibility in `ℤ/nℤ` from annihilators.** If every `r : ZMod n` with `r * d = 0` also has
`r * x = 0`, then `d ∣ x`. With `g = gcd(d, n)`, the element `n / g` kills `d`, hence `x`, so `g`
divides `x`; and `g = d * d⁻¹` is a multiple of `d` in `ZMod n` (`ZMod.mul_inv_eq_gcd`). -/
theorem dvd_of_forall_mul_eq_zero {n : ℕ} [NeZero n] {d x : ZMod n}
    (h : ∀ r : ZMod n, r * d = 0 → r * x = 0) : d ∣ x := by
  set g := Nat.gcd d.val n
  obtain ⟨m, hm⟩ : g ∣ n := Nat.gcd_dvd_right _ _
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [hm, h0, mul_zero])
  -- `m = n / g` kills `d`
  have hmd : (m : ZMod n) * d = 0 := by
    obtain ⟨k, hk⟩ : g ∣ d.val := Nat.gcd_dvd_left _ _
    rw [← natCast_zmod_val d, ← Nat.cast_mul, natCast_eq_zero_iff, hk]
    exact ⟨k, by rw [← mul_assoc, mul_comm m g, ← hm]⟩
  -- hence `m` kills `x`, so `g ∣ x.val`
  have hgx : g ∣ x.val := by
    have hmx := h _ hmd
    rw [← natCast_zmod_val x, ← Nat.cast_mul, natCast_eq_zero_iff] at hmx
    refine (Nat.mul_dvd_mul_iff_left hmpos).1 ?_
    rwa [mul_comm m g, ← hm]
  calc d ∣ (g : ZMod n) := ⟨d⁻¹, (mul_inv_eq_gcd d).symm⟩
    _ ∣ (x.val : ZMod n) := Nat.cast_dvd_cast hgx
    _ = x := natCast_zmod_val x

end ZMod
