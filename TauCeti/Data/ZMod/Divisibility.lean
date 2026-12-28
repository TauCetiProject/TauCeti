/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.Data.Int.Cast.Divisibility

/-!
# Divisibility read off congruences modulo `n`

Facts about integers read off congruences in `ZMod n` and linear congruences modulo a nonzero
modulus `n`.

For `n ≠ 0`, a linear congruence `j b ≡ a (mod n)` has a solution `j : ZMod n` with canonical
representative `j.val` satisfying `n ∣ a - j.val * b` over `ℤ` if and only if `gcd b n ∣ a`
(`ZMod.exists_dvd_sub_val_mul_iff_gcd_dvd`). In particular, when `b` is a unit modulo `n ≠ 0`,
a solution `j : ZMod n` with canonical representative `j.val` always exists
(`ZMod.exists_dvd_sub_val_mul`), which is the form a coset representative indexed by `Fin n` needs.

`ZMod.exists_dvd_sub_val_mul` is adapted from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean`, Chris Birkbeck, Apache-2.0).
`ZMod.natCast_dvd_val_sub_of_unitsMap_eq` is adapted from the same project (Chris Birkbeck,
`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `2baa76f74`, file
`projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean`, declaration
`natCast_val_sub_dvd_of_unitsMap_eq` (:665), generalized to an arbitrary divisor `d ∣ N` without
`[NeZero N]`.

## Main results

* `ZMod.dvd_val_intCast_iff`: divisibility of an integer by a divisor of the modulus can be read
  off the representative of its residue.
* `ZMod.natCast_dvd_iff_dvd_val`: for a divisor `d` of the modulus, divisibility by `d` in
  `ZMod n` can be read off the canonical representative.
* `ZMod.natCast_dvd_intCast_iff`: for a divisor `d` of the modulus, the residue of an integer is
  divisible by `d` in `ZMod n` exactly when the integer is; `ZMod.natCast_pow_dvd_intCast_iff` is
  the case of a power `p ^ k` modulo `p ^ M`.
* `ZMod.natCast_val_div_eq_intCast_div`: for `N ≠ 0`, division of a residue representative agrees
  with division of the original integer modulo the corresponding divisor of `N`.
* `ZMod.exists_dvd_sub_val_mul_iff_gcd_dvd`: for `n ≠ 0`, there is `j : ZMod n` whose canonical
  representative `j.val` satisfies `n ∣ a - j.val * b` if and only if `Int.gcd b n ∣ a`.
* `ZMod.exists_dvd_sub_val_mul`: for `n ≠ 0`, whenever `b` is a unit modulo `n`, there is
  `j : ZMod n` whose canonical representative `j.val` satisfies `n ∣ a - j.val * b`.
* `ZMod.natCast_dvd_val_sub_of_unitsMap_eq`: two units with the same image under `ZMod.unitsMap`
  along `d ∣ N` have `ZMod.val`s congruent modulo `d`, as integers.
* `ZMod.fun_val_div_natCast_ne_fun_intCast`: dividing the least nonnegative representatives of a
  nonzero family of residues modulo `N` by `N` gives a nonintegral family in a characteristic-zero
  division ring.
-/

public section

namespace ZMod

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

/-- For `k ≤ M`, the residue of an integer `z` modulo `p ^ M` is divisible by `p ^ k` in
`ZMod (p ^ M)` exactly when `p ^ k` divides `z`. -/
theorem natCast_pow_dvd_intCast_iff {p M k : ℕ} (hk : k ≤ M) (z : ℤ) :
    (p : ZMod (p ^ M)) ^ k ∣ (z : ZMod (p ^ M)) ↔ (p : ℤ) ^ k ∣ z := by
  simpa only [Nat.cast_pow] using natCast_dvd_intCast_iff (pow_dvd_pow p hk) z

/-- Dividing a residue representative by `d` agrees modulo `m` with dividing the original
integer, when `N ≠ 0` and `m * d` divides `N`. -/
theorem natCast_val_div_eq_intCast_div {N m d : ℕ} [NeZero N] (hmd : m * d ∣ N) (x : ℤ) :
    (((x : ZMod N).val / d : ℕ) : ZMod m) = ((x / d : ℤ) : ZMod m) := by
  have hd0 : (d : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne N) hmd))
  obtain ⟨k, hk⟩ : (m : ℤ) * d ∣ ((x : ZMod N).val : ℤ) - x :=
    dvd_trans (by exact_mod_cast hmd) ((intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp))
  have hval : ((x : ZMod N).val : ℤ) = x + d * (m * k) := by grind
  rw [← Int.cast_natCast, Int.natCast_div, hval, Int.add_mul_ediv_left _ _ hd0,
    intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by ring⟩

/-- **Solvability of a linear congruence modulo `n ≠ 0`.** For `n ≠ 0`, there is a residue
`j : ZMod n` whose canonical representative `j.val` satisfies `n ∣ a - j.val * b` if and only if
`Int.gcd b n ∣ a`. -/
theorem exists_dvd_sub_val_mul_iff_gcd_dvd (n : ℕ) [NeZero n] (a b : ℤ) :
    (∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b) ↔ (Int.gcd b n : ℤ) ∣ a := by
  constructor
  · rintro ⟨j, hj⟩
    have h1 : (Int.gcd b n : ℤ) ∣ a - (j.val : ℤ) * b := (Int.gcd_dvd_right b n).trans hj
    have h2 : (Int.gcd b n : ℤ) ∣ (j.val : ℤ) * b := dvd_mul_of_dvd_right (Int.gcd_dvd_left b n) _
    simpa only [sub_add_cancel] using dvd_add h1 h2
  · rintro ⟨k, rfl⟩
    refine ⟨((k * Int.gcdA b n : ℤ) : ZMod n), ?_⟩
    rw [← intCast_zmod_eq_zero_iff_dvd]
    have hbez : (Int.gcd b n : ZMod n) = (b : ZMod n) * Int.gcdA b n := by
      simpa using congrArg ((↑) : ℤ → ZMod n) (Int.gcd_eq_gcd_ab b n)
    push_cast
    rw [natCast_zmod_val, hbez]
    ring

/-- **A linear congruence with unit coefficient is solvable modulo `n ≠ 0`.** For `n ≠ 0`, if `b`
is a unit modulo `n`, then there is a residue `j : ZMod n` whose canonical representative `j.val`
satisfies `n ∣ a - j.val * b`. -/
theorem exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ) (hb : IsUnit (b : ZMod n)) :
    ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b :=
  (exists_dvd_sub_val_mul_iff_gcd_dvd n a b).mpr <| by
    rw [Int.gcd_comm, Int.isCoprime_iff_gcd_eq_one.mp ((isUnit_intCast_iff_isCoprime b n).mp hb)]
    exact one_dvd a

/-- **From equal reductions to an integer congruence.** Two units with the same image under the
reduction `(ZMod N)ˣ → (ZMod d)ˣ` along `d ∣ N` have `ZMod.val`s congruent modulo `d`, as integers
(canonical representatives when `N ≠ 0`, absolute values when `N = 0`). -/
theorem natCast_dvd_val_sub_of_unitsMap_eq {N d : ℕ} {hd : d ∣ N}
    {u u' : (ZMod N)ˣ} (h_eq : unitsMap hd u = unitsMap hd u') :
    (d : ℤ) ∣ (((u : ZMod N).val : ℤ) - ((u' : ZMod N).val : ℤ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- `ZMod 0 = ℤ`, where `val` is `Int.natAbs`: both units have `val = 1`
    simp [val_unit'.mp u.isUnit, val_unit'.mp u'.isUnit]
  have : NeZero N := ⟨hN⟩
  have h_cast : ((u : ZMod N).val : ZMod d) = ((u' : ZMod N).val : ZMod d) := by
    simpa only [unitsMap_val, cast_eq_val] using congr_arg Units.val h_eq
  rw [← intCast_eq_intCast_iff_dvd_sub]
  exact_mod_cast h_cast.symm

/-- Dividing the least nonnegative representatives of a nonzero family of residues modulo `N` by
`N` cannot give an integer family in a characteristic-zero division ring. -/
theorem fun_val_div_natCast_ne_fun_intCast {ι K : Type*} [DivisionRing K] [CharZero K]
    {N : ℕ} [NeZero N] {a : ι → ZMod N} (ha : a ≠ 0) (t : ι → ℤ) :
    (fun j ↦ ((a j).val : K) / N) ≠ fun j ↦ (t j : K) := by
  have hdvd : ¬ ∀ j, (N : ℤ) ∣ ((a j).val : ℤ) := fun h ↦ ha <| funext fun j ↦ by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h j)
  simpa using Int.fun_cast_div_natCast_ne_fun_cast (K := K) hdvd t

end ZMod
