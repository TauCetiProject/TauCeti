/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# The Chinese remainder theorem for `ZMod n` and `(ZMod n)ˣ`

This module gathers Chinese remainder results for `ZMod n` and its unit group `(ZMod n)ˣ`:

* **Coprime and gcd–lcm forms**: `ZMod.chineseRemainder_apply_eq_castHom` computes the components
  of Mathlib's `ZMod.chineseRemainder` as reductions modulo the two factors. Without coprimality,
  `ZMod a × ZMod b` is still isomorphic to `ZMod (gcd a b) × ZMod (lcm a b)` as a ring
  (`ZMod.nonempty_ringEquiv_gcd_lcm`), bringing a product of cyclic groups into invariant-factor
  form.
* **LCM and prime-power uniqueness**: two integers agree modulo `lcm a b` if and only if they
  agree modulo both `a` and `b` (`ZMod.intCast_lcm_eq_intCast_iff`), and a residue modulo
  `N = lcm a b` is determined by its reductions modulo `a` and `b`
  (`ZMod.eq_of_castHom_eq_of_castHom_eq`). More generally, a residue or unit modulo `n` is
  determined by its reductions modulo the prime powers dividing `n`
  (`ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd`,
  `ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd`).
* **Prime-power product isomorphisms**: for `n ≠ 0`, `ZMod.equivPi_apply` identifies the components
  of Mathlib's `ZMod.equivPi` as reductions modulo `p ^ v_p(n)`, and `ZMod.unitsEquivPi` lifts this
  to the unit group `(ℤ/n)ˣ ≃* Π p ∣ n, (ℤ/p ^ v_p(n))ˣ` (`ZMod.unitsEquivPi_apply`,
  `ZMod.unitsMap_unitsEquivPi_symm`).

## Main definitions

* `ZMod.unitsEquivPi`: for `n ≠ 0`, the Chinese remainder isomorphism for units,
  `(ℤ/n)ˣ ≃* Π p ∣ n, (ℤ/p ^ v_p(n))ˣ`.

## Main results

* `ZMod.chineseRemainder_apply_eq_castHom`: components of `ZMod.chineseRemainder`.
* `ZMod.nonempty_ringEquiv_gcd_lcm`: `ZMod a × ZMod b ≃+* ZMod (gcd a b) × ZMod (lcm a b)`.
* `ZMod.intCast_lcm_eq_intCast_iff`: two integers agree modulo `lcm a b` if and only if they agree
  modulo both `a` and `b`.
* `ZMod.eq_of_castHom_eq_of_castHom_eq`: a residue modulo `lcm a b` is determined by its
  reductions modulo `a` and `b`.
* `ZMod.isUnit_iff_isUnit_castHom_and_isUnit_castHom`: a residue modulo `N` with `a ∣ N`, `b ∣ N`
  and `N ∣ a b` is a unit exactly when its reductions modulo `a` and `b` are.
* `ZMod.equivPi_apply`: for `n ≠ 0`, the components of Mathlib's Chinese remainder isomorphism
  `ZMod.equivPi` are the reductions modulo the prime powers exactly dividing `n`.
* `ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd`: a residue modulo `n` is determined by its
  reductions modulo the prime powers dividing `n`.
* `ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd`: the same for units, through
  `ZMod.unitsMap`.
* `ZMod.unitsEquivPi_apply`, `ZMod.unitsMap_unitsEquivPi_symm`: components of `ZMod.unitsEquivPi`
  and its inverse.
-/

public section

namespace ZMod

/-! ### Coprime and gcd–lcm forms -/

/-- The components of the Chinese remainder isomorphism are the reductions modulo `m` and
modulo `n`. -/
theorem chineseRemainder_apply_eq_castHom {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    chineseRemainder h x =
      (castHom (dvd_mul_right m n) (ZMod m) x, castHom (dvd_mul_left n m) (ZMod n) x) :=
  DFunLike.congr_fun (RingHom.ext_zmod (chineseRemainder h).toRingHom
    ((castHom (dvd_mul_right m n) _).prod (castHom (dvd_mul_left n m) _))) x

/-- **Chinese remainder theorem in gcd–lcm form.** For all natural numbers `a` and `b`, the rings
`ZMod a × ZMod b` and `ZMod (gcd a b) × ZMod (lcm a b)` are isomorphic. -/
theorem nonempty_ringEquiv_gcd_lcm (a b : ℕ) :
    Nonempty (ZMod a × ZMod b ≃+* ZMod (a.gcd b) × ZMod (a.lcm b)) := by
  -- Split `a = u * y` and `b = v * w` so that `lcm a b = u * v` and `gcd a b = y * w`, with the
  -- four products coprime; both sides are then `ZMod u × ZMod y × ZMod v × ZMod w`.
  suffices ∃ u y v w : ℕ, a = u * y ∧ b = v * w ∧ a.lcm b = u * v ∧ a.gcd b = y * w ∧
      u.Coprime y ∧ v.Coprime w ∧ u.Coprime v ∧ y.Coprime w by
    obtain ⟨u, y, v, w, ha, hb, hl, hg, huy, hvw, huv, hyw⟩ := this
    exact ⟨((ringEquivCongr ha).prodCongr (ringEquivCongr hb)).trans <|
      ((chineseRemainder huy).prodCongr (chineseRemainder hvw)).trans <|
      (RingEquiv.prodProdProdComm _ _ _ _).trans <|
      ((chineseRemainder huv).symm.prodCongr (chineseRemainder hyw).symm).trans <|
      RingEquiv.prodComm.trans <| (ringEquivCongr hg.symm).prodCongr (ringEquivCongr hl.symm)⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, 1, 1, b, by simp⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, a, 0, 1, by simp⟩
  -- `u` collects the prime powers of `a` at least those of `b`, and `v` the remaining ones of `b`.
  set u := Nat.factorizationLCMLeft a b
  set v := Nat.factorizationLCMRight a b
  have hu : u ∣ a := Nat.factorizationLCMLeft_dvd_left a b
  have hv : v ∣ b := Nat.factorizationLCMRight_dvd_right a b
  have huv : u.Coprime v := Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b
  have hl : a.lcm b = u * v := (Nat.factorizationLCMLeft_mul_factorizationLCMRight ha hb).symm
  have hu0 : 0 < u := Nat.factorizationLCMLeft_pos a b
  have hv0 : 0 < v := Nat.factorizationLCMRight_pos a b
  have ha' : a = u * (a / u) := (Nat.mul_div_cancel' hu).symm
  have hb' : b = v * (b / v) := (Nat.mul_div_cancel' hv).symm
  -- A prime dividing `a / u` divides `v`, and a prime dividing `b / v` divides `u`, because
  -- `a` and `b` divide `lcm a b = u * v`.
  have hy (p : ℕ) (hp : p ∣ a / u) : p ∣ v := by
    refine Nat.dvd_of_mul_dvd_mul_left hu0 ?_
    rw [← hl]
    exact (Nat.mul_dvd_mul_left u hp).trans (ha' ▸ Nat.dvd_lcm_left a b)
  have hw (p : ℕ) (hp : p ∣ b / v) : p ∣ u := by
    refine Nat.dvd_of_mul_dvd_mul_left hv0 ?_
    rw [mul_comm v u, ← hl]
    exact (Nat.mul_dvd_mul_left v hp).trans (hb' ▸ Nat.dvd_lcm_right a b)
  have hcop {x y : ℕ} (h : ∀ p, p.Prime → p ∣ x → p ∣ y → p ∣ u ∧ p ∣ v) : x.Coprime y :=
    Nat.coprime_of_dvd fun p hp hx hy ↦ hp.ne_one <| Nat.eq_one_of_dvd_one <|
      huv.gcd_eq_one ▸ Nat.dvd_gcd (h p hp hx hy).1 (h p hp hx hy).2
  refine ⟨u, a / u, v, b / v, ha', hb', hl, ?_, hcop fun p _ h h' ↦ ⟨h, hy p h'⟩,
    hcop fun p _ h h' ↦ ⟨hw p h', h⟩, huv, hcop fun p _ h h' ↦ ⟨hw p h', hy p h⟩⟩
  refine Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)) ?_
  rw [Nat.gcd_mul_lcm, hl]
  nth_rw 1 [ha', hb']
  ring

/-! ### LCM congruences and prime-power decompositions -/

/-- Two integers agree modulo `lcm a b` if and only if they agree modulo both `a` and `b`:
`Int.modEq_and_modEq_iff_modEq_lcm` read in `ZMod`. -/
theorem intCast_lcm_eq_intCast_iff {a b : ℕ} {x y : ℤ} :
    (x : ZMod (Nat.lcm a b)) = y ↔ (x : ZMod a) = y ∧ (x : ZMod b) = y := by
  simpa only [intCast_eq_intCast_iff, Int.lcm_def, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := x) (b := y) (m := a) (n := b)).symm

/-- **A residue modulo `lcm a b` is determined by its reductions modulo `a` and `b`.** Two residues
modulo `N = lcm a b` that agree modulo `a` and modulo `b` are equal. The modulus is any `N` with
`a ∣ N`, `b ∣ N` and `N ∣ lcm a b`, so it need not be syntactically `Nat.lcm a b`. -/
theorem eq_of_castHom_eq_of_castHom_eq {N a b : ℕ} (ha : a ∣ N) (hb : b ∣ N)
    (hN : N ∣ Nat.lcm a b) {x y : ZMod N} (hxa : castHom ha (ZMod a) x = castHom ha (ZMod a) y)
    (hxb : castHom hb (ZMod b) x = castHom hb (ZMod b) y) : x = y := by
  obtain ⟨x, rfl⟩ := intCast_surjective x
  obtain ⟨y, rfl⟩ := intCast_surjective y
  simp only [map_intCast] at hxa hxb
  simpa only [map_intCast] using
    congrArg (castHom hN (ZMod N)) (intCast_lcm_eq_intCast_iff.mpr ⟨hxa, hxb⟩)

/-- **Units are detected by the reductions to two factors.** If `a ∣ N`, `b ∣ N` and `N ∣ a b`,
a residue modulo `N` is a unit exactly when its reductions modulo `a` and modulo `b` are, since
every prime factor of `N` divides `a` or `b`. Unlike `ZMod.eq_of_castHom_eq_of_castHom_eq`, which
needs `N ∣ lcm a b`, here `N ∣ a b` suffices, so `N = a b` is allowed. -/
theorem isUnit_iff_isUnit_castHom_and_isUnit_castHom {N a b : ℕ} (ha : a ∣ N) (hb : b ∣ N)
    (hN : N ∣ a * b) {x : ZMod N} :
    IsUnit x ↔ IsUnit (castHom ha (ZMod a) x) ∧ IsUnit (castHom hb (ZMod b) x) := by
  refine ⟨fun h ↦ ⟨h.map _, h.map _⟩, fun ⟨hxa, hxb⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := intCast_surjective x
  rw [map_intCast, isUnit_intCast_iff_isCoprime] at hxa hxb
  rw [isUnit_intCast_iff_isCoprime]
  exact (hxa.mul_left hxb).of_isCoprime_of_dvd_left (by exact_mod_cast hN)

/-- The component at `p` of the Chinese remainder isomorphism `ZMod.equivPi` is reduction modulo
`p ^ n.factorization p`. -/
@[simp]
theorem equivPi_apply (n : ℕ) (hn : n ≠ 0) (x : ZMod n) (p : n.primeFactors) :
    equivPi n hn x p = castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x :=
  RingHom.congr_fun
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (equivPi n hn).toRingHom)
      (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) x

/-- **A residue is determined by its reductions modulo prime powers.** Two residues modulo `n`
whose reductions modulo every prime power `p ^ k` dividing `n` agree are equal: the Chinese
remainder theorem in its uniqueness form, along the prime factorization of `n`, when `n ≠ 0`.
For `n = 0`, it says that an integer is determined by its reductions modulo all prime powers. -/
theorem eq_of_forall_cast_eq_of_prime_pow_dvd {n : ℕ} {x y : ZMod n}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → p ^ k ∣ n → (cast x : ZMod (p ^ k)) = cast y) : x = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- over `ℤ`, a difference divisible by arbitrarily large powers of `2` vanishes
    obtain ⟨x, rfl⟩ := intCast_surjective x
    obtain ⟨y, rfl⟩ := intCast_surjective y
    have h2 : ∀ k : ℕ, k ≠ 0 → (x : ZMod (2 ^ k)) = y := fun k hk ↦ by
      simpa only [cast_intCast (dvd_zero (2 ^ k))] using h 2 k Nat.prime_two hk (dvd_zero _)
    have hxy : x = y := TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ _)))
      (h2 ((x - y).natAbs + 1) (Nat.succ_ne_zero _))
    rw [hxy]
  · refine (equivPi n hn).injective (funext fun ⟨p, hp_mem⟩ ↦ ?_)
    simp only [equivPi_apply, castHom_apply]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    exact h p (n.factorization p) hp
      (hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp_mem)).ne'
      (Nat.ordProj_dvd n p)

/-- **A unit is determined by its reductions modulo prime powers.** Two units modulo `n` whose
images under `ZMod.unitsMap` agree for every prime power `p ^ k` dividing `n` are equal. -/
theorem units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd {n : ℕ} {u v : (ZMod n)ˣ}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → (hpk : p ^ k ∣ n) → unitsMap hpk u = unitsMap hpk v) :
    u = v :=
  Units.ext <| eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ by
    simpa only [unitsMap_val] using congr_arg Units.val (h p k hp hk hpk)

/-- **The Chinese remainder theorem for units**: for `n ≠ 0`, `(ℤ/n)ˣ` is the product of the unit
groups modulo the prime powers exactly dividing `n`. -/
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

end ZMod
