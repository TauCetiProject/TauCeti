/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.Valuation.Irreducible
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# `p`-th powers of units at the critical depth

Let `K` be a nonarchimedean local field, `p` a prime with `(p : K) ≠ 0`, and write
`e = v_K(p)` for its normalized valuation `natCastValuation K p hpK`. Above the threshold
`e < (p - 1) i`, the `p`-th power map carries `U(K,i)` isomorphically onto `U(K, i + e)`
(`TauCeti.map_powMonoidHom_unitFiltration_of_prime`). This file treats the depths at and below
the threshold, and in particular the *critical depth* `i ≥ 1` with `(p - 1) i = e`, which exists
exactly when `e > 0` (that is, `𝓀[K]` has characteristic `p`) and `p - 1` divides `e`.

For `x ∈ 𝓂[K] ^ i` the second-order expansion `(1 + x) ^ p = 1 + p x + x ^ p + p x ^ 2 w`
(`TauCeti.exists_one_add_pow_prime_eq`) shows:

* if `(p - 1) i ≤ e`, then `U(K,i) ^ p ⊆ U(K, p i)`
  (`TauCeti.map_powMonoidHom_unitFiltration_le_mul`), and conversely `z ^ p ∈ U(K, p i)` forces
  `z ∈ U(K,i)` (`TauCeti.comap_powMonoidHom_unitFiltration_mul_of_prime`, which uses the binomial
  estimate `Valuation.map_pow_sub_one_eq_pow_of_prime_of_lt`);
* at the critical depth, `p x = θ x π ^ e` and `x ^ p` both lie in `𝓂[K] ^ (p i)` while
  `p x ^ 2 w` lies one step deeper. So if `p = θ π ^ e` for a uniformizer `π` and
  `x = a π ^ i`, the class of `(1 + x) ^ p` in `U(K, p i) / U(K, p i + 1)` has residue coordinate
  `a₀ ^ p + θ₀ a₀`, where `a₀` and `θ₀` are the residues of `a` and `θ`
  (`TauCeti.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_unitFiltrationGradedPowHom`).

At a critical depth `i ≥ 1` we have `e > 0`, so `𝓀[K]` has characteristic `p` and the critical
graded map `a ↦ a ^ p + θ₀ a` of `𝓀[K]` is additive; the deeper
steps are reached by the bijection `U(K, i + 1) ^ p = U(K, p i + 1)`
(`TauCeti.map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq`). Hence the index of
`U(K,i) ^ p` in `U(K, p i)` is the number of roots of `X ^ p + θ₀ X` in `𝓀[K]`
(`TauCeti.relIndex_map_powMonoidHom_unitFiltration_eq_natCard`). It is also the number of `p`-th
roots of unity in `K` (`TauCeti.relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq`):
the source and target graded pieces have the same size, and the kernel comes from roots of unity
because powering is bijective one step deeper. In particular the index is at most `p`
(`TauCeti.relIndex_map_powMonoidHom_unitFiltration_le`).

In residue characteristic three these are the cubic power maps. If `e = v_K(3) = 1`, as for an
unramified extension of `ℚ_[3]`, depth `1` is already above the threshold and
`U(K,1) ^ 3 = U(K,2)` is `TauCeti.map_powMonoidHom_unitFiltration_of_prime`. If `e = 2`, the
critical depth is `i = 1`, and this file gives `U(K,1) ^ 3 ⊆ U(K,3)`,
`U(K,4) = U(K,2) ^ 3 ⊆ U(K,1) ^ 3` and `[U(K,3) : U(K,1) ^ 3] ≤ 3`. This bounds the last possible
inertia image in an elementary abelian extension, and the cube criterion
`TauCeti.mem_range_powMonoidHom_three_iff_of_natCastValuation_eq_two` identifies the obstruction
in residue coordinates. In residue characteristic
two, so that `e = v_K(2) > 0`, the critical depth for `p = 2` is `i = e`, where the graded map is
the additive map `a ↦ a ^ 2 + θ₀ a`.

## Main results

* `TauCeti.comap_powMonoidHom_unitFiltration_mul_of_prime`: for `(p - 1) i ≤ e`, `z ^ p ∈ U(K, p i)`
  if and only if `z ∈ U(K,i)`.
* `TauCeti.pow_mem_unitFiltration_mul` and `TauCeti.map_powMonoidHom_unitFiltration_le_mul`: for
  `(p - 1) i ≤ e`, `U(K,i) ^ p ⊆ U(K, p i)`.
* `TauCeti.map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq`: for `(p - 1) i = e`,
  `U(K, i + 1) ^ p = U(K, p i + 1)`.
* `TauCeti.comap_powMonoidHom_unitFiltration_mul_add_one_of_prime_of_mem`: for `(p - 1) i < e`, or
  in characteristic `p`, `z ^ p ∈ U(K, p i + 1)` if and only if `z ∈ U(K, i + 1)`.
* `TauCeti.pow_mem_unitFiltration_succ_of_not_dvd`: for `p ∤ m` and `(p - 1) m < p e`, or in
  characteristic `p`, a `p`-th power in `U(K,m)` with `p ∤ m` lies in `U(K, m + 1)`.
* `TauCeti.pow_mem_unitFiltration_of_natCast_mem`: if `p ∈ 𝓂[K] ^ k`, then `U(K,i) ^ p ⊆ U(K,m)` for
  `m ≤ k + i` and `m ≤ p i`.
* `TauCeti.pow_mem_unitFiltration_add_natCastValuation`: if `v_K(p) ≤ (p - 1) i` for every prime
  `p ∣ n`, then `U(K,i) ^ n ⊆ U(K, i + v_K(n))`.
* `TauCeti.relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq`: for `(p - 1) i = e`,
  the index `[U(K, p i) : U(K,i) ^ p]` is the number of `p`-th roots of unity in `K`.
* `TauCeti.natCard_map_unitFiltration_dvd_of_pow_eq_one`: for `(p - 1) i = e`, a homomorphism whose
  image of `U(K,i)` is killed by `p` maps `U(K, p i)` onto a group of order dividing `p`.
* `TauCeti.unitFiltrationGradedPowHom` and `TauCeti.unitFiltrationGradedPowHom_mk`: for
  `(p - 1) i = e` with `i ≠ 0`, the graded `p`-th power map
  `U(K,i) / U(K, i + 1) →* U(K, p i) / U(K, p i + 1)`, sending the class of `z` to that of `z ^ p`.
* `TauCeti.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_unitFiltrationGradedPowHom`:
  if `p = θ π ^ e` for a uniformizer `π`, on uniformizer coordinates the graded `p`-th power map is
  `c ↦ c ^ p + θ₀ c`.
* `TauCeti.relIndex_map_powMonoidHom_unitFiltration_eq_natCard`: for `(p - 1) i = e` with
  `i ≠ 0` and `p = θ π ^ e`, the index `[U(K, p i) : U(K,i) ^ p]` is the number of `c ∈ 𝓀[K]` with
  `c ^ p + θ₀ c = 0`.
* `TauCeti.relIndex_map_powMonoidHom_unitFiltration_le`: for `(p - 1) i = e`,
  `[U(K, p i) : U(K,i) ^ p] ≤ p`.
* `TauCeti.mem_range_powMonoidHom_three_iff_of_natCastValuation_eq_two`: for `v_K(3) = 2` and
  `3 = θ π ^ 2`, a unit in `U(K,3)` is a cube if and only if its residue coordinate has the form
  `a ^ 3 + θ₀ a`.

## References

* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, 2nd ed., Chapter I,
  (5.7) and (5.8), Corollary 2.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ}

/-- If `p ∈ 𝓂[K] ^ k`, the `p`-th power of a unit in `U(K,i)` lies in `U(K,m)` for every `m` that is
at most `k + i` and at most `p i`. In characteristic `p` the first bound is no condition. -/
theorem pow_mem_unitFiltration_of_natCast_mem (hp : p.Prime) {k i m : ℕ}
    (hk : (p : 𝒪[K]) ∈ 𝓂[K] ^ k) (hm : m ≤ k + i) (hm' : m ≤ p * i) {z : Kˣ}
    (hz : z ∈ unitFiltration K i) : z ^ p ∈ unitFiltration K m := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hγ := (Valuation.integer.v_irreducible_lt_one hπ).le
  rw [mem_maximalIdeal_pow_iff_valuation_le hπ, Subring.coe_natCast] at hk
  obtain ⟨hz1, hz⟩ := (mem_unitFiltration_iff_valuation_le hπ).1 hz
  refine (mem_unitFiltration_iff_valuation_le hπ).2 ⟨by simp [hz1], ?_⟩
  rw [Units.val_pow_eq_pow_val]
  refine ((valuation K).map_pow_sub_one_le_max_of_prime hp _).trans (max_le ?_ ?_)
  · refine (mul_le_mul' hk hz).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right_of_le_one hγ hm
  · refine (pow_le_pow_left₀ zero_le hz p).trans ?_
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right_of_le_one hγ hm'

/-- Membership of a `p`-th power in a step of the unit filtration, in terms of a uniformizer. -/
private theorem pow_mem_unitFiltration_iff_valuation_le (hp : p.Prime) {π : 𝒪[K]}
    (hπ : Irreducible π) {n : ℕ} {z : Kˣ} :
    z ^ p ∈ unitFiltration K n ↔ valuation K (z : K) = 1 ∧
      valuation K ((z : K) ^ p - 1) ≤ valuation K (π : K) ^ n := by
  simp [mem_unitFiltration_iff_valuation_le hπ, hp.ne_zero]

/-- The depth `p i` is at most the sum of `(p - 1) i` and `i`. -/
private theorem mul_le_sub_one_mul_add (hp : p.Prime) (i : ℕ) : p * i ≤ (p - 1) * i + i := by
  rw [← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]

/-- If `p ∈ 𝓂[K] ^ ((p - 1) * i)`, a `p`th power belongs to `U(K, p i)` precisely when
its base belongs to `U(K,i)`. In characteristic `p` this holds at every depth. -/
theorem comap_powMonoidHom_unitFiltration_mul_of_prime_of_mem (hp : p.Prime) {i : ℕ}
    (hi : (p : 𝒪[K]) ∈ 𝓂[K] ^ ((p - 1) * i)) :
    (unitFiltration K (p * i)).comap (powMonoidHom p) = unitFiltration K i := by
  refine le_antisymm (fun z hzp ↦ ?_) fun z hz ↦
    pow_mem_unitFiltration_of_natCast_mem hp hi (mul_le_sub_one_mul_add hp i) le_rfl hz
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [mem_maximalIdeal_pow_iff_valuation_le hπ, Subring.coe_natCast, pow_mul'] at hi
  rw [Subgroup.mem_comap, powMonoidHom_apply, pow_mem_unitFiltration_iff_valuation_le hp hπ,
    pow_mul'] at hzp
  refine (mem_unitFiltration_iff_valuation_le hπ).2 ⟨hzp.1, not_lt.1 fun hgt ↦ hzp.2.not_gt ?_⟩
  rw [(valuation K).map_pow_sub_one_eq_pow_of_prime_of_lt hp
    (hi.trans_lt (pow_lt_pow_left₀ hgt zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)))]
  exact pow_lt_pow_left₀ hgt zero_le hp.ne_zero

/-- At or below the critical depth, a `p`th power belongs to `U(K, p i)` precisely when
its base belongs to `U(K,i)`. This includes arbitrary elements of `Kˣ`. -/
theorem comap_powMonoidHom_unitFiltration_mul_of_prime (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {i : ℕ} (hi : (p - 1) * i ≤ natCastValuation K p hpK) :
    (unitFiltration K (p * i)).comap (powMonoidHom p) = unitFiltration K i := by
  apply comap_powMonoidHom_unitFiltration_mul_of_prime_of_mem hp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [mem_maximalIdeal_pow_iff_valuation_le hπ, Subring.coe_natCast,
    valuation_natCast_eq_pow hπ p hpK]
  exact pow_le_pow_right_of_le_one (Valuation.integer.v_irreducible_lt_one hπ).le hi

/-- **`p`-th powers at or below the threshold.** If `(p - 1) i ≤ v_K(p)`, the `p`-th power of a
unit in `U(K,i)` lies in `U(K, p i)`. -/
theorem pow_mem_unitFiltration_mul (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i ≤ natCastValuation K p hpK) {z : Kˣ} (hz : z ∈ unitFiltration K i) :
    z ^ p ∈ unitFiltration K (p * i) :=
  (SetLike.ext_iff.mp (comap_powMonoidHom_unitFiltration_mul_of_prime hp hpK hi) z).mpr hz

/-- **`p`-th powers at or below the threshold**, subgroup form: if `(p - 1) i ≤ v_K(p)`, then
`U(K,i) ^ p ⊆ U(K, p i)`. -/
theorem map_powMonoidHom_unitFiltration_le_mul (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i ≤ natCastValuation K p hpK) :
    (unitFiltration K i).map (powMonoidHom p) ≤ unitFiltration K (p * i) := by
  rintro _ ⟨z, hz, rfl⟩
  exact pow_mem_unitFiltration_mul hp hpK hi hz

/-- **One step beyond the critical depth.** If `(p - 1) i = v_K(p)`, the `p`-th power map carries
`U(K, i + 1)` onto `U(K, p i + 1)`. -/
theorem map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq (hp : p.Prime)
    (hpK : (p : K) ≠ 0) {i : ℕ} (hi : (p - 1) * i = natCastValuation K p hpK) :
    (unitFiltration K (i + 1)).map (powMonoidHom p) = unitFiltration K (p * i + 1) := by
  have hpi : p * i = (p - 1) * i + i := by rw [← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  rw [map_powMonoidHom_unitFiltration_of_prime hp hpK (by rw [← hi, mul_add, mul_one]; omega)]
  congr 1
  omega

/-- **`p`-th powers strictly below the threshold.** If `p ∈ 𝓂[K] ^ ((p - 1) i + 1)`, that is, if
`(p - 1) i < v_K(p)` or `K` has characteristic `p`, a `p`-th power belongs to `U(K, p i + 1)`
precisely when its base belongs to `U(K, i + 1)`: the `p`-th power map multiplies the exact depth
`i` of a unit by `p`. -/
theorem comap_powMonoidHom_unitFiltration_mul_add_one_of_prime_of_mem (hp : p.Prime) {i : ℕ}
    (hi : (p : 𝒪[K]) ∈ 𝓂[K] ^ ((p - 1) * i + 1)) :
    (unitFiltration K (p * i + 1)).comap (powMonoidHom p) = unitFiltration K (i + 1) := by
  refine le_antisymm (fun z hzp ↦ ?_) fun z hz ↦
    pow_mem_unitFiltration_of_natCast_mem hp hi
      (by have := mul_le_sub_one_mul_add hp i; lia) (by nlinarith [hp.one_lt]) hz
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hlt {x : K} {n : ℕ} : valuation K x ≤ valuation K (π : K) ^ (n + 1) ↔
      valuation K x < valuation K (π : K) ^ n :=
    (Valuation.integer.integers (valuation K)).valuation_le_pow_succ_iff_lt hπ
  rw [mem_maximalIdeal_pow_iff_valuation_le hπ, Subring.coe_natCast, hlt, pow_mul'] at hi
  rw [Subgroup.mem_comap, powMonoidHom_apply, pow_mem_unitFiltration_iff_valuation_le hp hπ, hlt,
    pow_mul'] at hzp
  refine (mem_unitFiltration_iff_valuation_le hπ).2 ⟨hzp.1, hlt.2 <| not_le.1 fun hge ↦
    hzp.2.not_ge ?_⟩
  rw [(valuation K).map_pow_sub_one_eq_pow_of_prime_of_lt hp
    (hi.trans_le (pow_le_pow_left₀ zero_le hge _))]
  exact pow_le_pow_left₀ zero_le hge p

/-- **`p`-th powers of depth prime to `p`.** Let `p ∈ 𝓂[K] ^ k`. If `p ∤ m` and `(p - 1) m < p k`, a
`p`-th power in `U(K,m)` lies in `U(K, m + 1)`. So a unit of exact depth `m` is not a `p`-th power.
In characteristic `p` this holds for every `m` prime to `p`. -/
theorem pow_mem_unitFiltration_succ_of_not_dvd (hp : p.Prime) {k m : ℕ} (hk : (p : 𝒪[K]) ∈ 𝓂[K] ^ k)
    (hpm : ¬ p ∣ m) (hm : (p - 1) * m < p * k) {z : Kˣ}
    (hz : z ^ p ∈ unitFiltration K m) : z ^ p ∈ unitFiltration K (m + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hdiv := Nat.div_add_mod m (q + 1)
  have hlt := Nat.mod_lt m hp.pos
  have hmod : m % (q + 1) ≠ 0 := fun h ↦ hpm (Nat.dvd_of_mod_eq_zero h)
  set i := m / (q + 1)
  set r := m % (q + 1)
  rw [Nat.add_sub_cancel] at hm
  have hi : q * i + r ≤ k := by
    by_contra! h
    nlinarith
  have hz1 : z ∈ unitFiltration K (i + 1) := by
    rw [← comap_powMonoidHom_unitFiltration_mul_add_one_of_prime_of_mem hp
      (Ideal.pow_le_pow_right (by simp; lia) hk)]
    exact unitFiltration_antitone (by lia) hz
  exact pow_mem_unitFiltration_of_natCast_mem hp hk (by lia) (by lia) hz1

/-- **Powers at or above the threshold.** For `(n : K) ≠ 0` and a depth `i` with
`v_K(p) ≤ (p - 1) i` for every prime `p ∣ n`, the `n`-th power of a unit in `U(K,i)` lies in
`U(K, i + v_K(n))`. Strictly above the threshold, `TauCeti.map_powMonoidHom_unitFiltration` shows
that every unit in `U(K, i + v_K(n))` is such a power. -/
theorem pow_mem_unitFiltration_add_natCastValuation {n : ℕ} (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {x : Kˣ} (hx : x ∈ unitFiltration K i) :
    x ^ n ∈ unitFiltration K (i + natCastValuation K n hn) := by
  induction n using Nat.recOnMul generalizing i x with
  | zero => simp at hn
  | one => simpa [natCastValuation_one] using hx
  | prime p hp =>
    rcases (hi p hp hn dvd_rfl).lt_or_eq with h | h
    · exact (map_powMonoidHom_unitFiltration_of_prime hp hn h).le ⟨x, hx, rfl⟩
    · have hpi : i + (p - 1) * i = p * i := by
        rw [add_comm, ← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]
      rw [h, hpi]
      exact pow_mem_unitFiltration_mul hp hn h.ge hx
  | mul a b iha ihb =>
    have ha : (a : K) ≠ 0 := left_ne_zero_of_mul (by simpa using hn)
    have hb : (b : K) ≠ 0 := right_ne_zero_of_mul (by simpa using hn)
    rw [pow_mul, natCastValuation_mul K ha hb, ← add_assoc]
    exact ihb hb (fun p hp hpK hpb ↦ (hi p hp hpK (hpb.mul_left a)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      (iha ha (fun p hp hpK hpa ↦ hi p hp hpK (hpa.mul_right b)) hx)

/-- At critical depth the index of the `p`th powers of `U(K,i)` in `U(K, p i)` is
exactly the number of `p`th roots of unity in `K`. -/
theorem relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq
    (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ} (hi : natCastValuation K p hpK = (p - 1) * i) :
    ((unitFiltration K i).map (powMonoidHom p)).relIndex (unitFiltration K (p * i)) =
      Nat.card (rootsOfUnity p K) := by
  let f : Kˣ →* Kˣ := powMonoidHom p
  have hpre := comap_powMonoidHom_unitFiltration_mul_of_prime hp hpK hi.ge
  have hker : f.ker ≤ unitFiltration K i := by
    rw [← hpre]
    exact MonoidHom.ker_le_comap _ _
  have hdis : Disjoint (unitFiltration K (i + 1)) f.ker := by
    rw [← rootsOfUnity_eq_ker]
    apply Disjoint.symm
    apply disjoint_rootsOfUnity_unitFiltration_of_prime hp hpK
    rw [hi, Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hp.one_lt)
  have hcard := Subgroup.relIndex_mul_card (unitFiltration K (i + 1)) f.ker
  rw [hdis.eq_bot, Subgroup.card_bot, mul_one] at hcard
  have hpos : (unitFiltration K (i + 1)).relIndex (unitFiltration K i) ≠ 0 := by
    cases i <;> exact Subgroup.relIndex_ne_zero
  -- Compare the indices through the image in the target and through the kernel in the source.
  have hle : unitFiltration K (i + 1) ≤ unitFiltration K i := unitFiltration_antitone i.le_succ
  have hmap : (unitFiltration K i).map f ≤ unitFiltration K (p * i) :=
    Subgroup.map_le_iff_le_comap.mpr hpre.ge
  have heq := Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono (f := f) hle) hmap
  have htarget : ((unitFiltration K (i + 1)).map f).relIndex (unitFiltration K (p * i)) =
      (unitFiltration K (i + 1)).relIndex (unitFiltration K i) := by
    rw [map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq hp hpK hi.symm]
    -- At depth zero both quotients have size q - 1. At positive depths each has size q.
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [Nat.mul_zero]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp.pos hi₀).ne'
    rw [hj]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    rw [relIndex_unitFiltration_succ_succ, relIndex_unitFiltration_succ_succ]
  rw [htarget, Subgroup.relIndex_map_map, sup_eq_left.mpr hker] at heq
  have hsource := Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hle hker)
  rw [Subgroup.relIndex_sup_left, hcard, mul_comm] at hsource
  rw [rootsOfUnity_eq_ker]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun hz ↦
    hpos (heq.symm.trans (by rw [hz, zero_mul]))) (heq.trans hsource.symm)

/-- At the critical depth `v_K(p) = (p - 1)i`, if the image of `U(K,i)` has exponent dividing
`p`, the image of `U(K, p i)` has order dividing `p`. This applies in particular to unit
reciprocity in an elementary abelian extension. -/
theorem natCard_map_unitFiltration_dvd_of_pow_eq_one {G : Type*} [Group G] {i : ℕ}
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK = (p - 1) * i)
    {φ : Kˣ →* G} (hφ : ∀ x ∈ unitFiltration K i, φ x ^ p = 1) :
    Nat.card ((unitFiltration K (p * i)).map φ) ∣ p := by
  have hle : (unitFiltration K i).map (powMonoidHom p) ≤ φ.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    exact hφ x hx
  rw [← Subgroup.relIndex_ker]
  refine (Subgroup.relIndex_dvd_of_le_left _ hle).trans ?_
  rw [relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq hp hpK hi]
  exact card_rootsOfUnity_dvd p

/-- The critical-depth binomial computation: if `p = θ π ^ e` with `(p - 1) (n + 1) = e` and
`p (n + 1) = m + 1`, then `(1 + a π ^ (n + 1)) ^ p - 1 = (a ^ p + θ a + t π) π ^ (m + 1)` for some
`t`. -/
private theorem exists_one_add_mul_pow_pow_sub_one_eq {R : Type*} [CommRing R] (hp : p.Prime)
    {π θ : R} {e n m : ℕ} (hθ : (p : R) = θ * π ^ e) (he : (p - 1) * (n + 1) = e)
    (hm : p * (n + 1) = m + 1) (a : R) :
    ∃ t, (1 + a * π ^ (n + 1)) ^ p - 1 = (a ^ p + θ * a + t * π) * π ^ (m + 1) := by
  obtain ⟨w, hw⟩ := exists_one_add_pow_prime_eq hp (a * π ^ (n + 1))
  have hme : m + 1 = e + (n + 1) := by
    rw [← hm, ← he, ← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]
  have hpow : (a * π ^ (n + 1)) ^ p = a ^ p * π ^ (m + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm (n + 1) p, hm]
  refine ⟨θ * a ^ 2 * w * π ^ n, ?_⟩
  rw [hw, hpow, hθ, hme]
  ring

/-- At the critical depth `n + 1`, with `p (n + 1) = m + 1`, the `p`-th power map
`U(K, n + 1) →* U(K, m + 1)`. -/
private noncomputable def unitFiltrationPowHom (hp : p.Prime) (hpK : (p : K) ≠ 0) {n m : ℕ}
    (he : (p - 1) * (n + 1) = natCastValuation K p hpK) (hm : p * (n + 1) = m + 1) :
    unitFiltration K (n + 1) →* unitFiltration K (m + 1) :=
  ((powMonoidHom p).comp (unitFiltration K (n + 1)).subtype).codRestrict _ fun z ↦
    hm ▸ pow_mem_unitFiltration_mul hp hpK he.le z.property

/-- The underlying unit of `unitFiltrationPowHom z` is `z ^ p`. -/
private theorem coe_unitFiltrationPowHom (hp : p.Prime) (hpK : (p : K) ≠ 0) {n m : ℕ}
    (he : (p - 1) * (n + 1) = natCastValuation K p hpK) (hm : p * (n + 1) = m + 1)
    (z : unitFiltration K (n + 1)) :
    ((unitFiltrationPowHom hp hpK he hm z : unitFiltration K (m + 1)) : Kˣ) = (z : Kˣ) ^ p :=
  rfl

/-- **The graded `p`-th power map at the critical depth.** If `(p - 1) (n + 1) = v_K(p)` and
`p (n + 1) = m + 1`, the `p`-th power map induces
`U(K, n + 1) / U(K, n + 2) →* U(K, m + 1) / U(K, m + 2)`; see
`TauCeti.unitFiltrationGradedPowHom_mk`. -/
noncomputable def unitFiltrationGradedPowHom (hp : p.Prime) (hpK : (p : K) ≠ 0) {n m : ℕ}
    (he : (p - 1) * (n + 1) = natCastValuation K p hpK) (hm : p * (n + 1) = m + 1) :
    UnitFiltrationGraded K (n + 1) →* UnitFiltrationGraded K (m + 1) :=
  QuotientGroup.map _ _ (unitFiltrationPowHom hp hpK he hm) fun z hz ↦ by
    have h := map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq hp hpK he
    rw [hm] at h
    rw [Subgroup.mem_subgroupOf] at hz
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, coe_unitFiltrationPowHom, ← h]
    exact Subgroup.mem_map_of_mem _ hz

/-- The graded `p`-th power map sends the class of `z` to the class of `z ^ p`. -/
@[simp]
theorem unitFiltrationGradedPowHom_mk (hp : p.Prime) (hpK : (p : K) ≠ 0) {n m : ℕ}
    (he : (p - 1) * (n + 1) = natCastValuation K p hpK) (hm : p * (n + 1) = m + 1)
    (z : unitFiltration K (n + 1)) :
    unitFiltrationGradedPowHom hp hpK he hm (QuotientGroup.mk z) =
      QuotientGroup.mk (⟨(z : Kˣ) ^ p, hm ▸ pow_mem_unitFiltration_mul hp hpK he.le z.property⟩ :
        unitFiltration K (m + 1)) := by
  rw [unitFiltrationGradedPowHom, QuotientGroup.map_mk]
  exact congrArg QuotientGroup.mk (Subtype.ext (coe_unitFiltrationPowHom hp hpK he hm z))

/-- **The critical graded map.** If `p = θ π ^ e` for a uniformizer `π`, then on uniformizer
coordinates the `p`-th power map of graded pieces at the critical depth is `c ↦ c ^ p + θ₀ c`, where
`θ₀` is the residue of `θ`. -/
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_unitFiltrationGradedPowHom
    (hp : p.Prime) (hpK : (p : K) ≠ 0) {n m : ℕ}
    (he : (p - 1) * (n + 1) = natCastValuation K p hpK) (hm : p * (n + 1) = m + 1)
    {π θ : 𝒪[K]} (hπ : Irreducible π) (hθ : (p : 𝒪[K]) = θ * π ^ natCastValuation K p hpK)
    (g : UnitFiltrationGraded K (n + 1)) :
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer m π hπ
        (Additive.ofMul (unitFiltrationGradedPowHom hp hpK he hm g)) =
      unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ (Additive.ofMul g) ^ p +
        IsLocalRing.residue 𝒪[K] θ *
          unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ (Additive.ofMul g) := by
  induction g using QuotientGroup.induction_on with | H z => ?_
  set u := unitFiltrationToIntegerUnits (n + 1) z
  have hu : (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ (n + 1) := by
    simpa [u] using TauCeti.IsLocalRing.mem_unitFiltration_iff.mp
      (unitFiltrationEquivInteger (n + 1) z).property
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hu
  obtain ⟨a, ha⟩ := hu
  obtain ⟨t, ht⟩ := exists_one_add_mul_pow_pow_sub_one_eq hp hθ he hm a
  have hzp : ∀ h, (unitFiltrationToIntegerUnits (m + 1) ⟨(z : Kˣ) ^ p, h⟩ : 𝒪[K]) =
      (u : 𝒪[K]) ^ p := fun _ ↦ by
    apply Subtype.ext
    simp [u]
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue n π hπ z a
      ha.symm, unitFiltrationGradedPowHom_mk,
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue m π hπ _
      (a ^ p + θ * a + t * π) (by rw [hzp, ← ht, ha, add_sub_cancel])]
  have hπ0 : IsLocalRing.residue 𝒪[K] π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr hπ.not_isUnit
  simp [hπ0]

/-- **The index of `p`-th powers at the critical depth.** Let `(p - 1) i = v_K(p)` with `i ≠ 0`,
and write `p = θ π ^ v_K(p)` for a uniformizer `π`. Then the index of `U(K,i) ^ p` in `U(K, p i)`
is the number of roots in the residue field of `X ^ p + θ₀ X`, where `θ₀` is the residue of `θ`. -/
theorem relIndex_map_powMonoidHom_unitFiltration_eq_natCard (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {i : ℕ} (hi0 : i ≠ 0) (hi : (p - 1) * i = natCastValuation K p hpK) {π θ : 𝒪[K]}
    (hπ : Irreducible π) (hθ : (p : 𝒪[K]) = θ * π ^ natCastValuation K p hpK) :
    ((unitFiltration K i).map (powMonoidHom p)).relIndex (unitFiltration K (p * i)) =
      Nat.card {c : 𝓀[K] // c ^ p + IsLocalRing.residue 𝒪[K] θ * c = 0} := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p * (n + 1) = m + 1 :=
    ⟨p * (n + 1) - 1, by have : 0 < p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos; omega⟩
  rw [hm]
  set H := (unitFiltration K (n + 1)).map (powMonoidHom p)
  set F := unitFiltrationGradedPowHom hp hpK hi hm
  have hdeep : unitFiltration K (m + 2) ≤ H := by
    have h := map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq hp hpK hi
    rw [hm] at h
    exact h ▸ Subgroup.map_mono (unitFiltration_antitone (by omega))
  -- Step 1: `H` is the preimage of the range of the graded map.
  have hcomap : H.subgroupOf (unitFiltration K (m + 1)) = F.range.comap (QuotientGroup.mk' _) := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, MonoidHom.mem_range]
    constructor
    · rintro ⟨z, hz, hzx⟩
      refine ⟨QuotientGroup.mk ⟨z, hz⟩, ?_⟩
      rw [unitFiltrationGradedPowHom_mk, QuotientGroup.mk'_apply]
      exact congrArg QuotientGroup.mk (Subtype.ext ((powMonoidHom_apply p z).symm.trans hzx))
    · rintro ⟨g, hg⟩
      induction g using QuotientGroup.induction_on with | H z => ?_
      rw [unitFiltrationGradedPowHom_mk, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hg
      rw [← mul_inv_cancel_left ((z : Kˣ) ^ p) (x : Kˣ)]
      exact H.mul_mem ⟨z, z.property, rfl⟩ (hdeep hg)
  -- Step 2: both graded pieces have `#𝓀[K]` elements, so the index of the range is the
  -- cardinality of the kernel.
  have hindex : F.range.index = Nat.card F.ker := by
    have h1 := Subgroup.card_ker_mul_card_range F
    have h2 := F.range.card_mul_index
    rw [natCard_unitFiltrationGraded_succ] at h1 h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans (h1.symm.trans (mul_comm _ _)))
  -- Step 3: on uniformizer coordinates, the kernel is the set of roots of `X ^ p + θ₀ X`.
  have hker : Nat.card F.ker =
      Nat.card {c : 𝓀[K] // c ^ p + IsLocalRing.residue 𝒪[K] θ * c = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      (Additive.ofMul.trans (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ).toEquiv)
      fun g ↦ ?_)
    rw [MonoidHom.mem_ker, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      ← unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_unitFiltrationGradedPowHom hp hpK hi
        hm hπ hθ,
      map_eq_zero_iff _ (AddEquiv.injective _), ofMul_eq_zero]
  rw [Subgroup.relIndex, hcomap, Subgroup.index_comap_of_surjective _
    (QuotientGroup.mk'_surjective _), hindex, hker]

/-- **`p`-th powers have index at most `p` at the critical depth.** If `(p - 1) i = v_K(p)`, then
`[U(K, p i) : U(K,i) ^ p] ≤ p`, since the index is the number of `p`-th roots of unity in `K`. -/
theorem relIndex_map_powMonoidHom_unitFiltration_le (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i = natCastValuation K p hpK) :
    ((unitFiltration K i).map (powMonoidHom p)).relIndex (unitFiltration K (p * i)) ≤ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq hp hpK hi.symm]
  exact card_rootsOfUnity K p

/-! ### The cubic obstruction in residue coordinates -/

/-- If `3 = θπ²`, cubing induces a map from the first to the third graded piece
by the additive polynomial `a ↦ a³ + residue(θ) a` in the coordinates given by `π`. -/
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube
    {π θ : 𝒪[K]} (hπ : Irreducible π) (hθ : 3 = θ * π ^ 2)
    (u : unitFiltration K 1) (w : unitFiltration K 3) (hw : (w : Kˣ) = (u : Kˣ) ^ 3) :
    let a := unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 0 π hπ
      (Additive.ofMul (QuotientGroup.mk u))
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ
      (Additive.ofMul (QuotientGroup.mk w)) = a ^ 3 + residue 𝒪[K] θ * a := by
  have hu : (unitFiltrationToIntegerUnits 1 u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ 1 := by
    simpa only [coe_unitFiltrationEquivInteger] using
      TauCeti.IsLocalRing.mem_unitFiltration_iff.mp (unitFiltrationEquivInteger 1 u).property
  rw [pow_one, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hu
  obtain ⟨b, hb⟩ := hu
  rw [mul_comm] at hb
  have hw' : (unitFiltrationToIntegerUnits 3 w : 𝒪[K]) =
      (unitFiltrationToIntegerUnits 1 u : 𝒪[K]) ^ 3 := by
    apply Subtype.ext
    simp [hw]
  have hcube : (unitFiltrationToIntegerUnits 3 w : 𝒪[K]) - 1 =
      (b ^ 3 + θ * b + θ * b ^ 2 * π) * π ^ 3 := by
    rw [hw', sub_eq_iff_eq_add.mp hb]
    linear_combination (b * π + b ^ 2 * π ^ 2) * hθ
  have hzero : residue 𝒪[K] π = 0 := (hπ.residue_eq_zero_iff_dvd π).2 dvd_rfl
  dsimp only
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue
    2 π hπ w _ hcube,
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue
      0 π hπ u b (by simpa using hb)]
  simp [hzero]

/-- **Cube criterion at depth three.** When `v_K(3) = 2`, a unit of depth three is a cube
in `Kˣ` if and only if its third residue coordinate lies in the image of `a ↦ a³ + residue(θ) a`,
where `θ = 3/π²`. -/
theorem mem_range_powMonoidHom_three_iff_of_natCastValuation_eq_two
    (h3 : (3 : K) ≠ 0) (he : natCastValuation K 3 h3 = 2)
    {π θ : 𝒪[K]} (hπ : Irreducible π) (hθ : 3 = θ * π ^ 2) (w : unitFiltration K 3) :
    (w : Kˣ) ∈ (powMonoidHom 3 : Kˣ →* Kˣ).range ↔
      unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ
        (Additive.ofMul (QuotientGroup.mk w)) ∈
          Set.range (fun a : 𝓀[K] ↦ a ^ 3 + residue 𝒪[K] θ * a) := by
  have hpre : (unitFiltration K 3).comap (powMonoidHom 3) = unitFiltration K 1 :=
    comap_powMonoidHom_unitFiltration_mul_of_prime Nat.prime_three h3 (i := 1) he.ge
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x ∈ unitFiltration K 1 := by
      rw [← hpre, Subgroup.mem_comap, hx]
      exact w.property
    exact ⟨_, (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube
      hπ hθ ⟨x, hx'⟩ w hx.symm).symm⟩
  · -- Lift the residue solution to a principal unit, then correct its cube by a deep cube.
    rintro ⟨a, ha⟩
    obtain ⟨q, rfl⟩ :=
      (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 0 π hπ).surjective a
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toMul
    rw [← ofMul_toMul q, ← hu] at ha
    have hx : (u : Kˣ) ^ 3 ∈ unitFiltration K 3 :=
      (Subgroup.map_le_iff_le_comap.mpr hpre.ge) (Subgroup.apply_coe_mem_map _ _ u)
    let x : unitFiltration K 3 := ⟨_, hx⟩
    have heq := (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ).injective
      ((unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube hπ hθ u x rfl).trans ha)
    have hquot := QuotientGroup.eq.mp (congrArg Additive.toMul heq)
    have hd : (x : Kˣ)⁻¹ * w ∈ unitFiltration K 4 := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using hquot
    have hdeep : (unitFiltration K 2).map (powMonoidHom 3) = unitFiltration K 4 :=
      map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq Nat.prime_three h3 (i := 1) he.symm
    rw [← hdeep] at hd
    have hx' : (x : Kˣ) ∈ (powMonoidHom 3 : Kˣ →* Kˣ).range := ⟨u, rfl⟩
    exact (mul_mem_cancel_left (inv_mem hx')).mp (Subgroup.map_le_range _ _ hd)

end TauCeti
