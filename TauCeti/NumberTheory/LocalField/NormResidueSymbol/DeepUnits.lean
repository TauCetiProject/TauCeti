/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Basic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Functoriality
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Nondegeneracy
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Critical

/-!
# The norm-residue symbol on deep units

Let `K` be a nonarchimedean local field containing the `n`-th roots of unity, with `n ≠ 0` in `K`.
The residue characteristic may divide `n`. Let `i` be a depth with `v_K(p) ≤ (p - 1) i` for every
prime `p ∣ n`, and put `h = i + v_K(n)`. The units in `U(K, h + 1)` are `n`-th powers, so they pair
trivially with everything. This file treats the critical depth `h` itself.

* A unit in `U(K, h)` pairs trivially with every unit. Equivalently, its `n`-th root generates an
  unramified extension.
* If `v_K(b) ≥ h`, the symbol `(a, b)` of a unit `a` depends only on `a` modulo `b`.

For a number field these are the local facts by which the power residue symbol `(b / a)_n` of
elements `a ≡ 1` and `b ≡ 0` modulo a deep ideal depends only on `a` modulo `b`.

If the residue characteristic `p` does not divide `n`, the first statement is the triviality of the
tame symbol on units, proved in `TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Basic`. If
`p ∣ n`, its proof only uses that the symbol is bimultiplicative, kills `n`-th powers and satisfies
the Steinberg relation `(1 - x, x) = 1`:

* For a unit `1 - x` in `U(K, h)` and a principal unit `1 - y`, the element `1 - x y` is an `n`-th
  power, and the identity `(1 - x) + x (1 - y) = 1 - x y` gives `(1 - x, x (1 - y)) = 1`, hence
  `(1 - x, 1 - y) = 1`.
* A general unit is `ω w` with `w` a principal unit and `ω` a root of unity of order dividing
  `q - 1`, where `q` is the order of the residue field. For `u` in `U(K, h)` the order of `(u, ω)`
  divides `q - 1`. It also divides the largest power of `p` dividing `n`, since the principal unit
  `u` is a `d`-th power for the prime-to-`p` part `d` of `n`. These are coprime, so `(u, ω) = 1`.

The second statement follows from the first, the Steinberg relation and the fact that the units in
`U(K, h + 1)` are `n`-th powers.

For `n = p ^ (j + 1)` a power of a prime `p`, the bound on the depth is sharp: if
`(p - 1) h < v_K(p) ((j + 1) (p - 1) + 1)`, some unit in `U(K, h)` pairs nontrivially with a unit.

* For `n = p`, increasing `h` by one if necessary, we may assume that `p ∤ h`. Let `v_K(x) = h`. The
  unit `1 - x` has exact depth `h`, so it is not a `p`-th power
  (`TauCeti.pow_mem_unitFiltration_succ_of_not_dvd`) and pairs nontrivially with some element. It
  pairs trivially with `x`, whose valuation is prime to `p`, so it pairs nontrivially with a unit.
* In general `(a, u ^ (p ^ j))_{p ^ (j + 1)} = (a, u)_p`, and if `v_K(p) ≤ (p - 1) i` the
  `p ^ j`-th power of `u ∈ U(K, i)` lies in `U(K, i + j v_K(p))`.

## Main results

* `TauCeti.normResidueSymbol_eq_one_of_mem_unitFiltration_add_natCastValuation`: `(u, b) = 1` for
  `u ∈ U(K, h)` and a unit `b`.
* `TauCeti.normResidueSymbol_eq_one_of_valuation_sub_one_le`: `(u, b) = 1` for a unit `u ≡ 1`
  modulo `b`, when `v_K(b) ≥ h`.
* `TauCeti.normResidueSymbol_eq_of_valuation_sub_le`: `(a, b) = (a', b)` for units `a ≡ a'`
  modulo `b`, when `v_K(b) ≥ h`.
* `TauCeti.exists_normResidueSymbol_ne_one_of_prime` and
  `TauCeti.exists_normResidueSymbol_ne_one_of_prime_pow`: in prime-power degree, some unit of
  any depth below the critical one pairs nontrivially with a unit.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), Appendix, (A.17)–(A.18),
  pp. 86–88.
-/

public section

open IsLocalRing ValuativeRel

namespace TauCeti

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
/-- One step beyond the critical depth every unit is an `n`-th power. -/
private theorem mem_powerSubgroup_of_mem_unitFiltration_succ (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {u : Kˣ}
    (hu : u ∈ unitFiltration K (i + natCastValuation K n hn + 1)) : u ∈ powerSubgroup Kˣ n := by
  rw [powerSubgroup_eq_range_powMonoidHom]
  rw [add_right_comm] at hu
  refine unitFiltration_le_range_powMonoidHom hn (fun p hp hpK hpn ↦ ?_) hu
  exact (hi p hp hpK hpn).trans_lt
    (Nat.mul_lt_mul_of_pos_left i.lt_succ_self (Nat.sub_pos_of_lt hp.one_lt))

/-- A unit at positive critical depth pairs trivially with principal units. -/
private theorem normResidueSymbol_eq_one_of_mem_unitFiltration_one (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {u w : Kˣ}
    (hu : u ∈ unitFiltration K (i + natCastValuation K n hn)) (hw : w ∈ unitFiltration K 1) :
    normResidueSymbol K n u w = 1 := by
  rcases eq_or_ne u 1 with rfl | hu1
  · exact normResidueSymbol_one_left w
  obtain ⟨U, hU, hUu⟩ := mem_unitFiltration_iff_exists.1 hu
  obtain ⟨W, hW, hWw⟩ := mem_unitFiltration_iff_exists.1 hw
  -- `z = 1 - (1 - u) (1 - w)` is a unit one step deeper, so it is an `n`-th power
  have hzm : (U - 1 : 𝒪[K]) * (W - 1) ∈
      𝓂[K] ^ (i + natCastValuation K n hn + 1) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hU hW
  have hzu : IsUnit (1 - (U - 1 : 𝒪[K]) * (W - 1)) :=
    isUnit_one_sub_self_of_mem_nonunits _ <| (mem_maximalIdeal _).1 <|
      Ideal.pow_le_self (Nat.succ_ne_zero _) hzm
  let z : Kˣ := Units.map (Subring.subtype 𝒪[K]).toMonoidHom hzu.unit
  have hz : (z : K) = 1 - (u - 1) * (w - 1) := by
    rw [← hUu, ← hWw]
    simp [z]
  have hzp : z ∈ powerSubgroup Kˣ n := by
    refine mem_powerSubgroup_of_mem_unitFiltration_succ hn hi
      (mem_unitFiltration_iff_exists.2 ⟨hzu.unit, ?_, rfl⟩)
    rw [hzu.unit_spec, sub_sub_cancel_left]
    exact neg_mem hzm
  -- the Steinberg relations for `u + (1 - u) = 1` and `u / z + (1 - u) w / z = 1`
  let x : Kˣ := Units.mk0 (1 - u) (sub_ne_zero.2 fun h ↦ hu1 (Units.ext h.symm))
  have h₁ : normResidueSymbol K n u x = 1 := normResidueSymbol_eq_one_of_add_eq_one (by simp [x])
  have h₂ : normResidueSymbol K n (u / z) (x * w / z) = 1 := by
    refine normResidueSymbol_eq_one_of_add_eq_one ?_
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, div_eq_one_iff_eq z.ne_zero,
      hz, Units.val_mul, Units.val_mk0]
    ring
  rwa [normResidueSymbol_div_left, normResidueSymbol_eq_one_of_mem_powerSubgroup_left hzp, div_one,
    normResidueSymbol_div_right, normResidueSymbol_eq_one_of_mem_powerSubgroup_right u hzp, div_one,
    normResidueSymbol_mul_right, h₁, one_mul] at h₂

/-- **Units at the critical depth pair trivially with units.** Let `i` be a depth with
`v_K(p) ≤ (p - 1) i` for every prime `p ∣ n`. Then `(u, b) = 1` for every `u ∈ U(K, i + v_K(n))`
and every unit `b` of `𝒪[K]`. The residue characteristic may divide `n`; when it does not, `i = 0`
is allowed and `u` is an arbitrary unit. -/
theorem normResidueSymbol_eq_one_of_mem_unitFiltration_add_natCastValuation (hn : (n : K) ≠ 0)
    {i : ℕ} (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {u b : Kˣ}
    (hu : u ∈ unitFiltration K (i + natCastValuation K n hn)) (hb : b ∈ unitFiltration K 0) :
    normResidueSymbol K n u b = 1 := by
  by_cases hp : ringChar 𝓀[K] ∣ n
  swap
  · exact normResidueSymbol_eq_one_of_mem_unitFiltration_zero hp
      (unitFiltration_antitone (Nat.zero_le _) hu) hb
  -- write `b = ω w` with `ω ^ (q - 1) = 1` and `w` a principal unit
  set y := unitFiltrationZeroEquivProd K ⟨b, hb⟩
  have hby : b = y.1 * y.2 := by
    rw [coe_unitFiltrationZeroEquivProd_apply_snd, mul_comm b, mul_inv_cancel_left]
  rw [hby, normResidueSymbol_mul_right,
    normResidueSymbol_eq_one_of_mem_unitFiltration_one hn hi hu y.2.property, mul_one]
  -- `(u, ω)` is killed by `q - 1` and, as `u` is a `d`-th power where `n = p ^ k d`, by `p ^ k`
  obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) (ringChar 𝓀[K])
    (CharP.ringChar_ne_one)
  have hdepth : i + natCastValuation K n hn ≠ 0 := fun h ↦
    (natCastValuation_eq_zero_iff_not_dvd K n hn).1 (Nat.add_eq_zero_iff.1 h).2 hp
  obtain ⟨v, rfl⟩ := unitFiltration_one_le_range_powMonoidHom_of_isUnit
    (isUnit_natCast_iff_not_dvd.2 hd)
    (unitFiltration_antitone (Nat.one_le_iff_ne_zero.2 hdepth) hu)
  have h₁ : normResidueSymbol K n (v ^ d) y.1 ^ ringChar 𝓀[K] ^ k = 1 := by
    rw [← normResidueSymbol_pow_left, ← pow_mul, mul_comm d, ← hkd,
      normResidueSymbol_pow_left_eq_one]
  have h₂ : normResidueSymbol K n (v ^ d) y.1 ^ (Nat.card 𝓀[K] - 1) = 1 := by
    rw [← normResidueSymbol_pow_right, (mem_rootsOfUnity _ _).1 y.1.property,
      normResidueSymbol_one_right]
  have hcop : (ringChar 𝓀[K] ^ k).Coprime (Nat.card 𝓀[K] - 1) := by
    have hq := isUnit_natCast_natCard_pow_sub_one K one_ne_zero
    rw [pow_one, isUnit_natCast_iff_not_dvd] at hq
    exact ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.2 hq).pow_left k
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h₁)
    (orderOf_dvd_of_pow_eq_one h₂))

/-- **Units congruent to `1` modulo a deep element.** Let `i` be a depth with
`v_K(p) ≤ (p - 1) i` for every prime `p ∣ n`, and let `v_K(b) ≥ i + v_K(n)`. Then `(u, b) = 1` for
every unit `u` with `u ≡ 1` modulo `b`. -/
theorem normResidueSymbol_eq_one_of_valuation_sub_one_le (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {u b : Kˣ} (hu : u ∈ unitFiltration K 0)
    (hb : ((i + natCastValuation K n hn : ℕ) : ℤ) ≤ (normalizedValuation K b).toAdd)
    (hub : valuation K ((u : K) - 1) ≤ valuation K (b : K)) : normResidueSymbol K n u b = 1 := by
  rcases eq_or_ne u 1 with rfl | hu1
  · exact normResidueSymbol_one_left b
  -- `x = 1 - u` satisfies `(u, x) = 1`, so compare `b` with `x`
  let x : Kˣ := Units.mk0 (1 - u) (sub_ne_zero.2 fun h ↦ hu1 (Units.ext h.symm))
  have hx : normResidueSymbol K n u x = 1 := normResidueSymbol_eq_one_of_add_eq_one (by simp [x])
  have hxv : valuation K (x : K) = valuation K ((u : K) - 1) := Valuation.map_sub_swap _ _ _
  have hmem {j : ℕ} (hj : (j : ℤ) ≤ (normalizedValuation K x).toAdd) : u ∈ unitFiltration K j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · exact hu
    · let x' : Kˣ := Units.mk0 (u - 1) (sub_ne_zero.2 fun h ↦ hu1 (Units.ext h))
      have hx' : (x' : K) = u - 1 := Units.val_mk0 _
      rw [mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one hj0 hu1,
        ← hx', normalizedValuationWithZero_coe]
      exact hj.trans_eq ((toAdd_normalizedValuation_eq_iff_valuation_eq x x').2 hxv)
  have hbx := (toAdd_normalizedValuation_le_iff_valuation_le b x).2 (hxv.trans_le hub)
  rcases hbx.eq_or_lt with h | h
  · -- `b / x` is a unit
    rw [← div_mul_cancel b x, normResidueSymbol_mul_right, hx, mul_one]
    refine normResidueSymbol_eq_one_of_mem_unitFiltration_add_natCastValuation hn hi
      (hmem (hb.trans h.le)) ((mem_unitFiltration_zero _).2 ?_)
    rw [Units.val_div_eq_div_val, map_div₀,
      (toAdd_normalizedValuation_eq_iff_valuation_eq b x).1 h, div_self]
    exact (Valuation.ne_zero_iff _).2 x.ne_zero
  · -- `u` lies one step beyond the critical depth
    exact normResidueSymbol_eq_one_of_mem_powerSubgroup_left
      (mem_powerSubgroup_of_mem_unitFiltration_succ hn hi (hmem (by push_cast at hb ⊢; omega))) b

/-- **The symbol modulo a deep element.** Let `i` be a depth with `v_K(p) ≤ (p - 1) i` for every
prime `p ∣ n`, and let `v_K(b) ≥ i + v_K(n)`. Then `(a, b)` depends only on the unit `a` of `𝒪[K]`
modulo `b`. -/
theorem normResidueSymbol_eq_of_valuation_sub_le (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK ≤ (p - 1) * i) {a a' b : Kˣ} (ha : a ∈ unitFiltration K 0)
    (ha' : a' ∈ unitFiltration K 0)
    (hb : ((i + natCastValuation K n hn : ℕ) : ℤ) ≤ (normalizedValuation K b).toAdd)
    (hab : valuation K ((a : K) - a') ≤ valuation K (b : K)) :
    normResidueSymbol K n a b = normResidueSymbol K n a' b := by
  rw [← div_eq_one, ← normResidueSymbol_div_left]
  refine normResidueSymbol_eq_one_of_valuation_sub_one_le hn hi (div_mem ha ha') hb ?_
  rwa [Units.val_div_eq_div_val, div_sub_one a'.ne_zero, map_div₀,
    (mem_unitFiltration_zero _).1 ha', div_one]

/-- Below the critical bound `p e / (p - 1)`, every `i` can be increased to an `m` prime to `p`. -/
private theorem exists_le_and_not_dvd_and_mul_lt {p : ℕ} (hp : p.Prime) {i e : ℕ}
    (hi : (p - 1) * i < p * e) : ∃ m, i ≤ m ∧ ¬ p ∣ m ∧ (p - 1) * m < p * e := by
  by_cases h : p ∣ i
  · obtain ⟨k, rfl⟩ := h
    refine ⟨p * k + 1, Nat.le_succ _, fun h ↦ hp.one_lt.ne' <| Nat.dvd_one.mp
      ((Nat.dvd_add_right (dvd_mul_right p k)).mp h), ?_⟩
    have : (p - 1) * k < e := by
      rw [mul_left_comm] at hi
      exact lt_of_mul_lt_mul_left hi zero_le
    calc (p - 1) * (p * k + 1) = p * ((p - 1) * k) + (p - 1) := by ring
      _ < p * ((p - 1) * k + 1) := by lia
      _ ≤ _ := Nat.mul_le_mul_left p this
  · exact ⟨i, le_rfl, h, hi⟩

/-- **Sharpness of the critical depth in prime degree.** Let `p` be a prime number with `p ≠ 0` in
`K` and let `K` contain the `p`-th roots of unity. If `(p - 1) i < p v_K(p)`, some unit of depth `i`
pairs nontrivially with a unit. -/
theorem exists_normResidueSymbol_ne_one_of_prime {p : ℕ} [NeZero p] [HasEnoughRootsOfUnity K p]
    (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i < p * natCastValuation K p hpK) :
    ∃ a ∈ unitFiltration K 0, ∃ u ∈ unitFiltration K i, normResidueSymbol K p a u ≠ 1 := by
  obtain ⟨m, him, hpm, hm⟩ := exists_le_and_not_dvd_and_mul_lt hp hi
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hx1 : valuation K ((π : K) ^ m) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hγ1 hm0
  let x : Kˣ := Units.mk0 (π : K) hπ0 ^ m
  let w : Kˣ := Units.mk0 (1 - (π : K) ^ m)
    (sub_ne_zero.2 fun h ↦ by simp [← h] at hx1)
  have hwm : w ∈ unitFiltration K m := by
    rw [mem_unitFiltration_iff_valuation_sub_one_le hm0 hπ]
    simp [w]
  have hwm' : w ∉ unitFiltration K (m + 1) := by
    rw [mem_unitFiltration_iff_valuation_sub_one_le m.succ_ne_zero hπ]
    simpa [w] using pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 m.lt_succ_self
  by_contra! h
  have hw (b : Kˣ) : normResidueSymbol K p w b = 1 := by
    have hb : normResidueSymbol K p w b ^ m = 1 := by
      have hu : b ^ m / x ^ (normalizedValuation K b).toAdd ∈ unitFiltration K 0 := by
        rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, ← toAdd_eq_zero]
        simp [x, normalizedValuation_irreducible hπ, mul_comm]
      rw [← normResidueSymbol_pow_right,
        ← div_mul_cancel (b ^ m) (x ^ (normalizedValuation K b).toAdd),
        normResidueSymbol_mul_right, normResidueSymbol_zpow_right,
        (normResidueSymbol_eq_one_comm _ _).1 (h _ hu w (unitFiltration_antitone him hwm)),
        normResidueSymbol_eq_one_of_add_eq_one (b := x) (by simp [w, x]), one_zpow, one_mul]
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.2 hpm)
      (orderOf_dvd_of_pow_eq_one (by
        rw [← normResidueSymbol_pow_left, normResidueSymbol_pow_left_eq_one]))
      (orderOf_dvd_of_pow_eq_one hb))
  have hpv : (p : 𝒪[K]) ∈ 𝓂[K] ^ natCastValuation K p hpK :=
    span_natCast_eq_maximalIdeal_pow K p hpK ▸ Ideal.mem_span_singleton_self _
  obtain ⟨z, hz⟩ := (mem_powerSubgroup_iff p).1 ((forall_normResidueSymbol_eq_one_iff_left w).1 hw)
  exact hwm' (hz ▸ pow_mem_unitFiltration_succ_of_not_dvd hp hpv hpm hm (hz ▸ hwm))

/-- For a depth `h` below the critical one of degree `p ^ (j + 1)` there is a depth `i` below the
critical one of degree `p` with `e ≤ (p - 1) i` and `h ≤ i + j e`. -/
private theorem exists_le_mul_and_le_add_and_mul_lt {p : ℕ} (hp : p.Prime) {e h j : ℕ}
    (hh : (p - 1) * h < e * ((j + 1) * (p - 1) + 1)) :
    ∃ i, e ≤ (p - 1) * i ∧ h ≤ i + j * e ∧ (p - 1) * i < p * e := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hh
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  rw [Nat.add_sub_cancel] at *
  have hc : e ≤ q * (e ⌈/⌉ q) := (ceilDiv_le_iff_le_mul hp1).1 le_rfl
  have hc' : q * (e ⌈/⌉ q) < e + q := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have := Nat.mul_div_le (e + q - 1) q
    lia
  refine ⟨max (e ⌈/⌉ q) (h - j * e), hc.trans (Nat.mul_le_mul_left _ (le_max_left _ _)),
    tsub_le_iff_right.1 (le_max_right _ _), ?_⟩
  rcases max_choice (e ⌈/⌉ q) (h - j * e) with hmax | hmax <;> rw [hmax]
  · nlinarith
  · rcases Nat.le_total h (j * e) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle]
      positivity
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Nat.add_sub_cancel_left]
      nlinarith

/-- **Sharpness of the critical depth in prime-power degree.** Let `p` be a prime number with
`p ≠ 0` in `K` and let `K` contain the `p ^ (j + 1)`-th roots of unity. By
`TauCeti.normResidueSymbol_eq_one_of_mem_unitFiltration_add_natCastValuation`, all units pair
trivially with the units of depth `h` if `(p - 1) h ≥ v_K(p) ((j + 1) (p - 1) + 1)`. Conversely, if
`(p - 1) h < v_K(p) ((j + 1) (p - 1) + 1)`, some unit of depth `h` pairs nontrivially with a unit.
-/
theorem exists_normResidueSymbol_ne_one_of_prime_pow {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {j h : ℕ} [NeZero (p ^ (j + 1))] [HasEnoughRootsOfUnity K (p ^ (j + 1))]
    (hh : (p - 1) * h < natCastValuation K p hpK * ((j + 1) * (p - 1) + 1)) :
    ∃ a ∈ unitFiltration K 0, ∃ u ∈ unitFiltration K h,
      normResidueSymbol K (p ^ (j + 1)) a u ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : HasEnoughRootsOfUnity K p := .of_dvd K (dvd_pow_self p j.succ_ne_zero)
  obtain ⟨i, hei, hhi, hi⟩ := exists_le_mul_and_le_add_and_mul_lt hp hh
  obtain ⟨a, ha, u, hu, hau⟩ := exists_normResidueSymbol_ne_one_of_prime hp hpK hi
  have hjK : ((p ^ j : ℕ) : K) ≠ 0 := by simpa using pow_ne_zero j hpK
  refine ⟨a, ha, u ^ p ^ j, unitFiltration_antitone ?_ (pow_mem_unitFiltration_add_natCastValuation
    hjK (fun q hq hqK hqp ↦ ?_) hu), fun H ↦ hau ?_⟩
  · rw [natCastValuation_pow]
    · lia
    · exact hpK
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqp)
    exact hei
  · rw [← rootsOfUnityPowOfDvd_normResidueSymbol (dvd_pow_self p j.succ_ne_zero)]
    apply Subtype.ext
    rw [normResidueSymbol_pow_right] at H
    rw [coe_rootsOfUnityPowOfDvd_apply, (Nat.div_eq_iff_eq_mul_left hp.pos
      (dvd_pow_self p j.succ_ne_zero)).2 (pow_succ p j)]
    simpa using congrArg Subtype.val H

end TauCeti
