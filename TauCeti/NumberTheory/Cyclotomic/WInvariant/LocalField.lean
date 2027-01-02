/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.RootsOfUnity.PPower
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# The numbers `w_i(F)` of a local field

Let `F` be a nonarchimedean local field with residue field of characteristic `p` and cardinality
`q`, and let `i ≠ 0` be an integer. This file proves that the group `W_i(F) = H⁰(F, ℚ/ℤ(i))` is
finite and computes its order

`w_i(F) = (q ^ |i| - 1) * w_i^{(p)}(F)`,

where `w_i^{(p)}(F)` is the order of the `p`-primary part of `W_i(F)`.

*The prime-to-`p` part.* Every automorphism of a normal extension of `F` acts on a root of unity
`ζ` of order prime to `p` as a power of the Frobenius `ζ ↦ ζ ^ q`. So `ζ` lies in `W_i(F)` exactly
when `ζ ^ (q ^ |i| - 1) = 1`, as for the finite field with `q` elements.

*The `p`-primary part.* It is trivial if `F` has characteristic `p`. In characteristic zero it is
finite because a finite extension of `F` has only finitely many roots of unity. For `p` odd, let
`E = F(μ_p)`. Then `w_i^{(p)}(F)` is `#μ_{p^∞}(E) * p ^ v_p(i)` if `[E : F]` divides `i`, and `1`
otherwise. This is `TauCeti.WInvariant.natCard_primary_eq_ite_natCard_pPowerRootsOfUnity`, valid
over every field of characteristic different from `p`. If `p` is a uniformizer of `F`, for instance
if `F = ℚ_p`, the order is `p ^ (1 + v_p(i))` if `p - 1` divides `i`, and `1` otherwise.

For `p = 2` the group `Gal(F(μ_{2^n}) / F)` need not be cyclic, and these formulas fail. Let
`E = F(μ₄)`. Then `w_i^{(2)}(F)` is `#μ_{2^∞}(E) * 2 ^ v_2(i)` if `-1` is a square in `F`. Otherwise
it is `2` for odd `i`, and for even `i` it is `#μ_{2^∞}(E) * 2 ^ v_2(i)` if `F` is exceptional and
`#μ_{2^∞}(E) * 2 ^ (v_2(i) - 1)` if `F` is not exceptional. This is
`TauCeti.WInvariant.natCard_primary_two_eq_ite_natCard_pPowerRootsOfUnity`, valid over every field
of characteristic different from `2`. If `2` is a uniformizer of `F`, for instance if `F = ℚ_2`, the
order is `2` for odd `i` and `2 ^ (2 + v_2(i))` for even `i`.

## Main results

* `TauCeti.WInvariant.mem_iff_of_coprime_ringChar`: the roots of unity of order prime to `p` in
  `W_i(F)`.
* `TauCeti.WInvariant.finite_of_isNonarchimedeanLocalField`: `W_i(F)` is finite for `i ≠ 0`.
* `TauCeti.WInvariant.natCard_primary_of_ne_ringChar`: for a prime `ℓ ≠ p`, the `ℓ`-primary part of
  `W_i(F)` has order the full power of `ℓ` dividing `q ^ |i| - 1`.
* `TauCeti.WInvariant.natCard_primary_of_irreducible_natCast`,
  `TauCeti.WInvariant.natCard_primary_ratPadic`: the `p`-primary part for `p` odd when `p` is a
  uniformizer of `F`, and for `F = ℚ_p`.
* `TauCeti.WInvariant.natCard_primary_two_of_irreducible_two`,
  `TauCeti.WInvariant.natCard_primary_two_ratPadic`: the `2`-primary part when `2` is a uniformizer
  of `F`, and for `F = ℚ_2`.
* `TauCeti.wInvariant_eq_mul_natCard_primary_ringChar`: `w_i(F) = (q ^ |i| - 1) * w_i^{(p)}(F)`.
* `TauCeti.wInvariant_one_of_isNonarchimedeanLocalField`: `w_1(F) = (q - 1) * #μ_{p^∞}(F)`, the
  number of roots of unity of `F`.
* `TauCeti.wInvariant_of_natCast_ringChar_eq_zero`: `w_i(F) = q ^ |i| - 1` in equal characteristic.
* `TauCeti.wInvariant_of_irreducible_natCast`, `TauCeti.wInvariant_ratPadic`: the number `w_i(F)`
  for `p` odd when `p` is a uniformizer of `F`, and for `F = ℚ_p`.
* `TauCeti.wInvariant_of_irreducible_two`, `TauCeti.wInvariant_ratPadic_two`: the number `w_i(F)`
  when `2` is a uniformizer of `F`, and for `F = ℚ_2`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.2 and
  Example 2.1.2, for the odd primary parts over a general field, and Proposition 2.3 for the dyadic
  ones; Example 2.3.1 for `w_i(F)` as `q ^ i - 1` times a power of `p`, and Exercise 2.3 for
  `F = ℚ_p`.
* J.-P. Serre, *Local Fields*, Chapter IV, §4, for the cyclotomic extensions of a local field.
-/

public section

open ValuativeRel

namespace TauCeti

variable {F K : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {i : ℤ}

namespace WInvariant

/-- **The prime-to-`p` part of `W_i(F)` for a local field `F`.** A root of unity of order prime to
the residue characteristic lies in `W_i(F)` exactly when it is killed by `q ^ |i| - 1`, where `q` is
the cardinality of the residue field. -/
theorem mem_iff_of_coprime_ringChar [Normal F K] {x : Additive (CommGroup.torsion Kˣ)}
    (hx : (addOrderOf x).Coprime (ringChar 𝓀[F])) :
    x ∈ WInvariant F K i ↔ (Nat.card 𝓀[F] ^ i.natAbs - 1) • x = 0 := by
  let j : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hpow : ((x.toMul : Kˣ) : K) ^ addOrderOf x = 1 := (mem_rootsOfUnity' _ _).1
    (nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 (addOrderOf_nsmul_eq_zero x))
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift F
  refine mem_iff_of_forall_exists_apply_eq_pow (φ := j.restrictNormalHom φ) (j.injective ?_)
    fun σ ↦ ?_
  · exact (j.restrictNormalHom_commutes φ _).trans <|
      (hφ.apply_of_pow_eq_one hx (by rw [← map_pow, hpow, map_one])).trans (map_pow j _ _).symm
  · have hq : (Nat.card 𝓀[F]).Coprime (addOrderOf x) := by
      rw [FiniteField.natCard_eq_ringChar_pow_log 𝓀[F]]
      exact hx.symm.pow_left _
    obtain ⟨k, hk⟩ := exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one hq σ
    exact ⟨k, hk _ hpow⟩

/-- For `n` prime to the residue characteristic, `W_i(F)` contains the `n`-th roots of unity exactly
when `n` divides `q ^ |i| - 1`. -/
theorem torsionBy_le_iff_dvd_natCard_pow_sub_one [Normal F K] {n : ℕ}
    (hn : n.Coprime (ringChar 𝓀[F])) [HasEnoughRootsOfUnity K n] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i ↔ n ∣ Nat.card 𝓀[F] ^ i.natAbs - 1 := by
  have : NeZero n := ⟨ne_zero_of_coprime_ringChar hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨x, -, rfl⟩ := hζ.exists_addOrderOf_eq
  rw [torsionBy_addOrderOf_eq_span, Submodule.span_singleton_le_iff_mem,
    mem_iff_of_coprime_ringChar hn, addOrderOf_dvd_iff_nsmul_eq_zero]

/-- For a prime `ℓ` different from the residue characteristic and `i ≠ 0`, the `ℓ`-primary part of
`W_i(F)` has order the full power of `ℓ` dividing `q ^ |i| - 1`. -/
theorem natCard_primary_of_ne_ringChar [Normal F K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (h : ℓ ≠ ringChar 𝓀[F]) (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) = ℓ ^ (Nat.card 𝓀[F] ^ i.natAbs - 1).factorization ℓ := by
  have key (n : ℕ) := torsionBy_le_iff_dvd_natCard_pow_sub_one (F := F) (K := K) (i := i)
    (((Nat.coprime_primes hℓ.out (CharP.prime_ringChar 𝓀[F])).2 h).pow_left n)
  have h0 : Nat.card 𝓀[F] ^ i.natAbs - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (Int.natAbs_ne_zero.2 hi) Finite.one_lt_card)
  exact natCard_primary_eq_pow ((key _).2 (Nat.ordProj_dvd _ _))
    ((key _).not.2 (Nat.pow_succ_factorization_not_dvd h0 hℓ.out))

/-- **The `p`-primary part of `w_i(F)` when `p` is a uniformizer.** Let `p` be an odd prime that
is a uniformizer of `F`, that is, `F` is an unramified extension of `ℚ_p`. For `i ≠ 0`, the
`p`-primary part of `W_i(F)` has order `p ^ (1 + v_p(i))` if `p - 1` divides `i`, and is trivial
otherwise. -/
theorem natCard_primary_of_irreducible_natCast [Normal F K] {p : ℕ} [Fact p.Prime]
    [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (hp : p ≠ 2) (h : Irreducible (p : 𝒪[F]))
    (hi : i ≠ 0) :
    Nat.card (primary F K i p) =
      if ((p - 1 : ℕ) : ℤ) ∣ i then p ^ (1 + padicValInt p i) else 1 :=
  natCard_primary_of_irreducible_cyclotomic hp
    (Polynomial.irreducible_cyclotomic_prime_pow_of_prime F h.prime 2) hi

/-- **The `p`-primary part of `w_i(ℚ_p)`.** For an odd prime `p` and `i ≠ 0`, the `p`-primary part
of `W_i(ℚ_p)` has order `p ^ (1 + v_p(i))` if `p - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_ratPadic {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [Normal ℚ_[p] K] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (hp : p ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary ℚ_[p] K i p) =
      if ((p - 1 : ℕ) : ℤ) ∣ i then p ^ (1 + padicValInt p i) else 1 :=
  natCard_primary_of_irreducible_natCast hp (Padic.irreducible_natCast_self p) hi

/-- **The `2`-primary part of `w_i(F)` when `2` is a uniformizer.** Let `2` be a uniformizer of `F`,
that is, `F` is an unramified extension of `ℚ_2`. For `i ≠ 0`, the `2`-primary part of `W_i(F)` has
order `2` if `i` is odd, and `2 ^ (2 + v_2(i))` if `i` is even. -/
theorem natCard_primary_two_of_irreducible_two [Normal F K] [∀ n, HasEnoughRootsOfUnity K (2 ^ n)]
    (h : Irreducible (2 : 𝒪[F])) (hi : i ≠ 0) :
    Nat.card (primary F K i 2) = if Odd i then 2 else 2 ^ (2 + padicValInt 2 i) :=
  natCard_primary_two_of_irreducible_cyclotomic
    (Polynomial.irreducible_cyclotomic_prime_pow_of_prime F (R := 𝒪[F])
      (by exact_mod_cast h.prime) 3) hi

/-- **The `2`-primary part of `w_i(ℚ_2)`.** For `i ≠ 0`, the `2`-primary part of `W_i(ℚ_2)` has
order `2` if `i` is odd, and `2 ^ (2 + v_2(i))` if `i` is even. -/
theorem natCard_primary_two_ratPadic (K : Type*) [Field K] [Algebra ℚ_[2] K] [Normal ℚ_[2] K]
    [∀ n, HasEnoughRootsOfUnity K (2 ^ n)] (hi : i ≠ 0) :
    Nat.card (primary ℚ_[2] K i 2) = if Odd i then 2 else 2 ^ (2 + padicValInt 2 i) :=
  natCard_primary_two_of_irreducible_two (by exact_mod_cast Padic.irreducible_natCast_self 2) hi

/-- For `i ≠ 0`, the primary part of `W_i(F)` at the residue characteristic is finite. -/
private theorem finite_primary_ringChar [Normal F K] (hi : i ≠ 0) :
    Finite (primary F K i (ringChar 𝓀[F])) := by
  set p := ringChar 𝓀[F]
  have hp : p.Prime := CharP.prime_ringChar 𝓀[F]
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpF : (p : F) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2
      (natCast_eq_zero_of_algebra hpF K)
    rw [primary_eq_bot]
    infer_instance
  · have : NeZero ((p ^ 2 : ℕ) : F) := ⟨by simpa using hpF⟩
    let E := CyclotomicField (p ^ 2) F
    have : IsCyclotomicExtension {p ^ 2} F E := CyclotomicField.isCyclotomicExtension _ _
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {p ^ 2} F E
    have := finite_torsion_units_of_finiteDimensional F E
    refine finite_primary_of_isCyclotomicExtension (m := 2) ?_ E hi
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hp.two_le 2)

/-- Let `c` be the order of the `p`-primary part of `W_i(F)`, where `p` is the residue
characteristic, or `0` if it is infinite. Then `W_i(F)` is killed by `(q ^ |i| - 1) * c`. -/
private theorem nsmul_eq_zero_of_mem [Normal F K]
    {x : Additive (CommGroup.torsion Kˣ)} (hx : x ∈ WInvariant F K i) :
    ((Nat.card 𝓀[F] ^ i.natAbs - 1) * Nat.card (primary F K i (ringChar 𝓀[F]))) • x = 0 := by
  have hp := CharP.prime_ringChar 𝓀[F]
  set p := ringChar 𝓀[F]
  -- Write the order of `x` as `p ^ k * m` with `m` prime to `p`.
  have hfin : IsOfFinAddOrder x :=
    (WInvariant F K i).subtype.toAddMonoidHom.isOfFinAddOrder (isAddTorsion F K i ⟨x, hx⟩)
  obtain ⟨k, m, hm, hord⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hfin.addOrderOf_pos.ne' p hp.ne_one
  -- The multiple `p ^ k • x` has order `m`, so it is killed by `q ^ |i| - 1`.
  have h1 : (Nat.card 𝓀[F] ^ i.natAbs - 1) • p ^ k • x = 0 := by
    refine (mem_iff_of_coprime_ringChar ?_).1 (nsmul_mem hx _)
    rw [addOrderOf_nsmul_of_dvd (pow_ne_zero _ hp.ne_zero) (hord ▸ dvd_mul_right _ _), hord,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
    exact (hp.coprime_iff_not_dvd.2 hm).symm
  -- The multiple `m • x` lies in the `p`-primary part, so it is killed by its order.
  have h2 : Nat.card (primary F K i p) • m • x = 0 := by
    have hy : m • (⟨x, hx⟩ : WInvariant F K i) ∈ primary F K i p :=
      mem_primary_iff.2 ⟨k, Subtype.ext <| by simp [smul_smul, ← hord]⟩
    have h := congrArg Subtype.val <| congrArg Subtype.val <|
      card_nsmul_eq_zero' (x := (⟨_, hy⟩ : primary F K i p))
    simpa only [AddSubmonoidClass.coe_nsmul, Submodule.coe_zero] using h
  -- As `p ^ k` and `m` are coprime, it is enough that both kill the multiple of `x` in question.
  exact (nsmul_eq_zero_iff_of_coprime ((hp.coprime_iff_not_dvd.2 hm).pow_left k)).1
    ⟨by rw [smul_comm, mul_comm, mul_smul, h1, smul_zero],
      by rw [smul_comm, mul_smul, h2, smul_zero]⟩

/-- **`W_i(F)` is finite for a nonarchimedean local field `F` and `i ≠ 0`.** Here `K` can be any
normal extension of `F`, for instance a separable closure. -/
theorem finite_of_isNonarchimedeanLocalField (F K : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [Normal F K]
    {i : ℤ} (hi : i ≠ 0) : Finite (WInvariant F K i) := by
  have := finite_primary_ringChar (F := F) (K := K) hi
  have : NeZero (Nat.card 𝓀[F] ^ i.natAbs - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (Int.natAbs_ne_zero.2 hi) Finite.one_lt_card)⟩
  have : NeZero (Nat.card (primary F K i (ringChar 𝓀[F]))) := ⟨Nat.card_pos.ne'⟩
  exact finite_of_forall_nsmul_eq_zero fun _ ↦ nsmul_eq_zero_of_mem

end WInvariant

variable (F K i)

/-- **The number `w_i(F)` of a local field `F`.** Let `q` be the cardinality of the residue field of
`F` and `p` its characteristic. Then `w_i(F)` is `q ^ |i| - 1` times the order of the `p`-primary
part of `W_i(F)`. For `i = 0` both sides are `0`. -/
theorem wInvariant_eq_mul_natCard_primary_ringChar [IsSepClosure F K] :
    wInvariant F K i =
      (Nat.card 𝓀[F] ^ i.natAbs - 1) * Nat.card (WInvariant.primary F K i (ringChar 𝓀[F])) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain rfl | hi := eq_or_ne i 0
  · have := WInvariant.infinite_zero F K
    rw [wInvariant_def, Nat.card_eq_zero_of_infinite, Int.natAbs_zero, pow_zero, Nat.sub_self,
      zero_mul]
  have hcop : (Nat.card 𝓀[F] ^ i.natAbs - 1).Coprime (ringChar 𝓀[F]) :=
    ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.2 <| IsLocalRing.isUnit_natCast_iff_not_dvd.1
      (isUnit_natCast_natCard_pow_sub_one F (Int.natAbs_ne_zero.2 hi))).symm
  have := WInvariant.finite_of_isNonarchimedeanLocalField F K hi
  have hc := WInvariant.natCard_primary F K i (CharP.prime_ringChar 𝓀[F])
  refine Nat.dvd_antisymm ?_ ((hc ▸ hcop.pow_right _).mul_dvd_of_dvd_of_dvd ?_
    (hc ▸ Nat.ordProj_dvd _ _))
  · -- A generator of the cyclic group `W_i(F)` is killed by the right-hand side.
    obtain ⟨x, hx⟩ := IsAddCyclic.exists_ofOrder_eq_natCard (α := WInvariant F K i)
    rw [wInvariant_def, ← hx, addOrderOf_dvd_iff_nsmul_eq_zero]
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_nsmul, Submodule.coe_zero]
    exact WInvariant.nsmul_eq_zero_of_mem x.property
  · -- The field `K` contains the roots of unity of order `q ^ |i| - 1`, and they lie in `W_i(F)`.
    have : NeZero (Nat.card 𝓀[F] ^ i.natAbs - 1) := ⟨ne_zero_of_coprime_ringChar hcop⟩
    have : NeZero ((Nat.card 𝓀[F] ^ i.natAbs - 1 : ℕ) : F) :=
      ⟨natCast_ne_zero_of_coprime_ringChar hcop⟩
    have : NeZero ((Nat.card 𝓀[F] ^ i.natAbs - 1 : ℕ) : K) :=
      NeZero.nat_of_injective (algebraMap F K).injective
    rw [wInvariant_def, ← torsionBy_le_iff_dvd_natCard,
      WInvariant.torsionBy_le_iff_dvd_natCard_pow_sub_one hcop]

/-- The number `w_1(F)` of a local field `F` is `(q - 1) * #μ_{p^∞}(F)`, the number of roots of
unity of `F`. Here `q` is the cardinality and `p` the characteristic of the residue field, and `K`
can be any normal extension of `F`. -/
theorem wInvariant_one_of_isNonarchimedeanLocalField [Normal F K] :
    wInvariant F K 1 = (Nat.card 𝓀[F] - 1) * Nat.card (pPowerRootsOfUnity (ringChar 𝓀[F]) F) := by
  rw [wInvariant_def, Nat.card_congr (WInvariant.oneEquivRootsOfUnity F K).toEquiv,
    Nat.card_congr Additive.toMul, natCard_torsion_units]

/-- **The number `w_i(F)` in equal characteristic.** If the residue characteristic is zero in the
local field `F`, then `w_i(F) = q ^ |i| - 1`, as for the residue field. -/
theorem wInvariant_of_natCast_ringChar_eq_zero [IsSepClosure F K]
    (h : (ringChar 𝓀[F] : F) = 0) : wInvariant F K i = Nat.card 𝓀[F] ^ i.natAbs - 1 := by
  have : CharP K (ringChar 𝓀[F]) := (CharP.charP_iff_prime_eq_zero (CharP.prime_ringChar 𝓀[F])).2
    (natCast_eq_zero_of_algebra h K)
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  rw [wInvariant_eq_mul_natCard_primary_ringChar, WInvariant.primary_eq_bot,
    Nat.card_unique (α := (⊥ : Submodule ℤ (WInvariant F K i))), mul_one]

variable {F K i} in
/-- Let the prime `p` be a uniformizer of `F`. If the `p`-primary part of `W_i(F)` has order `c` for
`i ≠ 0`, then `w_i(F) = (q ^ |i| - 1) * c`. For `i = 0` both sides are `0`. -/
private theorem wInvariant_eq_mul_of_irreducible_natCast [IsSepClosure F K] {p : ℕ}
    [hp : Fact p.Prime] (h : Irreducible (p : 𝒪[F])) {c : ℕ}
    (hc : i ≠ 0 → (∀ n, HasEnoughRootsOfUnity K (p ^ n)) →
      Nat.card (WInvariant.primary F K i p) = c) :
    wInvariant F K i = (Nat.card 𝓀[F] ^ i.natAbs - 1) * c := by
  obtain rfl | hi := eq_or_ne i 0
  · simp [wInvariant_eq_mul_natCard_primary_ringChar]
  have : CharP 𝓀[F] p := (IsLocalRing.charP_residueField_iff hp.out).2
    ((IsLocalRing.mem_maximalIdeal _).2 h.not_isUnit)
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : NeZero (p : K) := ⟨fun h0 ↦ h.ne_zero <| Subtype.ext <| (algebraMap F K).injective <| by
    simpa using h0⟩
  rw [wInvariant_eq_mul_natCard_primary_ringChar, ringChar.eq 𝓀[F] p, hc hi fun _ ↦ inferInstance]

variable {K} in
/-- **The number `w_i(F)` when `p` is a uniformizer.** Let `p` be an odd prime that is a uniformizer
of `F`, that is, `F` is an unramified extension of `ℚ_p`, and let `q` be the cardinality of the
residue field. Then `w_i(F)` is `(q ^ |i| - 1) * p ^ (1 + v_p(i))` if `p - 1` divides `i`, and
`q ^ |i| - 1` otherwise. For `i = 0` both sides are `0`. -/
theorem wInvariant_of_irreducible_natCast [IsSepClosure F K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (h : Irreducible (p : 𝒪[F])) :
    wInvariant F K i = (Nat.card 𝓀[F] ^ i.natAbs - 1) *
      if ((p - 1 : ℕ) : ℤ) ∣ i then p ^ (1 + padicValInt p i) else 1 :=
  wInvariant_eq_mul_of_irreducible_natCast h fun hi _ ↦
    WInvariant.natCard_primary_of_irreducible_natCast hp2 h hi

variable {K} in
/-- **The number `w_i(F)` when `2` is a uniformizer.** Let `2` be a uniformizer of `F`, that is, `F`
is an unramified extension of `ℚ_2`, and let `q` be the cardinality of the residue field. Then
`w_i(F)` is `(q ^ |i| - 1) * 2` if `i` is odd, and `(q ^ |i| - 1) * 2 ^ (2 + v_2(i))` if `i` is
even. For `i = 0` both sides are `0`. -/
theorem wInvariant_of_irreducible_two [IsSepClosure F K] (h : Irreducible (2 : 𝒪[F])) :
    wInvariant F K i = (Nat.card 𝓀[F] ^ i.natAbs - 1) *
      if Odd i then 2 else 2 ^ (2 + padicValInt 2 i) :=
  wInvariant_eq_mul_of_irreducible_natCast (p := 2) (by exact_mod_cast h) fun hi _ ↦
    WInvariant.natCard_primary_two_of_irreducible_two h hi

/-- **The numbers `w_i(ℚ_p)`.** For an odd prime `p`, the number `w_i(ℚ_p)` is
`(p ^ |i| - 1) * p ^ (1 + v_p(i))` if `p - 1` divides `i`, and `p ^ |i| - 1` otherwise. For `i = 0`
both sides are `0`. -/
theorem wInvariant_ratPadic {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [IsSepClosure ℚ_[p] K] (hp : p ≠ 2) (i : ℤ) :
    wInvariant ℚ_[p] K i = (p ^ i.natAbs - 1) *
      if ((p - 1 : ℕ) : ℤ) ∣ i then p ^ (1 + padicValInt p i) else 1 := by
  rw [wInvariant_of_irreducible_natCast ℚ_[p] i hp (Padic.irreducible_natCast_self p),
    Padic.natCard_residueField]

/-- **The numbers `w_i(ℚ_2)`.** The number `w_i(ℚ_2)` is `(2 ^ |i| - 1) * 2` if `i` is odd, and
`(2 ^ |i| - 1) * 2 ^ (2 + v_2(i))` if `i` is even. For `i = 0` both sides are `0`. -/
theorem wInvariant_ratPadic_two (K : Type*) [Field K] [Algebra ℚ_[2] K] [IsSepClosure ℚ_[2] K]
    (i : ℤ) :
    wInvariant ℚ_[2] K i = (2 ^ i.natAbs - 1) *
      if Odd i then 2 else 2 ^ (2 + padicValInt 2 i) := by
  rw [wInvariant_of_irreducible_two ℚ_[2] i (by exact_mod_cast Padic.irreducible_natCast_self 2),
    Padic.natCard_residueField]

end TauCeti
