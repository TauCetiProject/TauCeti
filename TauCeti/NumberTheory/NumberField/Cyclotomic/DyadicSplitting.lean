/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.RingTheory.Ideal.Contraction
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Prime counts in dyadic cyclotomic fields

For a prime `q ≡ 3 mod 4`, the number of primes above `q` in `ℚ(μ_(2^m))` stabilizes
at `2^(v₂(q + 1) - 1)` once `m ≥ v₂(q + 1) + 1`. The finite-level formula combines
`ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three` with the cyclotomic splitting law
(L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 2.13).
Contraction identifies the primes of the full tower with those at any stable layer.
-/

public section

open Ideal NumberField
open scoped NumberField

namespace TauCeti.NumberField

/-- At level `2^m`, the number of primes above `q ≡ 3 mod 4` is `2^(min (m-2) (v₂(q+1)-1))`,
where the subtractions are in `ℕ`. The count stabilizes when `m ≥ v₂(q+1) + 1`. -/
theorem ncard_primesOver_two_pow_of_mod_four_eq_three {K : Type*} [Field K] [CharZero K]
    {m q : ℕ} [IsCyclotomicExtension {2 ^ m} ℚ K] [Fact q.Prime] (hq : q % 4 = 3) :
    (primesOver (span {(q : ℤ)}) (𝓞 K)).ncard = 2 ^ min (m - 2) (multiplicity 2 (q + 1) - 1) := by
  have : NumberField K := IsCyclotomicExtension.numberField {2 ^ m} ℚ K
  have hp : q.Prime := Fact.out
  have hn : ¬q ∣ 2 ^ m := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    omega
  have hcount := ncard_primesOver_mul_orderOf_eq_totient (K := K) q hn
  rcases m with _ | _ | m
  · have hq' : (q : ZMod 1) = 1 := Subsingleton.elim _ _
    simpa [hq'] using hcount
  · have hq' : (q : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod]
      have : q % 2 = 1 := by omega
      simp [this]
    simpa [hq'] using hcount
  rw [ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three hq (by omega),
    Nat.totient_prime_pow_succ Nat.prime_two] at hcount
  simp only [Nat.reduceSub, mul_one] at hcount
  have hv : 1 ≤ multiplicity 2 (q + 1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero q)).mp
      (by norm_num; omega)
  have hexp : min m (multiplicity 2 (q + 1) - 1) +
      max 1 (m + 2 - multiplicity 2 (q + 1)) = m + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ max 1 (m + 2 - multiplicity 2 (q + 1)))
  have hsub : m + 1 + 1 - 2 = m := by omega
  rw [hsub, ← pow_add, hexp, hcount]

/-- The number of prime ideals above `q ≡ 3 mod 4` in the ring of integers of the full
cyclotomic extension `ℚ(μ_(2^∞))` is `2^(v₂(q+1)-1)`. -/
theorem ncard_primesOver_cyclotomicTower_two_of_mod_four_eq_three {L : Type*} [Field L]
    [Algebra ℚ L] [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] {q : ℕ} [Fact q.Prime]
    (hq : q % 4 = 3) :
    (primesOver (span {(q : ℤ)}) (𝓞 (cyclotomicTower 2 ℚ L))).ncard =
      2 ^ (multiplicity 2 (q + 1) - 1) := by
  let E := cyclotomicTower 2 ℚ L
  let F (n : ℕ) := IntermediateField.adjoin ℚ {x : L | x ^ 2 ^ n = 1}
  let _ (n : ℕ) : Algebra ℚ (F n) := (F n).algebra'
  let _ : Algebra ℚ E := E.algebra'
  let f (n : ℕ) : F n →+* E :=
    (IntermediateField.inclusion (K := ℚ) (L := L) (E := F n) (F := E)
      (adjoin_pow_eq_one_le_cyclotomicTower 2 ℚ L n)).toRingHom
  let g (n : ℕ) : 𝓞 (F n) →ₐ[ℤ] 𝓞 E := (RingOfIntegers.mapRingHom (f n)).toIntAlgHom
  -- Use the images of the rings of integers as actual subalgebras of the full tower's integers.
  let S (n : ℕ) := (g n).range
  have hg_coe (n : ℕ) (y : 𝓞 (F n)) : (((g n y : 𝓞 E) : E) : L) = ((y : F n) : L) := by
    simp [g, f, RingOfIntegers.mapRingHom_apply, IntermediateField.coe_inclusion]
  have hmem (n : ℕ) (x : 𝓞 E) : x ∈ S n ↔ ((x : E) : L) ∈ F n := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg_coe]
      exact (y : F n).property
    · intro hx
      let y : F n := ⟨((x : E) : L), hx⟩
      have hy : IsIntegral ℤ y :=
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (F n) L) Subtype.val_injective).mp
          (x.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ E L))
      exact ⟨⟨y, hy⟩, RingOfIntegers.ext (Subtype.ext (hg_coe n ⟨y, hy⟩))⟩
  have hmono : Monotone S := fun i j hij x hx ↦
    (hmem j x).2 (monotone_adjoin_pow_eq_one 2 ℚ L hij ((hmem i x).1 hx))
  have hcover (x : 𝓞 E) : ∃ n, x ∈ S n := by
    obtain ⟨n, hn⟩ := mem_cyclotomicTower_iff.mp (x : E).property
    exact ⟨n, (hmem n x).2 hn⟩
  let n₀ := multiplicity 2 (q + 1) + 1
  let p : Ideal ℤ := span {(q : ℤ)}
  have hcard (n : ℕ) (hn : n₀ ≤ n) : (p.primesOver (S n)).ncard =
      2 ^ (multiplicity 2 (q + 1) - 1) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2 ^ n)
    have hcyc : IsCyclotomicExtension {2 ^ n} ℚ (F n) :=
      hζ.isCyclotomicExtension_adjoin_nth_roots (K := ℚ)
    -- The finite-layer count is stated with the canonical rational algebra, not the inclusion.
    have hcyc' : @IsCyclotomicExtension {2 ^ n} ℚ (F n) _ _ DivisionRing.toRatAlgebra := by
      rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ (F n)) (F n).algebra']
      exact hcyc
    have hg : Function.Injective (g n) := fun x y h ↦ RingOfIntegers.ext <| Subtype.ext <| by
      rw [← hg_coe, ← hg_coe, h]
    rw [Ideal.ncard_primesOver_congr (AlgEquiv.ofInjective (g n) hg),
      @ncard_primesOver_two_pow_of_mod_four_eq_three (F n) _ _ n q hcyc' _ hq,
      min_eq_right (by omega)]
  refine (p.bijOn_under_primesOver_of_stable_ncard S hmono hcover n₀ ?_).ncard_eq.trans
    (hcard n₀ le_rfl)
  intro n hn
  exact ⟨Set.finite_of_ncard_ne_zero (hcard n hn ▸ by positivity),
    (hcard n hn).trans (hcard n₀ le_rfl).symm⟩

end TauCeti.NumberField
