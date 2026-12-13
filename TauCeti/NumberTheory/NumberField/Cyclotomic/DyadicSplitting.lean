/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.Data.ZMod.OrderOf
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Ideal.IncreasingUnion
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.Ideal.CountingOver

/-!
# Prime counts in dyadic cyclotomic fields

For a prime `q ≡ 3 mod 4`, the number of primes above `q` in `ℚ(μ_(2^m))` stabilizes
at `2^(v₂(q + 1) - 1)` once `m ≥ v₂(q + 1) + 1`. The finite-level formula combines
`ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three` with the cyclotomic splitting law
(L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 2.13).
Contraction identifies the primes of the full tower with those at any stable layer.

Adjoining a number field `M` to the dyadic cyclotomic fields multiplies the number of primes
above `q ≡ 3 mod 4` by at most `[M : ℚ]`, both at each finite layer and in the full tower; no
disjointness between `M` and the tower is assumed. In the full tower the uniformly bounded layer
counts also show that the set of primes is finite.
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
  let F (n : ℕ) := IntermediateField.adjoin ℚ {x : L | x ^ 2 ^ n = 1}
  have hcard (n : ℕ) (hn : multiplicity 2 (q + 1) + 1 ≤ n) :
      (primesOver (span {(q : ℤ)}) (𝓞 (F n))).ncard = 2 ^ (multiplicity 2 (q + 1) - 1) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2 ^ n)
    have := hζ.isCyclotomicExtension_rat_adjoin_nth_roots
    rw [ncard_primesOver_two_pow_of_mod_four_eq_three (K := F n) (m := n) hq,
      min_eq_right (by omega)]
  rw [cyclotomicTower_eq_iSup, IntermediateField.ncard_primesOver_iSup_eq_of_stable _ F
    (monotone_adjoin_pow_eq_one 2 ℚ L) _ fun n hn ↦ ⟨Set.finite_of_ncard_ne_zero
      (hcard n hn ▸ by positivity), (hcard n hn).trans (hcard _ le_rfl).symm⟩, hcard _ le_rfl]

end TauCeti.NumberField

namespace IntermediateField

open Module TauCeti

variable {L : Type*} [Field L] [CharZero L]

/-- If `F` is the `2^n`-th cyclotomic field and `q ≡ 3 mod 4`, the number of primes above `q`
in the compositum `F ⊔ M` is at most `2^(min (n-2) (v₂(q+1)-1)) * [M : ℚ]`, where the
subtractions are in `ℕ`. -/
theorem ncard_primesOver_sup_le_two_pow_mul_finrank (M F : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] {n q : ℕ} [IsCyclotomicExtension {2 ^ n} ℚ F] [Fact q.Prime]
    (hq : q % 4 = 3) :
    ((span {(q : ℤ)}).primesOver (𝓞 ↥(F ⊔ M))).ncard ≤
      2 ^ min (n - 2) (multiplicity 2 (q + 1) - 1) * finrank ℚ M := by
  have : NumberField F := IsCyclotomicExtension.numberField {2 ^ n} ℚ F
  have : NumberField (F ⊔ M : IntermediateField ℚ L) :=
    { to_finiteDimensional := finiteDimensional_sup F M }
  let : Algebra F (F ⊔ M : IntermediateField ℚ L) := (inclusion le_sup_left).toAlgebra
  let : IsScalarTower ℚ F (F ⊔ M : IntermediateField ℚ L) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let p : Ideal ℤ := span {(q : ℤ)}
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hrank : finrank F (F ⊔ M : IntermediateField ℚ L) ≤ finrank ℚ M := by
    have h := F.relfinrank_sup_le_finrank M
    rwa [relfinrank_eq_finrank_of_le le_sup_left] at h
  -- Each prime of `F` has at most `[F ⊔ M : F] ≤ [M : ℚ]` primes above it in `F ⊔ M`.
  have hcount := p.ncard_primesOver_le_mul_of_tower (S := 𝓞 F) (T := 𝓞 ↥(F ⊔ M))
    (IsDedekindDomain.primesOver_finite p (𝓞 F)) fun P _ ↦
      (RamificationInertia.ncard_primesOver_le_finrank (S := 𝓞 ↥(F ⊔ M)) P).trans
        ((IsFractionRing.finrank_eq (𝓞 F) F (𝓞 ↥(F ⊔ M)) ↥(F ⊔ M)).symm.trans_le hrank)
  have hF : (p.primesOver (𝓞 F)).ncard = 2 ^ min (n - 2) (multiplicity 2 (q + 1) - 1) :=
    TauCeti.NumberField.ncard_primesOver_two_pow_of_mod_four_eq_three (K := F) (m := n) hq
  exact hF ▸ hcount

/-- In the compositum of a number field `M` and the full dyadic cyclotomic tower, the primes
above `q ≡ 3 mod 4` form a finite set of size at most `2^(v₂(q+1)-1) * [M : ℚ]`. No
disjointness between the field and the tower is assumed. -/
theorem finite_ncard_primesOver_cyclotomicTower_two_sup_le
    [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3) :
    let P := (span {(q : ℤ)}).primesOver (𝓞 ↥(cyclotomicTower 2 ℚ L ⊔ M))
    P.Finite ∧ P.ncard ≤ 2 ^ (multiplicity 2 (q + 1) - 1) * finrank ℚ M := by
  let F (n : ℕ) := adjoin ℚ {x : L | x ^ 2 ^ n = 1}
  have hsup : cyclotomicTower 2 ℚ L ⊔ M = ⨆ n, (F n ⊔ M) := by
    simp only [cyclotomicTower_eq_iSup, iSup_sup, F]
  have : (span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  dsimp only
  rw [hsup]
  refine finite_ncard_primesOver_iSup_le _ (fun n ↦ F n ⊔ M)
    (fun _ _ hij ↦ sup_le_sup_right (monotone_adjoin_pow_eq_one 2 ℚ L hij) M) fun n ↦ ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2 ^ n)
  have := hζ.isCyclotomicExtension_rat_adjoin_nth_roots
  have : NumberField (F n) := IsCyclotomicExtension.numberField {2 ^ n} ℚ (F n)
  have : NumberField (F n ⊔ M : IntermediateField ℚ L) :=
    { to_finiteDimensional := finiteDimensional_sup (F n) M }
  exact ⟨IsDedekindDomain.primesOver_finite _ _,
    (M.ncard_primesOver_sup_le_two_pow_mul_finrank (F n) (n := n) hq).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right two_pos (min_le_right _ _)))⟩

end IntermediateField
