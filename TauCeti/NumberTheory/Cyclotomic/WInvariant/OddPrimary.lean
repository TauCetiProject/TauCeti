/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Exponent
public import TauCeti.RingTheory.RootsOfUnity.PPower
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic

/-!
# The odd primary parts of `w_i(F)`

Let `F` be a field, `ℓ` an odd prime and `i ≠ 0` an integer. Put `r = [F(μ_ℓ) : F]`, and let
`ℓ ^ a` be the largest order of a root of unity of `ℓ`-power order in `F(μ_ℓ)`, assuming there is
one. Then the `ℓ`-primary part of `W_i(F) = H⁰(F, ℚ/ℤ(i))` has order `ℓ ^ (a + v_ℓ(i))` if `r`
divides `i`, and is trivial otherwise.

The extension `F(μ_{ℓ^ν}) / F` is cyclic, as `ℓ` is odd, and has degree `r ℓ ^ (ν - a)` for
`ν ≥ a`. The formula follows from the exponent criterion
`TauCeti.WInvariant.torsionBy_le_iff_exponent_dvd`, as `r` divides `ℓ - 1`. For `ℓ = 2` the Galois
groups need not be cyclic, and the formula fails. If `F(μ_ℓ)` contains all roots of unity of
`ℓ`-power order, the `ℓ`-primary part is infinite or trivial, see
`TauCeti.WInvariant.infinite_primary` and `TauCeti.WInvariant.primary_eq_bot_iff`.

For a number field `F`, the exponent `a` is the exponent of `ℓ` in the number of roots of unity of
`F(μ_ℓ)`. If the cyclotomic polynomial `Φ_{ℓ ^ 2}` is irreducible over `F`, for instance if `F = ℚ`,
then `r = ℓ - 1` and `a = 1`.

## Main results

* `TauCeti.WInvariant.torsionBy_prime_pow_le_iff`: for `ν ≥ 1`, `W_i(F)` contains the `ℓ ^ ν`-th
  roots of unity exactly when `r ℓ ^ (ν - a)` divides `i`.
* `TauCeti.WInvariant.natCard_primary_of_odd`: the order of the `ℓ`-primary part of `W_i(F)`.
* `TauCeti.WInvariant.natCard_primary_of_finite_pPowerRootsOfUnity`: the same order, in terms of the
  number of roots of unity of `ℓ`-power order of `F(μ_ℓ)`.
* `TauCeti.WInvariant.natCard_primary_of_irreducible_cyclotomic`: the case where `Φ_{ℓ ^ 2}` is
  irreducible over `F`.
* `TauCeti.WInvariant.natCard_primary_of_numberField`, `TauCeti.WInvariant.natCard_primary_rat`: the
  cases of a number field and of `ℚ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.2 and
  Example 2.1.2.
-/

public section

open NumberField.Units Polynomial

namespace TauCeti.WInvariant

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Normal F K] {i : ℤ} {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- Let `ℓ` be an odd prime and `E` an `ℓ`-th cyclotomic extension of `F` with a primitive
`ℓ ^ a`-th but no primitive `ℓ ^ (a + 1)`-th root of unity. For `ν ≥ 1`, the `ℓ ^ ν`-th roots of
unity all lie in `W_i(F)` exactly when `[E : F] * ℓ ^ (ν - a)` divides `i`. -/
theorem torsionBy_prime_pow_le_iff (hℓ : ℓ ≠ 2) (E : Type*) [Field E] [Algebra F E]
    [IsCyclotomicExtension {ℓ} F E] {a : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (ℓ ^ a))
    (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (ℓ ^ (a + 1))) {ν : ℕ} (hν : ν ≠ 0)
    [HasEnoughRootsOfUnity K (ℓ ^ ν)] :
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ((Module.finrank F E * ℓ ^ (ν - a) : ℕ) : ℤ) ∣ i := by
  have hp : ℓ.Prime := Fact.out
  -- The field `L = E(μ_{ℓ^ν})` is the `ℓ ^ ν`-th cyclotomic extension of `F`.
  have : NeZero ((ℓ ^ ν : ℕ) : E) := by
    have := IsCyclotomicExtension.neZero ℓ F E
    rw [Nat.cast_pow]
    infer_instance
  let L := CyclotomicField (ℓ ^ ν) E
  have : IsCyclotomicExtension {ℓ ^ ν} E L := CyclotomicField.isCyclotomicExtension _ _
  have : IsCyclotomicExtension {ℓ ^ ν} F L := by
    have := IsCyclotomicExtension.trans {ℓ} {ℓ ^ ν} F E L (algebraMap E L).injective
    rwa [Set.union_comm, ← IsCyclotomicExtension.iff_union_of_dvd] at this
    exact ⟨_, rfl, NeZero.ne _, dvd_pow_self ℓ hν⟩
  have : IsCyclic (ZMod (ℓ ^ ν))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hp hℓ ν
  have := IsCyclotomicExtension.isCyclic_aut (n := ℓ ^ ν) F L
  rw [torsionBy_le_iff_finrank_dvd L, ← Module.finrank_mul_finrank F E L,
    IsCyclotomicExtension.finrank_prime_pow_eq_pow_sub (ν := ν) hp hζ
      (IsCyclotomicExtension.ne_zero_of_forall_not_isPrimitiveRoot F hmax) (absurd · hℓ) hmax L]

/-- **The odd primary parts of `W_i(F)`.** Let `ℓ` be an odd prime and `E` an `ℓ`-th cyclotomic
extension of `F` with a primitive `ℓ ^ a`-th but no primitive `ℓ ^ (a + 1)`-th root of unity. For
`i ≠ 0`, the `ℓ`-primary part of `W_i(F)` has order `ℓ ^ (a + v_ℓ(i))` if `[E : F]` divides `i`, and
is trivial otherwise. -/
theorem natCard_primary_of_odd [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (E : Type*)
    [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] {a : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (ℓ ^ (a + 1)))
    (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if (Module.finrank F E : ℤ) ∣ i then ℓ ^ (a + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  split_ifs with h
  · have key (m : ℕ) : Submodule.torsionBy ℤ _ ((ℓ ^ (a + m) : ℕ) : ℤ) ≤ WInvariant F K i ↔
        m ≤ padicValInt ℓ i := by
      -- The degree `[E : F]` divides `ℓ - 1`, so it is prime to `ℓ`.
      have hcop : (Module.finrank F E).Coprime ℓ := by
        have hdvd := IsCyclotomicExtension.finrank_dvd_totient (n := ℓ) F E
        rw [Nat.totient_prime hp] at hdvd
        exact ((Nat.coprime_self_sub_left hp.one_le).2 (Nat.coprime_one_left ℓ)).coprime_dvd_left
          hdvd
      have ha : a ≠ 0 := IsCyclotomicExtension.ne_zero_of_forall_not_isPrimitiveRoot F hmax
      have hval : ((ℓ ^ m : ℕ) : ℤ) ∣ i ↔ m ≤ padicValInt ℓ i := by
        rw [Nat.cast_pow]
        exact (padicValInt_dvd_iff m i).trans (or_iff_right hi)
      rw [torsionBy_prime_pow_le_iff hℓ E hζ hmax (by omega), Nat.add_sub_cancel_left,
        Nat.cast_mul, ← hval]
      exact ⟨(dvd_mul_left _ _).trans, (hcop.pow_right m).isCoprime.mul_dvd h⟩
    exact natCard_primary_eq_pow ((key _).2 le_rfl) fun h' ↦
      Nat.not_succ_le_self _ ((key (_ + 1)).1 h')
  · have : HasEnoughRootsOfUnity K ℓ := by simpa using ‹∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)› 1
    rw [(primary_eq_bot_iff E).2 h, Nat.card_unique]

/-- **The odd primary parts of `w_i(F)` when `F(μ_ℓ)` has finitely many roots of unity of `ℓ`-power
order.** Let `ℓ` be an odd prime, `E = F(μ_ℓ)` and `i ≠ 0`. The `ℓ`-primary part of `W_i(F)` has
order `#μ_{ℓ^∞}(E) * ℓ ^ v_ℓ(i)` if `[E : F]` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_of_finite_pPowerRootsOfUnity
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (E : Type*)
    [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] [hE : Finite (pPowerRootsOfUnity ℓ E)]
    (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) = if (Module.finrank F E : ℤ) ∣ i then
      Nat.card (pPowerRootsOfUnity ℓ E) * ℓ ^ padicValInt ℓ i else 1 := by
  obtain ⟨a, ha⟩ := localRootOfUnityOrder_isPow ℓ E hE
  have key (n : ℕ) : (∃ ζ : E, IsPrimitiveRoot ζ (ℓ ^ n)) ↔ n ≤ a := by
    rw [primitiveRoot_pow_iff_dvd_localRootOfUnityOrder_of_finite ℓ E hE, ha,
      Nat.pow_dvd_pow_iff_le_right (Fact.out : ℓ.Prime).one_lt]
  obtain ⟨ζ, hζ⟩ := (key a).2 le_rfl
  rw [localRootOfUnityOrder_def] at ha
  rw [natCard_primary_of_odd hℓ E hζ (fun ξ hξ ↦ Nat.not_succ_le_self a ((key _).1 ⟨ξ, hξ⟩)) hi,
    ha, pow_add]

/-- **The odd primary parts of `w_i(F)` when `Φ_{ℓ ^ 2}` is irreducible over `F`.** Let `ℓ` be an
odd prime such that the cyclotomic polynomial `Φ_{ℓ ^ 2}` is irreducible over `F`. For `i ≠ 0`, the
`ℓ`-primary part of `W_i(F)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial
otherwise. -/
theorem natCard_primary_of_irreducible_cyclotomic
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (h : Irreducible (cyclotomic (ℓ ^ 2) F))
    (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  have h1 : Irreducible (cyclotomic ℓ F) := by
    simpa using irreducible_cyclotomic_pow_mono ℓ (by norm_num : 1 ≤ 2) h
  have : NeZero (ℓ : F) := by
    have : HasEnoughRootsOfUnity K ℓ := by simpa using ‹∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)› 1
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K ℓ
    have := hζ.neZero'
    exact ⟨fun h0 ↦ NeZero.ne (ℓ : K) (by rw [← map_natCast (algebraMap F K), h0, map_zero])⟩
  let E := CyclotomicField ℓ F
  have : IsCyclotomicExtension {ℓ} F E := CyclotomicField.isCyclotomicExtension _ _
  have hE : Module.finrank F E = ℓ - 1 := by
    rw [IsCyclotomicExtension.finrank E h1, Nat.totient_prime hp]
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot F E (Set.mem_singleton ℓ) hp.ne_zero
  -- A primitive `ℓ ^ 2`-th root of unity has degree `ℓ (ℓ - 1) > [E : F]`, so `E` contains none.
  rw [natCard_primary_of_odd hℓ E (a := 1) (by simpa using hζ) (fun ξ hξ ↦ ?_) hi, hE]
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have hle := minpoly.natDegree_le (A := F) ξ
  rw [← minpoly.eq_of_irreducible_of_monic h ?_ (cyclotomic.monic _ F), natDegree_cyclotomic, hE,
    Nat.totient_prime_pow_succ hp, pow_one] at hle
  · exact hle.not_gt (lt_mul_left (Nat.sub_pos_of_lt hp.one_lt) hp.one_lt)
  · rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hξ.isRoot_cyclotomic (NeZero.pos _)

/-- **The odd primary parts of `w_i(F)` for a number field `F`.** Let `ℓ` be an odd prime,
`E = F(μ_ℓ)` and `i ≠ 0`. The `ℓ`-primary part of `W_i(F)` has order `ℓ ^ (a + v_ℓ(i))` if `[E : F]`
divides `i`, where `ℓ ^ a` is the exact power of `ℓ` dividing the number of roots of unity of `E`,
and is trivial otherwise. -/
theorem natCard_primary_of_numberField [NumberField F] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (hℓ : ℓ ≠ 2) (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) = if (Module.finrank F E : ℤ) ∣ i then
      ℓ ^ ((torsionOrder E).factorization ℓ + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  have : NumberField E := IsCyclotomicExtension.numberField {ℓ} F E
  obtain ⟨ζ, hζ⟩ := NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := E)
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd (torsionOrder E) ℓ
  refine natCard_primary_of_odd hℓ E (hζ.pow (torsionOrder_pos E) (hm.trans (mul_comm _ _)))
    (fun ξ hξ ↦ ?_) hi
  exact Nat.pow_succ_factorization_not_dvd (torsionOrder_ne_zero E) hp
    (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hξ)

/-- **The odd primary parts of `w_i(ℚ)`.** For an odd prime `ℓ` and `i ≠ 0`, the `ℓ`-primary part of
`W_i(ℚ)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_rat (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary ℚ K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 :=
  natCard_primary_of_irreducible_cyclotomic hℓ (cyclotomic.irreducible_rat (NeZero.pos _)) hi

end TauCeti.WInvariant
