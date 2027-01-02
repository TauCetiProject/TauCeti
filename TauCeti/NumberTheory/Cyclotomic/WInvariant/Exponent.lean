/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# The exponent criterion for `W_i(F)`

Let `F` be a field, `K` a normal extension of `F` with enough `n`-th roots of unity, for instance a
separable closure when `n` is invertible in `F`, and `i` an integer. This file decides which roots
of unity lie in the group `W_i(F) = H⁰(F, ℚ/ℤ(i))`. The `n`-th roots of unity all lie in `W_i(F)`
exactly when the exponent of `Gal(F(μ_n) / F)` divides `i`. For a prime power `n = ℓ ^ ν` this says
that the `i`-th power of the cyclotomic character modulo `ℓ ^ ν` is trivial.

As every finite group of roots of unity is determined by its order, the criterion computes the
order `w_i(F)` when `W_i(F)` is finite: `n` divides `w_i(F)` exactly when the exponent of
`Gal(F(μ_n) / F)` divides `i`. For a prime `ℓ` and `n = ℓ ^ ν`, the same holds for the order of the
`ℓ`-primary part of `W_i(F)`, without a finiteness assumption.

For a prime `ℓ`, the group `Gal(F(μ_ℓ) / F)` is cyclic of order `[F(μ_ℓ) : F]`, so the `ℓ`-primary
part of `W_i(F)` is nontrivial exactly when this degree divides `i`.

The `n`-th roots of unity are written as the subgroup `Submodule.torsionBy ℤ _ n` of the group of
all roots of unity of `K`, and `F(μ_n)` is any `n`-th cyclotomic extension of `F`.

## Main results

* `TauCeti.WInvariant.torsionBy_le_iff_exponent_dvd`: the exponent criterion.
* `TauCeti.WInvariant.torsionBy_le_iff_forall_cyclotomicCharacterModPow`: its form for the
  cyclotomic character.
* `TauCeti.WInvariant.torsionBy_prime_pow_le_iff_of_isCyclic`: the criterion for `ℓ ^ ν`-th roots
  of unity in terms of `[F(μ_{ℓ ^ k}) : F]`, when `Gal(F(μ_{ℓ ^ ν}) / F)` is cyclic.
* `TauCeti.WInvariant.dvd_wInvariant_iff`, `TauCeti.WInvariant.pow_dvd_natCard_primary_iff`: the
  divisors of `w_i(F)`, and of the order of the `ℓ`-primary part.
* `TauCeti.WInvariant.finite_primary_iff`: the `ℓ`-primary part is finite exactly when `W_i(F)` does
  not contain all roots of unity of `ℓ`-power order.
* `TauCeti.WInvariant.natCard_primary_eq_pow`: the order of the `ℓ`-primary part is the largest
  power `ℓ ^ N` such that `W_i(F)` contains the `ℓ ^ N`-th roots of unity.
* `TauCeti.WInvariant.natCard_primary_eq_pow_add_padicValInt`: the order in terms of the valuation
  of `i`, when `W_i(F)` contains the `ℓ ^ (c + m)`-th roots of unity exactly for `ℓ ^ m ∣ i`.
* `TauCeti.WInvariant.primary_eq_bot_iff`: the `ℓ`-primary part is trivial exactly when
  `[F(μ_ℓ) : F]` does not divide `i`.
* `TauCeti.dvd_wInvariant_of_isPrimitiveRoot`, `TauCeti.two_dvd_wInvariant`: `n` divides `w_i(F)`
  for every `i` when `F` contains a primitive `n`-th root of unity; in particular `w_i(F)` is even
  outside characteristic two.
* `TauCeti.WInvariant.primary_ne_bot_of_isPrimitiveRoot`: the `ℓ`-primary part is nontrivial when
  `F` contains a primitive `ℓ`-th root of unity and `ℓ > 1`.
* `TauCeti.WInvariant.infinite_primary`: the `ℓ`-primary part is infinite when the degree of some
  extension of `F` containing all roots of unity of `ℓ`-power order divides `i`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.2 and its proof.
-/

public section

namespace TauCeti

namespace WInvariant

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {i : ℤ}

/-- The `n`-th roots of unity all lie in `W_i(F)` exactly when the `i`-th powers of the
automorphisms of `K / F` fix one primitive `n`-th root of unity `ζ`. -/
theorem torsionBy_le_iff_forall_zpow_apply_eq {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i ↔ ∀ σ : Gal(K/F), (σ ^ i) ζ = ζ := by
  obtain ⟨x, rfl, rfl⟩ := hζ.exists_addOrderOf_eq
  rw [torsionBy_addOrderOf_eq_span, Submodule.span_singleton_le_iff_mem, mem_iff]

/-- If the exponent of the Galois group of an `n`-th cyclotomic extension of `F` divides `i`, then
`W_i(F)` contains all `n`-th roots of unity of `K`, for every extension `K` of `F`. -/
theorem torsionBy_le_of_exponent_dvd {n : ℕ} [NeZero n] (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {n} F L] (h : (Monoid.exponent Gal(L/F) : ℤ) ∣ i) :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i := by
  intro x hx
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, nsmul_eq_zero_iff_toMul_mem_rootsOfUnity,
    mem_rootsOfUnity'] at hx
  exact mem_iff.2 fun σ ↦
    IsCyclotomicExtension.zpow_apply_eq_self_of_exponent_aut_dvd F L h σ hx

/-- **The exponent criterion.** Let `L` be an `n`-th cyclotomic extension of `F`. The `n`-th roots
of unity all lie in `W_i(F)` exactly when the exponent of `Gal(L / F)` divides `i`. For `i = 0` both
sides hold for every `n`. -/
theorem torsionBy_le_iff_exponent_dvd [Normal F K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i ↔ (Monoid.exponent Gal(L/F) : ℤ) ∣ i := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  rw [torsionBy_le_iff_forall_zpow_apply_eq hζ, IsCyclotomicExtension.exponent_aut_dvd_iff F hζ L]

/-- **The exponent criterion for the cyclotomic character.** Let `K` contain all roots of unity of
`ℓ`-power order. Those of order dividing `ℓ ^ ν` all lie in `W_i(F)` exactly when the `i`-th power
of the cyclotomic character of `Gal(K / F)` modulo `ℓ ^ ν` is trivial. -/
theorem torsionBy_le_iff_forall_cyclotomicCharacterModPow (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (ν : ℕ) :
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ∀ σ : Gal(K/F), cyclotomicCharacterModPow ℓ F K ν σ ^ i = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (ℓ ^ ν)
  rw [torsionBy_le_iff_forall_zpow_apply_eq hζ]
  refine forall_congr' fun σ ↦ ?_
  rw [← map_zpow, cyclotomicCharacterModPow_eq_one_iff]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ h ζ hζ.pow_eq_one⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  rw [map_pow, h]

/-- If an `n`-th cyclotomic extension of `F` has degree dividing `i`, then `W_i(F)` contains all
`n`-th roots of unity of `K`, for every extension `K` of `F`. -/
theorem torsionBy_le_of_finrank_dvd {n : ℕ} [NeZero n] (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {n} F L] (h : (Module.finrank F L : ℤ) ∣ i) :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {n} F L
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {n} F L
  rw [← IsGalois.card_aut_eq_finrank] at h
  exact torsionBy_le_of_exponent_dvd L
    ((Int.natCast_dvd_natCast.2 Group.exponent_dvd_nat_card).trans h)

/-- For a cyclic group `Gal(F(μ_n) / F)`, the group `W_i(F)` contains the `n`-th roots of unity
exactly when `[F(μ_n) : F]` divides `i`. -/
theorem torsionBy_le_iff_finrank_dvd [Normal F K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] [IsCyclic Gal(L/F)] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant F K i ↔ (Module.finrank F L : ℤ) ∣ i := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {n} F L
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {n} F L
  rw [torsionBy_le_iff_exponent_dvd L, IsCyclic.exponent_eq_card, IsGalois.card_aut_eq_finrank]

/-- **The criterion for prime-power roots of unity, for cyclic Galois groups.** Let `ℓ` be a prime,
`k ≥ 1`, and `k ≥ 2` if `ℓ = 2`, and let `E` be an `ℓ ^ k`-th cyclotomic extension of `F` with a
primitive `ℓ ^ a`-th but no primitive `ℓ ^ (a + 1)`-th root of unity. Let `ν ≥ k`, and let `L` be an
`ℓ ^ ν`-th cyclotomic extension of `F` whose Galois group is cyclic. Then the `ℓ ^ ν`-th roots of
unity all lie in `W_i(F)` exactly when `[E : F] * ℓ ^ (ν - a)` divides `i`, where `ν - a` is read as
`0` for `ν ≤ a`. -/
theorem torsionBy_prime_pow_le_iff_of_isCyclic [Normal F K] {ℓ k a ν : ℕ} (hℓ : ℓ.Prime)
    (hk : k ≠ 0) (hk2 : ℓ = 2 → k ≠ 1) (hkν : k ≤ ν) [HasEnoughRootsOfUnity K (ℓ ^ ν)]
    (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ ^ k} F E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (ℓ ^ (a + 1)))
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {ℓ ^ ν} F L] [IsCyclic Gal(L/F)] :
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ((Module.finrank F E * ℓ ^ (ν - a) : ℕ) : ℤ) ∣ i := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [torsionBy_le_iff_finrank_dvd L,
    IsCyclotomicExtension.finrank_prime_pow_eq_finrank_mul_pow_sub (ν := ν) hℓ hk hk2 hkν hζ hmax]

/-- **The divisors of `w_i(F)`.** Let `W_i(F)` be finite and let `L` be an `n`-th cyclotomic
extension of `F`. Then `n` divides `w_i(F)` exactly when the exponent of `Gal(L / F)` divides
`i`. -/
theorem dvd_wInvariant_iff [Normal F K] [Finite (WInvariant F K i)] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {n} F L] :
    n ∣ wInvariant F K i ↔ (Monoid.exponent Gal(L/F) : ℤ) ∣ i := by
  rw [wInvariant_def, ← torsionBy_le_iff_dvd_natCard, torsionBy_le_iff_exponent_dvd L]

/-- A primitive `n`-th root of unity of `F` gives an element of order `n` of `W_i(F)`, for
every `i`. -/
theorem exists_addOrderOf_eq_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) : ∃ x : WInvariant F K i, addOrderOf x = n := by
  obtain ⟨x, hx, hord⟩ := (hζ.map_of_injective (algebraMap F K).injective).exists_addOrderOf_eq
  refine ⟨⟨x, mem_iff.2 fun σ ↦ by rw [hx, AlgEquiv.commutes]⟩, ?_⟩
  rw [← addOrderOf_injective (WInvariant F K i).subtype.toAddMonoidHom
    (WInvariant F K i).subtype_injective, LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply,
    hord]

section Primary

variable {ℓ : ℕ}

/-- The `ℓ`-primary part of `W_i(F)`, as a group of roots of unity of `K`, contains the
`ℓ ^ ν`-th roots of unity exactly when `W_i(F)` does. -/
private theorem torsionBy_le_map_primary_iff (ν : ℕ) :
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤
      (primary F K i ℓ).map (WInvariant F K i).subtype ↔
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i := by
  refine ⟨fun h ↦ h.trans (Submodule.map_subtype_le _ _), fun h x hx ↦ ?_⟩
  refine ⟨⟨x, h hx⟩, mem_primary_iff.2 ⟨ν, Subtype.ext ?_⟩, rfl⟩
  rwa [Submodule.mem_torsionBy_iff, natCast_zsmul] at hx

variable (F K i ℓ) in
private theorem natCard_map_primary :
    Nat.card ((primary F K i ℓ).map (WInvariant F K i).subtype) = Nat.card (primary F K i ℓ) :=
  (Nat.card_congr (Submodule.equivMapOfInjective _
    (WInvariant F K i).subtype_injective _).toEquiv).symm

/-- If `W_i(F)` does not contain the `ℓ ^ (N + 1)`-th roots of unity, its `ℓ`-primary part is killed
by `ℓ ^ N`. -/
private theorem map_primary_le_torsionBy [Fact ℓ.Prime] {N : ℕ}
    (h : ¬ Submodule.torsionBy ℤ _ ((ℓ ^ (N + 1) : ℕ) : ℤ) ≤ WInvariant F K i) :
    (primary F K i ℓ).map (WInvariant F K i).subtype ≤
      Submodule.torsionBy ℤ _ ((ℓ ^ N : ℕ) : ℤ) := by
  rintro _ ⟨x, hx, rfl⟩
  -- The order `ℓ ^ m` of `x` satisfies `m ≤ N`, as `x` generates the `ℓ ^ m`-th roots of unity.
  obtain ⟨n, hn⟩ := mem_primary_iff.1 hx
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).1 <|
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa using congrArg Subtype.val hn)
  have hmN : m ≤ N := by
    by_contra! hlt
    refine h (le_trans ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 x.property))
    rw [← torsionBy_addOrderOf_eq_span, hm]
    exact Submodule.torsionBy_le_torsionBy_of_dvd _ _
      (Int.natCast_dvd_natCast.2 (pow_dvd_pow ℓ hlt))
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact (dvd_of_eq hm).trans (pow_dvd_pow ℓ hmN)

/-- For a prime `ℓ`, the power `ℓ ^ ν` divides the order of the `ℓ`-primary part of `W_i(F)` exactly
when `W_i(F)` contains the `ℓ ^ ν`-th roots of unity. If the `ℓ`-primary part is infinite, both
sides hold for every `ν`. -/
theorem pow_dvd_natCard_primary_iff_torsionBy_le [Fact ℓ.Prime] (ν : ℕ)
    [HasEnoughRootsOfUnity K (ℓ ^ ν)] :
    ℓ ^ ν ∣ Nat.card (primary F K i ℓ) ↔
      Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i := by
  rw [← natCard_map_primary, ← torsionBy_le_map_primary_iff]
  rcases finite_or_infinite ((primary F K i ℓ).map (WInvariant F K i).subtype) with hfin | hinf
  · rw [← torsionBy_le_iff_dvd_natCard]
  · rw [Nat.card_eq_zero_of_infinite]
    refine iff_of_true (dvd_zero _) ((torsionBy_le_map_primary_iff ν).2 ?_)
    obtain _ | N := ν
    · simp
    by_contra h
    have := HasEnoughRootsOfUnity.of_dvd K (pow_dvd_pow ℓ N.le_succ)
    have : Finite (Submodule.torsionBy ℤ (Additive (CommGroup.torsion Kˣ)) ((ℓ ^ N : ℕ) : ℤ)) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_torsionBy_torsion_units]
        exact NeZero.ne _)
    exact hinf.not_finite (Finite.Set.subset _ (map_primary_le_torsionBy h))

/-- **Finiteness of the `ℓ`-primary part.** Let `K` contain all roots of unity of `ℓ`-power order.
The `ℓ`-primary part of `W_i(F)` is finite exactly when `W_i(F)` does not contain all of them. -/
theorem finite_primary_iff [Fact ℓ.Prime] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] :
    Finite (primary F K i ℓ) ↔
      ∃ n, ¬ Submodule.torsionBy ℤ _ ((ℓ ^ n : ℕ) : ℤ) ≤ WInvariant F K i := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ Nat.finite_of_card_ne_zero fun h ↦
    hn ((pow_dvd_natCard_primary_iff_torsionBy_le n).1 (h ▸ dvd_zero _))⟩
  by_contra! hall
  exact Nat.card_pos.ne' (Nat.eq_zero_of_dvd_of_lt
    ((pow_dvd_natCard_primary_iff_torsionBy_le _).2 (hall (Nat.card (primary F K i ℓ))))
    (Nat.lt_pow_self (Fact.out : ℓ.Prime).one_lt))

/-- **The order of the `ℓ`-primary part.** For a prime `ℓ` and an `ℓ ^ ν`-th cyclotomic extension
`L` of `F`, the power `ℓ ^ ν` divides the order of the `ℓ`-primary part of `W_i(F)` exactly when the
exponent of `Gal(L / F)` divides `i`. -/
theorem pow_dvd_natCard_primary_iff [Normal F K] [Fact ℓ.Prime] (ν : ℕ)
    [HasEnoughRootsOfUnity K (ℓ ^ ν)] (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {ℓ ^ ν} F L] :
    ℓ ^ ν ∣ Nat.card (primary F K i ℓ) ↔ (Monoid.exponent Gal(L/F) : ℤ) ∣ i := by
  rw [pow_dvd_natCard_primary_iff_torsionBy_le, torsionBy_le_iff_exponent_dvd L]

/-- If `W_i(F)` contains the `ℓ ^ N`-th but not the `ℓ ^ (N + 1)`-th roots of unity, its
`ℓ`-primary part has order `ℓ ^ N`. -/
theorem natCard_primary_eq_pow [Fact ℓ.Prime] {N : ℕ}
    (h : Submodule.torsionBy ℤ _ ((ℓ ^ N : ℕ) : ℤ) ≤ WInvariant F K i)
    (h' : ¬ Submodule.torsionBy ℤ _ ((ℓ ^ (N + 1) : ℕ) : ℤ) ≤ WInvariant F K i) :
    Nat.card (primary F K i ℓ) = ℓ ^ N := by
  -- An `ℓ ^ (N + 1)`-th root of unity `y` outside `W_i(F)` is primitive.
  obtain ⟨y, hy, hyW⟩ := not_le_iff_exists_mem_notMem.1 h'
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at hy
  have hord : addOrderOf y = ℓ ^ (N + 1) := addOrderOf_eq_prime_pow
    (fun h0 ↦ hyW (h (by rwa [Submodule.mem_torsionBy_iff, natCast_zsmul]))) hy
  have hord' : addOrderOf (ℓ • y) = ℓ ^ N := by
    rw [addOrderOf_nsmul_of_dvd (NeZero.ne ℓ) (hord ▸ dvd_pow_self ℓ N.succ_ne_zero), hord,
      pow_succ, Nat.mul_div_cancel _ (NeZero.pos ℓ)]
  rw [← natCard_map_primary, le_antisymm (map_primary_le_torsionBy h')
    ((torsionBy_le_map_primary_iff N).2 h), ← hord', natCard_torsionBy_addOrderOf]

/-- Let `i ≠ 0` and let `ℓ ^ v` be the exact power of `ℓ` dividing `i`. If, for all `m ≥ v`, the
group `W_i(F)` contains the `ℓ ^ (c + m)`-th roots of unity exactly when `ℓ ^ m` divides `i`, then
its `ℓ`-primary part has order `ℓ ^ (c + v)`. -/
theorem natCard_primary_eq_pow_add_padicValInt [Fact ℓ.Prime] {c : ℕ} (hi : i ≠ 0)
    (h : ∀ m, padicValInt ℓ i ≤ m → (Submodule.torsionBy ℤ _ ((ℓ ^ (c + m) : ℕ) : ℤ) ≤
      WInvariant F K i ↔ ((ℓ ^ m : ℕ) : ℤ) ∣ i)) :
    Nat.card (primary F K i ℓ) = ℓ ^ (c + padicValInt ℓ i) := by
  have hval (m : ℕ) : ((ℓ ^ m : ℕ) : ℤ) ∣ i ↔ m ≤ padicValInt ℓ i := by
    rw [Nat.cast_pow]
    exact (padicValInt_dvd_iff m i).trans (or_iff_right hi)
  exact natCard_primary_eq_pow ((h _ le_rfl).2 ((hval _).2 le_rfl)) fun h' ↦
    Nat.not_succ_le_self _ ((hval _).1 ((h (_ + 1) (Nat.le_succ _)).1 h'))

/-- **When the `ℓ`-primary part vanishes.** Let `ℓ` be a prime and `E` an `ℓ`-th cyclotomic
extension of `F`. The `ℓ`-primary part of `W_i(F)` is trivial exactly when `[E : F]` does not divide
`i`. For `ℓ = 2` it is never trivial, as `E = F` and `-1` lies in `W_i(F)`. -/
theorem primary_eq_bot_iff [Normal F K] [Fact ℓ.Prime] [HasEnoughRootsOfUnity K ℓ]
    (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] :
    primary F K i ℓ = ⊥ ↔ ¬ (Module.finrank F E : ℤ) ∣ i := by
  have hcyc : IsCyclic (ZMod ℓ)ˣ := ZMod.isCyclic_units_prime Fact.out
  have := IsCyclotomicExtension.isCyclic_aut (n := ℓ) F E
  rw [← torsionBy_le_iff_finrank_dvd (K := K) (n := ℓ) E]
  refine ⟨fun h hle ↦ ?_, fun h ↦ ?_⟩
  · have : HasEnoughRootsOfUnity K (ℓ ^ 1) := by rwa [pow_one]
    have hdvd := (pow_dvd_natCard_primary_iff_torsionBy_le (F := F) (K := K) (ℓ := ℓ) 1).2
      (by rwa [pow_one])
    rw [h, Nat.card_unique, pow_one] at hdvd
    exact (Fact.out : ℓ.Prime).not_dvd_one hdvd
  · have hcard := natCard_primary_eq_pow (F := F) (K := K) (i := i) (ℓ := ℓ) (N := 0)
      (by simp) (by simpa using h)
    exact Submodule.subsingleton_iff_eq_bot.1
      (Nat.card_eq_one_iff_unique.1 (hcard.trans (pow_zero ℓ))).1

/-- If `F` contains a primitive `ℓ`-th root of unity, where `ℓ > 1`, then the `ℓ`-primary part of
`W_i(F)` is nontrivial for every `i`. -/
theorem primary_ne_bot_of_isPrimitiveRoot (hℓ : 1 < ℓ) {ζ : F} (hζ : IsPrimitiveRoot ζ ℓ) :
    primary F K i ℓ ≠ ⊥ := by
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨x, hx⟩ := exists_addOrderOf_eq_of_isPrimitiveRoot (K := K) (i := i) hζ
  have hxP : x ∈ primary F K i ℓ :=
    mem_primary_iff.2 ⟨1, by rw [pow_one, ← hx, addOrderOf_nsmul_eq_zero]⟩
  intro h
  rw [h, Submodule.mem_bot] at hxP
  exact hℓ.ne' (hx.symm.trans (by rw [hxP, addOrderOf_zero]))

/-- **Unbounded roots of unity.** Let `E` be an extension of `F` containing primitive `ℓ ^ a`-th
roots of unity for all `a`. If `[E : F]` divides `i`, the `ℓ`-primary part of `W_i(F)` is
infinite. -/
theorem infinite_primary [Fact ℓ.Prime] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (E : Type*) [Field E] [Algebra F E] (hE : ∀ a, ∃ ζ : E, IsPrimitiveRoot ζ (ℓ ^ a))
    (h : (Module.finrank F E : ℤ) ∣ i) : Infinite (primary F K i ℓ) := by
  refine not_finite_iff_infinite.1 fun hfin ↦ ?_
  obtain ⟨n, hn⟩ := finite_primary_iff.1 hfin
  obtain ⟨ζ, hζ⟩ := hE n
  let L := IntermediateField.adjoin F {ζ}
  have : IsCyclotomicExtension {ℓ ^ n} F L := hζ.intermediateField_adjoin_isCyclotomicExtension F
  have hL : Module.finrank F L ∣ Module.finrank F E := ⟨_, (Module.finrank_mul_finrank F L E).symm⟩
  exact hn (torsionBy_le_of_finrank_dvd L ((Int.natCast_dvd_natCast.2 hL).trans h))

end Primary

end WInvariant

variable (F K : Type*) [Field F] [Field K] [Algebra F K] (i : ℤ)

variable {F} in
/-- If `F` contains a primitive `n`-th root of unity, then `n` divides `w_i(F)` for every `i`. When
`W_i(F)` is infinite, `w_i(F) = 0`. -/
theorem dvd_wInvariant_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ wInvariant F K i := by
  obtain ⟨x, hx⟩ := WInvariant.exists_addOrderOf_eq_of_isPrimitiveRoot (K := K) (i := i) hζ
  rw [wInvariant_def, ← hx]
  exact addOrderOf_dvd_natCard x

/-- **`w_i(F)` is even** for every `i` when the characteristic of `F` is not two, as `-1` lies in
`W_i(F)`. -/
theorem two_dvd_wInvariant [NeZero (2 : F)] : 2 ∣ wInvariant F K i :=
  dvd_wInvariant_of_isPrimitiveRoot K i (IsPrimitiveRoot.neg_one_iff.2 two_ne_zero)

end TauCeti
