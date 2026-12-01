/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

/-!
# Odd unit classes of a CM number field

For a CM number field `K` and an odd integer `n`, complex conjugation acts on the group of
of `𝓞 K` modulo `n`-th powers (`(𝓞 K)ˣ ⧸ ((𝓞 K)ˣ)ⁿ`, or additively
`QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`) as an involution. Every unit whose class is
anti-invariant under complex conjugation — that is, `u * unitsComplexConj K u` is an `n`-th power
— is a root of unity times an `n`-th power
(`mem_torsion_sup_range_pow_iff_mul_unitsComplexConj_mem`).
The same conclusion holds when `u * complexConj K u` is an `n`-th power in `Kˣ`, since `𝓞 K` is
integrally closed in `K`.

When `n = p` is an odd prime, this identifies the `-1`-eigenspace of complex conjugation on
`k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` (for any `ZMod p`-algebra `k`) with the
image of the roots of unity of `K`. That image is trivial when `K` has no primitive `p`-th root
of unity; when `K` has a primitive `p`-th root of unity, it is one-dimensional over a field `k` of
characteristic `p`, and every ring automorphism `f` of `K` acts on it by the modulo-`p` cyclotomic
character `modularCyclotomicCharacter`. Consequently every odd unit class outside the cyclotomic
character vanishes. This supplies the unit-term vanishing and rank bound needed for Kummer
reflection on CM and cyclotomic fields.

## Main results

* `NumberField.IsCMField.mem_torsion_sup_range_pow_iff_mul_unitsComplexConj_mem`: for odd `n`, a
  unit `u` of `𝓞 K` satisfies `u * unitsComplexConj K u ∈ (powMonoidHom n).range` iff
  `u ∈ Units.torsion K ⊔ (powMonoidHom n).range`.
* `TauCeti.NumberField.Units.torsion_le_range_pow_iff`: for a prime `p`, the roots of unity of a
  number field `K` are `p`-th powers in `(𝓞 K)ˣ` iff `K` contains no primitive `p`-th root of
  unity.
* `TauCeti.NumberField.Units.mapRingEquiv_torsion_mul_inv_pow_mem_range_pow`: when `K` contains
  the `n`-th roots of unity, any ring automorphism acts on `Units.torsion K` modulo `n`-th powers
  through `modularCyclotomicCharacter`.
* `NumberField.IsCMField.mem_range_pow_of_mul_unitsComplexConj_mem_of_ne_modularCyclotomicCharacter`
  (anti-invariant unit classes outside `modularCyclotomicCharacter` are `p`-th powers).
* `NumberField.IsCMField.unitPowClassAction`: the Galois action on
  `R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`.
* `NumberField.IsCMField.finrank_ker_id_add_unitPowClassAction_complexConj_of_isPrimitiveRoot`: over
  a field `k` of odd prime characteristic `p`, the `-1`-eigenspace of complex conjugation has
  dimension `1` when `K` contains a primitive `p`-th root of unity (and is `⊥` otherwise).
* `NumberField.IsCMField.eq_zero_of_mem_ker_id_add_of_unitPowClassAction_eq_smul`: every
  eigenvector in that `-1`-eigenspace with eigenvalue different from `modularCyclotomicCharacter`
  is zero.

## Provenance

Generalised from the quadratic-cyclotomic case in `five-five-r/GenFermat/FiveFiveKnownD6.lean`
of `https://github.com/wilg/math` (Apache-2.0) to arbitrary CM number fields and odd primes.

## References

* R. Sharifi, *Iwasawa theory*, lecture notes, §4.4, Theorem 4.4.2, Lemma 4.4.3 and
  Corollaries 4.4.4–4.4.5, pp. 111–113.
-/

public section

open NumberField TensorProduct

section GroupHelper

/-- An element of a group whose square and odd `n`-th power both lie in a subgroup `H` already
lies in `H`. -/
private theorem mem_of_sq_mem_of_pow_mem_of_odd {G : Type*} [Group G] {H : Subgroup G}
    {n : ℕ} (hn : Odd n) {x : G} (hx2 : x ^ 2 ∈ H) (hxn : x ^ n ∈ H) : x ∈ H := by
  obtain ⟨k, rfl⟩ := hn
  have hk : x ^ (2 * (k + 1)) ∈ H := by
    rw [pow_mul]
    exact H.pow_mem hx2 (k + 1)
  have hx : x = (x ^ (2 * k + 1))⁻¹ * x ^ (2 * (k + 1)) := by
    have h2 : x ^ (2 * (k + 1)) = x ^ (2 * k + 1) * x := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    rw [h2, inv_mul_cancel_left]
  exact hx ▸ H.mul_mem (H.inv_mem hxn) hk

/-- If an element `ζ` of a commutative group `G` has `ζ ^ (a - c) ∈ (powMonoidHom p).range` with
`a ≠ c` in `ZMod p` (`p` prime), then `ζ ∈ (powMonoidHom p).range`. -/
private theorem mem_range_pow_of_zpow_sub_mem {G : Type*} [CommGroup G] {p : ℕ} [Fact p.Prime]
    {ζ : G} {a c : ZMod p} (hne : a ≠ c)
    (hz : ζ ^ ((a.val : ℤ) - c.val) ∈ (powMonoidHom p : G →* G).range) :
    ζ ∈ (powMonoidHom p : G →* G).range := by
  let R := (powMonoidHom p : G →* G).range
  have hdiff : ((a - c)⁻¹ * (a - c) : ZMod p) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 hne)
  let d : ℕ := ((a - c)⁻¹).val
  have hmod : (d : ℤ) * ((a.val : ℤ) - c.val) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [d]
    simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg (sub_eq_zero.2 hdiff)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
  have hk' : (d : ℤ) * ((a.val : ℤ) - c.val) = 1 - (p : ℤ) * k := by
    rw [← hk]
    ring
  have h1 : ζ ^ ((d : ℤ) * ((a.val : ℤ) - c.val)) ∈ R := by
    simpa only [← zpow_mul, mul_comm] using Subgroup.zpow_mem R hz d
  have h1' : ζ ^ (1 - (p : ℤ) * k) ∈ R := hk' ▸ h1
  have hpk : ζ ^ ((p : ℤ) * k) ∈ R := by
    rw [mul_comm (p : ℤ) k, zpow_mul, zpow_natCast]
    exact ⟨ζ ^ k, rfl⟩
  have hzeta : ζ = ζ ^ (1 - (p : ℤ) * k) * ζ ^ ((p : ℤ) * k) := by
    rw [← zpow_add, sub_add_cancel, zpow_one]
  exact hzeta ▸ R.mul_mem h1' hpk

end GroupHelper

namespace TauCeti.NumberField.Units

open _root_.NumberField.Units

variable {K : Type*} [Field K]

/-- If `K` contains `n` `n`-th roots of unity (`n ≠ 0`), then `n` divides `torsionOrder K`. -/
private theorem dvd_torsionOrder_of_card_rootsOfUnity {n : ℕ} [NeZero n]
    (hcard : Nat.card {x // x ∈ rootsOfUnity n K} = n) : n ∣ torsionOrder K := by
  have hcardO : Nat.card (rootsOfUnity n (𝓞 K)) = n :=
    (Nat.card_congr (TauCeti.rootsOfUnityMulEquiv (𝓞 K) K n).toEquiv).trans hcard
  let f : rootsOfUnity n (𝓞 K) →* torsion K :=
    { toFun := fun ξ ↦ ⟨(ξ : (𝓞 K)ˣ), (CommGroup.mem_torsion _).2
        (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, (mem_rootsOfUnity n _).1 ξ.property⟩)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (fun x : torsion K ↦ (x : (𝓞 K)ˣ)) h)
  exact hcardO ▸ Subgroup.card_dvd_of_injective f hfinj

variable [NumberField K]

/-- For a prime `p`, every torsion unit of `𝓞 K` is a `p`-th power in `(𝓞 K)ˣ` if and only if
`K` contains no primitive `p`-th root of unity. -/
theorem torsion_le_range_pow_iff {p : ℕ} (hp : p.Prime) :
    torsion K ≤ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔
      ¬ ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro h ⟨ζ, hζ⟩
    obtain ⟨μ, hμ⟩ := exists_zpow_surjective (torsion K)
    have hμord : orderOf μ = torsionOrder K :=
      orderOf_eq_card_of_zpowers_eq_top (eq_top_iff.2 fun x _ ↦ hμ x)
    have hdvd : p ∣ torsionOrder K := dvd_torsionOrder_of_card_rootsOfUnity hζ.card_rootsOfUnity
    obtain ⟨w, hw⟩ := h μ.property
    have hw' : w ^ p = (μ : (𝓞 K)ˣ) := hw
    have hwf : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.2 ⟨p * torsionOrder K,
      mul_pos hp.pos (torsionOrder_pos K), by
      rw [pow_mul, hw', pow_torsionOrder_eq_one K μ.property]⟩
    obtain ⟨k, hk⟩ := hμ ⟨w, (CommGroup.mem_torsion w).2 hwf⟩
    dsimp only at hk
    have hk' : (μ ^ k) ^ p = μ := Subtype.ext (by rw [hk]; exact hw')
    have hpow : μ ^ (k * p - 1) = 1 := by
      rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast, hk', mul_inv_cancel]
    have hdvdk : (torsionOrder K : ℤ) ∣ k * p - 1 := by
      rwa [← hμord, orderOf_dvd_iff_zpow_eq_one]
    have hp1 : (p : ℤ) ∣ 1 := by
      have hk1 : (p : ℤ) ∣ k * p - 1 := dvd_trans (Int.natCast_dvd_natCast.2 hdvd) hdvdk
      simpa using dvd_sub (dvd_mul_left (p : ℤ) k) hk1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 hp1)
  · intro hno ζ hζ
    have hndvd : ¬ p ∣ torsionOrder K := fun hdvd ↦ by
      obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
      exact hno ⟨_, hμ.pow (torsionOrder_pos K) (Nat.div_mul_cancel hdvd).symm⟩
    have hcop : Nat.Coprime (torsionOrder K) p := (hp.coprime_iff_not_dvd.2 hndvd).symm
    let b : ℕ := ((torsionOrder K : ZMod p)⁻¹).val
    have hmod : (torsionOrder K * b) % p = 1 := by
      have h1 : (((torsionOrder K * b : ℕ)) : ZMod p) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hcop]
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_one] at h2
    obtain ⟨t, ht⟩ : ∃ t, torsionOrder K * b = p * t + 1 :=
      ⟨(torsionOrder K * b) / p, by rw [← hmod, Nat.div_add_mod]⟩
    have hpow : ζ ^ (p * t) * ζ = 1 := by
      rw [← pow_succ, ← ht, pow_mul, pow_torsionOrder_eq_one K hζ, one_pow]
    refine ⟨(ζ ^ t)⁻¹, ?_⟩
    rw [powMonoidHom_apply, inv_pow, ← pow_mul, mul_comm t p]
    exact inv_eq_of_mul_eq_one_right hpow

/-- When `K` contains `n` `n`-th roots of unity, any ring automorphism `f : K ≃+* K` acts on
every torsion unit `η` of `𝓞 K` modulo `n`-th powers by raising `η` to the modulo-`n`
cyclotomic character `modularCyclotomicCharacter K hcard f`. -/
theorem mapRingEquiv_torsion_mul_inv_pow_mem_range_pow {n : ℕ} [NeZero n]
    (hcard : Nat.card {x // x ∈ rootsOfUnity n K} = n) (f : K ≃+* K) {η : (𝓞 K)ˣ}
    (hη : η ∈ torsion K) :
    Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom η *
        (η ^ ((modularCyclotomicCharacter K hcard f : (ZMod n)ˣ) : ZMod n).val)⁻¹ ∈
      (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  have hdvd : n ∣ torsionOrder K := dvd_torsionOrder_of_card_rootsOfUnity hcard
  obtain ⟨μ, hμ⟩ := exists_zpow_surjective (torsion K)
  have hμord : orderOf μ = torsionOrder K :=
    orderOf_eq_card_of_zpowers_eq_top (eq_top_iff.2 fun x _ ↦ hμ x)
  let uf : (𝓞 K)ˣ ≃* (𝓞 K)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv f).toMulEquiv
  have hufμ : uf (μ : (𝓞 K)ˣ) ∈ torsion K :=
    (CommGroup.mem_torsion _).2
      (uf.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 μ.property))
  obtain ⟨a, ha⟩ := hμ ⟨uf (μ : (𝓞 K)ˣ), hufμ⟩
  have hufμ_eq : uf (μ : (𝓞 K)ˣ) = (μ : (𝓞 K)ˣ) ^ a := by
    simpa [← SubgroupClass.coe_zpow] using (congrArg (fun x : torsion K ↦ (x : (𝓞 K)ˣ)) ha).symm
  let ζ₀ : torsion K := μ ^ (torsionOrder K / n)
  have hζ₀ord : orderOf ζ₀ = n := by
    rw [orderOf_pow_of_dvd (Nat.div_ne_zero_iff_of_dvd hdvd |>.2
        ⟨(torsionOrder_pos K).ne', NeZero.ne n⟩)
      ((Nat.div_dvd_of_dvd hdvd).trans hμord.symm.dvd), hμord,
      Nat.div_div_self hdvd (torsionOrder_pos K).ne']
  have hζ₀pow : (ζ₀ : (𝓞 K)ˣ) ^ n = 1 := by
    rw [← SubgroupClass.coe_pow, ← hζ₀ord, pow_orderOf_eq_one, OneMemClass.coe_one]
  have hζ₀K : Units.map (algebraMap (𝓞 K) K).toMonoidHom (ζ₀ : (𝓞 K)ˣ) ∈ rootsOfUnity n K :=
    (mem_rootsOfUnity n _).2 (by rw [← map_pow, hζ₀pow, map_one])
  set c : ℕ := ((modularCyclotomicCharacter K hcard f : (ZMod n)ˣ) : ZMod n).val
  have hfζ₀_pow : uf (ζ₀ : (𝓞 K)ˣ) = (ζ₀ : (𝓞 K)ˣ) ^ c := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    simpa [uf, RingOfIntegers.mapRingEquiv_apply, RingOfIntegers.coe_eq_algebraMap] using
      modularCyclotomicCharacter.spec K hcard f hζ₀K
  have hζ₀a : uf (ζ₀ : (𝓞 K)ˣ) = (ζ₀ : (𝓞 K)ˣ) ^ a := by
    change uf ((μ : (𝓞 K)ˣ) ^ (torsionOrder K / n)) = ((μ : (𝓞 K)ˣ) ^ (torsionOrder K / n)) ^ a
    rw [map_pow, hufμ_eq, ← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast]
  have hdiv : (n : ℤ) ∣ a - c := by
    rw [← hζ₀ord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_natCast, mul_inv_eq_one]
    exact Subtype.ext (by
      rw [SubgroupClass.coe_zpow, SubgroupClass.coe_pow]
      exact hζ₀a.symm.trans hfζ₀_pow)
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨j, hj⟩ := hμ ⟨η, hη⟩
  have hηeq : η = (μ : (𝓞 K)ˣ) ^ j := by
    simpa [← SubgroupClass.coe_zpow] using (congrArg (fun x : torsion K ↦ (x : (𝓞 K)ˣ)) hj).symm
  refine ⟨((μ ^ (t * j) : torsion K) : (𝓞 K)ˣ), ?_⟩
  rw [powMonoidHom_apply, hηeq]
  change ((μ : (𝓞 K)ˣ) ^ (t * j)) ^ n = uf ((μ : (𝓞 K)ˣ) ^ j) * (((μ : (𝓞 K)ˣ) ^ j) ^ c)⁻¹
  rw [map_zpow, hufμ_eq, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, mul_comm j (c : ℤ), ← sub_mul, ht]
  congr 1
  ring

end TauCeti.NumberField.Units

namespace NumberField.IsCMField

open NumberField.Units TauCeti.NumberField.Units

section Units

variable {K : Type*} [Field K]

/-- Every unit in `Units.torsion K ⊔ (powMonoidHom n).range` has `u * unitsComplexConj K u` in
`(powMonoidHom n).range`, for every `n : ℕ`. -/
theorem mul_unitsComplexConj_mem_range_pow_of_mem_torsion_sup [CharZero K] [IsCMField K]
    [Algebra.IsIntegral ℚ K] {n : ℕ} {u : (𝓞 K)ˣ}
    (hu : u ∈ torsion K ⊔ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) :
    u * unitsComplexConj K u ∈ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  rw [Subgroup.mem_sup] at hu
  obtain ⟨ζ, hζ, -, ⟨w, rfl⟩, rfl⟩ := hu
  obtain ⟨m, hm, hζm⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion ζ).1 hζ)
  have hζconj : unitsComplexConj K ζ = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have h := mul_ringOfIntegersComplexConj_eq_one_of_pow_eq_one (K := K) hm.ne'
      (show (ζ : 𝓞 K) ^ m = 1 by rw [← Units.val_pow_eq_pow_val, hζm, Units.val_one])
    exact Units.ext (RingOfIntegers.ext (by
      simpa [Units.coe_mapEquiv, RingOfIntegers.mapRingEquiv_apply, ← coe_ringOfIntegersComplexConj]
        using congrArg ((↑) : 𝓞 K → K) h))
  refine ⟨w * unitsComplexConj K w, ?_⟩
  rw [powMonoidHom_apply, map_mul, powMonoidHom_apply, map_pow, hζconj, mul_pow,
    mul_mul_mul_comm, mul_inv_cancel, one_mul]

variable [NumberField K] [IsCMField K]

/-- **Anti-invariant unit classes in a CM field (odd powers).** If `n` is odd and a unit `u` of
`𝓞 K` satisfies `u * unitsComplexConj K u ∈ (powMonoidHom n).range`, then `u` is a root of unity
times an `n`-th power in `(𝓞 K)ˣ`. -/
theorem mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem {n : ℕ} (hn : Odd n)
    {u : (𝓞 K)ˣ}
    (hu : u * unitsComplexConj K u ∈ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) :
    u ∈ torsion K ⊔ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  let H := torsion K ⊔ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  have hsq : u ^ 2 = (unitsMulComplexConjInv K u : (𝓞 K)ˣ) * (u * unitsComplexConj K u) := by
    rw [unitsMulComplexConjInv_apply, mul_mul_mul_comm, inv_mul_cancel, mul_one, sq]
  have hx2 : u ^ 2 ∈ H :=
    hsq ▸ H.mul_mem (Subgroup.mem_sup_left (unitsMulComplexConjInv K u).property)
      (Subgroup.mem_sup_right hu)
  exact mem_of_sq_mem_of_pow_mem_of_odd hn hx2 (Subgroup.mem_sup_right ⟨u, rfl⟩)

/-- For odd `n`, a unit `u` of `𝓞 K` is a root of unity times an `n`-th power if and only if
`u * unitsComplexConj K u` is an `n`-th power. -/
theorem mem_torsion_sup_range_pow_iff_mul_unitsComplexConj_mem {n : ℕ} (hn : Odd n)
    (u : (𝓞 K)ˣ) :
    u ∈ torsion K ⊔ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔
      u * unitsComplexConj K u ∈ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range :=
  ⟨mul_unitsComplexConj_mem_range_pow_of_mem_torsion_sup,
    mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem hn⟩

/-- **Field-level anti-invariance for integral units.** If `n` is odd and an integral unit `u` of
`𝓞 K` has `u * complexConj K u` equal to an `n`-th power in `Kˣ`, then `u` is already a root of
unity times an `n`-th power in `(𝓞 K)ˣ`, because `𝓞 K` is integrally closed in `K`. -/
theorem mem_torsion_sup_range_pow_of_algebraMap_mul_complexConj_mem {n : ℕ} (hn : Odd n)
    {u : (𝓞 K)ˣ}
    (hu : Units.map (algebraMap (𝓞 K) K).toMonoidHom (u * unitsComplexConj K u) ∈
      (powMonoidHom n : Kˣ →* Kˣ).range) :
    u ∈ torsion K ⊔ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  obtain ⟨b, hb⟩ := hu
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hpow : (b : K) ^ n = algebraMap (𝓞 K) K ((u * unitsComplexConj K u : (𝓞 K)ˣ) : 𝓞 K) := by
    simpa [← Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap] using congrArg Units.val hb
  obtain ⟨v, hv⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_eq_algebraMap hn0 hpow
  refine mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem hn ⟨v, Units.ext ?_⟩
  apply RingOfIntegers.coe_injective
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow, hv, hpow]

/-- `-1` is a primitive `2`-nd root of unity in any field of characteristic zero. -/
private theorem neg_one_isPrimitiveRoot_two {K : Type*} [Field K] [CharZero K] :
    IsPrimitiveRoot (-1 : K) 2 :=
  (IsPrimitiveRoot.iff_def (-1 : K) 2).2 ⟨by norm_num, fun _ hl ↦
    even_iff_two_dvd.1 ((neg_one_pow_eq_one_iff_even (by norm_num)).1 hl)⟩

/-- In a CM number field containing no primitive `p`-th root of unity (`p` prime), every
anti-invariant unit modulo `p`-th powers is a `p`-th power. -/
theorem mem_range_pow_of_mul_unitsComplexConj_mem_of_not_isPrimitiveRoot {p : ℕ} (hp : p.Prime)
    (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) {u : (𝓞 K)ˣ}
    (hu : u * unitsComplexConj K u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) :
    u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  have hp2 : p ≠ 2 := fun h ↦ hno ⟨-1, h ▸ neg_one_isPrimitiveRoot_two⟩
  have hu' := mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem (hp.odd_of_ne_two hp2) hu
  have hle : torsion K ≤ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range :=
    (torsion_le_range_pow_iff hp).2 hno
  exact (sup_eq_right.2 hle) ▸ hu'

/-- **Odd unit classes outside the cyclotomic character vanish.** Let `K` be a CM number field
containing `p` `p`-th roots of unity (`p` prime). If `u : (𝓞 K)ˣ` has `u * unitsComplexConj K u` a
`p`-th power and some ring automorphism `f : K ≃+* K` acts on `u` modulo `p`-th powers by an
exponent `a : ZMod p` different from `modularCyclotomicCharacter K hcard f`, then `u` is a `p`-th
power in `(𝓞 K)ˣ`. -/
theorem mem_range_pow_of_mul_unitsComplexConj_mem_of_ne_modularCyclotomicCharacter
    {p : ℕ} [Fact p.Prime] (hcard : Nat.card {x // x ∈ rootsOfUnity p K} = p) {u : (𝓞 K)ˣ}
    (hu : u * unitsComplexConj K u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)
    {f : K ≃+* K} {a : ZMod p}
    (hact : Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u * (u ^ a.val)⁻¹ ∈
      (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)
    (hne : a ≠ (modularCyclotomicCharacter K hcard f : (ZMod p)ˣ)) :
    u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  let uf : (𝓞 K)ˣ ≃* (𝓞 K)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv f).toMulEquiv
  let R := (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h2 | hodd
  · have ha : a = 0 := by
      subst h2
      have h1 : (modularCyclotomicCharacter K hcard f : (ZMod 2)ˣ) = 1 := Subsingleton.elim _ _
      rw [h1, Units.val_one] at hne
      fin_cases a
      · rfl
      · exact absurd rfl hne
    rw [ha, ZMod.val_zero, pow_zero, inv_one, mul_one] at hact
    obtain ⟨w, hw⟩ := hact
    refine ⟨uf.symm w, ?_⟩
    rw [powMonoidHom_apply, ← map_pow, ← powMonoidHom_apply, hw]
    exact uf.symm_apply_apply u
  · obtain ⟨ζ, hζ, -, ⟨b, rfl⟩, hζb⟩ := Subgroup.mem_sup.1
      (mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem hodd hu)
    let c : ZMod p := (modularCyclotomicCharacter K hcard f : (ZMod p)ˣ)
    have h1 : ζ ^ a.val * (u ^ a.val)⁻¹ ∈ R := by
      refine ⟨(b ^ a.val)⁻¹, ?_⟩
      rw [powMonoidHom_apply, inv_pow]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_mul, mul_comm a.val p, pow_mul, mul_comm (ζ ^ a.val),
        mul_comm ((u ^ a.val)⁻¹), ← mul_assoc, ← mul_pow, mul_comm (b ^ p) ζ, ← hζb,
        powMonoidHom_apply, mul_inv_cancel]
    have h2 : uf u * (uf ζ)⁻¹ ∈ R := by
      refine ⟨uf b, ?_⟩
      rw [powMonoidHom_apply, ← map_pow, ← hζb, powMonoidHom_apply, map_mul,
        mul_comm (uf ζ), mul_inv_cancel_right]
    have h3 : uf ζ * (ζ ^ c.val)⁻¹ ∈ R := mapRingEquiv_torsion_mul_inv_pow_mem_range_pow hcard f hζ
    have hpow : ζ ^ ((a.val : ℤ) - c.val) ∈ R := by
      have hid : ζ ^ ((a.val : ℤ) - c.val) =
          (ζ ^ a.val * (u ^ a.val)⁻¹) * (uf u * (u ^ a.val)⁻¹)⁻¹ *
            (uf u * (uf ζ)⁻¹) * (uf ζ * (ζ ^ c.val)⁻¹) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_rev, inv_inv]
        group
      exact hid ▸ R.mul_mem (R.mul_mem (R.mul_mem h1 (R.inv_mem hact)) h2) h3
    exact hζb ▸ R.mul_mem (mem_range_pow_of_zpow_sub_mem hne hpow) ⟨b, rfl⟩

end Units

section LinearAction

/-- The Galois action of `K ≃+* K` on the scalar-extended unit power-class module
`R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`. -/
noncomputable def unitPowClassAction (R K : Type*) [CommRing R] [Field K] (n : ℕ) :
    (K ≃+* K) →* Module.End R (R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)) where
  toFun f := LinearMap.baseChange R
    (QuotSMulTop.map (n : ℤ)
      (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap)
  map_one' := by
    have hmap : (Units.map (RingOfIntegers.mapRingEquiv (1 : K ≃+* K)).toMonoidHom
        ).toAdditive.toIntLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro u
      apply Additive.toMul.injective
      apply Units.ext
      apply RingOfIntegers.ext
      rfl
    rw [hmap, QuotSMulTop.map_id, LinearMap.baseChange_id]
    rfl
  map_mul' f g := by
    have hcomp : (Units.map (RingOfIntegers.mapRingEquiv (f * g)).toMonoidHom
        ).toAdditive.toIntLinearMap =
        (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap ∘ₗ
          (Units.map (RingOfIntegers.mapRingEquiv g).toMonoidHom).toAdditive.toIntLinearMap := by
      apply LinearMap.ext
      intro u
      apply Additive.toMul.injective
      apply Units.ext
      apply RingOfIntegers.ext
      rfl
    rw [hcomp, QuotSMulTop.map_comp, LinearMap.baseChange_comp]
    rfl

/-- The Galois action `unitPowClassAction` acts on pure tensors by applying `f` to the unit. -/
@[simp]
theorem unitPowClassAction_tmul {R K : Type*} [CommRing R] [Field K]
    (n : ℕ) (f : K ≃+* K) (r : R) (u : (𝓞 K)ˣ) :
    unitPowClassAction R K n f (r ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul u)) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk
        (Additive.ofMul (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u)) := by
  rw [unitPowClassAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.baseChange_tmul,
    QuotSMulTop.map_apply_mk]
  rfl

/-- A unit class vanishes in `QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)` iff it is an `n`-th power. -/
private theorem quotSMulTop_mk_eq_zero_iff {K : Type*} [Field K] (n : ℕ) (u : (𝓞 K)ˣ) :
    (Submodule.Quotient.mk (Additive.ofMul u) : QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)) = 0 ↔
      u ∈ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  rw [Submodule.Quotient.mk_eq_zero, ← Submodule.mem_toAddSubgroup,
    TauCeti.zsmulTop_toAddSubgroup_eq_powerSubgroup, Additive.mem_toAddSubgroup,
    TauCeti.powerSubgroup_eq_range_powMonoidHom]
  rfl

end LinearAction

section ReflectionModules

open NumberField.Units TauCeti.NumberField.Units

variable {k K : Type*} [CommRing k] [Field K] [NumberField K] [IsCMField K]

/-- For an odd prime `p` and any `ZMod p`-algebra `k`, `1 - c` sends every element of
`k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` into the `k`-span of `Units.torsion K`. -/
private theorem sub_conj_mem_span_torsion {p : ℕ} [Algebra (ZMod p) k] (hp : p.Prime)
    (hodd : p ≠ 2) (y : k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) :
    y - unitPowClassAction k K p (complexConj K).toRingEquiv y ∈
      Submodule.span k (Set.range fun ζ : torsion K ↦
        (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) := by
  let T : Submodule k _ := Submodule.span k (Set.range fun ζ : torsion K ↦
    (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
      QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)))
  induction y using TensorProduct.inductionOn with
  | tmul r m =>
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      obtain ⟨u, rfl⟩ := Additive.ofMul.surjective m
      have hanti : (u * (unitsComplexConj K u)⁻¹) *
          unitsComplexConj K (u * (unitsComplexConj K u)⁻¹) ∈
          (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
        refine ⟨1, ?_⟩
        rw [powMonoidHom_apply, one_pow, map_mul, map_inv,
          show unitsComplexConj K (unitsComplexConj K u) = u from
            Units.ext (RingOfIntegers.ext (complexConj_apply_apply K u))]
        group
      obtain ⟨ζ, hζ, -, ⟨b, rfl⟩, hζb⟩ := Subgroup.mem_sup.1
        (mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem (hp.odd_of_ne_two hodd) hanti)
      have hb0 : (Submodule.Quotient.mk (Additive.ofMul (b ^ p)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = 0 :=
        (quotSMulTop_mk_eq_zero_iff p (b ^ p)).2 ⟨b, rfl⟩
      have hmk : (Submodule.Quotient.mk (Additive.ofMul (u * (unitsComplexConj K u)⁻¹)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) =
          Submodule.Quotient.mk (Additive.ofMul ζ) := by
        rw [← hζb, powMonoidHom_apply, ofMul_mul, Submodule.Quotient.mk_add, hb0, add_zero]
      have hmap :
          Units.map (RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv).toMonoidHom u =
            unitsComplexConj K u := Units.ext (RingOfIntegers.ext rfl)
      have hsub : r ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul u) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) -
          r ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (unitsComplexConj K u)) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) =
          r • ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul ζ)) := by
        rw [← TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hmk,
          ← Submodule.Quotient.mk_sub, sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      rw [unitPowClassAction_tmul, hmap]
      exact hsub ▸ T.smul_mem r (Submodule.subset_span ⟨⟨ζ, hζ⟩, rfl⟩)
  | add y₁ y₂ hy₁ hy₂ =>
    rw [map_add, add_sub_add_comm]
    exact T.add_mem hy₁ hy₂

/-- For an odd prime `p` and any `ZMod p`-algebra `k`, the `-1`-eigenspace of complex conjugation
on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` lies in the `k`-span of the images of
`Units.torsion K`. -/
private theorem mem_span_torsion_of_mem_ker_id_add {p : ℕ} [Algebra (ZMod p) k] (hp : p.Prime)
    (hodd : p ≠ 2) {x : k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)}
    (hx : x ∈ LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv)) :
    x ∈ Submodule.span k (Set.range fun ζ : torsion K ↦
      (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).2
    ((hp.coprime_iff_not_dvd.2 fun hdvd ↦ hodd ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left
      hp.ne_one)).symm)
  obtain ⟨u2, hu2⟩ := h2.map (algebraMap (ZMod p) k)
  have hu2' : (2 : k) = u2 := by simpa only [map_ofNat] using hu2.symm
  have hx' : unitPowClassAction k K p (complexConj K).toRingEquiv x = -x := by
    have h0 := LinearMap.mem_ker.1 hx
    rw [LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg'] at h0
    exact h0
  have hx2 : (2 : k) • x = x - unitPowClassAction k K p (complexConj K).toRingEquiv x := by
    rw [hx', sub_neg_eq_add, two_smul]
  have hx_eq : x = (u2⁻¹ : kˣ) • (x - unitPowClassAction k K p (complexConj K).toRingEquiv x) := by
    rw [← hx2, hu2', ← Units.smul_def, inv_smul_smul]
  exact hx_eq ▸ Submodule.smul_mem _ ((u2⁻¹ : kˣ) : k) (sub_conj_mem_span_torsion hp hodd x)

/-- **Vanishing of the `-1`-eigenspace without `p`-th roots of unity.** If `K` contains no
primitive `p`-th root of unity (`p` prime), then for any `ZMod p`-algebra `k`, the `-1`-eigenspace
of complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` is trivial. -/
theorem ker_id_add_unitPowClassAction_complexConj_eq_bot_of_not_isPrimitiveRoot {p : ℕ}
    [Algebra (ZMod p) k] (hp : p.Prime) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) :
    LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv) = ⊥ := by
  have hp2 : p ≠ 2 := fun h ↦ hno ⟨-1, h ▸ neg_one_isPrimitiveRoot_two⟩
  rw [eq_bot_iff]
  intro x hx
  have hxmem := mem_span_torsion_of_mem_ker_id_add hp hp2 hx
  have hle : torsion K ≤ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range :=
    (torsion_le_range_pow_iff hp).2 hno
  have hspan : Submodule.span k (Set.range fun ζ : torsion K ↦
      (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨ζ, rfl⟩
    have h0 : (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = 0 :=
      (quotSMulTop_mk_eq_zero_iff p (ζ : (𝓞 K)ˣ)).2 (hle ζ.property)
    dsimp only
    rw [h0, TensorProduct.tmul_zero]
  rwa [hspan] at hxmem

/-- **The `-1`-eigenspace transforms by `modularCyclotomicCharacter`.** For an odd prime `p`,
a `ZMod p`-algebra `k`, and a CM field `K` containing `p` `p`-th roots of unity, every `f : K ≃+* K`
acts on the `-1`-eigenspace of `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` as scalar
multiplication by `algebraMap (ZMod p) k (modularCyclotomicCharacter K hcard f)`. -/
theorem unitPowClassAction_apply_of_mem_ker_id_add {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (hodd : p ≠ 2) (hcard : Nat.card {x // x ∈ rootsOfUnity p K} = p) (f : K ≃+* K)
    {x : k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)}
    (hx : x ∈ LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv)) :
    unitPowClassAction k K p f x =
      algebraMap (ZMod p) k ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p) • x := by
  let c : ℕ := ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p).val
  have hgen : ∀ ζ : torsion K,
      unitPowClassAction k K p f
          ((1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) =
        algebraMap (ZMod p) k ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p) •
          ((1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) := by
    intro ζ
    have hdiff : (Submodule.Quotient.mk (Additive.ofMul
          (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom (ζ : (𝓞 K)ˣ) *
            ((ζ : (𝓞 K)ˣ) ^ c)⁻¹)) : QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = 0 :=
      (quotSMulTop_mk_eq_zero_iff p _).2
        (mapRingEquiv_torsion_mul_inv_pow_mem_range_pow hcard f ζ.property)
    have hq : (Submodule.Quotient.mk (Additive.ofMul
          (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom (ζ : (𝓞 K)ˣ))) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) =
        c • Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) := by
      rw [ofMul_mul, ofMul_inv, ofMul_pow, Submodule.Quotient.mk_add, Submodule.Quotient.mk_neg,
        Submodule.Quotient.mk_smul, add_neg_eq_zero] at hdiff
      exact hdiff
    rw [unitPowClassAction_tmul, hq, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul k,
      ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_zmod_val]
  have hxmem := mem_span_torsion_of_mem_ker_id_add (Fact.out : p.Prime) hodd hx
  refine Submodule.span_induction (p := fun y _ ↦
    unitPowClassAction k K p f y =
      algebraMap (ZMod p) k ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p) • y)
    (by rintro _ ⟨ζ, rfl⟩; exact hgen ζ) (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2, smul_add])
    (fun r _ _ h1 ↦ by simp [h1, smul_comm r]) hxmem

/-- **Vanishing of odd unit eigenvectors outside `modularCyclotomicCharacter`.** Over a field `k`
of odd prime characteristic `p`, any vector in the `-1`-eigenspace of complex conjugation on
`k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` on which some `f : K ≃+* K` acts by a
scalar `a ≠ algebraMap (ZMod p) k (modularCyclotomicCharacter K hcard f)` is zero. -/
theorem eq_zero_of_mem_ker_id_add_of_unitPowClassAction_eq_smul {k₀ K : Type*} [Field k₀]
    [Field K] [NumberField K] [IsCMField K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k₀]
    (hodd : p ≠ 2) (hcard : Nat.card {x // x ∈ rootsOfUnity p K} = p) {f : K ≃+* K} {a : k₀}
    {x : k₀ ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)}
    (hx : x ∈ LinearMap.ker (LinearMap.id + unitPowClassAction k₀ K p (complexConj K).toRingEquiv))
    (hact : unitPowClassAction k₀ K p f x = a • x)
    (hne : a ≠ algebraMap (ZMod p) k₀
      ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p)) :
    x = 0 := by
  have h1 : (a - algebraMap (ZMod p) k₀
      ((modularCyclotomicCharacter K hcard f : (ZMod p)ˣ) : ZMod p)) • x = 0 := by
    rw [sub_smul, ← hact, ← unitPowClassAction_apply_of_mem_ker_id_add hodd hcard f hx, sub_self]
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)

/-- A torsion generator of `𝓞 K` gives a nonzero pure tensor in
`k₀ ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` whenever `K` has a primitive `p`-th root of
unity and `k₀` is a field of characteristic `p`. -/
private theorem tmul_torsion_generator_ne_zero {k₀ K : Type*} [Field k₀] [Field K]
    [NumberField K] {p : ℕ} [Algebra (ZMod p) k₀] (hp : p.Prime)
    (hroot : ∃ ζ : K, IsPrimitiveRoot ζ p) {μ : torsion K}
    (hμ : Function.Surjective (fun j : ℤ ↦ μ ^ j)) :
    ((1 : k₀) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (μ : (𝓞 K)ˣ)) :
      QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hμnot : (μ : (𝓞 K)ˣ) ∉ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
    intro hmem
    refine (torsion_le_range_pow_iff hp).1 (fun ζ hζ ↦ ?_) hroot
    obtain ⟨j, hj⟩ := hμ ⟨ζ, hζ⟩
    have hj' : ζ = (μ : (𝓞 K)ˣ) ^ j := by
      simpa [← SubgroupClass.coe_zpow] using (congrArg (fun x : torsion K ↦ (x : (𝓞 K)ˣ)) hj).symm
    exact hj' ▸ Subgroup.zpow_mem _ hmem j
  have hm₀ : (Submodule.Quotient.mk (Additive.ofMul (μ : (𝓞 K)ˣ)) :
      QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) ≠ 0 := fun h0 ↦
    hμnot ((quotSMulTop_mk_eq_zero_iff p (μ : (𝓞 K)ˣ)).1 h0)
  let instMod : Module (ZMod p) (QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) :=
    AddCommGroup.zmodModule (G := QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) (n := p) fun m ↦ by
      rw [← natCast_zsmul]
      exact Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator (Additive (𝓞 K)ˣ) (p : ℤ)) m
  have hfree : Module.Free (ZMod p) (QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) :=
    @Module.Free.of_divisionRing (ZMod p) _ _ _ instMod
  let instProj : Module.Projective (ZMod p) (QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) :=
    @Module.Projective.of_free (ZMod p) _ _ _ instMod hfree
  obtain ⟨φ, hφ⟩ := @Module.Projective.exists_dual_eq_one _ _ (ZMod p) _ instMod instProj _ hm₀
  let ψ : QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ) →ₗ[ℤ] k₀ :=
    ((algebraMap (ZMod p) k₀).toAddMonoidHom.comp φ.toAddMonoidHom).toIntLinearMap
  let lift : k₀ ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ) →ₗ[k₀] k₀ := AlgebraTensorModule.lift
    { toFun := fun r ↦ r • ψ
      map_add' := fun r s ↦ by ext m; simp [add_smul]
      map_smul' := fun r s ↦ by ext m; simp [mul_smul] }
  intro h0
  have hev : lift ((1 : k₀) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (μ : (𝓞 K)ˣ)) :
      QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) = 0 := by rw [h0, map_zero]
  rw [AlgebraTensorModule.lift_tmul] at hev
  change ((1 : k₀) • ψ (Submodule.Quotient.mk (Additive.ofMul (μ : (𝓞 K)ˣ)))) = 0 at hev
  simp only [ψ, one_smul, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, hφ, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, map_one] at hev
  exact one_ne_zero hev

/-- **Dimension of the `-1`-eigenspace when `μ_p ⊆ K`.** Over a field `k` of odd prime
characteristic `p`, if `K` contains a primitive `p`-th root of unity, then the `-1`-eigenspace of
complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` has `k`-dimension `1`. -/
theorem finrank_ker_id_add_unitPowClassAction_complexConj_of_isPrimitiveRoot {k₀ K : Type*}
    [Field k₀] [Field K] [NumberField K] [IsCMField K] {p : ℕ} [Algebra (ZMod p) k₀]
    (hp : p.Prime) (hodd : p ≠ 2) (hroot : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank k₀
        (LinearMap.ker (LinearMap.id + unitPowClassAction k₀ K p (complexConj K).toRingEquiv)) =
      1 := by
  obtain ⟨μ, hμ⟩ := exists_zpow_surjective (torsion K)
  let v₀ : k₀ ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ) :=
    (1 : k₀) ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul (μ : (𝓞 K)ˣ))
  have hv₀ne : v₀ ≠ 0 := tmul_torsion_generator_ne_zero hp hroot hμ
  have hker_eq : LinearMap.ker
      (LinearMap.id + unitPowClassAction k₀ K p (complexConj K).toRingEquiv) =
      Submodule.span k₀ {v₀} := by
    apply le_antisymm
    · intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span k₀ {v₀})
        ?_ (zero_mem _) (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
        (fun r _ _ h1 ↦ Submodule.smul_mem _ r h1)
        (mem_span_torsion_of_mem_ker_id_add hp hodd hx)
      rintro _ ⟨ζ, rfl⟩
      obtain ⟨j, hj⟩ := hμ ζ
      have hj' : (ζ : (𝓞 K)ˣ) = (μ : (𝓞 K)ˣ) ^ j := by
        simpa [← SubgroupClass.coe_zpow] using
          (congrArg (fun x : torsion K ↦ (x : (𝓞 K)ˣ)) hj).symm
      have htmul : (1 : k₀) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = (j : k₀) • v₀ := by
        rw [hj', ofMul_zpow, Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
          ← Int.cast_smul_eq_zsmul k₀]
      dsimp only
      rw [htmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.add_apply,
        LinearMap.id_apply, unitPowClassAction_tmul]
      have hconj : Units.map (RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv).toMonoidHom
          (μ : (𝓞 K)ˣ) = (μ : (𝓞 K)ˣ)⁻¹ :=
        (Units.ext (RingOfIntegers.ext rfl)).trans (unitsComplexConj_torsion K μ)
      change v₀ + (1 : k₀) ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul
        (Units.map (RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv).toMonoidHom
          (μ : (𝓞 K)ˣ))) = 0
      rw [hconj, ofMul_inv, Submodule.Quotient.mk_neg, TensorProduct.tmul_neg, add_neg_cancel]
  rw [hker_eq, finrank_span_singleton hv₀ne]

/-- **Dimension of the `-1`-eigenspace when `μ_p ⊄ K`.** Over any nontrivial `ZMod p`-algebra
`k` (`p` prime), if `K` contains no primitive `p`-th root of unity, then the `-1`-eigenspace of
complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` has `k`-dimension `0`. -/
theorem finrank_ker_id_add_unitPowClassAction_complexConj_of_not_isPrimitiveRoot {p : ℕ}
    [Nontrivial k] [Algebra (ZMod p) k] (hp : p.Prime) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank k
        (LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv)) =
      0 := by
  rw [ker_id_add_unitPowClassAction_complexConj_eq_bot_of_not_isPrimitiveRoot hp hno, finrank_bot]

end ReflectionModules

end NumberField.IsCMField
