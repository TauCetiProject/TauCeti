/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Module.ZMod.TensorProduct
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Odd unit classes of a CM number field

For a CM number field `K` and an odd integer `n`, complex conjugation acts on the group of units
of `𝓞 K` modulo `n`-th powers (`(𝓞 K)ˣ ⧸ ((𝓞 K)ˣ)ⁿ`, or additively
`QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`) as an involution. Every unit whose class is
anti-invariant under complex conjugation — that is, `u * unitsComplexConj K u` is an `n`-th power
— is a root of unity times an `n`-th power
(`mem_torsion_sup_range_pow_iff_mul_unitsComplexConj_mem`).
The same conclusion holds when `u * complexConj K u` is an `n`-th power in `Kˣ`, since `𝓞 K` is
integrally closed in `K`.

When `n = p` is an odd prime, this identifies the `-1`-eigenspace of complex conjugation on
`k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` (for any commutative ring `k`) with the
image of the roots of unity of `K`. That image is trivial when `K` has no primitive `p`-th root
of unity; when `K` has a primitive `p`-th root of unity, it is one-dimensional over a field `k` of
characteristic `p`, and every ring automorphism `f` of `K` acts on it by the modulo-`p` cyclotomic
character `modularCyclotomicCharacter`. Consequently every odd unit class outside the cyclotomic
character vanishes. This supplies the unit-term vanishing and rank bound needed for Kummer
reflection on CM and cyclotomic fields.

The torsion inputs, which hold in every number field, are
`TauCeti.NumberField.Units.torsion_le_range_pow_iff` and
`TauCeti.NumberField.Units.mapRingEquiv_torsion_mul_inv_pow_mem_range_pow`.

## Main definitions

* `TauCeti.NumberField.Units.unitPowClassAction`: the action of the ring automorphisms of a field
  `K` on `R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`.

## Main results

* `NumberField.IsCMField.mem_torsion_sup_range_pow_iff_mul_unitsComplexConj_mem`: for odd `n`, a
  unit `u` of `𝓞 K` satisfies `u * unitsComplexConj K u ∈ (powMonoidHom n).range` iff
  `u ∈ Units.torsion K ⊔ (powMonoidHom n).range`.
* `NumberField.IsCMField.mem_range_pow_of_mul_unitsComplexConj_mem_of_ne_modularCyclotomicCharacter`
  (anti-invariant unit classes outside `modularCyclotomicCharacter` are `p`-th powers).
* `NumberField.IsCMField.ker_id_add_unitPowClassAction_complexConj_eq_bot_of_not_isPrimitiveRoot`:
  when `K` contains no primitive `p`-th root of unity, the `-1`-eigenspace of complex conjugation
  is `⊥`.
* `NumberField.IsCMField.finrank_ker_id_add_unitPowClassAction_complexConj_of_isPrimitiveRoot`: over
  a field `k` of odd prime characteristic `p`, the `-1`-eigenspace of complex conjugation has
  dimension `1` when `K` contains a primitive `p`-th root of unity.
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

namespace TauCeti.NumberField.Units

/-- The Galois action of `K ≃+* K` on the scalar-extended unit power-class module
`R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`: an automorphism `f` acts on units through its
restriction `RingOfIntegers.mapRingEquiv f` to `𝓞 K`. -/
noncomputable def unitPowClassAction (R K : Type*) [CommRing R] [Field K] (n : ℕ) :
    (K ≃+* K) →* Module.End R (R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)) where
  toFun f := LinearMap.baseChange R
    (QuotSMulTop.map (n : ℤ)
      (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap)
  map_one' := by
    have hmap : (Units.map (RingOfIntegers.mapRingEquiv (1 : K ≃+* K)).toMonoidHom
        ).toAdditive.toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun u ↦ Additive.toMul.injective <| Units.ext <| RingOfIntegers.ext <| by simp
    rw [hmap, QuotSMulTop.map_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  map_mul' f g := by
    have hcomp : (Units.map (RingOfIntegers.mapRingEquiv (f * g)).toMonoidHom
        ).toAdditive.toIntLinearMap =
        (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap ∘ₗ
          (Units.map (RingOfIntegers.mapRingEquiv g).toMonoidHom).toAdditive.toIntLinearMap :=
      LinearMap.ext fun u ↦ Additive.toMul.injective <| Units.ext <| RingOfIntegers.ext <| by simp
    rw [hcomp, QuotSMulTop.map_comp, LinearMap.baseChange_comp, Module.End.mul_eq_comp]

/-- The Galois action `unitPowClassAction` acts on pure tensors by applying `f` to the unit. -/
@[simp]
theorem unitPowClassAction_tmul {R K : Type*} [CommRing R] [Field K]
    (n : ℕ) (f : K ≃+* K) (r : R) (u : (𝓞 K)ˣ) :
    unitPowClassAction R K n f (r ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul u)) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk
        (Additive.ofMul (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u)) := by
  rw [unitPowClassAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.baseChange_tmul,
    QuotSMulTop.map_apply_mk, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul]

end TauCeti.NumberField.Units

namespace NumberField.IsCMField

open NumberField.Units TauCeti.NumberField.Units

section Units

variable {K : Type*} [Field K]

/-- The unit map induced by complex conjugation is `unitsComplexConj K`. -/
theorem units_map_mapRingEquiv_complexConj [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K] :
    Units.map (RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv).toMonoidHom =
      (unitsComplexConj K).toMonoidHom :=
  -- Mathlib defines `unitsComplexConj K` as `Units.mapEquiv` of this ring isomorphism.
  rfl

/-- Complex conjugation on the units of `𝓞 K` is an involution. -/
@[simp]
theorem unitsComplexConj_unitsComplexConj [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
    (u : (𝓞 K)ˣ) : unitsComplexConj K (unitsComplexConj K u) = u := by
  simp_rw [Units.ext_iff, RingOfIntegers.ext_iff, Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv,
    RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv, complexConj_apply_apply]

/-- A field of characteristic zero has the primitive square root of unity `-1`, so a prime `p`
for which it has no primitive `p`-th root of unity is not `2`. -/
private theorem ne_two_of_not_exists_isPrimitiveRoot [CharZero K] {p : ℕ}
    (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) : p ≠ 2 :=
  fun h ↦ hno ⟨-1, h ▸ IsPrimitiveRoot.neg_one 0 (by norm_num)⟩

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
  -- `u ^ 2` is a root of unity times `u * unitsComplexConj K u`, and `u ^ n` is an `n`-th power.
  have hsq : u ^ 2 = (unitsMulComplexConjInv K u : (𝓞 K)ˣ) * (u * unitsComplexConj K u) := by
    rw [unitsMulComplexConjInv_apply, mul_mul_mul_comm, inv_mul_cancel, mul_one, sq]
  have hx2 : u ^ 2 ∈ H :=
    hsq ▸ H.mul_mem (Subgroup.mem_sup_left (unitsMulComplexConjInv K u).property)
      (Subgroup.mem_sup_right hu)
  -- As `2` and `n` are coprime, `u` is a product of powers of `u ^ 2` and `u ^ n`.
  obtain ⟨i, j, hij⟩ :=
    TauCeti.exists_zpow_mul_zpow_eq_of_coprime (G := (𝓞 K)ˣ) (Nat.coprime_two_left.2 hn)
  exact hij u ▸ H.mul_mem (H.zpow_mem hx2 i) (H.zpow_mem (Subgroup.mem_sup_right ⟨u, rfl⟩) j)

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

/-- In a CM number field containing no primitive `p`-th root of unity (`p` prime), every
anti-invariant unit modulo `p`-th powers is a `p`-th power. -/
theorem mem_range_pow_of_mul_unitsComplexConj_mem_of_not_isPrimitiveRoot {p : ℕ} (hp : p.Prime)
    (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) {u : (𝓞 K)ˣ}
    (hu : u * unitsComplexConj K u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) :
    u ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  have hu' := mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem
    (hp.odd_of_ne_two (ne_two_of_not_exists_isPrimitiveRoot hno)) hu
  exact (sup_eq_right.2 ((torsion_le_range_pow_iff hp).2 hno)) ▸ hu'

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
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · -- For `p = 2` the character is trivial, so `a = 0` and `hact` says that `f` maps `u` to a
    -- square; apply `f⁻¹`.
    obtain rfl : a = 0 := by
      rw [Subsingleton.elim (modularCyclotomicCharacter K hcard f) 1, Units.val_one] at hne
      fin_cases a
      · rfl
      · exact absurd rfl hne
    rw [ZMod.val_zero, pow_zero, inv_one, mul_one] at hact
    obtain ⟨w, hw⟩ := hact
    refine ⟨Units.map (RingOfIntegers.mapRingEquiv f.symm).toMonoidHom w, ?_⟩
    rw [powMonoidHom_apply, ← map_pow, ← powMonoidHom_apply, hw]
    exact Units.ext (RingOfIntegers.ext (by simp))
  · obtain ⟨ζ, hζ, -, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.1
      (mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem hodd hu)
    -- Pass to the `p`-th power classes. There `u` has the class of the root of unity `ζ`, on
    -- which `f` acts both by `a` (by `hact`) and by the cyclotomic character.
    have hπ (x : (𝓞 K)ˣ) :
        x ∈ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔ TauCeti.powerClassHom _ p x = 1 := by
      rw [← MonoidHom.mem_ker, TauCeti.ker_powerClassHom,
        TauCeti.powerSubgroup_eq_range_powMonoidHom]
    have hc := (hπ _).1 (mapRingEquiv_torsion_mul_inv_pow_mem_range_pow hcard f hζ)
    rw [hπ] at hact ⊢
    simp only [powMonoidHom_apply, map_mul, map_inv, map_pow,
      TauCeti.powerClassQuotient_pow_eq_one, mul_one, mul_inv_eq_one] at hact hc ⊢
    -- The order of the class of `ζ` divides `p`, and it is not `p` because `a ≠ c` in `ZMod p`.
    rcases (Nat.dvd_prime Fact.out).1 (orderOf_dvd_of_pow_eq_one
      (TauCeti.powerClassQuotient_pow_eq_one p (TauCeti.powerClassHom _ p ζ))) with h1 | hord
    · exact orderOf_eq_one_iff.1 h1
    · have hmod := pow_eq_pow_iff_modEq.1 (hact.symm.trans hc)
      rw [hord, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at hmod
      exact absurd hmod hne

end Units

section ReflectionModules

variable {k K : Type*} [CommRing k] [Field K] [NumberField K] [IsCMField K]

/-- For an odd prime `p` and any commutative ring `k`, `1 - c` sends every element of
`k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` into the `k`-span of `Units.torsion K`. -/
private theorem sub_conj_mem_span_torsion {p : ℕ} (hp : p.Prime)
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
        rw [powMonoidHom_apply, one_pow, map_mul, map_inv, unitsComplexConj_unitsComplexConj]
        group
      obtain ⟨ζ, hζ, -, ⟨b, rfl⟩, hζb⟩ := Subgroup.mem_sup.1
        (mem_torsion_sup_range_pow_of_mul_unitsComplexConj_mem (hp.odd_of_ne_two hodd) hanti)
      have hb0 : (Submodule.Quotient.mk (Additive.ofMul (b ^ p)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = 0 :=
        (TauCeti.quotSMulTop_mk_eq_zero_iff p (b ^ p)).2 ⟨b, rfl⟩
      have hmk : (Submodule.Quotient.mk (Additive.ofMul (u * (unitsComplexConj K u)⁻¹)) :
          QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) =
          Submodule.Quotient.mk (Additive.ofMul ζ) := by
        rw [← hζb, powMonoidHom_apply, ofMul_mul, Submodule.Quotient.mk_add, hb0, add_zero]
      have hsub : r ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul u) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) -
          r ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (unitsComplexConj K u)) :
            QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) =
          r • ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul ζ)) := by
        rw [← TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hmk,
          ← Submodule.Quotient.mk_sub, sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      rw [unitPowClassAction_tmul, units_map_mapRingEquiv_complexConj, MulEquiv.coe_toMonoidHom]
      exact hsub ▸ T.smul_mem r (Submodule.subset_span ⟨⟨ζ, hζ⟩, rfl⟩)
  | add y₁ y₂ hy₁ hy₂ =>
    rw [map_add, add_sub_add_comm]
    exact T.add_mem hy₁ hy₂

/-- For an odd prime `p` and any commutative ring `k`, the `-1`-eigenspace of complex conjugation
on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` lies in the `k`-span of the images of
`Units.torsion K`. The module is killed by the odd number `p`, so `2` acts invertibly on it, by
`(p + 1) / 2`. -/
private theorem mem_span_torsion_of_mem_ker_id_add {p : ℕ} (hp : p.Prime)
    (hodd : p ≠ 2) {x : k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)}
    (hx : x ∈ LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv)) :
    x ∈ Submodule.span k (Set.range fun ζ : torsion K ↦
      (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hodd
  have hp0 (y : k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) : (p : ℤ) • y = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul r y => rw [← TensorProduct.tmul_smul,
        Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator _ _) y, TensorProduct.tmul_zero]
    | add y z hy hz => rw [smul_add, hy, hz, add_zero]
  have hx' : unitPowClassAction k K p (complexConj K).toRingEquiv x = -x := by
    have h0 := LinearMap.mem_ker.1 hx
    rw [LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg'] at h0
    exact h0
  have hx_eq : x = ((m : ℤ) + 1) •
      (x - unitPowClassAction k K p (complexConj K).toRingEquiv x) := by
    rw [hx', sub_neg_eq_add, ← two_zsmul, smul_smul,
      show ((m : ℤ) + 1) * 2 = p + 1 by rw [hm]; push_cast; ring, add_smul, hp0, zero_add,
      one_smul]
  exact hx_eq ▸ zsmul_mem (sub_conj_mem_span_torsion hp hodd x) _

/-- **Vanishing of the `-1`-eigenspace without `p`-th roots of unity.** If `K` contains no
primitive `p`-th root of unity (`p` prime), then for any commutative ring `k`, the `-1`-eigenspace
of complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` is trivial. -/
theorem ker_id_add_unitPowClassAction_complexConj_eq_bot_of_not_isPrimitiveRoot {p : ℕ}
    (hp : p.Prime) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) :
    LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxmem := mem_span_torsion_of_mem_ker_id_add hp (ne_two_of_not_exists_isPrimitiveRoot hno) hx
  have hle : torsion K ≤ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range :=
    (torsion_le_range_pow_iff hp).2 hno
  have hspan : Submodule.span k (Set.range fun ζ : torsion K ↦
      (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ))) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨ζ, rfl⟩
    have h0 : (Submodule.Quotient.mk (Additive.ofMul (ζ : (𝓞 K)ˣ)) :
        QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) = 0 :=
      (TauCeti.quotSMulTop_mk_eq_zero_iff p (ζ : (𝓞 K)ˣ)).2 (hle ζ.property)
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
      (TauCeti.quotSMulTop_mk_eq_zero_iff p _).2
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

/-- **Dimension of the `-1`-eigenspace when `μ_p ⊆ K`.** Over a field `k` of odd prime
characteristic `p`, if `K` contains a primitive `p`-th root of unity, then the `-1`-eigenspace of
complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` has `k`-dimension `1`: it
is spanned by the class of a generator of `Units.torsion K`, which is not a `p`-th power. -/
theorem finrank_ker_id_add_unitPowClassAction_complexConj_of_isPrimitiveRoot {k₀ K : Type*}
    [Field k₀] [Field K] [NumberField K] [IsCMField K] {p : ℕ} [Algebra (ZMod p) k₀]
    (hp : p.Prime) (hodd : p ≠ 2) (hroot : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank k₀
        (LinearMap.ker (LinearMap.id + unitPowClassAction k₀ K p (complexConj K).toRingEquiv)) =
      1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨μ, hμ⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (torsion K)).1 inferInstance
  have hμt : μ ∈ torsion K := by rw [← hμ]; exact Subgroup.mem_zpowers μ
  set v₀ : k₀ ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ) :=
    (1 : k₀) ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul μ) with hv₀
  -- `v₀ ≠ 0`: otherwise `μ`, and with it all of `torsion K`, would consist of `p`-th powers.
  have hv₀ne : v₀ ≠ 0 := TauCeti.one_tmul_ne_zero_of_nsmul_eq_zero
    (fun y ↦ by
      rw [← natCast_zsmul]
      exact Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator (Additive (𝓞 K)ˣ) (p : ℤ)) y)
    fun h0 ↦ (torsion_le_range_pow_iff hp).1
      (hμ ▸ Subgroup.zpowers_le.2 ((TauCeti.quotSMulTop_mk_eq_zero_iff p μ).1 h0)) hroot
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
      obtain ⟨j, hj⟩ : ∃ j : ℤ, μ ^ j = ζ :=
        Subgroup.mem_zpowers_iff.1 (by rw [hμ]; exact ζ.property)
      dsimp only
      rw [← hj, ofMul_zpow, Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
        ← Int.cast_smul_eq_zsmul k₀]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.add_apply,
        LinearMap.id_apply, hv₀, unitPowClassAction_tmul, units_map_mapRingEquiv_complexConj,
        MulEquiv.coe_toMonoidHom,
        show unitsComplexConj K μ = μ⁻¹ from unitsComplexConj_torsion K ⟨μ, hμt⟩, ofMul_inv,
        Submodule.Quotient.mk_neg, TensorProduct.tmul_neg, add_neg_cancel]
  rw [hker_eq, finrank_span_singleton hv₀ne]

/-- **Dimension of the `-1`-eigenspace when `μ_p ⊄ K`.** Over any nontrivial commutative ring `k`
(`p` prime), if `K` contains no primitive `p`-th root of unity, then the `-1`-eigenspace of
complex conjugation on `k ⊗[ℤ] QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)` has `k`-dimension `0`. -/
theorem finrank_ker_id_add_unitPowClassAction_complexConj_of_not_isPrimitiveRoot {p : ℕ}
    [Nontrivial k] (hp : p.Prime) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank k
        (LinearMap.ker (LinearMap.id + unitPowClassAction k K p (complexConj K).toRingEquiv)) =
      0 := by
  rw [ker_id_add_unitPowClassAction_complexConj_eq_bot_of_not_isPrimitiveRoot hp hno, finrank_bot]

end ReflectionModules

end NumberField.IsCMField
