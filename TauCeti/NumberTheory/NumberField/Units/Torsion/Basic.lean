/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.Algebra.CharZero.OrderOfNegOne
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Module.ZMod.TensorProduct
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Torsion units of a number field

The torsion subgroup of the units of a number field `K` is cyclic, so `K` contains a primitive
root of unity of order `torsionOrder K`. That root generates a cyclotomic subfield of degree
`φ(torsionOrder K)`, which bounds the totient of the torsion order by the degree of `K`. By
Dirichlet's unit theorem, every unit is a root of unity if and only if the unit rank is zero. These
are the inputs to the count of roots of unity in a quadratic field. Since the order of every root
of unity divides the torsion order, for `1 < p` there is a largest `d` such that `K` contains a
primitive `p ^ d`-th root of unity.

The torsion of semireal fields, which needs neither finite degree nor Dirichlet's unit theorem,
is in `TauCeti.NumberTheory.NumberField.Units.Basic`.

Modulo `p`-th powers, for a prime `p`, the torsion units vanish exactly when `p` does not divide
the torsion order, that is, when `K` has no primitive `p`-th root of unity: `p`-th powering is onto
the finite group `torsion K` exactly when `p` is prime to its order. When `K` contains `n` distinct
`n`-th roots of unity, a ring automorphism `f` of `K` is a power map on the cyclic group
`torsion K`, and its exponent agrees modulo `n` with the cyclotomic character of `f`, read on a
primitive `n`-th root of unity. So `f` acts on torsion units modulo `n`-th powers through
`modularCyclotomicCharacter`.

Heights of Heegner points and the Gross–Zagier formula carry a factor `u²`, where for an imaginary
quadratic field `u` is the order of `𝓞_K^× / {±1}`. This is half the number `w = torsionOrder K` of
roots of unity, `halfTorsionOrder K := torsionOrder K / 2` in `ℚ`, defined for every field. In any
number field it is the index of `{±1}` in the roots of unity, and when the unit rank is zero, as
for an imaginary quadratic field, it is the index of `{±1}` in the units.

## Main results

* `TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder`: `K` contains a primitive
  root of unity of order `torsionOrder K`.
* `TauCeti.NumberField.Units.hasEnoughRootsOfUnity_torsionOrder`: the same as an instance of
  `HasEnoughRootsOfUnity`.
* `TauCeti.NumberField.Units.exists_isPrimitiveRoot_iff_dvd_torsionOrder`: `K` contains a primitive
  `n`-th root of unity iff `n` divides `torsionOrder K`.
* `TauCeti.NumberField.Units.totient_torsionOrder_le_finrank`: `φ(torsionOrder K) ≤ [K : ℚ]`.
* `TauCeti.NumberField.Units.exists_forall_exists_isPrimitiveRoot_pow_iff_le`: for `1 < p` there
  is a largest `d` such that `K` contains a primitive `p ^ d`-th root of unity.
* `TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero`: every unit is torsion iff the
  unit rank is zero.
* `TauCeti.NumberField.Units.torsion_le_range_powMonoidHom_iff_coprime`: every torsion unit is an
  `n`-th power in `(𝓞 K)ˣ` iff `n` is coprime to `torsionOrder K`.
* `TauCeti.NumberField.Units.torsion_le_range_powMonoidHom_iff`: for a prime `p`, every torsion
  unit is a `p`-th power in `(𝓞 K)ˣ` iff `K` contains no primitive `p`-th root of unity.
* `TauCeti.NumberField.Units.one_tmul_mk_ne_zero_of_zpowers_eq_torsion`: when `K` contains a
  primitive `p`-th root of unity, a generator of the torsion units has a nonzero class modulo `p`.
* `units_map_mapRingEquiv_mul_inv_pow_mem_range_powMonoidHom_of_mem_torsion` (in the same
  namespace): when `K` contains `n` distinct `n`-th roots of unity, a ring automorphism of `K` acts
  on torsion units modulo `n`-th powers through `modularCyclotomicCharacter`.
* `IsPrimitiveRoot.coe_autToPow_eq_natCast_of_smul_eq_pow`: the cyclotomic character of an
  automorphism of `K`, read off from its action on a generator of the torsion units.
* `TauCeti.NumberField.Units.halfTorsionOrder`: half the number of roots of unity, in `ℚ`, with
  `2 * u = w` (`two_mul_halfTorsionOrder`), `0 < u` in a number field (`halfTorsionOrder_pos`)
  and `u ≠ w` (`halfTorsionOrder_ne_torsionOrder`).
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_relIndex_zpowers_neg_one`: `u` is the index of
  `{±1}` in the roots of unity.
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_index_zpowers_neg_one`: for unit rank zero (an
  imaginary quadratic field, or `ℚ`), `u` is the index of `{±1}` in the units.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter I, §6.
-/

public section

open NumberField NumberField.Units
open scoped NumberField TensorProduct

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-- A number field contains a primitive root of unity whose order is the torsion order: a
generator of the cyclic torsion subgroup of the units. The argument is extracted from the proof
of Mathlib's `IsCyclotomicExtension.Rat.torsionOrder_eq`. -/
theorem exists_isPrimitiveRoot_torsionOrder : ∃ ζ : K, IsPrimitiveRoot ζ (torsionOrder K) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  exact ⟨_, hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)⟩

/-- A number field `K` contains enough roots of unity of order `torsionOrder K`. -/
instance hasEnoughRootsOfUnity_torsionOrder : HasEnoughRootsOfUnity K (torsionOrder K) where
  prim := exists_isPrimitiveRoot_torsionOrder
  cyc := rootsOfUnity.isCyclic K _

/-- A number field `K` contains a primitive `n`-th root of unity, for `n ≠ 0`, exactly when `n`
divides the torsion order of `K`. -/
theorem exists_isPrimitiveRoot_iff_dvd_torsionOrder {n : ℕ} [NeZero n] :
    (∃ ζ : K, IsPrimitiveRoot ζ n) ↔ n ∣ torsionOrder K := by
  refine ⟨fun ⟨ζ, hζ⟩ ↦ dvd_torsionOrder_of_isPrimitiveRoot hζ, fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
  exact ⟨ζ ^ k, hζ.pow (torsionOrder_pos K) (hk.trans (mul_comm n k))⟩

/-- For a prime `p`, a number field `K` contains a primitive `p ^ m`-th root of unity exactly when
`m` is at most the exponent of `p` in the torsion order of `K`. -/
theorem exists_isPrimitiveRoot_pow_iff_le_factorization {p : ℕ} (hp : p.Prime) {m : ℕ} :
    (∃ ζ : K, IsPrimitiveRoot ζ (p ^ m)) ↔ m ≤ (torsionOrder K).factorization p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [exists_isPrimitiveRoot_iff_dvd_torsionOrder,
    hp.pow_dvd_iff_le_factorization (torsionOrder_ne_zero K)]

/-- The totient of the torsion order is at most the degree: a primitive root of unity of order
`torsionOrder K` generates a subfield of degree `φ(torsionOrder K)`. -/
theorem totient_torsionOrder_le_finrank : (torsionOrder K).totient ≤ Module.finrank ℚ K := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
  simpa using hζ.lcm_totient_le_finrank hζ
    (Polynomial.cyclotomic.irreducible_rat (by simp [torsionOrder_pos]))

/-- **A number field contains only finitely many `p`-power roots of unity.** For `1 < p` there is
a largest `d` such that `K` contains a primitive `p ^ d`-th root of unity: `K` contains a
primitive `p ^ m`-th root of unity exactly when `m ≤ d`. -/
theorem exists_forall_exists_isPrimitiveRoot_pow_iff_le {p : ℕ} (hp : 1 < p) :
    ∃ d, ∀ m, (∃ ζ : K, IsPrimitiveRoot ζ (p ^ m)) ↔ m ≤ d := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨multiplicity p (torsionOrder K), fun m ↦ ?_⟩
  rw [exists_isPrimitiveRoot_iff_dvd_torsionOrder,
    (Nat.finiteMultiplicity_iff.2 ⟨hp.ne', torsionOrder_pos K⟩).pow_dvd_iff_le_multiplicity]

/-- **Every unit is a root of unity if and only if the unit rank is zero.** By Dirichlet's unit
theorem, `(𝓞 K)ˣ ⧸ torsion K` is a free `ℤ`-module of rank `rank K`, so it is trivial if and only
if `rank K = 0`. -/
theorem torsion_eq_top_iff_rank_eq_zero : torsion K = ⊤ ↔ rank K = 0 := by
  rw [← finrank_modTorsion, Module.finrank_eq_zero_iff_of_free,
    Additive.toMul.subsingleton_congr, QuotientGroup.subsingleton_iff]

/-- Every torsion unit of `𝓞 K` is an `n`-th power in `(𝓞 K)ˣ` if and only if `n` is coprime to
the torsion order of `K`. -/
theorem torsion_le_range_powMonoidHom_iff_coprime {n : ℕ} :
    torsion K ≤ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔ n.Coprime (torsionOrder K) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- Both sides fail: only `1` is a `0`-th power, while the torsion order is even.
    have h1 : torsionOrder K ≠ 1 := fun h ↦ by simpa [h] using even_torsionOrder (K := K)
    refine iff_of_false (fun h ↦ h1 ?_) (by rwa [Nat.coprime_zero_left])
    rw [torsionOrder, Subgroup.card_eq_one]
    refine eq_bot_iff.2 fun ζ hζ ↦ ?_
    obtain ⟨w, rfl⟩ := h hζ
    simp
  have hle : torsion K ≤ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔
      (powMonoidHom n : torsion K →* torsion K).range = ⊤ := by
    refine ⟨fun h ↦ MonoidHom.range_eq_top.2 fun ζ ↦ ?_, fun h ζ hζ ↦ ?_⟩
    · obtain ⟨w, hw⟩ := h ζ.property
      rw [powMonoidHom_apply] at hw
      have hwt : w ∈ torsion K := (CommGroup.mem_torsion w).2 <|
        ((CommGroup.mem_torsion _).1 (hw ▸ ζ.property)).of_pow hn
      exact ⟨⟨w, hwt⟩, Subtype.ext hw⟩
    · obtain ⟨w, hw⟩ := MonoidHom.range_eq_top.1 h ⟨ζ, hζ⟩
      exact ⟨w, congrArg Subtype.val hw⟩
  rw [hle, powMonoidHom_range_eq_top_iff_coprime, ← torsionOrder, Nat.coprime_comm]

/-- For a prime `p`, every torsion unit of `𝓞 K` is a `p`-th power in `(𝓞 K)ˣ` if and only if
`K` contains no primitive `p`-th root of unity. -/
theorem torsion_le_range_powMonoidHom_iff {p : ℕ} (hp : p.Prime) :
    torsion K ≤ (powMonoidHom p : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ↔
      ¬ ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [torsion_le_range_powMonoidHom_iff_coprime, hp.coprime_iff_not_dvd,
    exists_isPrimitiveRoot_iff_dvd_torsionOrder]

/-- **The torsion units survive modulo `p`.** If `K` contains a primitive `p`-th root of unity, then
a generator `μ` of the torsion units is not a `p`-th power, and its class in the units modulo `p`-th
powers stays nonzero after extending scalars to a nontrivial ring `k` of characteristic `p`. -/
theorem one_tmul_mk_ne_zero_of_zpowers_eq_torsion {k : Type*} [Ring k] [Nontrivial k] {p : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) k] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {μ : (𝓞 K)ˣ}
    (hμ : Subgroup.zpowers μ = torsion K) :
    (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Additive.ofMul μ) :
      QuotSMulTop (p : ℤ) (Additive (𝓞 K)ˣ)) ≠ 0 :=
  one_tmul_ne_zero_of_nsmul_eq_zero
    (fun y ↦ by
      rw [← natCast_zsmul]
      exact Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator (Additive (𝓞 K)ˣ) (p : ℤ)) y)
    fun h0 ↦ (torsion_le_range_powMonoidHom_iff Fact.out).1
      (hμ ▸ Subgroup.zpowers_le.2 ((quotSMulTop_mk_eq_zero_iff p μ).1 h0)) ⟨ζ, hζ⟩

omit [NumberField K] in
/-- An automorphism of `K` that raises a generator of the torsion units to the power `n` has
cyclotomic character `n` modulo `p`. -/
theorem _root_.IsPrimitiveRoot.coe_autToPow_eq_natCast_of_smul_eq_pow {F : Type*} [Field F]
    [Algebra F K] {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {μ : (𝓞 K)ˣ}
    (hμ : Subgroup.zpowers μ = torsion K) {g : K ≃ₐ[F] K} {n : ℕ} (hn : g • μ = μ ^ n) :
    (hζ.autToPow F g : ZMod p) = n := by
  rw [hζ.coe_autToPow_eq_natCast_iff]
  let z : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
  have hzζ : ((z : 𝓞 K) : K) = ζ := by rw [IsUnit.unit_spec, hζ.coe_toInteger]
  have hz : z ∈ torsion K := (CommGroup.mem_torsion z).2 <| isOfFinOrder_iff_pow_eq_one.2
    ⟨p, NeZero.pos p, (hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne p)).pow_eq_one⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hμ.ge hz)
  have hgz : g • z = z ^ n := by rw [← hj, smul_zpow', hn, ← zpow_natCast, zpow_comm, zpow_natCast]
  rw [← hzζ, ← algebraMap_smul_eq_apply, ← Units.coe_smul, hgz, Units.val_pow_eq_pow_val, map_pow]

/-- When `K` contains `n` distinct `n`-th roots of unity, any ring automorphism `f : K ≃+* K` acts
on every torsion unit `η` of `𝓞 K` modulo `n`-th powers by raising `η` to the modulo-`n`
cyclotomic character `modularCyclotomicCharacter K hcard f`. -/
theorem units_map_mapRingEquiv_mul_inv_pow_mem_range_powMonoidHom_of_mem_torsion {n : ℕ} [NeZero n]
    (hcard : Nat.card {x // x ∈ rootsOfUnity n K} = n) (f : K ≃+* K) {η : (𝓞 K)ˣ}
    (hη : η ∈ torsion K) :
    Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom η *
        (η ^ ((modularCyclotomicCharacter K hcard f : (ZMod n)ˣ) : ZMod n).val)⁻¹ ∈
      (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
  set uf := Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom
  set c := ((modularCyclotomicCharacter K hcard f : (ZMod n)ˣ) : ZMod n).val
  -- `uf` preserves the cyclic group `torsion K`, on which it is therefore a power map.
  have huf (g : torsion K) : uf g ∈ torsion K :=
    (CommGroup.mem_torsion _).2 (uf.isOfFinOrder ((CommGroup.mem_torsion _).1 g.property))
  obtain ⟨a, ha⟩ := MonoidHom.map_cyclic ((uf.comp (torsion K).subtype).codRestrict _ huf)
  have ha' {g : (𝓞 K)ˣ} (hg : g ∈ torsion K) : uf g = g ^ a := congrArg Subtype.val (ha ⟨g, hg⟩)
  -- A primitive `n`-th root of unity `ζ₀` in `𝓞 K`, on which `uf` acts by the character.
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.1 hcard
  have hζ₀ := hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne n)
  set ζ₀ := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit
  have hfζ₀ : uf ζ₀ = ζ₀ ^ c := by
    have := modularCyclotomicCharacter.spec K hcard f
      (hζ.isUnit_unit (NeZero.ne n)).mem_rootsOfUnity
    refine Units.ext <| RingOfIntegers.ext ?_
    simpa [uf, ζ₀, c, ← RingOfIntegers.coe_eq_algebraMap, IsPrimitiveRoot.coe_toInteger] using this
  have hζ₀t : ζ₀ ∈ torsion K :=
    (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, hζ₀.pow_eq_one⟩)
  -- Comparing the two actions on `ζ₀`, of order `n`, gives `n ∣ a - c`.
  obtain ⟨t, ht⟩ : (n : ℤ) ∣ a - c := by
    rw [hζ₀.eq_orderOf, orderOf_dvd_sub_iff_zpow_eq_zpow, ← ha' hζ₀t, hfζ₀, zpow_natCast]
  refine ⟨η ^ t, ?_⟩
  rw [powMonoidHom_apply, ha' hη, ← zpow_natCast η c, ← zpow_sub, ht]
  group

end TauCeti.NumberField.Units

namespace TauCeti.NumberField.Units

section HalfTorsionOrder

open Module

variable (K : Type*) [Field K]

/-- Half the number of roots of unity of a field `K`, as a rational number (meaningful mainly for
number fields). For an imaginary quadratic field this is the unit index `u = #(𝓞_K^× / {±1})` of
the Gross–Zagier formula (`halfTorsionOrder_eq_index_zpowers_neg_one`). For a real quadratic
field the unit group is infinite and this is not that index. -/
noncomputable def halfTorsionOrder : ℚ :=
  (torsionOrder K : ℚ) / 2

theorem halfTorsionOrder_def : halfTorsionOrder K = (torsionOrder K : ℚ) / 2 := by
  rw [halfTorsionOrder]

/-- `2u = w`. -/
theorem two_mul_halfTorsionOrder : 2 * halfTorsionOrder K = torsionOrder K := by
  rw [halfTorsionOrder]
  ring

/-- Half the number of roots of unity of a number field is positive: `w ≥ 1`, so `w / 2 > 0`. -/
theorem halfTorsionOrder_pos [NumberField K] : 0 < halfTorsionOrder K := by
  rw [halfTorsionOrder]
  exact div_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) two_pos

/-- Half the number of roots of unity of a number field is nonzero. -/
@[simp]
theorem halfTorsionOrder_ne_zero [NumberField K] : halfTorsionOrder K ≠ 0 :=
  (halfTorsionOrder_pos K).ne'

/-- Half the number of roots of unity of a number field differs from `w`: `0 < w / 2`, so
`w / 2 ≠ w`. -/
theorem halfTorsionOrder_ne_torsionOrder [NumberField K] :
    halfTorsionOrder K ≠ torsionOrder K := by
  rw [← two_mul_halfTorsionOrder]
  linarith [halfTorsionOrder_pos K]

variable {K} [NumberField K]

/-- **Half the number of roots of unity is the index of `{±1}` among them.** In any number
field, `u = w / 2` is the index of the subgroup `{±1}` in the torsion subgroup of `𝓞_K^×`. -/
theorem halfTorsionOrder_eq_relIndex_zpowers_neg_one :
    halfTorsionOrder K = (Subgroup.zpowers (-1 : (𝓞 K)ˣ)).relIndex (torsion K) := by
  have hle : Subgroup.zpowers (-1 : (𝓞 K)ˣ) ≤ torsion K :=
    Subgroup.zpowers_le.mpr neg_one_mem_torsion
  have h := Subgroup.relIndex_mul_card (Subgroup.zpowers (-1 : (𝓞 K)ˣ)) (torsion K)
  rw [inf_of_le_left hle, Nat.card_zpowers, TauCeti.Units.orderOf_neg_one_of_charZero] at h
  rw [halfTorsionOrder, torsionOrder, ← h]
  push_cast
  ring

/-- **The unit index is the index of `{±1}`.** If the unit rank is zero, as for `ℚ` and for an
imaginary quadratic field, every unit is a root of unity, so `u = w / 2` is the index of the
subgroup `{±1}` in `𝓞_K^×`. -/
theorem halfTorsionOrder_eq_index_zpowers_neg_one (hr : rank K = 0) :
    halfTorsionOrder K = (Subgroup.zpowers (-1 : (𝓞 K)ˣ)).index := by
  rw [halfTorsionOrder_eq_relIndex_zpowers_neg_one, torsion_eq_top_iff_rank_eq_zero.2 hr,
    Subgroup.relIndex_top_right]

end HalfTorsionOrder

end TauCeti.NumberField.Units
