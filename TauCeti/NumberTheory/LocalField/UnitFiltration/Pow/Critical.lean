/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Units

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
  (`TauCeti.map_powMonoidHom_unitFiltration_le_mul`);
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
(`TauCeti.relIndex_map_powMonoidHom_unitFiltration_eq_natCard`), and in particular it is at most
`p` (`TauCeti.relIndex_map_powMonoidHom_unitFiltration_le`).

In residue characteristic three these are the cubic power maps. If `e = v_K(3) = 1`, as for an
unramified extension of `ℚ_[3]`, depth `1` is already above the threshold and
`U(K,1) ^ 3 = U(K,2)` is `TauCeti.map_powMonoidHom_unitFiltration_of_prime`. If `e = 2`, the
critical depth is `i = 1`, and this file gives `U(K,1) ^ 3 ⊆ U(K,3)`,
`U(K,4) = U(K,2) ^ 3 ⊆ U(K,1) ^ 3` and `[U(K,3) : U(K,1) ^ 3] ≤ 3`. In residue characteristic
two, so that `e = v_K(2) > 0`, the critical depth for `p = 2` is `i = e`, where the graded map is
the additive map `a ↦ a ^ 2 + θ₀ a`.

## Main results

* `TauCeti.pow_mem_unitFiltration_mul` and `TauCeti.map_powMonoidHom_unitFiltration_le_mul`: for
  `(p - 1) i ≤ e`, `U(K,i) ^ p ⊆ U(K, p i)`.
* `TauCeti.map_powMonoidHom_unitFiltration_succ_of_sub_one_mul_eq`: for `(p - 1) i = e`,
  `U(K, i + 1) ^ p = U(K, p i + 1)`.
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

## References

* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, 2nd ed., Chapter I,
  (5.7) and (5.8), Corollary 2.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField Polynomial

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ}

/-- **`p`-th powers at or below the threshold.** If `(p - 1) i ≤ v_K(p)`, the `p`-th power of a
unit in `U(K,i)` lies in `U(K, p i)`. -/
theorem pow_mem_unitFiltration_mul (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i ≤ natCastValuation K p hpK) {z : Kˣ} (hz : z ∈ unitFiltration K i) :
    z ^ p ∈ unitFiltration K (p * i) := by
  set e := natCastValuation K p hpK
  have hpi : p * i = (p - 1) * i + i := by rw [← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]
  obtain ⟨u, hu, huz⟩ := mem_unitFiltration_iff_exists.mp hz
  refine mem_unitFiltration_iff_exists.mpr ⟨u ^ p, ?_, by simp [huz]⟩
  obtain ⟨w, hw⟩ := exists_one_add_pow_prime_eq hp ((u : 𝒪[K]) - 1)
  rw [add_sub_cancel] at hw
  have hpe : (p : 𝒪[K]) ∈ 𝓂[K] ^ e := by
    rw [← span_natCast_eq_maximalIdeal_pow K p hpK]
    exact Ideal.subset_span rfl
  rw [Units.val_pow_eq_pow_val, hw,
    show ∀ x : 𝒪[K], 1 + p * x + x ^ p + p * x ^ 2 * w - 1 = p * x + x ^ p + p * x ^ 2 * w by
      intro x; ring]
  refine add_mem (add_mem ?_ ?_) ?_
  · refine Ideal.pow_le_pow_right (show p * i ≤ e + i by omega) ?_
    rw [pow_add]
    exact Ideal.mul_mem_mul hpe hu
  · rw [mul_comm p i, pow_mul]
    exact Ideal.pow_mem_pow hu p
  · refine Ideal.mul_mem_right w _ (Ideal.pow_le_pow_right (show p * i ≤ e + i * 2 by omega) ?_)
    rw [pow_add, pow_mul]
    exact Ideal.mul_mem_mul hpe (Ideal.pow_mem_pow hu 2)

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

/-- At depth zero, the index of `U(K,0) ^ p` in `U(K,0)` is at most `#μ_p(K) ≤ p` when
`v_K(p) = 0`, by `TauCeti.card_integerUnitPowerClasses`. -/
private theorem relIndex_map_powMonoidHom_unitFiltration_zero_le (hp : p.Prime)
    (hpK : (p : K) ≠ 0) (he : natCastValuation K p hpK = 0) :
    ((unitFiltration K 0).map (powMonoidHom p)).relIndex (unitFiltration K 0) ≤ p := by
  rw [Subgroup.relIndex, Subgroup.subgroupOf_map_powMonoidHom_eq_range,
    unitFiltrationZeroEquivIntegerUnits.index_range_powMonoidHom p, Subgroup.index_eq_card,
    card_integerUnitPowerClasses hpK, he, pow_zero, mul_one]
  have : NeZero p := ⟨hp.ne_zero⟩
  exact card_rootsOfUnity K p

/-- **`p`-th powers have index at most `p` at the critical depth.** If `(p - 1) i = v_K(p)`, then
`[U(K, p i) : U(K,i) ^ p] ≤ p`. At `i = 0`, where `p` is prime to the residue characteristic, the
index is at most the number of `p`-th roots of unity in `K`, which is at most `p`. -/
theorem relIndex_map_powMonoidHom_unitFiltration_le (hp : p.Prime) (hpK : (p : K) ≠ 0) {i : ℕ}
    (hi : (p - 1) * i = natCastValuation K p hpK) :
    ((unitFiltration K i).map (powMonoidHom p)).relIndex (unitFiltration K (p * i)) ≤ p := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [mul_zero] at hi ⊢
    exact relIndex_map_powMonoidHom_unitFiltration_zero_le hp hpK hi.symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hpπ : (p : 𝒪[K]) ∈ Ideal.span {π ^ natCastValuation K p hpK} := by
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq, ← span_natCast_eq_maximalIdeal_pow]
    exact Ideal.subset_span rfl
  obtain ⟨θ, hθ⟩ := Ideal.mem_span_singleton'.mp hpπ
  rw [relIndex_map_powMonoidHom_unitFiltration_eq_natCard hp hpK hi0 hi hπ hθ.symm]
  -- The roots of `X ^ p + θ₀ X`, a polynomial of degree `p`, number at most `p`.
  set P : 𝓀[K][X] := X ^ p + C (IsLocalRing.residue 𝒪[K] θ) * X
  have hdeg : P.natDegree = p := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_X (R := 𝓀[K]) ▸ hp.one_lt)
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (hdeg ▸ hp.pos)
  calc Nat.card {c : 𝓀[K] // c ^ p + IsLocalRing.residue 𝒪[K] θ * c = 0}
      = Nat.card (P.rootSet 𝓀[K]) :=
        Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by simp [mem_rootSet, hP0, P])
    _ ≤ P.natDegree := ncard_rootSet_le P 𝓀[K]
    _ = p := hdeg

end TauCeti
