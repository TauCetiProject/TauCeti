/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup
import TauCeti.FieldTheory.GaloisCohomology.Residue.Coefficients
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Field
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The tame character of the inertia group

Let `O` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `B` be a
valuation subring of `Kˢ` over `O`, with inertia group `I` in the absolute Galois group of `K`, and
let `n` be invertible in `B`. Then `I` acts trivially on the `n`-th roots of unity, and an `n`-th
root `β` of `ϖ` gives a homomorphism

```text
I → μₙ,      σ ↦ σ β / β,
```

the restriction to `I` of the Kummer cocycle of `ϖ`. This file proves that it is surjective, and
that every continuous homomorphism `I → μₙ` is a multiple of it.

No henselian or completeness hypothesis is made on `O`.

## Main results

* `ValuationSubring.smul_kummerCoeff_eq_self_of_mem_inertiaGroup`: inertia acts trivially on the
  roots of unity of invertible order.
* `ValuationSubring.exists_mem_inertiaGroup_kummerCocycle_eq`: inertia acts transitively on the
  `n`-th roots of a uniformizer, for every `n`; so the tame character is surjective.
* `ValuationSubring.exists_zsmul_kummerCocycle_eq`: every continuous cocycle on inertia with values
  in the `n`-th roots of unity is a multiple of the tame character.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VII, §5.
-/

public section

open IsLocalRing TauCeti TauCeti.ContCohomology

namespace ValuationSubring

variable {K : Type*} [Field K] (B : ValuationSubring (SeparableClosure K))
  {O : ValuationSubring K} [IsDiscreteValuationRing O]
  (hB : B.comap (algebraMap K (SeparableClosure K)) = O)
  {ϖ : O} (hϖ : Irreducible ϖ)

omit [IsDiscreteValuationRing O] in
/-- Inertia acts trivially on the roots of unity of invertible order. -/
theorem smul_kummerCoeff_eq_self_of_mem_inertiaGroup {n : ℕ} (hn : IsUnit (n : B))
    {σ : AbsoluteGaloisGroup K} (hσ : σ ∈ B.inertiaGroup (AbsoluteGaloisGroup K))
    (ζ : KummerCoeff K n) : σ • ζ = ζ :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    smul_eq_of_mem_inertiaGroup_of_pow_eq_one (AbsoluteGaloisGroup K) B hσ
      (by simpa using (B.valuation_eq_one_iff (n : B)).1 hn)
      ((mem_rootsOfUnity' n _).1 ζ.toMul.property)

section TameCharacter

variable {n : ℕ} (hn : IsUnit (n : B)) {a : Kˣ} (ha : (a : K) = ϖ) {β : (SeparableClosure K)ˣ}
  (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)

omit [IsDiscreteValuationRing O] in
include ha hβ in
private theorem valuation_root_pow :
    B.valuation (β : SeparableClosure K) ^ n = B.valuation (algebraMap K _ (ϖ : K)) := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, hβ, ← ha, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

include hB hϖ ha

/-- **Inertia acts transitively on the `n`-th roots of a uniformizer**: for an `n`-th root `β`,
every `n`-th root of unity is `σ β / β` for some `σ` in the inertia group. In particular the tame
character is surjective when `n` is invertible at the place. -/
theorem exists_mem_inertiaGroup_kummerCocycle_eq (ζ : KummerCoeff K n) :
    ∃ σ ∈ B.inertiaGroup (AbsoluteGaloisGroup K), kummerCocycle hβ σ = ζ := by
  have h0 : 0 < B.valuation (algebraMap K _ (ϖ : K)) :=
    pos_iff_ne_zero.2 (by simpa using hϖ.ne_zero)
  have h1 : B.valuation (algebraMap K _ (ϖ : K)) ≠ 1 := by
    refine ne_of_lt ?_
    rw [← mem_nonunits_iff, ← mem_nonunits_comap, hB]
    exact coe_mem_nonunits_iff.2 hϖ.not_isUnit
  have hβv := valuation_root_pow B ha hβ
  have : NeZero n := ⟨by rintro rfl; exact h1 (by rw [← hβv, pow_zero])⟩
  -- `T` is the orbit of `β` under inertia, a set of `n`-th roots of `ϖ`, and `P` is its product
  let T : Set (UnitsCoeff K) :=
    MulAction.orbit (B.inertiaGroup (AbsoluteGaloisGroup K)) (Additive.ofMul β)
  have hT : T ⊆ Set.range fun ξ : KummerCoeff K n ↦ kummerCoeffIncl K n ξ + Additive.ofMul β := by
    intro x hx
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.1 hx
    exact ⟨kummerCocycle hβ σ, by
      simp only [kummerCoeffIncl_kummerCocycle, sub_add_cancel, Subgroup.smul_def]⟩
  have : Finite T := (Set.finite_range _).subset hT
  let _ : Fintype T := Fintype.ofFinite T
  let P : UnitsCoeff K := ∑ x : T, (x : UnitsCoeff K)
  have hP (σ : AbsoluteGaloisGroup K) (hσ : σ ∈ B.inertiaGroup (AbsoluteGaloisGroup K)) :
      σ • P = P := by
    refine Finset.smul_sum.trans (Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
      (Equiv.sum_comp (MulAction.toPerm (⟨σ, hσ⟩ : B.inertiaGroup (AbsoluteGaloisGroup K)))
        fun x : T ↦ (x : UnitsCoeff K)))
    exact (MulAction.orbit.coe_smul.trans (Subgroup.mk_smul ..)).symm
  have hTv (x : T) : B.valuation (((x : UnitsCoeff K).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = B.valuation (β : SeparableClosure K) := by
    obtain ⟨ξ, hξ⟩ := hT x.property
    rw [← hξ, toMul_add, toMul_ofMul, Units.val_mul, map_mul, toMul_kummerCoeffIncl,
      valuation_coe_kummerCoeff, one_mul]
  have hPv : B.valuation ((P.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      B.valuation (β : SeparableClosure K) ^ Nat.card T := by
    simp only [P, toMul_sum, Units.coe_prod, map_prod, hTv, Finset.prod_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := B.exists_valuation_eq_zpow_of_forall_mem_inertiaGroup hB hϖ
    (x := (P.toMul : (SeparableClosure K)ˣ)) (Units.ne_zero _)
    fun σ hσ ↦ unitsCoeff_smul_eq_self_iff.1 (hP σ hσ)
  have hkn : (Nat.card T : ℤ) = k * n := by
    refine zpow_right_injective₀ h0 h1 ?_
    simp only [zpow_mul, ← hk, zpow_natCast, hPv]
    rw [← hβv, ← pow_mul, ← pow_mul, mul_comm]
  -- so `T` has at least `n` elements, and there are at most `n` roots of unity
  have hle : Nat.card (KummerCoeff K n) ≤ Nat.card T := by
    have : Nonempty T := ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
    exact (card_rootsOfUnity _ n).trans (Nat.le_of_dvd Nat.card_pos
      (Int.natCast_dvd_natCast.1 (hkn ▸ dvd_mul_left _ _)))
  obtain ⟨σ, hσ⟩ := (Set.eq_of_subset_of_ncard_le hT ((Finite.card_range_le _).trans hle)
    (Set.finite_range _)).ge ⟨ζ, rfl⟩
  refine ⟨σ, σ.property, kummerCoeffIncl_injective K n ?_⟩
  rw [kummerCoeffIncl_kummerCocycle, sub_eq_iff_eq_add, ← Subgroup.smul_def]
  exact hσ

include hn in
/-- **Every character of inertia with values in the `n`-th roots of unity is a multiple of the tame
character** `σ ↦ σ β / β`, written additively, for an `n`-th root `β` of a uniformizer. -/
theorem exists_zsmul_kummerCocycle_eq
    (ψ : Z1 (B.inertiaGroup (AbsoluteGaloisGroup K)) (KummerCoeff K n)) :
    ∃ k : ℤ, ∀ σ : B.inertiaGroup (AbsoluteGaloisGroup K),
      (ψ : B.inertiaGroup (AbsoluteGaloisGroup K) → KummerCoeff K n) σ =
        k • kummerCocycle hβ σ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  -- by Hilbert 90, `ψ σ = σ γ / γ` for a unit `γ`
  obtain ⟨γ, hγ⟩ := exists_smul_sub_eq_kummerCoeffIncl_of_isClosed
    (B.isClosed_inertiaGroup_algEquiv (K := K)) ψ
  have hγn (σ : B.inertiaGroup (AbsoluteGaloisGroup K)) :
      (σ : AbsoluteGaloisGroup K) • n • γ = n • γ :=
    smul_nsmul_eq_self_of_smul_sub_eq_kummerCoeffIncl (hγ σ)
  obtain ⟨k, hk⟩ := B.exists_valuation_eq_zpow_of_forall_mem_inertiaGroup hB hϖ
    (x := ((n • γ).toMul : (SeparableClosure K)ˣ)) (Units.ne_zero _)
    fun σ hσ ↦ unitsCoeff_smul_eq_self_iff.1 (hγn ⟨σ, hσ⟩)
  -- `γ / βᵏ` is a unit at the place whose `n`-th power is fixed by inertia, so it is fixed
  set δ : UnitsCoeff K := γ - k • Additive.ofMul β with hδ
  have hδ1 : B.valuation ((δ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le hn0).1 ?_
    have h0 : B.valuation (algebraMap K _ (ϖ : K)) ≠ 0 := by simpa using hϖ.ne_zero
    have hγv : B.valuation ((γ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ^ n =
        B.valuation (algebraMap K _ (ϖ : K)) ^ k := by simpa using hk
    simp only [hδ, toMul_sub, toMul_zsmul, toMul_ofMul, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, map_div₀, map_zpow₀, div_pow, hγv]
    rw [← zpow_natCast, zpow_comm, zpow_natCast, valuation_root_pow B ha hβ,
      div_self (zpow_ne_zero _ h0)]
  have hδσ (σ : B.inertiaGroup (AbsoluteGaloisGroup K)) :
      (σ : AbsoluteGaloisGroup K) • δ = δ := by
    refine unitsCoeff_smul_eq_self_iff.2 ?_
    refine smul_eq_of_mem_inertiaGroup_of_smul_pow_eq (AbsoluteGaloisGroup K) B σ.property
      (by simpa using (B.valuation_eq_one_iff (n : B)).1 hn) hδ1 ?_
    have hβσ : (σ : AbsoluteGaloisGroup K) • n • (Additive.ofMul β : UnitsCoeff K) =
        n • Additive.ofMul β := smul_nsmul_eq_self_of_smul_sub_eq_kummerCoeffIncl
          (kummerCoeffIncl_kummerCocycle hβ σ).symm
    have h : (σ : AbsoluteGaloisGroup K) • n • δ = n • δ := by
      have hk' : n • k • (Additive.ofMul β : UnitsCoeff K) = k • n • Additive.ofMul β := by
        rw [← natCast_zsmul, ← natCast_zsmul, zsmul_comm]
      rw [hδ, nsmul_sub, smul_sub, hγn, hk', smul_comm _ k, hβσ]
    simpa using unitsCoeff_smul_eq_self_iff.1 h
  refine ⟨k, fun σ ↦ kummerCoeffIncl_injective K n ?_⟩
  have h := hδσ σ
  rw [hδ, smul_sub, sub_eq_sub_iff_sub_eq_sub, hγ, smul_comm, ← zsmul_sub] at h
  rw [h, map_zsmul, kummerCoeffIncl_kummerCocycle]

end TameCharacter

end ValuationSubring
