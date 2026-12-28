/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaField
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology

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

variable {K : Type*} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {B : ValuationSubring (SeparableClosure K)}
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

/-- The value of `σ • x` in `Kˢ`, for a unit `x`. -/
private theorem coe_toMul_smul (σ : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    (((σ • x).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      σ ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) := by
  rw [Additive.toMul_smul, AlgEquiv.smul_units_def]
  -- the value of `Units.map σ x` is `σ x`
  rfl

private theorem smul_eq_self_iff {σ : AbsoluteGaloisGroup K} {x : UnitsCoeff K} :
    σ • x = x ↔ σ ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = x.toMul := by
  rw [← coe_toMul_smul, Units.val_inj, Additive.toMul.injective.eq_iff]

private theorem valuation_kummerCoeffIncl {n : ℕ} [NeZero n] (ζ : KummerCoeff K n) :
    B.valuation (((kummerCoeffIncl K n ζ).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      1 := by
  rw [toMul_kummerCoeffIncl]
  exact B.valuation.map_eq_one_of_pow_eq_one (NeZero.ne n)
    ((mem_rootsOfUnity' n _).1 ζ.toMul.property)

/-- **Hilbert 90** for a cocycle with values in the roots of unity on a closed subgroup. -/
private theorem exists_smul_sub_eq_kummerCoeffIncl {n : ℕ} {I : Subgroup (AbsoluteGaloisGroup K)}
    (hI : IsClosed (I : Set (AbsoluteGaloisGroup K))) (ψ : Z1 I (KummerCoeff K n)) :
    ∃ γ : UnitsCoeff K, ∀ σ : I, (σ : AbsoluteGaloisGroup K) • γ - γ =
      kummerCoeffIncl K n ((ψ : I → KummerCoeff K n) σ) := by
  have := subsingleton_H1_unitsCoeff_of_isClosed K I hI
  let c := cocyclesMap1 I (KummerCoeff K n) I (UnitsCoeff K) (ContinuousMonoidHom.id I)
    (kummerCoeffIncl K n) continuous_of_discreteTopology
    (fun σ ↦ kummerCoeffIncl_equivariant K n σ) ψ
  have h : (c : I → UnitsCoeff K) ∈ B1 I (UnitsCoeff K) :=
    H1pi_eq_zero_iff.1 (Subsingleton.elim (c : H1 I (UnitsCoeff K)) 0)
  rw [← range_d0] at h
  obtain ⟨γ, hγ⟩ := AddMonoidHom.mem_range.1 h
  exact ⟨γ, fun σ ↦ (d0_apply γ σ).symm.trans <| (congrFun hγ σ).trans <|
    cocyclesMap1_apply _ _ _ _ _ _ _ _ _ _⟩

variable {n : ℕ} (hn : IsUnit (n : B)) {a : Kˣ} (ha : (a : K) = ϖ) {β : (SeparableClosure K)ˣ}
  (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)

omit [IsDiscreteValuationRing O] in
include ha hβ in
private theorem valuation_root_pow :
    B.valuation (β : SeparableClosure K) ^ n = B.valuation (algebraMap K _ (ϖ : K)) := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, hβ, ← ha]
  -- the value of `Units.map f a` is `f a`
  rfl

include hB hϖ ha

/-- **Inertia acts transitively on the `n`-th roots of a uniformizer**: for an `n`-th root `β`,
every `n`-th root of unity is `σ β / β` for some `σ` in the inertia group. In particular the tame
character is surjective when `n` is invertible at the place. -/
theorem exists_mem_inertiaGroup_kummerCocycle_eq (ζ : KummerCoeff K n) :
    ∃ σ ∈ B.inertiaGroup (AbsoluteGaloisGroup K), kummerCocycle hβ σ = ζ := by
  have h0 : 0 < B.valuation (algebraMap K _ (ϖ : K)) :=
    pos_iff_ne_zero.2 (by simpa using hϖ.ne_zero)
  have h1 := (valuation_algebraMap_lt_one_of_not_isUnit hB hϖ.not_isUnit).ne
  have hβv := valuation_root_pow (B := B) ha hβ
  have : NeZero n := ⟨by rintro rfl; exact h1 (by rw [← hβv, pow_zero])⟩
  -- `S` is the set of the `σ β / β`, and `P` the product of the `ξ β` for `ξ ∈ S`
  let S : Set (KummerCoeff K n) := Set.range fun σ : B.inertiaGroup (AbsoluteGaloisGroup K) ↦
    kummerCocycle hβ σ
  have : Finite S := inferInstance
  let _ : Fintype S := Fintype.ofFinite S
  let P : UnitsCoeff K := ∑ ξ : S, (kummerCoeffIncl K n ξ + Additive.ofMul β)
  have hP (σ : AbsoluteGaloisGroup K) (hσ : σ ∈ B.inertiaGroup (AbsoluteGaloisGroup K)) :
      σ • P = P := by
    let f : S → S := fun ξ ↦ ⟨σ • ξ + kummerCocycle hβ σ, by
      obtain ⟨τ, hτ⟩ := ξ.property
      refine ⟨⟨σ, hσ⟩ * τ, ?_⟩
      rw [← hτ]
      exact (mem_Z1_iff.1 (kummerCocycle_mem_Z1 hβ)).2 σ τ⟩
    have hf : Function.Bijective f := Finite.injective_iff_bijective.1 fun ξ ξ' h ↦
      Subtype.ext (smul_left_cancel σ (add_right_cancel (congrArg Subtype.val h)))
    rw [Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun ξ _ ↦ ?_)
      (hf.sum_comp fun ξ : S ↦ kummerCoeffIncl K n ξ + (Additive.ofMul β : UnitsCoeff K))
    rw [map_add, kummerCoeffIncl_kummerCocycle, kummerCoeffIncl_equivariant, smul_add]
    abel
  have hPv : B.valuation ((P.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      B.valuation (β : SeparableClosure K) ^ Nat.card S := by
    simp only [P, toMul_sum, toMul_add, toMul_ofMul, Units.coe_prod, Units.val_mul, map_prod,
      map_mul, valuation_kummerCoeffIncl, one_mul, Finset.prod_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := exists_valuation_eq_zpow_of_forall_mem_inertiaGroup hB hϖ
    (x := (P.toMul : (SeparableClosure K)ˣ)) (Units.ne_zero _)
    fun σ hσ ↦ smul_eq_self_iff.1 (hP σ hσ)
  have hkn : (Nat.card S : ℤ) = k * n := by
    refine zpow_right_injective₀ h0 h1 ?_
    simp only [zpow_mul, ← hk, zpow_natCast, hPv]
    rw [← hβv, ← pow_mul, ← pow_mul, mul_comm]
  -- so `S` has at least `n` elements, and there are at most `n` roots of unity
  have hle : Nat.card (KummerCoeff K n) ≤ Nat.card S := by
    have : Nonempty S := ⟨⟨_, 1, rfl⟩⟩
    exact (card_rootsOfUnity _ n).trans (Nat.le_of_dvd Nat.card_pos
      (Int.natCast_dvd_natCast.1 (hkn ▸ dvd_mul_left _ _)))
  obtain ⟨σ, hσ⟩ := (Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
    ((Set.ncard_univ _).trans_le hle)).ge (Set.mem_univ ζ)
  exact ⟨σ, σ.property, hσ⟩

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
  obtain ⟨γ, hγ⟩ := exists_smul_sub_eq_kummerCoeffIncl
    (B.isClosed_inertiaGroup_algEquiv (K := K)) ψ
  have hγn (σ : B.inertiaGroup (AbsoluteGaloisGroup K)) :
      (σ : AbsoluteGaloisGroup K) • n • γ = n • γ := by
    rw [← sub_eq_zero, smul_comm, ← nsmul_sub, hγ, ← map_nsmul,
      ZModModule.char_nsmul_eq_zero, map_zero]
  obtain ⟨k, hk⟩ := exists_valuation_eq_zpow_of_forall_mem_inertiaGroup hB hϖ
    (x := ((n • γ).toMul : (SeparableClosure K)ˣ)) (Units.ne_zero _)
    fun σ hσ ↦ smul_eq_self_iff.1 (hγn ⟨σ, hσ⟩)
  -- `γ / βᵏ` is a unit at the place whose `n`-th power is fixed by inertia, so it is fixed
  set δ : UnitsCoeff K := γ - k • Additive.ofMul β with hδ
  have hδ1 : B.valuation ((δ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le hn0).1 ?_
    have h0 : B.valuation (algebraMap K _ (ϖ : K)) ≠ 0 := by simpa using hϖ.ne_zero
    have hγv : B.valuation ((γ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ^ n =
        B.valuation (algebraMap K _ (ϖ : K)) ^ k := by simpa using hk
    simp only [hδ, toMul_sub, toMul_zsmul, toMul_ofMul, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, map_div₀, map_zpow₀, div_pow, hγv]
    rw [← zpow_natCast, zpow_comm, zpow_natCast, valuation_root_pow ha hβ,
      div_self (zpow_ne_zero _ h0)]
  have hδσ (σ : B.inertiaGroup (AbsoluteGaloisGroup K)) :
      (σ : AbsoluteGaloisGroup K) • δ = δ := by
    refine smul_eq_self_iff.2 ?_
    refine smul_eq_of_mem_inertiaGroup_of_smul_pow_eq (AbsoluteGaloisGroup K) B σ.property
      (by simpa using (B.valuation_eq_one_iff (n : B)).1 hn) hδ1 ?_
    have hβσ : (σ : AbsoluteGaloisGroup K) • n • (Additive.ofMul β : UnitsCoeff K) =
        n • Additive.ofMul β := by
      rw [← sub_eq_zero, smul_comm, ← nsmul_sub, ← kummerCoeffIncl_kummerCocycle hβ, ← map_nsmul,
        ZModModule.char_nsmul_eq_zero, map_zero]
    have h : (σ : AbsoluteGaloisGroup K) • n • δ = n • δ := by
      have hk' : n • k • (Additive.ofMul β : UnitsCoeff K) = k • n • Additive.ofMul β := by
        rw [← natCast_zsmul, ← natCast_zsmul, zsmul_comm]
      rw [hδ, nsmul_sub, smul_sub, hγn, hk', smul_comm _ k, hβσ]
    simpa using smul_eq_self_iff.1 h
  refine ⟨k, fun σ ↦ kummerCoeffIncl_injective K n ?_⟩
  have h := hδσ σ
  rw [hδ, smul_sub, sub_eq_sub_iff_sub_eq_sub, hγ, smul_comm, ← zsmul_sub] at h
  rw [h, map_zsmul, kummerCoeffIncl_kummerCocycle]

end TameCharacter

end ValuationSubring
