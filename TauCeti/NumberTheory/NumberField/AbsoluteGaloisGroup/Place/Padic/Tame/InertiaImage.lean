/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.InertiaCharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

/-!
# Characters of inertia at a place of an algebraic closure, killed by a tame exponent

Let `A` be the place of an algebraic closure `Ω` of a number field given by an embedding
`e : Ω →+* ℚ_pᵃˡᵍ`. A continuous homomorphism from the decomposition group `D_A` to a discrete
group, killed by an exponent `m` prime to `p`, maps the inertia group `I_A` onto a cyclic group,
since it factors through the tame quotient. Hence two such homomorphisms `f` and `κ` are related
on `I_A`: if `κ γ` has order `m` and `κ g = κ γ ^ b`, then `f g = f γ ^ b`.

## Main results

* `Nat.Coprime.card_of_pow_eq_one`: a finite group killed by `m` has order prime to every prime
  not dividing `m`.
* `TauCeti.PadicAlgCl.isCyclic_map_inertiaSubgroup`: the image of `I_A` is cyclic.
* `Subgroup.fst_eq_pow_of_isCyclic`: coordinates in a cyclic group of pairs.
* `TauCeti.PadicAlgCl.apply_eq_pow_of_mem_inertiaSubgroup`: the relation on `I_A`.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- A finite group killed by `m` has order prime to every prime `q ∤ m`. -/
theorem _root_.Nat.Coprime.card_of_pow_eq_one {A : Type*} [Group A] [Finite A] {m q : ℕ}
    (hq : q.Prime) (hm : ∀ a : A, a ^ m = 1) (hqm : ¬ q ∣ m) : (Nat.card A).Coprime q := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun h ↦ hqm ?_)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := A) q h
  rw [← ha]
  exact orderOf_dvd_of_pow_eq_one (hm a)

/-- **The inertia image is cyclic.** A continuous homomorphism from `D_A` to a discrete group,
killed by an exponent `m` prime to the residue characteristic, maps `I_A` onto a cyclic group. -/
theorem isCyclic_map_inertiaSubgroup {A : Type*} [Group A] [TopologicalSpace A]
    [DiscreteTopology A]
    {F : ((integerValuationSubring p).comap e).decompositionSubgroup K →* A}
    (hF : Continuous F) {m : ℕ}
    (hm : ∀ g, F g ^ m = 1) (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m) :
    IsCyclic ((((integerValuationSubring p).comap e).inertiaSubgroup K).map F) := by
  let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  let F' : Field.absoluteGaloisGroup Kᵥ →* A := F.comp j.toMonoidHom
  have hF' : Continuous F' := hF.comp j.continuous
  let R := F'.range
  have : Finite R := by
    have hc : IsCompact (Set.range F') := isCompact_range hF'
    have := hc.finite_of_discrete
    exact this.to_subtype
  let f : Field.absoluteGaloisGroup Kᵥ →* R := F'.rangeRestrict
  have hf : Continuous f := hF'.subtype_mk _
  have hcard : (Nat.card R).Coprime (ringChar 𝓀[Kᵥ]) :=
    Nat.Coprime.card_of_pow_eq_one (CharP.prime_ringChar 𝓀[Kᵥ])
      (fun ⟨_, ⟨τ, rfl⟩⟩ ↦ Subtype.ext (by simpa [F'] using hm (j τ))) hp
  have hcyc := LocalFieldsRamification.isCyclic_map_inertiaSubgroup_of_coprime_card hf hcard
  have heq : (((integerValuationSubring p).comap e).inertiaSubgroup K).map F =
      ((inertiaSubgroup Kᵥ).map f).map R.subtype := by
    ext x
    simp only [Subgroup.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨j.symm g, ?_, ?_⟩
      · rw [mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem]
        simpa [j] using hg
      · change F (j (j.symm g)) = F g
        rw [ContinuousMulEquiv.apply_symm_apply]
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨j τ, (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e
        τ).mp hτ, rfl⟩
  rw [heq]
  exact isCyclic_of_surjective _ (MonoidHom.subgroupMap_surjective R.subtype _)

/-- In a cyclic group `H` of pairs killed by `m`, if the second coordinate of `x` has order `m`
and that of `y` is its `b`-th power, then so is the first coordinate. -/
theorem _root_.Subgroup.fst_eq_pow_of_isCyclic {M N : Type*} [CommGroup M] [CommGroup N]
    {H : Subgroup (M × N)} [IsCyclic H] {m : ℕ} (hm : ∀ x ∈ H, x ^ m = 1) {x y : M × N}
    (hx : x ∈ H) (hy : y ∈ H) (hxo : orderOf x.2 = m) {b : ℕ} (hb : y.2 = x.2 ^ b) :
    y.1 = x.1 ^ b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩)
  have hk' : (g : M × N) ^ k = x := congrArg Subtype.val hk
  have hn' : (g : M × N) ^ n = y := congrArg Subtype.val hn
  have hg1 : (g : M × N) ^ m = 1 := hm _ g.prop
  -- the second coordinate of the generator has order `m`
  have ho : orderOf (g : M × N).2 = m := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (by rw [← Prod.pow_snd, hg1]; rfl)) ?_
    rw [← hxo]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← hk', Prod.pow_snd, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      pow_orderOf_eq_one, one_zpow]
  have hdvd : ((m : ℕ) : ℤ) ∣ n - k * b := by
    rw [← ho, orderOf_dvd_iff_zpow_eq_one, zpow_sub, ← Prod.pow_snd, hn', hb, ← hk',
      Prod.pow_snd, ← zpow_natCast, ← zpow_mul, mul_inv_cancel]
  obtain ⟨c, hc⟩ := hdvd
  have h1 : (g : M × N).1 ^ (n - k * b) = 1 := by
    rw [hc, zpow_mul, zpow_natCast, ← Prod.pow_fst, hg1]
    exact one_zpow c
  rw [← hn', ← hk', Prod.pow_fst, Prod.pow_fst, ← zpow_natCast, ← zpow_mul]
  rw [zpow_sub, mul_inv_eq_one] at h1
  exact h1

/-- **Characters of inertia through a Kummer character.** Let `f` and `κ` be continuous
homomorphisms from `D_A` to discrete commutative groups, killed by `m` prime to the residue
characteristic. If `γ, g ∈ I_A`, `κ γ` has order `m` and `κ g = κ γ ^ b`, then `f g = f γ ^ b`: the
image of `I_A` under `(f, κ)` is cyclic. -/
theorem apply_eq_pow_of_mem_inertiaSubgroup {M N : Type*} [CommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [CommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    {f : ((integerValuationSubring p).comap e).decompositionSubgroup K →* M}
    {κ : ((integerValuationSubring p).comap e).decompositionSubgroup K →* N}
    (hf : Continuous f) (hκ : Continuous κ) {m : ℕ} (hfm : ∀ g, f g ^ m = 1)
    (hκm : ∀ g, κ g ^ m = 1) (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m)
    {γ g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hγ : γ ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K)
    (hg : g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K)
    (hγo : orderOf (κ γ) = m) {b : ℕ} (hb : κ g = κ γ ^ b) : f g = f γ ^ b := by
  let F := f.prod κ
  have hF : Continuous F := hf.prodMk hκ
  have hFm (x) : F x ^ m = 1 := Prod.ext (hfm x) (hκm x)
  have := isCyclic_map_inertiaSubgroup K e hF hFm hp
  exact Subgroup.fst_eq_pow_of_isCyclic (H := (((integerValuationSubring p).comap e).inertiaSubgroup
    K).map F) (fun x ⟨y, _, hy⟩ ↦ hy ▸ hFm y) ⟨γ, hγ, rfl⟩ ⟨g, hg, rfl⟩ hγo hb

end TauCeti.PadicAlgCl
