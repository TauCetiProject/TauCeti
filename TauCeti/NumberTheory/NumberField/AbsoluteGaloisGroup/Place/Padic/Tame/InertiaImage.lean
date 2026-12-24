/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.InertiaCharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.FieldTheory.Kummer.Continuous
import TauCeti.GroupTheory.Exponent
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Characters of inertia at a place of an algebraic closure, killed by a tame exponent

Let `A` be the place of an algebraic closure `Ω` of a number field given by an embedding
`e : Ω →+* ℚ_pᵃˡᵍ`. A continuous homomorphism from the decomposition group `D_A` to a discrete
group, killed by an exponent `m` prime to `p`, maps the inertia group `I_A` onto a cyclic group,
since it factors through the tame quotient. Hence two such homomorphisms `f` and `κ` are related
on `I_A`: if `κ γ` has order `m` and `κ g = κ γ ^ b`, then `f g = f γ ^ b`. This applies to the
Kummer character `κ` of an `m`-th root of an element of `K`.

## Main results

* `TauCeti.PadicAlgCl.isCyclic_map_inertiaSubgroup`: the image of `I_A` is cyclic.
* `TauCeti.PadicAlgCl.apply_eq_pow_of_mem_inertiaSubgroup`: the relation on `I_A`.
* `TauCeti.PadicAlgCl.apply_eq_pow_of_apply_eq_pow_mul`: the relation for a Kummer character `κ`.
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
    (CharP.prime_ringChar 𝓀[Kᵥ]).coprime_card_of_pow_eq_one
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
      · exact (F'.coe_rangeRestrict _).trans (congrArg F (j.apply_symm_apply g))
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨j τ, (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e
        τ).mp hτ, rfl⟩
  rw [heq]
  exact isCyclic_of_surjective _ (MonoidHom.subgroupMap_surjective R.subtype _)

/-- **Characters of inertia through a Kummer character.** Let `f` and `κ` be continuous
homomorphisms from `D_A` to discrete groups, killed by `m` prime to the residue
characteristic. If `γ, g ∈ I_A`, `κ γ` has order `m` and `κ g = κ γ ^ b`, then `f g = f γ ^ b`: the
image of `I_A` under `(f, κ)` is cyclic. -/
theorem apply_eq_pow_of_mem_inertiaSubgroup {M N : Type*} [Group M] [TopologicalSpace M]
    [DiscreteTopology M] [Group N] [TopologicalSpace N] [DiscreteTopology N]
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

/-- **Characters of inertia through the Kummer character of a root of a uniformizer.** Let `χ` be
a continuous homomorphism from `Gal(Ω/K)` to a discrete group, killed by `m`, prime to the residue
characteristic of the place `A` given by `e`, and `ζ ∈ K` a primitive `m`-th root of unity. If
`γ ∈ I_A` moves an `m`-th root `r ≠ 0` of an element of `K` by `ζ` and `g ∈ I_A` moves it by
`ζ ^ b`, then `χ g = χ γ ^ b`. -/
theorem apply_eq_pow_of_apply_eq_pow_mul {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) {m : ℕ} [NeZero m] (hχm : ∀ g, χ g ^ m = 1)
    (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {γ : Ω ≃ₐ[K] Ω}
    (hγ : γ ∈ ((integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K} {r : Ω}
    (hr0 : r ≠ 0) (hr : r ^ m = algebraMap K Ω π) (hγr : γ r = algebraMap K Ω ζ * r)
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K) {b : ℕ}
    (hgr : (g : Ω ≃ₐ[K] Ω) r = algebraMap K Ω ζ ^ b * r) :
    χ g = χ γ ^ b := by
  have : HasEnoughRootsOfUnity K m := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨γ', hγ', rfl⟩ : ∃ γ' ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K,
      (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype γ' = γ := by
    rwa [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hγ
  let _ : TopologicalSpace (rootsOfUnity m Ω) := ⊥
  have : DiscreteTopology (rootsOfUnity m Ω) := ⟨rfl⟩
  let κ := (kummerCharacterOfPowEq hr0 hr).comp
    (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype
  have hκ (σ) : ((κ σ : Ωˣ) : Ω) = (σ : Ω ≃ₐ[K] Ω) r / r :=
    coe_kummerCharacterOfPowEq_apply _ _ _
  have hκc : Continuous κ := by
    rw [MonoidHom.coe_comp, Subgroup.coe_subtype]
    exact ((kummerCharacterOfPowEq hr0 hr).continuous_of_isOpen_ker
      (isOpen_ker_kummerCharacterOfPowEq hr0 hr)).comp continuous_subtypeVal
  have hγo : orderOf (κ γ') = m := by
    refine (IsPrimitiveRoot.eq_orderOf ?_).symm
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff, hκ,
      ← Subgroup.subtype_apply, hγr, mul_div_cancel_right₀ _ hr0]
    exact hζ.map_of_injective (algebraMap K Ω).injective
  have hb : κ g = κ γ' ^ b := by
    ext
    rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hκ, hκ, hgr,
      mul_div_cancel_right₀ _ hr0, ← Subgroup.subtype_apply, hγr, mul_div_cancel_right₀ _ hr0]
  exact apply_eq_pow_of_mem_inertiaSubgroup K e (f := χ.toMonoidHom.comp
    (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype)
    (by rw [MonoidHom.coe_comp, Subgroup.coe_subtype]
        exact χ.continuous.comp continuous_subtypeVal) hκc
    (fun _ ↦ hχm _) (fun σ ↦ by ext; simp) hp hγ' hg hγo hb

end TauCeti.PadicAlgCl
