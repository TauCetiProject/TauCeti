/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Annihilator
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.AdicCompletion
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Card.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup
import TauCeti.RingTheory.Valuation.ResidueCharacteristic
import TauCeti.Topology.Algebra.GroupAction.InternalHom.FixedPoints

/-!
# The order of `H¹` of a decomposition group with coefficients prime to the place

Let `K` be a number field, `Ω` an algebraically closed normal extension of `K`,
`e : Ω →+* ℚ_pᵃˡᵍ` an embedding, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces, above the
place `v` of `K` induced by `e`. Let `M` be a finite discrete module over the decomposition group
`D_A ≤ Gal(Ω/K)`, killed by an integer `n` prime to `p`. Then

```text
#H¹(D_A, M) = #H⁰(D_A, M) · #H⁰(D_A, Hom(M, μₙ(Ω))),
#H¹(D_A, M) ≤ #H⁰(D_A, M) · #ker(γ - 1)   for every γ in the inertia group I_A.
```

These are the local Euler characteristic formula and local duality at a place of `Ω` where the
coefficients are prime to the residue characteristic, and the bound of the dual invariants by a
single element of inertia; when `M` is tamely ramified, `γ` can be taken to be a tame generator, and
the bound controls the classes of `G_K` restricted to `D_A` through the action of one element.
When `M` is moreover a module over a local ring `O`, on which `D_A` acts `O`-linearly, orders are
powers of the order of the residue field with exponent the length
(`TauCeti.natCard_eq_pow_length_toNat`), so both the equality and the bound on orders become
statements on lengths (`TauCeti.length_eq_add_of_natCard_eq_mul`,
`TauCeti.length_le_length_add_length_of_natCard_le_mul`), with `H⁰(D_A, Hom(M, μₙ(Ω)))` carrying
the domain `O`-module structure `TauCeti.InternalHom.fixedPointsDomainModule`:

```text
length_O H¹(D_A, M) = length_O H⁰(D_A, M) + length_O H⁰(D_A, Hom(M, μₙ(Ω))),
length_O H¹(D_A, M) ≤ length_O H⁰(D_A, M) + length_O ker(γ - 1)   for every γ in I_A.
```

The equality is transported from the completion `K_v`
(`TauCeti.ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom`) along the
isomorphism of topological groups `G_{K_v} ≃ D_A`
(`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`). The roots of unity
correspond through the embedding `Ω → K_vᵃˡᵍ` that this isomorphism intertwines: both `μₙ(Ω)` and
`μₙ(K_vˢᵉᵖ)` map bijectively onto `μₙ(K_vᵃˡᵍ)`, each having `n` elements. The residue
characteristic of `A` is `p`, so `n` is a unit at `A` and an element of `I_A` fixes `μₙ(Ω)`
(`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one`, applied at `A` itself). Hence the
equivariant homomorphisms `M → μₙ(Ω)` are bounded by `#ker(γ - 1)`
(`TauCeti.InternalHom.natCard_fixedPoints_le_natCard_ker`).

For the algebraic closure of `K`, every place `A` above `v` is of the form `e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`), so the statements hold at
every place of `Kᵃˡᵍ` above `v` for `n` prime to `p`.

## Main results

* `TauCeti.PadicAlgCl.natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom`
  and its namesake in the namespace `ValuationSubring.LiesOver`, at any place of `Kᵃˡᵍ` above `v`:
  `#H¹(D_A, M) = #H⁰(D_A, M) · #H⁰(D_A, Hom(M, μₙ))`.
* `TauCeti.PadicAlgCl.natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker` and
  `ValuationSubring.LiesOver.natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker`:
  `#H¹(D_A, M) ≤ #H⁰(D_A, M) · #ker(γ - 1)` for `γ ∈ I_A`.
* `TauCeti.PadicAlgCl.length_H1_decompositionSubgroup_eq_length_H0_add_length_H0_internalHom`
  and its `ValuationSubring.LiesOver` counterpart:
  `length_O H¹(D_A, M) = length_O H⁰(D_A, M) + length_O H⁰(D_A, Hom(M, μₙ))`.
* `TauCeti.PadicAlgCl.length_H1_decompositionSubgroup_le_length_invariants_add_length_ker` and
  `ValuationSubring.LiesOver.length_H1_decompositionSubgroup_le_length_invariants_add_length_ker`:
  `length_O H¹(D_A, M) ≤ length_O H⁰(D_A, M) + length_O ker(γ - 1)` for `γ ∈ I_A`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.6) and
  (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Theorems 2.1 and 2.8.

## Provenance

The length bound is that of `New.Selmer.length_localCocycles_le` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh/src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean`, Apache 2.0, Copyright 2026
Anthropic, PBC), stated here for the cohomology of the decomposition group rather than for its
modules of cocycles, and proved from the local Euler characteristic formula and local duality.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

local notation "D" =>
  ValuationSubring.decompositionSubgroup K
    (ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e)

/-- The isomorphism `G_{K_v} ≃ D_A`, read on the absolute Galois group `AbsoluteGaloisGroup K_v`
of the separable closure, at which the local cohomology is stated. -/
private abbrev absoluteGaloisGroupEquiv : AbsoluteGaloisGroup Kᵥ ≃ₜ* D :=
  (absoluteGaloisGroupRestrictEquiv Kᵥ).symm.trans
    (absoluteGaloisGroupEquivDecompositionSubgroup K e)

/-- The `n`-th roots of unity of `K_vˢᵉᵖ` and of `Ω` correspond through `K_vᵃˡᵍ`. -/
private def kummerCoeffEquivRootsOfUnity {n : ℕ} [NeZero n] :
    KummerCoeff Kᵥ n ≃+ Additive (rootsOfUnity n Ω) :=
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Kᵥ := charZero_of_injective_algebraMap (algebraMap K Kᵥ).injective
  have : NeZero (n : Kᵥ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  MulEquiv.toAdditive <|
    (rootsOfUnityEquivOfPrimitiveRoots
      (algebraMap (SeparableClosure Kᵥ) (AlgebraicClosure Kᵥ)).injective
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty _ n)).trans
    (rootsOfUnityEquivOfPrimitiveRoots (toAlgebraicClosureAdicCompletion K e).injective
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty _ n)).symm

omit [Normal K Ω] in
/-- In `K_vᵃˡᵍ`, the image of a root of unity of `K_vˢᵉᵖ` and the image of the corresponding root
of unity of `Ω` agree. -/
private theorem toAlgebraicClosureAdicCompletion_kummerCoeffEquivRootsOfUnity {n : ℕ} [NeZero n]
    (y : KummerCoeff Kᵥ n) :
    toAlgebraicClosureAdicCompletion K e
        ((((kummerCoeffEquivRootsOfUnity K e y).toMul : rootsOfUnity n Ω) : Ωˣ) : Ω) =
      ((((y.toMul : rootsOfUnity n (SeparableClosure Kᵥ)) : (SeparableClosure Kᵥ)ˣ) :
        SeparableClosure Kᵥ) : AlgebraicClosure Kᵥ) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Kᵥ := charZero_of_injective_algebraMap (algebraMap K Kᵥ).injective
  -- Unfolded, the correspondence is `y ↦ g⁻¹ (f y)` for the two maps `f`, `g` into `μₙ(K_vᵃˡᵍ)`
  simp only [kummerCoeffEquivRootsOfUnity, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    MulEquiv.trans_apply]
  exact (rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (toAlgebraicClosureAdicCompletion K e).injective
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty _ n) _).trans
      (val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe _ _ _)

/-- The correspondence of roots of unity is equivariant along `G_{K_v} ≃ D_A`. -/
private theorem kummerCoeffEquivRootsOfUnity_smul {n : ℕ} [NeZero n] (τ : AbsoluteGaloisGroup Kᵥ)
    (y : KummerCoeff Kᵥ n) :
    kummerCoeffEquivRootsOfUnity K e (τ • y) =
      absoluteGaloisGroupEquiv K e τ • kummerCoeffEquivRootsOfUnity K e y := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext
    ((toAlgebraicClosureAdicCompletion K e).injective ?_)))
  set σ := (absoluteGaloisGroupRestrictEquiv Kᵥ).symm τ with hσ
  have h := toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e
    σ ((((kummerCoeffEquivRootsOfUnity K e y).toMul : rootsOfUnity n Ω) : Ωˣ) : Ω)
  rw [toAlgebraicClosureAdicCompletion_kummerCoeffEquivRootsOfUnity] at h
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    toAlgebraicClosureAdicCompletion_kummerCoeffEquivRootsOfUnity]
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass] at h ⊢
  rw [← absoluteGaloisGroupRestrictEquiv_symm_apply_coe, ← h, absoluteGaloisGroupEquiv,
    ContinuousMulEquiv.trans_apply]
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, Subgroup.smul_def,
    AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
  rw [← hσ]

variable {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroup K) M]
  [ContinuousSMul (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroup K) M]
  [Finite M]
  {n : ℕ}

/-- **The order of `H¹` of a decomposition group with coefficients prime to the place.** For a
finite discrete `D_A`-module `M` killed by `n` with `p ∤ n`,
`#H¹(D_A, M) = #H⁰(D_A, M) · #H⁰(D_A, Hom(M, μₙ(Ω)))`. -/
theorem natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) :
    Nat.card (H1 D M) = Nat.card (H0 D M) *
      Nat.card (H0 D (InternalHom D M (Additive (rootsOfUnity n Ω)))) := by
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  set ψ := absoluteGaloisGroupEquiv K e
  -- Make `M` a `G_{K_v}`-module through `ψ`, and compare all three groups across `ψ`.
  let : DistribMulAction (AbsoluteGaloisGroup Kᵥ) M :=
    DistribMulAction.compHom M (ψ : AbsoluteGaloisGroup Kᵥ →* D)
  have hact (τ : AbsoluteGaloisGroup Kᵥ) (m : M) : ψ τ • m = τ • m := rfl
  have : ContinuousSMul (AbsoluteGaloisGroup Kᵥ) M := MulAction.continuousSMul_compHom ψ.continuous
  have h1 : Nat.card (H1 D M) = Nat.card (H1 (AbsoluteGaloisGroup Kᵥ) M) :=
    Nat.card_congr (explicitMap1Equiv D M (AbsoluteGaloisGroup Kᵥ) M ψ (AddEquiv.refl M)
      continuous_id continuous_id hact).toEquiv
  have h0 : Nat.card (H0 D M) = Nat.card (H0 (AbsoluteGaloisGroup Kᵥ) M) :=
    Nat.card_congr (Equiv.ofBijective _ (explicitMap0_bijective D M
      (ψ : AbsoluteGaloisGroup Kᵥ →* D) ψ.surjective (AddMonoidHom.id M) Function.bijective_id
      hact))
  rw [h1, h0, InternalHom.natCard_fixedPoints_eq_of_surjective
      (φ := (ψ : AbsoluteGaloisGroup Kᵥ →* D)) ψ.surjective hact
      (kummerCoeffEquivRootsOfUnity K e) (kummerCoeffEquivRootsOfUnity_smul K e)]
  exact ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom p M hpn hM

/-- **The order of `H¹` of a decomposition group is bounded by one element of inertia.** For a
finite discrete `D_A`-module `M` killed by `n` with `p ∤ n` and any `γ` in the inertia group `I_A`,
`#H¹(D_A, M) ≤ #H⁰(D_A, M) · #ker(γ - 1)`. -/
theorem natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) {γ : D}
    (hγ : γ ∈ ((PadicAlgCl.integerValuationSubring p).comap e).inertiaSubgroup K) :
    Nat.card (H1 D M) ≤
      Nat.card (H0 D M) * Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker := by
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  have : CharZero Kᵥ := charZero_of_injective_algebraMap (algebraMap K Kᵥ).injective
  have hn : (n : Kᵥ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom K e hpn hM]
  -- `γ` lies in the inertia group of `A` in `Gal(Ω/K)`, and `n` is a unit at `A` since the residue
  -- characteristic of `A` is `p`, so `γ` fixes `μₙ(Ω)`.
  have hγA : (γ : Ω ≃ₐ[K] Ω) ∈
      ((PadicAlgCl.integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω) :=
    ((PadicAlgCl.integerValuationSubring p).comap e).inertiaGroup_algEquiv_eq_map_inertiaSubgroup.ge
      ⟨γ, hγ, rfl⟩
  have : CharP (IsLocalRing.ResidueField ((PadicAlgCl.integerValuationSubring p).comap e)) p :=
    (IsLocalRing.charP_residueField_iff Fact.out).mpr
      ((ValuationSubring.valuation_lt_one_iff _ _).mpr (by
        simpa using ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one p e))
  have hnA : ((PadicAlgCl.integerValuationSubring p).comap e).valuation n = 1 := by
    rwa [ValuationSubring.valuation_natCast_eq_one_iff, ringChar.eq _ p]
  have hγμ (y : Additive (rootsOfUnity n Ω)) : γ • y = y := by
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, Subgroup.smul_def,
      AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
    exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one _ _ hγA hnA
      ((mem_rootsOfUnity' n _).mp y.toMul.property)
  exact Nat.mul_le_mul_left _ (InternalHom.natCard_fixedPoints_le_natCard_ker
    ((kummerCoeffEquivRootsOfUnity K e).symm.trans (kummerCoeffAddEquivZMod hn.isUnit)) hγμ)

/-- **The length equality for `H¹` of a decomposition group with coefficients prime to the
place.** Let `M` be a finite discrete `D_A`-module over a commutative local ring `O` (with
`O`-linear `D_A`-action), killed by `n` with `p ∤ n`. Then
`length_O H¹(D_A, M) = length_O H⁰(D_A, M) + length_O H⁰(D_A, Hom(M, μₙ(Ω)))`, where the dual
invariants carry the domain `O`-module structure `InternalHom.fixedPointsDomainModule`. -/
theorem length_H1_decompositionSubgroup_eq_length_H0_add_length_H0_internalHom (O : Type*)
    [CommRing O] [IsLocalRing O] [Module O M] [SMulCommClass D O M] [ContinuousConstSMul O M]
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) :
    letI := InternalHom.fixedPointsDomainModule O D M (N := Additive (rootsOfUnity n Ω))
    Module.length O (H1 D M) =
      Module.length O (H0 D M) +
        Module.length O (H0 D (InternalHom D M (Additive (rootsOfUnity n Ω)))) := by
  let := InternalHom.fixedPointsDomainModule O D M (N := Additive (rootsOfUnity n Ω))
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  exact length_eq_add_of_natCard_eq_mul
    (natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom K e hpn hM)

/-- **The length of `H¹` of a decomposition group with coefficients prime to the place.** Let `M`
be moreover a module over a local ring `O`, on which `D_A` acts `O`-linearly. For `M` killed by `n`
with `p ∤ n` and any `γ` in the inertia group `I_A`,
`length_O H¹(D_A, M) ≤ length_O H⁰(D_A, M) + length_O ker(γ - 1)`, where `H⁰(D_A, M) = M^{D_A}` is
the `O`-submodule of invariants. -/
theorem length_H1_decompositionSubgroup_le_length_invariants_add_length_ker (O : Type*)
    [CommRing O] [IsLocalRing O] [Module O M] [SMulCommClass D O M] [ContinuousConstSMul O M]
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) {γ : D}
    (hγ : γ ∈ ((PadicAlgCl.integerValuationSubring p).comap e).inertiaSubgroup K) :
    Module.length O (H1 D M) ≤
      Module.length O (Representation.ofDistribMulAction O D M).invariants +
        Module.length O (LinearMap.ker (DistribSMul.toLinearMap O M γ - LinearMap.id)) := by
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  have : Finite (H1 D M) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom K e hpn hM]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  refine TauCeti.length_le_length_add_length_of_natCard_le_mul ?_
  -- The invariants and the kernel are the same subsets of `M` as `H⁰` and `ker(γ - 1)`.
  have h0 : Nat.card (H0 D M) = Nat.card (Representation.ofDistribMulAction O D M).invariants :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ by
      simp [H0, FixedPoints.mem_addSubgroup, Representation.mem_invariants])
  have hker : Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker =
      Nat.card (LinearMap.ker (DistribSMul.toLinearMap O M γ - LinearMap.id)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ by simp)
  rw [← h0, ← hker]
  exact natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker K e hpn hM hγ

end TauCeti.PadicAlgCl

namespace ValuationSubring.LiesOver

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {A : ValuationSubring (AlgebraicClosure K)} (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (A.decompositionSubgroup K) M]
  [ContinuousSMul (A.decompositionSubgroup K) M] [Finite M] {n : ℕ}

/-- **The order of `H¹` at a place prime to the coefficients.** For a place `A` of `Kᵃˡᵍ` above a
finite place `v` of `K` above `p`, and a finite discrete `D_A`-module `M` killed by `n` with
`p ∤ n`, `#H¹(D_A, M) = #H⁰(D_A, M) · #H⁰(D_A, Hom(M, μₙ))`. -/
theorem natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom
    (hA : A.LiesOver v) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hpn : ¬ p ∣ n)
    (hM : ∀ x : M, n • x = 0) :
    Nat.card (H1 (A.decompositionSubgroup K) M) = Nat.card (H0 (A.decompositionSubgroup K) M) *
      Nat.card (H0 (A.decompositionSubgroup K)
        (InternalHom (A.decompositionSubgroup K) M
          (Additive (rootsOfUnity n (AlgebraicClosure K))))) := by
  obtain ⟨e, rfl⟩ := hA.exists_comap_integerValuationSubring_eq p hv
  exact PadicAlgCl.natCard_H1_decompositionSubgroup_eq_natCard_H0_mul_natCard_H0_internalHom K e
    hpn hM

/-- **The order of `H¹` at a place prime to the coefficients is bounded by one element of
inertia.** For a place `A` of `Kᵃˡᵍ` above a finite place `v` of `K` above `p`, a finite discrete
`D_A`-module `M` killed by `n` with `p ∤ n`, and any `γ` in the inertia group `I_A`,
`#H¹(D_A, M) ≤ #H⁰(D_A, M) · #ker(γ - 1)`. -/
theorem natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker
    (hA : A.LiesOver v) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hpn : ¬ p ∣ n)
    (hM : ∀ x : M, n • x = 0) {γ : A.decompositionSubgroup K} (hγ : γ ∈ A.inertiaSubgroup K) :
    Nat.card (H1 (A.decompositionSubgroup K) M) ≤ Nat.card (H0 (A.decompositionSubgroup K) M) *
      Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker := by
  obtain ⟨e, rfl⟩ := hA.exists_comap_integerValuationSubring_eq p hv
  exact PadicAlgCl.natCard_H1_decompositionSubgroup_le_natCard_H0_mul_natCard_ker K e hpn hM hγ

/-- **The length equality for `H¹` at a place prime to the coefficients.** Let `M` be a finite
discrete `D_A`-module over a commutative local ring `O` (with `O`-linear `D_A`-action). For a place
`A` of `Kᵃˡᵍ` above a finite place `v` of `K` above `p` and `M` killed by `n` with `p ∤ n`,
`length_O H¹(D_A, M) = length_O H⁰(D_A, M) + length_O H⁰(D_A, Hom(M, μₙ))`, where the dual
invariants carry the domain `O`-module structure `InternalHom.fixedPointsDomainModule`. -/
theorem length_H1_decompositionSubgroup_eq_length_H0_add_length_H0_internalHom (O : Type*)
    [CommRing O] [IsLocalRing O] [Module O M]
    [SMulCommClass (A.decompositionSubgroup K) O M] [ContinuousConstSMul O M]
    (hA : A.LiesOver v) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hpn : ¬ p ∣ n)
    (hM : ∀ x : M, n • x = 0) :
    letI := InternalHom.fixedPointsDomainModule O (A.decompositionSubgroup K) M
      (N := Additive (rootsOfUnity n (AlgebraicClosure K)))
    Module.length O (H1 (A.decompositionSubgroup K) M) =
      Module.length O (H0 (A.decompositionSubgroup K) M) +
        Module.length O (H0 (A.decompositionSubgroup K)
          (InternalHom (A.decompositionSubgroup K) M
            (Additive (rootsOfUnity n (AlgebraicClosure K))))) := by
  obtain ⟨e, rfl⟩ := hA.exists_comap_integerValuationSubring_eq p hv
  exact PadicAlgCl.length_H1_decompositionSubgroup_eq_length_H0_add_length_H0_internalHom K e O
    hpn hM

/-- **The length of `H¹` at a place prime to the coefficients.** Let `M` be moreover a module over a
local ring `O`, on which `D_A` acts `O`-linearly. For a place `A` of `Kᵃˡᵍ` above a finite place
`v` of `K` above `p`, `M` killed by `n` with `p ∤ n`, and any `γ` in the inertia group `I_A`,
`length_O H¹(D_A, M) ≤ length_O H⁰(D_A, M) + length_O ker(γ - 1)`, where `H⁰(D_A, M) = M^{D_A}` is
the `O`-submodule of invariants. -/
theorem length_H1_decompositionSubgroup_le_length_invariants_add_length_ker (O : Type*)
    [CommRing O] [IsLocalRing O] [Module O M]
    [SMulCommClass (A.decompositionSubgroup K) O M] [ContinuousConstSMul O M]
    (hA : A.LiesOver v) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hpn : ¬ p ∣ n)
    (hM : ∀ x : M, n • x = 0) {γ : A.decompositionSubgroup K} (hγ : γ ∈ A.inertiaSubgroup K) :
    Module.length O (H1 (A.decompositionSubgroup K) M) ≤
      Module.length O
          (Representation.ofDistribMulAction O (A.decompositionSubgroup K) M).invariants +
        Module.length O (LinearMap.ker (DistribSMul.toLinearMap O M γ - LinearMap.id)) := by
  obtain ⟨e, rfl⟩ := hA.exists_comap_integerValuationSubring_eq p hv
  exact PadicAlgCl.length_H1_decompositionSubgroup_le_length_invariants_add_length_ker K e O hpn hM
    hγ

end ValuationSubring.LiesOver
