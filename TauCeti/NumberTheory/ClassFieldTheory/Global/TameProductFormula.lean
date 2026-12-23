/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.InertiaImage
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Symbol
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalFactors
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The tame product formula

Let `L` be a number field containing a primitive `m`-th root of unity `ζ`, `Ω` an algebraic
closure of `L` and `χ` a locally constant character of `Gal(Ω/L)` killed by `m` and trivial at the
complex conjugations of `Ω`, the elements acting as complex conjugation for some embedding
`Ω → ℂ` (there are none if `L` is totally complex). Let `w i` be distinct places of `L` prime to
`m`, with places `A i` of `Ω` above them, arithmetic Frobenius elements `φ i` and inertia elements
`γ i` moving an `m`-th root of a uniformizer by `ζ`. Let `y ∈ Lˣ` be a unit at every `w i`, whose
`m`-th roots are moved by `φ i` by `ζ ^ b i`. If at every other place `χ` is trivial on the
decomposition group, or on the inertia group with `y` a unit there, then
`∑ i, b i • χ (γ i) = 0`.

The proof reads `χ` on the global Artin symbol of `y`, which is trivial, as a product of local
factors. The factors at the real places vanish: the Artin symbol of `-1` there is a complex
conjugation (`TauCeti.ClassFieldTheory.exists_ringHom_complex_mapOfAlgebra_apply_eq_conj`).
Outside the `w i` the factors vanish. At `w i` the local Artin symbol `g` of `y` lies in inertia
and moves an `m`-th root of a uniformizer by `ζ ^ b i`
(`TauCeti.PadicAlgCl.apply_div_eq_apply_div_of_geometricArtinMap_eq`); since `χ` and the Kummer
character of that root map inertia onto a cyclic group, `χ g = χ (γ i) ^ b i`.

## Main results

* `TauCeti.isOpen_ker_kummerCharacterOfPowEq`: Kummer characters are continuous.
* `TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow`: the local factor at a tame place.
* `TauCeti.ClassFieldTheory.lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one`: a character
  trivial at the complex conjugations kills the Artin symbol of `-1` at a real place.
* `TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one`: the product of the local
  factors at a finite set of places, outside which they vanish, is trivial.
* `TauCeti.GaloisRep.tameProductFormula`: the tame product formula.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped Pointwise ValuativeRel IntermediateField ComplexConjugate

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- An element of `K` of valuation `exp (-1)` at `v` is a uniformizer of `K_v`. -/
theorem isUniformizer_unitsMap_algebraMap {π : K} (hπ0 : π ≠ 0)
    (hπ : v.valuation K π = WithZero.exp (-1)) :
    TauCeti.IsUniformizer (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (Units.mk0 π hπ0)) := by
  rw [TauCeti.isUniformizer_def]
  have h := coe_normalizedValuation_unitsMap_algebraMap (K := K) v (Units.mk0 π hπ0)
  rw [Units.val_mk0, hπ, ← WithZero.exp_neg, neg_neg] at h
  exact WithZero.coe_injective h

/-- A unit at `v` of `K` has normalized valuation `1` in `K_v`. -/
theorem normalizedValuation_unitsMap_algebraMap_eq_one {y : Kˣ} (hy : v.valuation K (y : K) = 1) :
    TauCeti.normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom y) = 1 := by
  have h := coe_normalizedValuation_unitsMap_algebraMap (K := K) v y
  rw [hy, inv_one] at h
  exact WithZero.coe_injective h

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- **Kummer characters are continuous**: the Kummer character of an `n`-th root `y` of an element
of `K` has open kernel for the Krull topology, which contains the fixing subgroup of `K⟮y⟯`. -/
theorem isOpen_ker_kummerCharacterOfPowEq {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra.IsIntegral K F] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] {y : F} {a : K}
    (hy0 : y ≠ 0) (hy : y ^ n = algebraMap K F a) :
    IsOpen ((kummerCharacterOfPowEq hy0 hy).ker : Set (F ≃ₐ[K] F)) := by
  have : FiniteDimensional K K⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) (IntermediateField.fixingSubgroup_isOpen K⟮y⟯)
  have hσy : σ y = y := hσ ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  rw [MonoidHom.mem_ker]
  ext
  rw [coe_kummerCharacterOfPowEq_apply, hσy, div_self hy0]
  rfl

end TauCeti

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- The global Artin symbol of an idele concentrated at the place of `e`, read by a character
`χ` of `Gal(Ω/K)`, is `χ` at the image in `D_A` of any representative of the local symbol. -/
theorem lift_finiteIdeleArtinMap_eq_of_geometricArtinMap_eq {G : Type*} [CommGroup G]
    [TopologicalSpace G] [T1Space G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)
    (z : (Kᵥ)ˣ) {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ z) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (ClassFieldTheory.finiteIdeleArtinMap K
          (FiniteAdeleRing.unitsOfAdicCompletion K _ z)) =
      χ (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) := by
  rw [lift_finiteIdeleArtinMap_unitsOfAdicCompletion K e _ ψ z, geometricArtinMapAt_eq_mk K e hτ,
    TopologicalAbelianization.lift_mk]
  change χ (ψ.symm.autCongrContinuousMulEquiv (ψ.autCongrContinuousMulEquiv _)) = _
  rw [AlgEquiv.autCongrContinuousMulEquiv_apply, AlgEquiv.autCongrContinuousMulEquiv_apply]
  congr 1
  ext x
  simp [AlgEquiv.autCongr_apply]

omit [Normal K Ω] [IsAlgClosed Ω] in
/-- An arithmetic Frobenius for `Nat.card (𝓞 K ⧸ v)` at the place `A` of `Ω` given by `e` lies in
`D_A` and raises residues to the power `Nat.card 𝓀[K_v]`. -/
theorem exists_residue_smul_eq_pow_of_isFrob {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ) :
    ∃ h : φ ∈ ((integerValuationSubring p).comap e).decompositionSubgroup K,
      ∀ x : (integerValuationSubring p).comap e, IsLocalRing.residue _
        ((⟨φ, h⟩ : ((integerValuationSubring p).comap e).decompositionSubgroup K) • x) =
          IsLocalRing.residue _ x ^ Nat.card 𝓀[Kᵥ] := by
  rw [ValuationSubring.isFrob_iff] at hφ
  obtain ⟨hdec, hres⟩ := hφ
  refine ⟨MulAction.mem_stabilizer_iff.mpr
    ((ValuationSubring.mem_decompositionGroup_iff _ _).mp hdec), fun x ↦ ?_⟩
  rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  exact (ValuationSubring.residue_smul_eq_pow_iff _ _ x _).mpr (hres x x.prop)

/-- **The local Artin symbol of a unit on a root of a uniformizer.** At the place `A` of `Ω` given
by `e`, over `v` prime to `m`, let `r` be an `m`-th root of a uniformizer `π ∈ K` and `s` an
`m`-th root of a `v`-unit `y ∈ K` that an arithmetic Frobenius `φ` moves by `c`. Then the image in
`D_A` of a representative `τ` of the local Artin symbol of `y` moves `r` by `c`. -/
theorem apply_eq_mul_of_geometricArtinMap_eq {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity Kᵥ m]
    (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m) {π : K} (hπ0 : π ≠ 0)
    (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1)) {r : Ω}
    (hr : r ^ m = algebraMap K Ω π) {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ)
    (y : Kˣ) (hy : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K (y : K) = 1) {s : Ω}
    (hs : s ^ m = algebraMap K Ω y) {c : Ω} (hφs : φ • s = c * s)
    {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ (Units.map (algebraMap K Kᵥ).toMonoidHom y)) :
    (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) r = c * r := by
  have hrᵥ : toAlgebraicClosureAdicCompletion K e r ^ m = algebraMap Kᵥ (AlgebraicClosure Kᵥ)
      (Units.map (algebraMap K Kᵥ).toMonoidHom (Units.mk0 π hπ0) : Kᵥ) := by
    rw [← map_pow, hr, AlgHom.commutes, IsScalarTower.algebraMap_apply K Kᵥ]
    rfl
  have hsᵥ : toAlgebraicClosureAdicCompletion K e s ^ m =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) (Units.map (algebraMap K Kᵥ).toMonoidHom y : Kᵥ) := by
    rw [← map_pow, hs, AlgHom.commutes, IsScalarTower.algebraMap_apply K Kᵥ]
    rfl
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m), eq_comm, map_eq_zero] at hr
    exact hπ0 hr
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m), eq_comm, map_eq_zero] at hs
    exact y.ne_zero hs
  obtain ⟨hdec, hφ'⟩ := exists_residue_smul_eq_pow_of_isFrob K e hφ
  have h := apply_div_eq_apply_div_of_geometricArtinMap_eq K e hp
    (HeightOneSpectrum.isUniformizer_unitsMap_algebraMap _ hπ0 hπ)
    (HeightOneSpectrum.normalizedValuation_unitsMap_algebraMap_eq_one _ hy) hrᵥ hsᵥ hφ' hτ
  have hφs' : ((⟨φ, hdec⟩ : ((integerValuationSubring p).comap e).decompositionSubgroup K) :
      Ω ≃ₐ[K] Ω) s = c * s := hφs
  rw [hφs', map_mul, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hs0),
    div_eq_iff ((map_ne_zero _).mpr hr0), ← map_mul] at h
  exact (toAlgebraicClosureAdicCompletion K e).injective h

/-- **Characters of inertia through the Kummer character of a root of a uniformizer.** Let `χ` be
a continuous character of `Gal(Ω/K)` with discrete values killed by `m`, prime to the residue
characteristic of the place `A` given by `e`, and `ζ ∈ K` a primitive `m`-th root of unity. If
`γ ∈ I_A` moves an `m`-th root `r ≠ 0` of an element of `K` by `ζ` and `g ∈ I_A` moves it by
`ζ ^ b`, then `χ g = χ γ ^ b`. -/
theorem apply_eq_pow_of_apply_eq_pow_mul {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) {m : ℕ} [NeZero m] (hχm : ∀ g, χ g ^ m = 1)
    (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {γ : Ω ≃ₐ[K] Ω}
    (hγ : γ ∈ ((integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K} {r : Ω}
    (hr0 : r ≠ 0) (hr : r ^ m = algebraMap K Ω π) (hγr : γ • r = algebraMap K Ω ζ * r)
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K) {b : ℕ}
    (hgr : (g : Ω ≃ₐ[K] Ω) r = algebraMap K Ω ζ ^ b * r) :
    χ g = χ γ ^ b := by
  have : HasEnoughRootsOfUnity K m := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨γ', hγ', rfl⟩ : ∃ γ' ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K,
      (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype γ' = γ := by
    rwa [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hγ
  have hγr' : (γ' : Ω ≃ₐ[K] Ω) r = algebraMap K Ω ζ * r := hγr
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
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff, hκ, hγr',
      mul_div_cancel_right₀ _ hr0]
    exact hζ.map_of_injective (algebraMap K Ω).injective
  have hb : κ g = κ γ' ^ b := by
    ext
    change ((κ g : Ωˣ) : Ω) = ((κ γ' : Ωˣ) : Ω) ^ b
    rw [hκ, hκ, hgr, mul_div_cancel_right₀ _ hr0, hγr', mul_div_cancel_right₀ _ hr0]
  exact apply_eq_pow_of_mem_inertiaSubgroup K e (f := χ.toMonoidHom.comp
    (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype)
    (by rw [MonoidHom.coe_comp, Subgroup.coe_subtype]
        exact χ.continuous.comp continuous_subtypeVal) hκc
    (fun _ ↦ hχm _) (fun σ ↦ by ext; simp) hp hγ' hg hγo hb

/-- **The tame local factor.** Let `A` be the place of `Ω` given by `e`, over the place `v` of `K`,
with `m` prime to `v` and `ζ ∈ K` a primitive `m`-th root of unity. Let `χ` be a continuous
character of `Gal(Ω/K)` with discrete values killed by `m`, `φ` an arithmetic Frobenius at `A`,
and `γ` an element of the inertia group of `A` moving an `m`-th root `r` of a uniformizer `π ∈ K`
by `ζ`. If `y` is a `v`-unit of `K` with an `m`-th root `s` moved by `φ` by `ζ ^ b`, then the
global Artin symbol of the idele concentrated at `v` with component `y` is read by `χ` as
`χ γ ^ b`. -/
theorem lift_finiteIdeleArtinMap_eq_pow {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K) {m : ℕ}
    (hχm : ∀ g, χ g ^ m = 1)
    (hm : (m : 𝓞 K) ∉ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {γ : Ω ≃ₐ[K] Ω}
    (hγ : γ ∈ ((integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K}
    (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1)) {r : Ω}
    (hr : r ^ m = algebraMap K Ω π) (hγr : γ • r = algebraMap K Ω ζ * r) {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ)
    (y : Kˣ) (hy : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K (y : K) = 1) {s : Ω}
    (hs : s ^ m = algebraMap K Ω y) {b : ℕ} (hφs : φ • s = algebraMap K Ω ζ ^ b * s) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (ClassFieldTheory.finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _
          (Units.map (algebraMap K Kᵥ).toMonoidHom y))) = χ γ ^ b := by
  have : NeZero m := ⟨by rintro rfl; exact hm (by simp)⟩
  have : HasEnoughRootsOfUnity Kᵥ m :=
    ⟨⟨_, hζ.map_of_injective (algebraMap K Kᵥ).injective⟩, rootsOfUnity.isCyclic _ _⟩
  have hp : ¬ ringChar 𝓀[Kᵥ] ∣ m := fun h ↦
    hm ((HeightOneSpectrum.natCast_residueField_adicCompletion_eq_zero_iff _).mp
      ((ringChar.spec _ _).mpr h))
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m), eq_comm, map_eq_zero] at hr
    exact hπ0 hr
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective
    (ClassFieldTheory.geometricArtinMap Kᵥ (Units.map (algebraMap K Kᵥ).toMonoidHom y))
  rw [lift_finiteIdeleArtinMap_eq_of_geometricArtinMap_eq K e χ ψ _ hτ]
  have hgI := absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e
    (ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_geometricArtinMap _ _ (by
      rw [(ValuativeRel.isEquiv (ValuativeRel.valuation _) Valued.v).eq_one_iff_eq_one]
      change Valued.v (algebraMap K Kᵥ (y : K)) = 1
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply, hy])
      τ hτ)
  exact apply_eq_pow_of_apply_eq_pow_mul K e χ hχm hp hζ hγ hr0 hr hγr hgI
    (apply_eq_mul_of_geometricArtinMap_eq K e hp hπ0 hπ hr hφ y hy hs hφs hτ)

end TauCeti.PadicAlgCl

namespace ValuationSubring

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  {v : HeightOneSpectrum (𝓞 K)}

/-- **Every place of `Ω` above `v` comes from a `p`-adic embedding**, for any algebraically closed
normal extension `Ω` of `K` (transported from `AlgebraicClosure K`). -/
theorem LiesOver.exists_comap_integerValuationSubring_eq' [Normal K Ω] [IsAlgClosed Ω] (p : ℕ)
    [Fact p.Prime] {A : ValuationSubring Ω} (hv : (p : 𝓞 K) ∈ v.asIdeal) (h : A.LiesOver v) :
    ∃ e : Ω →+* PadicAlgCl p, (PadicAlgCl.integerValuationSubring p).comap e = A := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  have hA' : (A.comap (ψ.symm : AlgebraicClosure K →+* Ω)).LiesOver v := by
    refine (liesOver_iff _).mpr fun x ↦ ?_
    rw [mem_nonunits_comap, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact (liesOver_iff _).mp h x
  obtain ⟨e', he'⟩ := hA'.exists_comap_integerValuationSubring_eq p hv
  refine ⟨e'.comp (ψ : Ω →+* AlgebraicClosure K), ?_⟩
  rw [← comap_comap, he', comap_comap]
  ext x
  simp [mem_comap]

end ValuationSubring

namespace TauCeti.ClassFieldTheory

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] {G : Type*} [CommGroup G] [TopologicalSpace G] [T1Space G]
  (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)

/-- A place of `Ω` over `v` comes from a `p`-adic embedding. -/
theorem exists_comap_eq_of_liesOver {v : HeightOneSpectrum (𝓞 K)} {B : ValuationSubring Ω}
    (hB : B.LiesOver v) : ∃ (p : ℕ) (_ : Fact p.Prime) (e : Ω →+* PadicAlgCl p),
      (integerValuationSubring p).comap e = B ∧ (e.comp (algebraMap K Ω)).padicPrime p = v := by
  obtain ⟨p, hp, hpv⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal :=
    ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.prime_ringChar _,
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, ringChar.Nat.cast_ringChar])⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ := hB.exists_comap_integerValuationSubring_eq' p hpv
  refine ⟨p, this, e, he, ?_⟩
  have h1 := ValuationSubring.liesOver_comap_integerValuationSubring (K := K) p e rfl
  rw [he] at h1
  exact ValuationSubring.LiesOver.unique (K := K) _ h1 hB

/-- **A local factor that vanishes.** At a place `B` of `Ω` over `v`, if `χ` is trivial on the
decomposition group of `B`, or on its inertia group and `z` is a unit, then the global Artin
symbol of the idele concentrated at `v` with component `z` is killed by `χ`. -/
theorem lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver
    {v : HeightOneSpectrum (𝓞 K)} (z : (v.adicCompletion K)ˣ) {B : ValuationSubring Ω}
    (hB : B.LiesOver v)
    (h : (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∨
      ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∧ Valued.v (z : v.adicCompletion K) = 1)) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v z)) = 1 := by
  obtain ⟨p, _, e, rfl, rfl⟩ := exists_comap_eq_of_liesOver hB
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (geometricArtinMap _ z)
  rw [PadicAlgCl.lift_finiteIdeleArtinMap_eq_of_geometricArtinMap_eq K e χ ψ z hτ]
  set g := PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e τ
  rcases h with h | ⟨h, hz⟩
  · exact h _ ((ValuationSubring.mem_decompositionGroup_iff _ _).mpr
      (MulAction.mem_stabilizer_iff.mp g.prop))
  · have hz' : ValuativeRel.valuation _ (z : HeightOneSpectrum.adicCompletion K
        ((e.comp (algebraMap K Ω)).padicPrime p)) = 1 := by
      rwa [(ValuativeRel.isEquiv (ValuativeRel.valuation _) Valued.v).eq_one_iff_eq_one]
    refine h _ ?_
    rw [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup]
    exact ⟨g, PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e
      (mem_inertiaSubgroup_of_mk_eq_geometricArtinMap _ z hz' τ hτ), rfl⟩

/-- **The tame local factor at a place `B` of `Ω` over `v`.** See
`TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow`; here every `m`-th root of `y` is moved by
`φ` by `ζ ^ b`. -/
theorem lift_finiteIdeleArtinMap_eq_pow_of_liesOver [DiscreteTopology G] {m : ℕ}
    (hχm : ∀ g, χ g ^ m = 1) {v : HeightOneSpectrum (𝓞 K)} {B : ValuationSubring Ω}
    (hB : B.LiesOver v) (hm : (m : 𝓞 K) ∉ v.asIdeal) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    {γ : Ω ≃ₐ[K] Ω} (hγ : γ ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K}
    (hπ : v.valuation K π = WithZero.exp (-1)) {r : Ω} (hr : r ^ m = algebraMap K Ω π)
    (hγr : γ • r = algebraMap K Ω ζ * r) {φ : Ω ≃ₐ[K] Ω}
    (hφ : B.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ v.asIdeal)) φ) (y : Kˣ)
    (hy : v.valuation K (y : K) = 1) {b : ℕ}
    (hφs : ∀ s : Ω, s ^ m = algebraMap K Ω y → φ • s = algebraMap K Ω ζ ^ b * s) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v
          (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom y))) = χ γ ^ b := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω y) (Nat.pos_of_ne_zero hm0)
  obtain ⟨p, _, e, rfl, rfl⟩ := exists_comap_eq_of_liesOver hB
  exact PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow K e χ ψ hχm hm hζ hγ hπ hr hγr hφ y hy hs
    (hφs s hs)

/-- At a real place `w` of `K`, every nontrivial `τ ∈ G_{K_w}` acts on `Kᵃˡᵍ` through
`G_{K_w} → G_K` as complex conjugation for some embedding `Kᵃˡᵍ → ℂ`. -/
theorem exists_ringHom_complex_mapOfAlgebra_apply_eq_conj {w : InfinitePlace K} (hw : w.IsReal)
    [Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    {τ : Field.absoluteGaloisGroup w.Completion} (hτ : τ ≠ 1) :
    ∃ σ : AlgebraicClosure K →+* ℂ, ∀ x,
      σ ((Field.absoluteGaloisGroup.mapOfAlgebra K w.Completion τ).toRingEquiv x) = conj (σ x) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let _ : Algebra w.Completion ℂ := ((algebraMap ℝ ℂ).comp e.toRingHom).toAlgebra
  let f : AlgebraicClosure w.Completion →ₐ[w.Completion] ℂ := IsAlgClosed.lift
  -- `ℂ` is algebraic over `K_w ≅ ℝ`, so the embedding `f` of `K_wᵃˡᵍ` into `ℂ` is onto
  have hint : (f : AlgebraicClosure w.Completion →+* ℂ).IsIntegral := by
    refine RingHom.IsIntegral.tower_top (algebraMap w.Completion _) _ ?_
    rw [f.comp_algebraMap]
    exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e.surjective)
      (algebraMap_isIntegral_iff.mpr inferInstance)
  let F : AlgebraicClosure w.Completion ≃+* ℂ :=
    RingEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral _ hint)
  have hF (r : ℝ) : F.symm r = algebraMap w.Completion _ (e.symm r) := by
    rw [F.symm_apply_eq]
    change (r : ℂ) = f _
    rw [f.commutes]
    change (r : ℂ) = ((e (e.symm r) : ℝ) : ℂ)
    rw [e.apply_symm_apply]
  -- `Field.absoluteGaloisGroup F` is by definition `Gal(Fᵃˡᵍ/F)`
  let τ' : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := τ
  -- `τ` read on `ℂ` through `F` is an `ℝ`-automorphism of `ℂ`
  let ρ : ℂ →ₐ[ℝ] ℂ :=
    { (F.symm.trans (τ'.toRingEquiv.trans F)).toRingHom with
      commutes' := fun r ↦ by
        change F (τ' (F.symm r)) = r
        rw [hF, AlgEquiv.commutes, ← hF, F.apply_symm_apply] }
  have hρ (z) : ρ (F z) = F (τ' z) := congrArg (F ∘ τ') (F.symm_apply_apply z)
  rcases Complex.real_algHom_eq_id_or_conj ρ with h | h
  · refine (hτ (AlgEquiv.ext fun z ↦ F.injective ?_)).elim
    rw [← hρ, h, AlgHom.id_apply]
    rfl
  · refine ⟨(f : AlgebraicClosure w.Completion →+* ℂ).comp (algebraMap _ _), fun x ↦ ?_⟩
    have h1 := AlgEquiv.restrictNormal_commutes (τ'.restrictScalars K) (AlgebraicClosure K) x
    change f (algebraMap _ _ (AlgEquiv.restrictNormal (τ'.restrictScalars K) _ x)) = _
    rw [h1]
    change F (τ' _) = conj (F _)
    rw [← hρ, h]
    rfl

omit [Normal K Ω] [IsAlgClosed Ω] in
/-- At a real place `w` of `K`, a character of `G_K` trivial on every element acting as complex
conjugation for some embedding into `ℂ` kills the global Artin symbol of `-1 ∈ K_wˣ`. -/
theorem lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one
    (hreal : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ g = 1)
    {w : InfinitePlace K} (hw : w.IsReal) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = 1 := by
  -- `χ` is read on `G_K` by conjugating with `ψ`
  have key (σ : AlgebraicClosure K →+* ℂ) (g : Field.absoluteGaloisGroup K)
      (hg : ∀ x, σ (g.toRingEquiv x) = conj (σ x)) :
      TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G) g = 1 := by
    rw [TopologicalAbelianization.lift_mk]
    -- `Field.absoluteGaloisGroup K` is by definition `Gal(Kᵃˡᵍ/K)`
    let g' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g
    change χ (ψ.symm.autCongrContinuousMulEquiv g') = 1
    rw [AlgEquiv.autCongrContinuousMulEquiv_apply]
    refine hreal _ (σ.comp ψ.toRingHom) fun x ↦ ?_
    simp only [RingHom.comp_apply, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
      AlgEquiv.symm_symm, RingEquiv.toRingHom_eq_coe]
    change σ (ψ (ψ.symm (g' (ψ x)))) = conj (σ (ψ x))
    rw [AlgEquiv.apply_symm_apply]
    exact hg (ψ x)
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure w.Completion).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (AlgHom.commutes _ a).symm
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w (-1))
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    rw [QuotientGroup.mk_one, eq_comm, infiniteArtinAt_eq_one_iff_of_isReal w hw] at hτ
    norm_num at hτ
  obtain ⟨σ, hσ⟩ := exists_ringHom_complex_mapOfAlgebra_apply_eq_conj hw hτ1
  rw [absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt w _ hτ]
  exact key σ _ hσ

/-- **The product of the tame local factors is trivial.** Let `χ` be a continuous character of
`Gal(Ω/K)` with discrete values, trivial at every element acting as complex conjugation for some
embedding `Ω → ℂ`, and let `y ∈ Kˣ`. If at every place `v` outside
a finite set `S₀` and every place `B` of `Ω` above it, `χ` is trivial on `D_B`, or on `I_B` with
`y` a unit at `v`, then the product over `S₀` of the global Artin symbols of the ideles
concentrated at `v` with component `y`, read by `χ`, is `1`. -/
theorem prod_lift_finiteIdeleArtinMap_eq_one [DiscreteTopology G]
    (hreal : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ g = 1) (y : Kˣ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (hoff : ∀ v ∉ S₀, ∀ B : ValuationSubring Ω, B.LiesOver v →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∧ v.valuation K (y : K) = 1)) :
    ∏ v ∈ S₀, TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v
          (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom y))) = 1 := by
  let χ' : Field.absoluteGaloisGroup K →ₜ* G :=
    χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom
  let θ := (TopologicalAbelianization.lift χ').toMonoidHom.comp (finiteIdeleArtinMap K)
  have hθ (x) : θ x = TopologicalAbelianization.lift χ' (finiteIdeleArtinMap K x) := rfl
  have hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [MonoidHom.coe_ker]
    exact (isOpen_discrete ({1} : Set G)).preimage
      ((TopologicalAbelianization.lift χ').continuous.comp (continuous_finiteIdeleArtinMap K))
  have hloc (v) (hv : v ∉ S₀) (u : (v.adicCompletion K)ˣ)
      (hu : Valued.v (u : v.adicCompletion K) = 1) :
      θ (FiniteAdeleRing.unitsOfAdicCompletion K v u) = 1 := by
    obtain ⟨B, hB⟩ := HeightOneSpectrum.exists_liesOver Ω v
    exact lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver χ ψ u hB
      ((hoff v hv B hB).imp_right fun h ↦ ⟨h.1, hu⟩)
  have h := FiniteAdeleRing.finprod_map_unitsOfAdicCompletion_unitsProj_of_finset hopen S₀ hloc
    (FiniteAdeleRing.unitEmbedding (𝓞 K) K y)
  have hθK : θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K y) = 1 :=
    map_finiteIdeleArtinMap_unitEmbedding_eq_one _ (fun _ hw ↦
      lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one χ ψ hreal hw) y
  rw [hθK] at h
  have hsupp : Function.mulSupport (fun v ↦ θ (FiniteAdeleRing.unitsOfAdicCompletion K v
      (FiniteAdeleRing.unitsProj K v (FiniteAdeleRing.unitEmbedding (𝓞 K) K y)))) ⊆ S₀ := by
    intro v hv
    by_contra hvS
    refine hv ?_
    obtain ⟨B, hB⟩ := HeightOneSpectrum.exists_liesOver Ω v
    dsimp only
    rw [FiniteAdeleRing.unitsProj_unitEmbedding, hθ]
    refine lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver χ ψ _ hB
      ((hoff v hvS B hB).imp_right fun h ↦ ⟨h.1, ?_⟩)
    change Valued.v (algebraMap K (v.adicCompletion K) y) = 1
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply, h.2]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at h
  simpa only [hθ, FiniteAdeleRing.unitsProj_unitEmbedding] using h

end TauCeti.ClassFieldTheory

namespace TauCeti.GaloisRep

open ClassFieldTheory

/-- Over a totally complex field `L`, no `L`-automorphism of `Ω` acts as complex conjugation for
an embedding `Ω → ℂ`: it would make the embedding of `L` real. So the hypothesis `hreal` of
`tameProductFormula` holds vacuously. -/
theorem not_forall_apply_eq_conj_of_isTotallyComplex {L Ω : Type*} [Field L]
    [IsTotallyComplex L] [Field Ω] [Algebra L Ω] (g : Ω ≃ₐ[L] Ω) (σ : Ω →+* ℂ) :
    ¬∀ x, σ (g x) = conj (σ x) := by
  intro h
  let φ := σ.comp (algebraMap L Ω)
  have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun a ↦ by
    rw [ComplexEmbedding.conjugate_coe_eq]
    change conj (σ (algebraMap L Ω a)) = σ (algebraMap L Ω a)
    rw [← h, AlgEquiv.commutes]
  exact InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex (InfinitePlace.mk φ)) ⟨φ, hφ, rfl⟩

/-- **The tame product formula.** Let `L` be a number field containing a primitive `m`-th root of
unity `ζ`, `Ω` an algebraic closure of `L` and `χ` a locally constant character of `Gal(Ω/L)` with
values in an abelian group killed by `m`, trivial at every element acting as complex conjugation
for some embedding `Ω → ℂ` (automatic for `L` totally complex,
`not_forall_apply_eq_conj_of_isTotallyComplex`). Let `w i` be distinct places of `L` prime
to `m`, with places `A i` of `Ω` above them, arithmetic Frobenius elements `φ i` and inertia
elements `γ i` moving an `m`-th root of a uniformizer by `ζ`. Let `y ≠ 0` be a unit at every `w i`
whose `m`-th roots are moved by `φ i` by `ζ ^ b i`. If at every other place `χ` is trivial on the
decomposition group, or on the inertia group with `y` a unit there, then
`∑ i, b i • χ (γ i) = 0`. -/
theorem tameProductFormula {L : Type} {Ω : Type*} [Field L] [NumberField L] [Field Ω]
    [Algebra L Ω] [Normal L Ω] [IsAlgClosed Ω] {m : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {ι : Type*} [Fintype ι] (w : ι → HeightOneSpectrum (𝓞 L))
    (A : ι → ValuationSubring Ω) (φ γ : ι → Ω ≃ₐ[L] Ω) {M : Type*} [AddCommGroup M]
    (χ : (Ω ≃ₐ[L] Ω) →* Multiplicative M) (y : L) (b : ι → ZMod m)
    (hχ : IsLocallyConstant χ) (hM : ∀ a : M, m • a = 0)
    (hreal : ∀ g : Ω ≃ₐ[L] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ g = 1)
    (hw : Function.Injective w)
    (hm : ∀ i, (m : 𝓞 L) ∉ (w i).asIdeal) (hA : ∀ i, (A i).LiesOver (w i))
    (hφ : ∀ i, (A i).IsFrob (Ω ≃ₐ[L] Ω) (Nat.card (𝓞 L ⧸ (w i).asIdeal)) (φ i))
    (hγ : ∀ i, γ i ∈ (A i).inertiaGroup (Ω ≃ₐ[L] Ω) ∧ ∃ π : L,
      (w i).valuation L π = WithZero.exp (-1) ∧
      ∃ r : Ω, r ^ m = algebraMap L Ω π ∧ γ i • r = algebraMap L Ω ζ * r)
    (hy0 : y ≠ 0) (hy : ∀ i, (w i).valuation L y = 1)
    (hφy : ∀ i, ∀ r : Ω, r ^ m = algebraMap L Ω y → φ i • r = algebraMap L Ω ζ ^ (b i).val * r)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 L), v ∉ Set.range w → ∀ B : ValuationSubring Ω,
      B.LiesOver v → (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∧ v.valuation L y = 1)) :
    ∑ i, (b i).val • (χ (γ i)).toAdd = 0 := by
  classical
  let _ : TopologicalSpace (Multiplicative M) := ⊥
  have : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  let χc : (Ω ≃ₐ[L] Ω) →ₜ* Multiplicative M := ⟨χ, hχ.continuous⟩
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  have h := prod_lift_finiteIdeleArtinMap_eq_one χc ψ hreal (Units.mk0 y hy0) (Finset.univ.image w)
    fun v hv B hB ↦ hoff v (by simpa using hv) B hB
  rw [Finset.prod_image fun i _ j _ hij ↦ hw hij] at h
  have hfac (i : ι) : TopologicalAbelianization.lift
      (χc.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
        Field.absoluteGaloisGroup L →ₜ* Multiplicative M)
      (finiteIdeleArtinMap L (FiniteAdeleRing.unitsOfAdicCompletion L (w i)
        (Units.map (algebraMap L ((w i).adicCompletion L)).toMonoidHom (Units.mk0 y hy0)))) =
      χ (γ i) ^ (b i).val := by
    obtain ⟨hγi, π, hπ, r, hr, hγr⟩ := hγ i
    exact lift_finiteIdeleArtinMap_eq_pow_of_liesOver χc ψ
      (fun g ↦ Multiplicative.toAdd.injective (by
        change ((χ g) ^ m).toAdd = 0
        rw [toAdd_pow, hM])) (hA i) (hm i) hζ hγi hπ hr hγr (hφ i) (Units.mk0 y hy0) (hy i)
      (hφy i)
  simp_rw [hfac] at h
  rw [← toAdd_one, ← h, toAdd_prod]
  simp [toAdd_pow]

end TauCeti.GaloisRep
