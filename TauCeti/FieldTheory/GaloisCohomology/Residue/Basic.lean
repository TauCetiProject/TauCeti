/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Residue.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Residue
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup
import TauCeti.FieldTheory.GaloisCohomology.Inertia
import TauCeti.FieldTheory.GaloisCohomology.Residue.Tame
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology

/-!
# The residue map in degree two and the tame symbol

Let `O` be a discrete valuation ring with fraction field `K` and residue field `k`, and let `n` be
invertible in `O`. This file constructs the residue map

```text
∂ : H²(K, μₙ ⊗ μₙ) → H¹(k, μₙ)
```

on explicit continuous cohomology, and proves that it carries the Galois symbol of `K` to minus the
Kummer class of the tame symbol.

Fix a separably closed place `w` over `O`, with decomposition group `D` and inertia group `I`. A
class on the absolute Galois group of `K` is restricted to `D`. As `H²(I, μₙ ⊗ μₙ) = 0`, the
Hochschild–Serre edge map sends it to `H¹(D ⧸ I, H¹(I, μₙ ⊗ μₙ))`, and the cup product with the
Kummer class `κ(π)` of a uniformizer `π` identifies `μₙ` with `H¹(I, μₙ ⊗ μₙ)`. Finally `D ⧸ I` is
the absolute Galois group of `k`. The map does not depend on `π`.

The sign convention is the one with the uniformizer in the first variable:
`∂(κ(π) ⌣ κ(u)) = κ(ū)`, so that `∂(κ(u) ⌣ κ(π)) = -κ(ū)`, for a unit `u` with residue `ū`. The tame
symbol is normalized by `{u, π} ↦ ū`, which is the reason for the sign in the comparison.

No henselian or completeness hypothesis is made on `O`, and `k` need not be perfect.

## Main definitions

* `ValuationSubring.SepPlace.residueHom`: the residue map `∂`.

## Main results

* `ValuationSubring.SepPlace.resCupInvariants_kummerMap_bijective`: the cup product with `κ(π)`
  is a bijection from `μₙ` onto `H¹(I, μₙ ⊗ μₙ)`.
* `ValuationSubring.SepPlace.explicitRes1_kummerMap_unitGroup`: the Kummer class of a unit is
  inflated from the residue field.
* `ValuationSubring.SepPlace.residueHom_kummerMap_cup_kummerMap_unitGroup`,
  `ValuationSubring.SepPlace.residueHom_kummerMap_unitGroup_cup_kummerMap` and
  `ValuationSubring.SepPlace.residueHom_kummerMap_unitGroup_cup_kummerMap_unitGroup`: the residue of
  the cup product of two Kummer classes, for a uniformizer and a unit, in both orders, and for two
  units.
* `ValuationSubring.SepPlace.residueHom_galoisSymbol`: `∂` of the Galois symbol of `x ∈ K₂(K)` is
  minus the Kummer class of the tame symbol of `x`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, Appendix.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Chapters 6
  and 7.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public section

open IsLocalRing TauCeti TauCeti.ContCohomology TauCeti.DiagonalTensorPower

namespace ValuationSubring.SepPlace

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K}
  (w : SepPlace O) {n : ℕ} (hn : IsUnit (n : O))

/-! ### The inertia group -/

include hn in
private theorem smul_eq_self_of_mem_inertiaSubgroup (σ : w.place.inertiaSubgroup K)
    (ζ : KummerCoeff K n) : σ • ζ = ζ := by
  have h := smul_kummerCoeff_eq_self_of_mem_inertiaGroup (w.isUnit_natCast_place hn)
    ((w.place.inertiaSubgroupEquiv K σ).property) ζ
  rwa [coe_inertiaSubgroupEquiv] at h

/-! ### Unramified classes -/

/-- **Reduction of the inertia invariants of the roots of unity.** For `n` invertible in `O`, all
`n`-th roots of unity of `Kˢ` are fixed by inertia, and this is `kummerCoeffResidueEquiv` on
them. -/
noncomputable def kummerCoeffInvariantsEquiv :
    FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n) ≃+
      KummerCoeff (ResidueField O) n :=
  ((AddEquiv.addSubgroupCongr (_root_.eq_top_iff.2 fun ζ _ σ ↦
    w.smul_eq_self_of_mem_inertiaSubgroup hn σ ζ)).trans AddSubgroup.topEquiv).trans
      (w.kummerCoeffResidueEquiv hn)

/-- The reduction of an inertia invariant root of unity is its reduction as a root of unity. -/
@[simp]
theorem kummerCoeffInvariantsEquiv_apply
    (ζ : FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n)) :
    w.kummerCoeffInvariantsEquiv hn ζ = w.kummerCoeffResidueEquiv hn ζ :=
  (rfl)

/-- **Kummer cohomology of the residue field as cohomology of the decomposition group modulo
inertia**: the isomorphism `H¹(D ⧸ I, μₙ(Kˢ) ^ I) ≃ H¹(G_k, μₙ(kˢ))` given by the isomorphism
`galoisResidueEquiv` of groups and the reduction `kummerCoeffInvariantsEquiv` of coefficients. -/
noncomputable def kummerH1ResidueEquiv :
    H1 (w.place.decompositionSubgroup K ⧸ w.place.inertiaSubgroup K)
      (FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n)) ≃+
    H1 (AbsoluteGaloisGroup (ResidueField O)) (KummerCoeff (ResidueField O) n) :=
  explicitMap1Equiv _ _ _ _ w.galoisResidueEquiv.symm (w.kummerCoeffInvariantsEquiv hn)
    continuous_of_discreteTopology continuous_of_discreteTopology fun g ζ ↦ by
      obtain ⟨d, rfl⟩ := w.galoisResidueHom_surjective g
      rw [← galoisResidueEquiv_mk, ContinuousMulEquiv.symm_apply_apply, galoisResidueEquiv_mk]
      exact w.kummerCoeffResidueEquiv_smul hn d ζ

/-- **The Kummer class of a unit is unramified**: its restriction to the decomposition group is
inflated from the Kummer class of its residue. -/
theorem explicitRes1_kummerMap_unitGroup (u : O.unitGroup) :
    explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n (isUnit_natCast hn) (u : Kˣ)).toAdd =
      explicitInfl1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
        ((w.kummerH1ResidueEquiv hn).symm (kummerMap (ResidueField O) n
          (isUnit_natCast_residueField hn) (O.unitGroupToResidueFieldUnits u)).toAdd) := by
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map (isUnit_natCast_residueField hn)
    (O.unitGroupToResidueFieldUnits u)
  obtain ⟨β, hβ, h⟩ := w.exists_kummerCoeffResidueEquiv_kummerCocycle hn u hα
  rw [kummerMap_eq_kummerCocycleClass _ hα, kummerMap_eq_kummerCocycleClass _ hβ,
    kummerCocycleClass_def, kummerCocycleClass_def, kummerH1ResidueEquiv,
    explicitMap1Equiv_symm_apply]
  refine (explicitRes1_mk ..).trans (Eq.trans ?_ (congrArg (explicitInfl1
    (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K))
      (explicitMap1_mk ..)).symm)
  refine Eq.trans ?_ (explicitInfl1_mk ..).symm
  refine congrArg _ (Subtype.ext (funext fun d ↦ (w.kummerCoeffResidueEquiv hn).injective ?_))
  rw [cocyclesMap1_apply, cocyclesMap1_apply]
  refine (h d).trans (Eq.trans ?_ (w.kummerCoeffInvariantsEquiv_apply hn _))
  refine Eq.trans ?_ (congrArg _ (cocyclesMap1_apply ..)).symm
  refine (congrArg (kummerCocycle hα) (w.galoisResidueEquiv_mk d).symm).trans
    ((w.kummerCoeffInvariantsEquiv hn).apply_symm_apply _).symm

private theorem explicitRes1_inertia_kummerMap_unitGroup (u : O.unitGroup) :
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n (isUnit_natCast hn) (u : Kˣ)).toAdd) = 0 := by
  rw [w.explicitRes1_kummerMap_unitGroup hn]
  exact DFunLike.congr_fun (explicitRes1_comp_explicitInfl1 (w.place.decompositionSubgroup K)
    (KummerCoeff K n) (w.place.inertiaSubgroup K)) _

/-! ### The cup product with a uniformizer -/

include hn in
private theorem smul_tensor_eq_self_of_mem_inertiaSubgroup (σ : w.place.inertiaSubgroup K)
    (x : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) : σ • x = x := by
  refine (smul_eq_map _ x).trans ?_
  have h : DistribSMul.toAddMonoidHom (KummerCoeff K n)
      ((σ : w.place.decompositionSubgroup K) : AbsoluteGaloisGroup K) = .id _ :=
    AddMonoidHom.ext fun ζ ↦ w.smul_eq_self_of_mem_inertiaSubgroup hn σ ζ
  rw [h, DiagonalTensorPower.map_id, AddMonoidHom.id_apply]

private theorem compactSpace_inertiaSubgroup : CompactSpace (w.place.inertiaSubgroup K) :=
  have : CompactSpace (w.place.inertiaGroup (AbsoluteGaloisGroup K)) :=
    isCompact_iff_compactSpace.1 w.place.isClosed_inertiaGroup_algEquiv.isCompact
  (w.place.inertiaSubgroupEquiv K).symm.toHomeomorph.compactSpace

variable [IsDiscreteValuationRing O]

include hn in
private theorem subsingleton_H2_inertiaSubgroup :
    Subsingleton (H2 (w.place.inertiaSubgroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)) := by
  have : IsDiscreteValuationRing (w.place.comap (algebraMap K (SeparableClosure K))) := by
    rw [w.comap_place]; infer_instance
  have := w.place.subsingleton_H2_inertiaGroup
    (M := DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)
    fun x ↦ ⟨n, w.isUnit_natCast_place hn,
      nsmul_eq_zero (ZModModule.char_nsmul_eq_zero n) two_ne_zero x⟩
  exact (explicitMap2Equiv (w.place.inertiaGroup (AbsoluteGaloisGroup K)) _
    (w.place.inertiaSubgroup K) _ (w.place.inertiaSubgroupEquiv K) (.refl _)
      continuous_id continuous_id fun σ x ↦
        congrArg (· • x) (w.place.coe_inertiaSubgroupEquiv K σ)).symm.toEquiv.subsingleton

/-- Every homomorphism from the inertia group to `μₙ` is a multiple of the tame character. -/
private theorem exists_zsmul_kummerCocycle_eq_toAdd {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (hn : IsUnit (n : w.place)) {β : (SeparableClosure K)ˣ}
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (φ : w.place.inertiaSubgroup K →ₜ* Multiplicative (KummerCoeff K n)) :
    ∃ k : ℤ, ∀ σ : w.place.inertiaSubgroup K, (φ σ).toAdd =
      k • kummerCocycle hβ (σ : w.place.decompositionSubgroup K) := by
  let e : w.place.inertiaSubgroup K ≃ₜ* w.place.inertiaGroup (AbsoluteGaloisGroup K) :=
    w.place.inertiaSubgroupEquiv K
  obtain ⟨k, hk⟩ := exists_zsmul_kummerCocycle_eq w.comap_place hϖ hn ha hβ
    ⟨_, mem_Z1_of_smul_eq_self_of_continuousMonoidHom
      (G := w.place.inertiaGroup (AbsoluteGaloisGroup K))
      (fun σ ζ ↦ smul_kummerCoeff_eq_self_of_mem_inertiaGroup hn σ.property ζ)
      (φ.comp e.symm.toContinuousMonoidHom)⟩
  refine ⟨k, fun σ ↦ ?_⟩
  rw [← coe_inertiaSubgroupEquiv, ← hk]
  exact congrArg (fun τ ↦ (φ τ).toAdd) (e.symm_apply_apply σ).symm

/-- **The cup product with the Kummer class of a uniformizer** identifies the `n`-th roots of unity
with the first cohomology of inertia with coefficients in their tensor square. -/
theorem resCupInvariants_kummerMap_bijective {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) :
    Function.Bijective (resCupInvariants (w.place.inertiaSubgroup K)
      (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
      (fun d x y ↦ smul_tmulPairing (d : AbsoluteGaloisGroup K) x y)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n (isUnit_natCast hn) a).toAdd)) := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map (isUnit_natCast hn) a
  have hc := congrArg (explicitRes1 _ (KummerCoeff K n) (w.place.inertiaSubgroup K))
    ((congrArg (explicitRes1 _ (KummerCoeff K n) (w.place.decompositionSubgroup K))
      ((kummerMap_eq_kummerCocycleClass (isUnit_natCast hn) hβ).trans
        (kummerCocycleClass_def hβ))).trans (explicitRes1_mk ..))
  refine (resCupInvariants_bijective_iff _ _ _ _
    (w.smul_tensor_eq_self_of_mem_inertiaSubgroup hn) (hc.trans (explicitRes1_mk ..)).symm).2
      fun φ ↦ ?_
  simp only [cocyclesMap1_apply]
  -- `m` generates the roots of unity, and `x ↦ m ⊗ x` identifies them with their tensor square
  have : IsAddCyclic (KummerCoeff K n) := isAddCyclic_of_injective
    (kummerCoeffAddEquivZMod (isUnit_natCast hn)).toAddMonoidHom (AddEquiv.injective _)
  obtain ⟨m, hm⟩ := IsAddCyclic.exists_generator (α := KummerCoeff K n)
  have hbij := tmulPairing_bijective (G := AbsoluteGaloisGroup K) hm
  let e := AddEquiv.ofBijective _ hbij
  obtain ⟨k, hk⟩ := w.exists_zsmul_kummerCocycle_eq_toAdd hϖ ha (w.isUnit_natCast_place hn) hβ
    { toMonoidHom := e.symm.toAddMonoidHom.toMultiplicative.comp φ.toMonoidHom
      continuous_toFun := (continuous_of_discreteTopology (f := e.symm)).comp φ.continuous }
  have hφ (σ : w.place.inertiaSubgroup K) : (φ σ).toAdd = tmulPairing (AbsoluteGaloisGroup K) _
      (kummerCocycle hβ (σ : w.place.decompositionSubgroup K)) (k • m) := by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hm (kummerCocycle hβ (σ : w.place.decompositionSubgroup K)))
    refine (e.apply_symm_apply _).symm.trans ((congrArg e (hk σ)).trans ?_)
    -- `e` is by definition `x ↦ m ⊗ x`
    change tmulPairing (AbsoluteGaloisGroup K) _ m _ = _
    rw [← hj]
    simp only [map_zsmul, AddMonoidHom.smul_apply]
  refine ⟨⟨k • m, fun σ ↦ w.smul_eq_self_of_mem_inertiaSubgroup hn σ _⟩, fun σ ↦ (hφ σ).symm,
    fun b hb ↦ Subtype.ext (hbij.injective ?_)⟩
  obtain ⟨σ, hσ, hσm⟩ := exists_mem_inertiaGroup_kummerCocycle_eq w.comap_place hϖ ha hβ m
  obtain ⟨τ, hτ⟩ := (w.place.inertiaSubgroupEquiv K).surjective ⟨σ, hσ⟩
  have hτ' : ((τ : w.place.decompositionSubgroup K) : AbsoluteGaloisGroup K) = σ := by
    rw [← coe_inertiaSubgroupEquiv, hτ]
  have hτm : kummerCocycle hβ (τ : w.place.decompositionSubgroup K) = m := by rw [hτ', hσm]
  have h := (hb τ).trans (hφ τ)
  rw [hτm] at h
  refine Eq.trans ?_ h
  exact congrArg (fun z ↦ tmulPairing (AbsoluteGaloisGroup K) _ z (b : KummerCoeff K n)) hτm.symm

/-! ### The residue map -/

/-- The restrictions to inertia of the Kummer classes of two uniformizers agree. -/
private theorem explicitRes1_inertia_kummerMap_congr {ϖ ϖ' : O} (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') {a a' : Kˣ} (ha : (a : K) = ϖ) (ha' : (a' : K) = ϖ') :
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n (isUnit_natCast hn) a).toAdd) =
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n (isUnit_natCast hn) a').toAdd) := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible O hϖ hϖ'
  have hau : a' = a * ((O.unitGroupMulEquiv.symm u : O.unitGroup) : Kˣ) :=
    Units.ext (by simp [ha, ha', ← hu])
  rw [hau, map_mul, toAdd_mul, map_add, map_add,
    w.explicitRes1_inertia_kummerMap_unitGroup hn, add_zero]

/-- **The residue map** `∂ : H²(K, μₙ ⊗ μₙ) → H¹(k, μₙ)` of a discrete valuation ring `O` with
fraction field `K` and residue field `k`, for `n` invertible in `O`, read at a separably closed
place `w` over `O`. It is restriction to the decomposition group, followed by the residue
`TauCeti.ContCohomology.edgeResidue` along the Kummer class of a uniformizer, on which it does not
depend. It is normalized by `∂(κ(π) ⌣ κ(u)) = κ(ū)`
(`residueHom_kummerMap_cup_kummerMap_unitGroup`). -/
noncomputable def residueHom :
    H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) →+
    H1 (AbsoluteGaloisGroup (ResidueField O)) (KummerCoeff (ResidueField O) n) :=
  haveI := w.subsingleton_H2_inertiaSubgroup hn
  haveI := w.compactSpace_inertiaSubgroup
  let hϖ := (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  ((w.kummerH1ResidueEquiv hn).toAddMonoidHom.comp
    (edgeResidue _ _ _ _ (w.resCupInvariants_kummerMap_bijective hn hϖ
      (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl))).comp
    (explicitRes2 _ _ (w.place.decompositionSubgroup K))

/-- **The residue does not depend on the uniformizer**: it can be computed with any of them. -/
private theorem residueHom_apply {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ} (ha : (a : K) = ϖ)
    [Subsingleton (H2 (w.place.inertiaSubgroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2))]
    [CompactSpace (w.place.inertiaSubgroup K)]
    (x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)) :
    w.residueHom hn x = w.kummerH1ResidueEquiv hn (edgeResidue _ _ _ _
      (w.resCupInvariants_kummerMap_bijective hn hϖ ha)
        (explicitRes2 _ _ (w.place.decompositionSubgroup K) x)) := by
  refine congrArg _ (DFunLike.congr_fun (edgeResidue_congr _ _ _ _ _ _ ?_) _)
  exact w.explicitRes1_inertia_kummerMap_congr hn
    (IsDiscreteValuationRing.exists_irreducible O).choose_spec hϖ rfl ha

/-- **The residue of `κ(π) ⌣ κ(u)`** is the Kummer class of the residue of `u`, for a uniformizer
`π` and a unit `u` of `O`. -/
theorem residueHom_kummerMap_cup_kummerMap_unitGroup {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.residueHom hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n (isUnit_natCast hn) a).toAdd
        (kummerMap K n (isUnit_natCast hn) (u : Kˣ)).toAdd) =
      (kummerMap (ResidueField O) n (isUnit_natCast_residueField hn)
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  have := w.compactSpace_inertiaSubgroup
  rw [w.residueHom_apply hn hϖ ha, explicitRes2_explicitCup11,
    w.explicitRes1_kummerMap_unitGroup hn, edgeResidue_explicitCup11_explicitInfl1,
    AddEquiv.apply_symm_apply]

/-- **The residue vanishes on products of two units.** -/
theorem residueHom_kummerMap_unitGroup_cup_kummerMap_unitGroup (u v : O.unitGroup) :
    w.residueHom hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n (isUnit_natCast hn) (u : Kˣ)).toAdd
        (kummerMap K n (isUnit_natCast hn) (v : Kˣ)).toAdd) = 0 := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  have := w.compactSpace_inertiaSubgroup
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [w.residueHom_apply hn hϖ (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl,
    explicitRes2_explicitCup11, w.explicitRes1_kummerMap_unitGroup hn,
    w.explicitRes1_kummerMap_unitGroup hn,
    ← explicitInfl2_explicitCup11, edgeResidue_explicitInfl2, map_zero]

/-- **The residue of `κ(u) ⌣ κ(π)`** is minus the Kummer class of the residue of `u`, for a unit `u`
and a uniformizer `π` of `O`. -/
theorem residueHom_kummerMap_unitGroup_cup_kummerMap {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.residueHom hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n (isUnit_natCast hn) (u : Kˣ)).toAdd
        (kummerMap K n (isUnit_natCast hn) a).toAdd) =
      -(kummerMap (ResidueField O) n (isUnit_natCast_residueField hn)
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  rw [← w.residueHom_kummerMap_cup_kummerMap_unitGroup hn hϖ ha u, ← map_neg]
  refine congrArg _ ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).injective ?_)
  rw [map_neg, ← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11,
    ← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11, SymbolGroup.symbol_swap, map_neg,
    map_neg]

/-! ### Comparison with the tame symbol -/

/-- **The Galois residue and the tame symbol.** For a surjective discrete valuation `v` of `K` and
`n` invertible in the residue field, the residue of the Galois symbol of `x ∈ K₂(K)` is minus the
Kummer class of the tame symbol of `x`. -/
theorem residueHom_galoisSymbol {v : Valuation K (WithZero (Multiplicative ℤ))}
    [IsDiscreteValuationRing v.valuationSubring] (hv : Function.Surjective v)
    (w : SepPlace v.valuationSubring) (hn : IsUnit (n : v.valuationSubring)) (x : SymbolGroup K) :
    w.residueHom hn ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm
        (galoisSymbol (isUnit_natCast hn) 2 ((MilnorK.degreeTwoEquiv K).symm x))) =
      -(kummerMap (ResidueField v.valuationSubring) n (isUnit_natCast_residueField hn)
        (v.tameSymbolHom x).toMul).toAdd := by
  obtain ⟨t, ht⟩ := v.surjective_iff_exists_ord_eq_one.1 hv
  have htO : (t : K) ∈ v.valuationSubring :=
    v.mem_valuationSubring_iff_ord_nonneg.2 (ht.ge.trans' zero_le_one)
  have hϖ : Irreducible (⟨t, htO⟩ : v.valuationSubring) :=
    (v.irreducible_iff_ord_eq_one hv _).2 ht
  let φ : SymbolGroup K →+ _ := ((w.residueHom hn).comp
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm.toAddMonoidHom).comp
    ((galoisSymbol (isUnit_natCast hn) 2).comp (MilnorK.degreeTwoEquiv K).symm.toAddMonoidHom)
  let ψ : SymbolGroup K →+ _ := -((kummerMap (ResidueField v.valuationSubring) n
    (isUnit_natCast_residueField hn)).toAdditiveLeft.comp v.tameSymbolHom)
  have hφ (a b : Kˣ) : φ (SymbolGroup.symbol a b) = w.residueHom hn (explicitCup11 _ _ _ _
      (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
        smul_tmulPairing (kummerMap K n (isUnit_natCast hn) a).toAdd
          (kummerMap K n (isUnit_natCast hn) b).toAdd) :=
    congrArg (w.residueHom hn) ((AddEquiv.symm_apply_eq _).2
      (galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11 _ a b))
  have hψ (y : SymbolGroup K) : ψ y = -(kummerMap (ResidueField v.valuationSubring) n
      (isUnit_natCast_residueField hn) (v.tameSymbolHom y).toMul).toAdd := rfl
  refine DFunLike.congr_fun (v.symbolGroup_hom_ext (φ := φ) (ψ := ψ) ht (fun u u' ↦ ?_)
    fun u ↦ ?_) x
  · rw [hφ, hψ, w.residueHom_kummerMap_unitGroup_cup_kummerMap_unitGroup hn,
      v.tameSymbolHom_symbol_coe_coe, toMul_zero, map_one, toAdd_one, neg_zero]
  · rw [hφ, hψ, w.residueHom_kummerMap_unitGroup_cup_kummerMap hn hϖ rfl,
      v.tameSymbolHom_symbol_coe_of_ord_eq_one u ht, toMul_ofMul]

end ValuationSubring.SepPlace
