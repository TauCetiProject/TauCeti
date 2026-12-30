/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
public import TauCeti.FieldTheory.GaloisCohomology.Residue.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Residue
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology
import TauCeti.FieldTheory.GaloisCohomology.Inertia
import TauCeti.FieldTheory.GaloisCohomology.Residue.Tame
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# The residue map in degree two and the tame symbol

Let `O` be a discrete valuation ring with fraction field `K` and residue field `k`, and let `n` be
invertible in `O`. This file constructs the residue map

```text
∂ : H²(K, μₙ ⊗ μₙ) → H¹(k, μₙ)
```

on explicit continuous cohomology, and proves that it carries the Galois symbol of `K` to minus the
Kummer class of the tame symbol. It also proves that `∂` commutes with the change of level
`μₙ → μₘ` for `m ∣ n`, which makes the residues at the levels `ℓʳ` a compatible family.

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

* `ValuationSubring.SepPlace.kummerH1ResidueEquiv`: the isomorphism of `H¹(D ⧸ I, μₙ)` with
  `H¹(k, μₙ)`, computed on cocycles by `kummerH1ResidueEquiv_mk` and `kummerH1ResidueEquiv_symm_mk`.
* `ValuationSubring.SepPlace.residueH2`: the residue map `∂`.

## Main results

* `ValuationSubring.SepPlace.resCupInvariants_kummerMap_bijective`: the cup product with `κ(π)`
  is a bijection from `μₙ` onto `H¹(I, μₙ ⊗ μₙ)`.
* `ValuationSubring.SepPlace.explicitRes1_kummerMap_coe`: the Kummer class of a unit is
  inflated from the residue field.
* `ValuationSubring.SepPlace.explicitRes1_inertia_kummerMap_congr`: the Kummer classes of two
  uniformizers agree on inertia.
* `ValuationSubring.SepPlace.residueH2_eq_edgeResidue`: `∂` can be computed with any uniformizer.
* `ValuationSubring.SepPlace.residueH2_eq_zero_iff`: the kernel of `∂` consists of the classes whose
  restriction to `D` is inflated from `D ⧸ I`.
* `ValuationSubring.SepPlace.residueH2_surjective`: `∂` is surjective.
* `ValuationSubring.SepPlace.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible`,
  `ValuationSubring.SepPlace.residueH2_explicitCup11_kummerMap_coe_kummerMap_of_irreducible` and
  `ValuationSubring.SepPlace.residueH2_explicitCup11_kummerMap_coe_kummerMap_coe`: the residue of
  the cup product of two Kummer classes, for a uniformizer and a unit, in both orders, and for two
  units; `ValuationSubring.SepPlace.residueH2_explicitCup11_kummerMap_self_of_irreducible`: the
  residue of the square of the Kummer class of a uniformizer.
* `ValuationSubring.SepPlace.residueH2_explicitCoeff2_kummerCoeffPow` and
  `ValuationSubring.SepPlace.residueH2_kummerTensorPow`: `∂` commutes with the change of level
  `μₙ → μₘ`, `ζ ↦ ζ ^ (n / m)`, for `m ∣ n`.
* `ValuationSubring.SepPlace.residueH2_galoisSymbol`: `∂` of the Galois symbol of `x ∈ K₂(K)` is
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
  have h := w.place.smul_kummerCoeff_eq_self_of_mem_inertiaGroup (w.isUnit_natCast_place hn)
    ((w.place.inertiaSubgroupEquiv K σ).property) ζ
  rwa [coe_inertiaSubgroupEquiv_apply] at h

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

/-- The inertia invariant root of unity with reduction `ζ` is the root of unity with reduction
`ζ`. -/
@[simp]
theorem coe_kummerCoeffInvariantsEquiv_symm_apply (ζ : KummerCoeff (ResidueField O) n) :
    ((w.kummerCoeffInvariantsEquiv hn).symm ζ : KummerCoeff K n) =
      (w.kummerCoeffResidueEquiv hn).symm ζ := by
  rw [AddEquiv.eq_symm_apply, ← kummerCoeffInvariantsEquiv_apply, AddEquiv.apply_symm_apply]

/-- The reduction of the inertia invariants is equivariant along the isomorphism
`galoisResidueEquiv` of groups. -/
theorem kummerCoeffInvariantsEquiv_galoisResidueEquiv_symm_smul
    (g : AbsoluteGaloisGroup (ResidueField O))
    (ζ : FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n)) :
    w.kummerCoeffInvariantsEquiv hn (w.galoisResidueEquiv.symm g • ζ) =
      g • w.kummerCoeffInvariantsEquiv hn ζ := by
  obtain ⟨d, rfl⟩ := w.galoisResidueHom_surjective g
  rw [galoisResidueEquiv_symm_galoisResidueHom, kummerCoeffInvariantsEquiv_apply,
    kummerCoeffInvariantsEquiv_apply,
    coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
    kummerCoeffResidueEquiv_smul]

/-- **Kummer cohomology of the residue field as cohomology of the decomposition group modulo
inertia**: the isomorphism `H¹(D ⧸ I, μₙ(Kˢ) ^ I) ≃ H¹(G_k, μₙ(kˢ))` given by the isomorphism
`galoisResidueEquiv` of groups and the reduction `kummerCoeffInvariantsEquiv` of coefficients. -/
noncomputable def kummerH1ResidueEquiv :
    H1 (w.place.decompositionSubgroup K ⧸ w.place.inertiaSubgroup K)
      (FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n)) ≃+
    H1 (AbsoluteGaloisGroup (ResidueField O)) (KummerCoeff (ResidueField O) n) :=
  explicitMap1Equiv _ _ _ _ w.galoisResidueEquiv.symm (w.kummerCoeffInvariantsEquiv hn)
    continuous_of_discreteTopology continuous_of_discreteTopology
      (w.kummerCoeffInvariantsEquiv_galoisResidueEquiv_symm_smul hn)

/-- `kummerH1ResidueEquiv` on the class of a cocycle: reduce its values, and read it along
`galoisResidueEquiv`. -/
@[simp]
theorem kummerH1ResidueEquiv_mk
    (c : Z1 (w.place.decompositionSubgroup K ⧸ w.place.inertiaSubgroup K)
      (FixedPoints.addSubgroup (w.place.inertiaSubgroup K) (KummerCoeff K n))) :
    w.kummerH1ResidueEquiv hn (c : H1 _ _) =
      (cocyclesMap1 _ _ _ _ w.galoisResidueEquiv.symm.toContinuousMonoidHom
        (w.kummerCoeffInvariantsEquiv hn).toAddMonoidHom continuous_of_discreteTopology
          (w.kummerCoeffInvariantsEquiv_galoisResidueEquiv_symm_smul hn) c : H1 _ _) := by
  rw [kummerH1ResidueEquiv, explicitMap1Equiv_apply]
  exact explicitMap1_mk ..

/-- The inverse of `kummerH1ResidueEquiv` on the class of a cocycle: lift its values to inertia
invariant roots of unity, and read it along `galoisResidueEquiv`. -/
@[simp]
theorem kummerH1ResidueEquiv_symm_mk
    (c : Z1 (AbsoluteGaloisGroup (ResidueField O)) (KummerCoeff (ResidueField O) n)) :
    (w.kummerH1ResidueEquiv hn).symm (c : H1 _ _) =
      (cocyclesMap1 _ _ _ _ w.galoisResidueEquiv.toContinuousMonoidHom
        (w.kummerCoeffInvariantsEquiv hn).symm.toAddMonoidHom continuous_of_discreteTopology
          (AddEquiv.symm_map_smul_of_map_smul_of_rightInverse _ w.galoisResidueEquiv.symm
            w.galoisResidueEquiv w.galoisResidueEquiv.symm_apply_apply
              (w.kummerCoeffInvariantsEquiv_galoisResidueEquiv_symm_smul hn)) c : H1 _ _) := by
  rw [kummerH1ResidueEquiv, explicitMap1Equiv_symm_apply]
  exact explicitMap1_mk ..

/-- **The Kummer class of a unit is unramified**: its restriction to the decomposition group is
inflated from the Kummer class of its residue. -/
theorem explicitRes1_kummerMap_coe (u : O.unitGroup) :
    explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd =
      explicitInfl1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
        ((w.kummerH1ResidueEquiv hn).symm (kummerMap (ResidueField O) n
          hn.natCast_of_algebra (O.unitGroupToResidueFieldUnits u)).toAdd) := by
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hn.natCast_of_algebra
    (O.unitGroupToResidueFieldUnits u)
  obtain ⟨β, hβ, h⟩ := w.exists_kummerCoeffResidueEquiv_kummerCocycle hn u hα
  rw [kummerMap_eq_kummerCocycleClass _ hα, kummerMap_eq_kummerCocycleClass _ hβ,
    kummerCocycleClass_def, kummerCocycleClass_def,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, kummerH1ResidueEquiv_symm_mk,
    explicitInfl1_mk, explicitRes1_mk]
  -- both cocycles take the value `d β / β` at `d`, which reduces to `δ α / α`
  refine congrArg _ (Subtype.ext (funext fun d ↦ (w.kummerCoeffResidueEquiv hn).injective ?_))
  rw [cocyclesMap1_apply, cocyclesMap1_apply]
  refine (h d).trans ?_
  rw [← galoisResidueEquiv_mk]
  refine Eq.trans ?_ (w.kummerCoeffInvariantsEquiv_apply hn _)
  -- the lifted cocycle at the class of `d` is the preimage of `δ α / α`; `rw` cannot use
  -- `cocyclesMap1_apply` here, as the equivariance is stated for the equivalences themselves
  exact ((congrArg (w.kummerCoeffInvariantsEquiv hn) (cocyclesMap1_apply ..)).trans
    ((w.kummerCoeffInvariantsEquiv hn).apply_symm_apply _)).symm

/-- **The Kummer class of a unit restricts to zero on inertia.** -/
theorem explicitRes1_inertia_kummerMap_coe (u : O.unitGroup) :
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd) = 0 := by
  rw [w.explicitRes1_kummerMap_coe hn]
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

variable [IsDiscreteValuationRing O]

include hn in
/-- The second cohomology of inertia with coefficients in `μₙ ⊗ μₙ` vanishes. -/
theorem subsingleton_H2_inertiaSubgroup :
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
        congrArg (· • x) (w.place.coe_inertiaSubgroupEquiv_apply K σ)).symm.toEquiv.subsingleton

/-- Every homomorphism from the inertia group to `μₙ` is a multiple of the tame character. -/
private theorem exists_zsmul_kummerCocycle_eq_toAdd {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (hn : IsUnit (n : w.place)) {β : (SeparableClosure K)ˣ}
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (φ : w.place.inertiaSubgroup K →ₜ* Multiplicative (KummerCoeff K n)) :
    ∃ k : ℤ, ∀ σ : w.place.inertiaSubgroup K, (φ σ).toAdd =
      k • kummerCocycle hβ (σ : w.place.decompositionSubgroup K) := by
  let e : w.place.inertiaSubgroup K ≃ₜ* w.place.inertiaGroup (AbsoluteGaloisGroup K) :=
    w.place.inertiaSubgroupEquiv K
  obtain ⟨k, hk⟩ := w.place.exists_zsmul_kummerCocycle_eq w.comap_place hϖ hn ha hβ
    ⟨_, mem_Z1_of_smul_eq_self_of_continuousMonoidHom
      (G := w.place.inertiaGroup (AbsoluteGaloisGroup K))
      (fun σ ζ ↦ w.place.smul_kummerCoeff_eq_self_of_mem_inertiaGroup hn σ.property ζ)
      (φ.comp e.symm.toContinuousMonoidHom)⟩
  refine ⟨k, fun σ ↦ ?_⟩
  rw [← coe_inertiaSubgroupEquiv_apply, ← hk]
  -- by definition, the cocycle attached to `φ ∘ e.symm` takes the value `φ (e.symm τ)` at `τ`
  exact congrArg (fun τ ↦ (φ τ).toAdd) (e.symm_apply_apply σ).symm

/-- **The cup product with the Kummer class of a uniformizer** identifies the `n`-th roots of unity
with the first cohomology of inertia with coefficients in their tensor square. -/
theorem resCupInvariants_kummerMap_bijective {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) :
    Function.Bijective (resCupInvariants (w.place.inertiaSubgroup K)
      (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
      (fun d x y ↦ smul_tmulPairing (d : AbsoluteGaloisGroup K) x y)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n hn.natCast_of_algebra a).toAdd)) := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map hn.natCast_of_algebra a
  -- the restriction to inertia of the Kummer class is the class of the restricted Kummer cocycle
  have hc := congrArg (explicitRes1 _ (KummerCoeff K n) (w.place.inertiaSubgroup K))
    ((congrArg (explicitRes1 _ (KummerCoeff K n) (w.place.decompositionSubgroup K))
      ((kummerMap_eq_kummerCocycleClass hn.natCast_of_algebra hβ).trans
        (kummerCocycleClass_def hβ))).trans (explicitRes1_mk ..))
  refine (resCupInvariants_bijective_iff _ _ _ _
    (w.smul_tensor_eq_self_of_mem_inertiaSubgroup hn) (hc.trans (explicitRes1_mk ..)).symm).2
      fun φ ↦ ?_
  simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, ContinuousMonoidHom.subgroupSubtype_apply]
  -- `m` generates the roots of unity, and `x ↦ m ⊗ x` identifies them with their tensor square
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨m, hm⟩ := IsAddCyclic.exists_generator (α := KummerCoeff K n)
  have hbij := tmulPairing_bijective (G := AbsoluteGaloisGroup K) hm
  let e := AddEquiv.ofBijective _ hbij
  obtain ⟨k, hk⟩ := w.exists_zsmul_kummerCocycle_eq_toAdd hϖ ha (w.isUnit_natCast_place hn) hβ
    { toMonoidHom := e.symm.toAddMonoidHom.toMultiplicative.comp φ.toMonoidHom
      continuous_toFun := (continuous_of_discreteTopology (f := e.symm)).comp φ.continuous }
  -- by definition, that homomorphism is `σ ↦ e.symm (φ σ)`
  have hk (σ : w.place.inertiaSubgroup K) : e.symm (φ σ).toAdd =
      k • kummerCocycle hβ (σ : w.place.decompositionSubgroup K) := hk σ
  have hφ (σ : w.place.inertiaSubgroup K) : (φ σ).toAdd = tmulPairing (AbsoluteGaloisGroup K) _
      (kummerCocycle hβ (σ : w.place.decompositionSubgroup K)) (k • m) := by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hm (kummerCocycle hβ (σ : w.place.decompositionSubgroup K)))
    rw [← e.apply_symm_apply (φ σ).toAdd, hk, AddEquiv.ofBijective_apply, ← hj]
    simp only [map_zsmul, AddMonoidHom.smul_apply]
  refine ⟨⟨k • m, fun σ ↦ w.smul_eq_self_of_mem_inertiaSubgroup hn σ _⟩, fun σ ↦ (hφ σ).symm,
    fun b hb ↦ Subtype.ext (hbij.injective ?_)⟩
  obtain ⟨σ, hσ, hσm⟩ := w.place.exists_mem_inertiaGroup_kummerCocycle_eq w.comap_place hϖ ha hβ m
  obtain ⟨τ, hτ⟩ := (w.place.inertiaSubgroupEquiv K).surjective ⟨σ, hσ⟩
  have hτ' : ((τ : w.place.decompositionSubgroup K) : AbsoluteGaloisGroup K) = σ := by
    rw [← coe_inertiaSubgroupEquiv_apply, hτ]
  have hτm : kummerCocycle hβ (τ : w.place.decompositionSubgroup K) = m := by rw [hτ', hσm]
  have h := (hb τ).trans (hφ τ)
  rw [hτm] at h
  exact h

/-! ### The residue map -/

omit [IsDiscreteValuationRing O] in
/-- **The Kummer classes of two uniformizers have the same restriction to inertia.** -/
theorem explicitRes1_inertia_kummerMap_congr {ϖ ϖ' : O} (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') {a a' : Kˣ} (ha : (a : K) = ϖ) (ha' : (a' : K) = ϖ') :
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n hn.natCast_of_algebra a).toAdd) =
    explicitRes1 (w.place.decompositionSubgroup K) (KummerCoeff K n) (w.place.inertiaSubgroup K)
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (w.place.decompositionSubgroup K)
        (kummerMap K n hn.natCast_of_algebra a').toAdd) := by
  obtain ⟨u, hu⟩ := ValuationRing.unique_irreducible hϖ hϖ'
  have hau : a' = a * ((O.unitGroupMulEquiv.symm u : O.unitGroup) : Kˣ) :=
    Units.ext (by simp [ha, ha', ← hu])
  rw [hau, map_mul, toAdd_mul, map_add, map_add,
    w.explicitRes1_inertia_kummerMap_coe hn, add_zero]

/-- **The residue map** `∂ : H²(K, μₙ ⊗ μₙ) → H¹(k, μₙ)` of a discrete valuation ring `O` with
fraction field `K` and residue field `k`, for `n` invertible in `O`, read at a separably closed
place `w` over `O`. It is restriction to the decomposition group, followed by the residue
`TauCeti.ContCohomology.edgeResidue` along the Kummer class of a uniformizer, on which it does not
depend. It is normalized by `∂(κ(π) ⌣ κ(u)) = κ(ū)`
(`residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible`). -/
noncomputable def residueH2 :
    H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) →+
    H1 (AbsoluteGaloisGroup (ResidueField O)) (KummerCoeff (ResidueField O) n) :=
  haveI := w.subsingleton_H2_inertiaSubgroup hn
  let hϖ := (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  ((w.kummerH1ResidueEquiv hn).toAddMonoidHom.comp
    (edgeResidue _ _ _ _ (w.resCupInvariants_kummerMap_bijective hn hϖ
      (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl))).comp
    (explicitRes2 _ _ (w.place.decompositionSubgroup K))

/-- **The residue does not depend on the uniformizer**: it can be computed with any of them. -/
theorem residueH2_eq_edgeResidue {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ} (ha : (a : K) = ϖ)
    (x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)) :
    haveI := w.subsingleton_H2_inertiaSubgroup hn
    w.residueH2 hn x = w.kummerH1ResidueEquiv hn (edgeResidue _ _ _ _
      (w.resCupInvariants_kummerMap_bijective hn hϖ ha)
        (explicitRes2 _ _ (w.place.decompositionSubgroup K) x)) := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  have hϖ₀ := (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  rw [← edgeResidue_congr _ _ _ _ (w.resCupInvariants_kummerMap_bijective hn hϖ₀
    (a := Units.mk0 _ (by simpa using hϖ₀.ne_zero)) rfl) _
      (w.explicitRes1_inertia_kummerMap_congr hn hϖ₀ hϖ rfl ha)]
  simp only [residueH2, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- **The kernel of the residue**: the residue of `x` vanishes exactly when the restriction of `x`
to the decomposition group is inflated from the quotient by the inertia group. -/
theorem residueH2_eq_zero_iff {x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)} :
    w.residueH2 hn x = 0 ↔ explicitRes2 _ _ (w.place.decompositionSubgroup K) x ∈
      (explicitInfl2 (w.place.decompositionSubgroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)
          (w.place.inertiaSubgroup K)).range := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [w.residueH2_eq_edgeResidue hn hϖ (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl,
    EmbeddingLike.map_eq_zero_iff, edgeResidue_eq_zero_iff]

/-- **The residue of `κ(π) ⌣ κ(u)`** is the Kummer class of the residue of `u`, for a uniformizer
`π` and a unit `u` of `O`. -/
theorem residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible {ϖ : O}
    (hϖ : Irreducible ϖ) {a : Kˣ} (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.residueH2 hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n hn.natCast_of_algebra a).toAdd
        (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd) =
      (kummerMap (ResidueField O) n hn.natCast_of_algebra
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  rw [w.residueH2_eq_edgeResidue hn hϖ ha, explicitRes2_explicitCup11,
    w.explicitRes1_kummerMap_coe hn, edgeResidue_explicitCup11_explicitInfl1,
    AddEquiv.apply_symm_apply]

/-- **The residue map is surjective.** -/
theorem residueH2_surjective : Function.Surjective (w.residueH2 hn) := by
  intro y
  obtain ⟨b, hb⟩ := kummerMap_surjective hn.natCast_of_algebra (Multiplicative.ofAdd y)
  obtain ⟨u, rfl⟩ := O.surjective_unitGroupToResidueFieldUnits b
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ⟨_, (w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hn hϖ
    (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl u).trans (congrArg Multiplicative.toAdd hb)⟩

/-- **The residue vanishes on products of two units.** -/
theorem residueH2_explicitCup11_kummerMap_coe_kummerMap_coe (u v : O.unitGroup) :
    w.residueH2 hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd
        (kummerMap K n hn.natCast_of_algebra (v : Kˣ)).toAdd) = 0 := by
  have := w.subsingleton_H2_inertiaSubgroup hn
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [w.residueH2_eq_edgeResidue hn hϖ (a := Units.mk0 _ (by simpa using hϖ.ne_zero)) rfl,
    explicitRes2_explicitCup11, w.explicitRes1_kummerMap_coe hn,
    w.explicitRes1_kummerMap_coe hn,
    ← explicitInfl2_explicitCup11, edgeResidue_explicitInfl2, map_zero]

/-- The absolute Galois group is locally compact, being compact and Hausdorff. Instance search
does not find this within its default budget under the imports of this file, so it is assembled
here from the Krull topology being Hausdorff. -/
local instance : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- **The residue of `κ(u) ⌣ κ(π)`** is minus the Kummer class of the residue of `u`, for a unit `u`
and a uniformizer `π` of `O`. -/
theorem residueH2_explicitCup11_kummerMap_coe_kummerMap_of_irreducible {ϖ : O}
    (hϖ : Irreducible ϖ) {a : Kˣ} (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.residueH2 hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd
        (kummerMap K n hn.natCast_of_algebra a).toAdd) =
      -(kummerMap (ResidueField O) n hn.natCast_of_algebra
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  rw [← w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hn hϖ ha u, ← map_neg]
  refine congrArg _ ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).injective ?_)
  rw [map_neg, ← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11,
    ← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11, SymbolGroup.symbol_swap, map_neg,
    map_neg]

/-- **The residue of `κ(π) ⌣ κ(π)`** is the Kummer class of `-1`, for a uniformizer `π` of `O`. -/
theorem residueH2_explicitCup11_kummerMap_self_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) :
    w.residueH2 hn (explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
      continuous_of_discreteTopology smul_tmulPairing
        (kummerMap K n hn.natCast_of_algebra a).toAdd
        (kummerMap K n hn.natCast_of_algebra a).toAdd) =
      (kummerMap (ResidueField O) n hn.natCast_of_algebra (-1)).toAdd := by
  rw [← O.unitGroupToResidueFieldUnits_neg_one,
    ← w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hn hϖ ha]
  -- `{π, π} = {π, -1}`
  refine congrArg _ ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).injective ?_)
  rw [← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11,
    ← galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11, SymbolGroup.symbol_self]

/-! ### Change of level -/

section Level

variable {m : ℕ} (hmn : m ∣ n)

/-- The change of level preserves the kernel of the residue. -/
private theorem residueH2_explicitCoeff2_kummerCoeffPow_eq_zero
    {x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)}
    (hx : w.residueH2 hn x = 0) :
    w.residueH2 (hn.natCast_of_dvd hmn) (explicitCoeff2 _ _
      (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)) continuous_of_discreteTopology x) = 0 := by
  rw [residueH2_eq_zero_iff] at hx ⊢
  obtain ⟨t, ht⟩ := hx
  -- the change of level, as an equivariant map for the decomposition group
  let f : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2
      →+[w.place.decompositionSubgroup K]
        DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K m) 2 :=
    { toAddMonoidHom := mapDistribMulActionHom 2 (kummerCoeffPow K hmn)
      map_smul' := fun d ↦ map_smul (mapDistribMulActionHom 2 (kummerCoeffPow K hmn))
        (d : AbsoluteGaloisGroup K) }
  -- restriction to the decomposition group commutes with the change of level
  have hres : explicitRes2 _ _ (w.place.decompositionSubgroup K) (explicitCoeff2 _ _
      (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)) continuous_of_discreteTopology x) =
      explicitCoeff2 _ _ f continuous_of_discreteTopology
        (explicitRes2 _ _ (w.place.decompositionSubgroup K) x) := by
    rw [explicitRes2_eq_explicitMap2, explicitRes2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2,
      explicitCoeff2_eq_explicitMap2, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply]
    refine (DFunLike.congr_fun (explicitMap2_comp ..).symm x).trans
      (Eq.trans ?_ (DFunLike.congr_fun (explicitMap2_comp ..) x))
    exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)) x
  rw [hres, ← ht]
  exact explicitCoeff2_explicitInfl2_mem_range _ _ _ f _ t

/-- **The residue commutes with change of level**: for `m ∣ n`, the residue at level `m` of the
image of `x ∈ H²(K, μₙ ⊗ μₙ)` under `μₙ ⊗ μₙ → μₘ ⊗ μₘ` is the image under `μₙ → μₘ` of the residue
of `x` at level `n`. Both coefficient maps are the power map `ζ ↦ ζ ^ (n / m)`, in each factor. -/
theorem residueH2_explicitCoeff2_kummerCoeffPow
    (x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)) :
    w.residueH2 (hn.natCast_of_dvd hmn) (explicitCoeff2 _ _
      (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)) continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (kummerCoeffPow (ResidueField O) hmn) continuous_of_discreteTopology
        (w.residueH2 hn x) := by
  have hm : IsUnit (m : O) := hn.natCast_of_dvd hmn
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let a : Kˣ := Units.mk0 ((ϖ : O) : K) (by simpa using hϖ.ne_zero)
  -- the residue of `x` is that of `y = κ(π) ⌣ κ(u)` for a unit `u`, so `∂(x - y) = 0`
  obtain ⟨b, hb⟩ := kummerMap_surjective hn.natCast_of_algebra
    (Multiplicative.ofAdd (w.residueH2 hn x))
  obtain ⟨u, rfl⟩ := O.surjective_unitGroupToResidueFieldUnits b
  set y := explicitCup11 _ _ _ _ (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n))
    continuous_of_discreteTopology smul_tmulPairing
      (kummerMap K n hn.natCast_of_algebra a).toAdd
      (kummerMap K n hn.natCast_of_algebra (u : Kˣ)).toAdd with hy
  have hyx : w.residueH2 hn y = w.residueH2 hn x :=
    (w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hn hϖ rfl u).trans
      (congrArg Multiplicative.toAdd hb)
  have hxy : w.residueH2 hn (x - y) = 0 := by rw [map_sub, hyx, sub_self]
  -- the change of level sends `y` to `κ(π) ⌣ κ(u)` at level `m`
  rw [← sub_add_cancel x y, map_add, map_add, map_add,
    w.residueH2_explicitCoeff2_kummerCoeffPow_eq_zero hn hmn hxy, hxy, zero_add, zero_add, hy,
    explicitCoeff2_explicitCup11 (hμ' := continuous_of_discreteTopology)
      (hequiv' := smul_tmulPairing) (hcM := continuous_of_discreteTopology)
      (hcN := continuous_of_discreteTopology) (hcP := continuous_of_discreteTopology)
      (fP := mapDistribMulActionHom 2 (kummerCoeffPow K hmn))
      (hpair := fun _ _ ↦ (mapDistribMulActionHom_apply _ _).trans (map_tmulPairing _ _ _)),
    explicitCoeff1_kummerCoeffPow_kummerMap, explicitCoeff1_kummerCoeffPow_kummerMap,
    w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hm hϖ rfl u,
    w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible hn hϖ rfl u,
    explicitCoeff1_kummerCoeffPow_kummerMap]

/-- **The residue commutes with change of level**, for the change of level
`TauCeti.kummerTensorPow` on Mathlib's continuous cohomology: for `m ∣ n`, the residue at level `m`
of the image of `x ∈ H²(K, μₙ ⊗ μₙ)` in `H²(K, μₘ ⊗ μₘ)` is the image under `μₙ → μₘ` of the residue
of `x` at level `n`. -/
theorem residueH2_kummerTensorPow
    (x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)) :
    w.residueH2 (hn.natCast_of_dvd hmn)
        ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
          (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K m) 2)).symm
          (kummerTensorPow K hmn 2 2 (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
            (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) x))) =
      explicitCoeff1 _ _ (kummerCoeffPow (ResidueField O) hmn) continuous_of_discreteTopology
        (w.residueH2 hn x) := by
  -- `kummerTensorPow` is the map on cohomology of the equivariant map `μₙ^{⊗2} → μₘ^{⊗2}`
  have hmap : kummerTensorPow K hmn 2 2 = (continuousCohomologyFunctor _ _ 2).map
      (ofDiscreteModuleMap
        (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)).toAddMonoidHom.toIntLinearMap
        fun g t ↦ map_smul (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)) g t) := by
    rw [kummerTensorPow_eq_continuousCohomologyFunctor_map]
    congr 1
    ext t
    -- the coefficient object `ofDiscreteModule` has the tensor power as its carrier
    have h := (mapDistribMulActionHom_apply (kummerCoeffPow K hmn)
      (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm
    exact (ofDiscreteModuleMap_hom_apply (M := DiagonalTensorPower (AbsoluteGaloisGroup K)
      (KummerCoeff K n) 2) _ _ t).trans (h.trans (ofDiscreteModuleMap_hom_apply
        (mapDistribMulActionHom 2 (kummerCoeffPow K hmn)).toAddMonoidHom.toIntLinearMap _ t).symm)
  rw [hmap, explicitH2AddEquivContinuousCohomology_coeffMap, AddEquiv.symm_apply_apply]
  exact w.residueH2_explicitCoeff2_kummerCoeffPow hn hmn x

end Level

/-! ### Comparison with the tame symbol -/

/-- **The Galois residue and the tame symbol.** For a surjective discrete valuation `v` of `K` and
`n` invertible in the residue field, the residue of the Galois symbol of `x ∈ K₂(K)` is minus the
Kummer class of the tame symbol of `x`. -/
theorem residueH2_galoisSymbol {v : Valuation K (WithZero (Multiplicative ℤ))}
    [IsDiscreteValuationRing v.valuationSubring] (hv : Function.Surjective v)
    (w : SepPlace v.valuationSubring) (hn : IsUnit (n : v.valuationSubring)) (x : SymbolGroup K) :
    w.residueH2 hn ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm
        (galoisSymbol hn.natCast_of_algebra 2 ((MilnorK.degreeTwoEquiv K).symm x))) =
      -(kummerMap (ResidueField v.valuationSubring) n hn.natCast_of_algebra
        (v.tameSymbolHom x).toMul).toAdd := by
  have hnK : IsUnit (n : K) := hn.natCast_of_algebra
  have hnk : IsUnit (n : ResidueField v.valuationSubring) := hn.natCast_of_algebra
  obtain ⟨t, ht⟩ := v.surjective_iff_exists_ord_eq_one.1 hv
  have htO : (t : K) ∈ v.valuationSubring :=
    v.mem_valuationSubring_iff_ord_nonneg.2 (ht.ge.trans' zero_le_one)
  have hϖ : Irreducible (⟨t, htO⟩ : v.valuationSubring) :=
    (v.irreducible_iff_ord_eq_one hv _).2 ht
  let φ : SymbolGroup K →+ _ := ((w.residueH2 hn).comp
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm.toAddMonoidHom).comp
    ((galoisSymbol hnK 2).comp
      (MilnorK.degreeTwoEquiv K).symm.toLinearMap.toAddMonoidHom)
  let ψ : SymbolGroup K →+ _ := -((kummerMap (ResidueField v.valuationSubring) n
    hnk).toAdditiveLeft.comp v.tameSymbolHom)
  have hφ (y : SymbolGroup K) : φ y = w.residueH2 hn
      ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)).symm
          (galoisSymbol hnK 2 ((MilnorK.degreeTwoEquiv K).symm y))) := by
    simp only [φ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap]
  have hψ (y : SymbolGroup K) : ψ y = -(kummerMap (ResidueField v.valuationSubring) n
      hnk (v.tameSymbolHom y).toMul).toAdd := by
    simp only [ψ, neg_apply, AddMonoidHom.comp_apply,
      MonoidHom.toAdditiveLeft_apply_apply]
  rw [← hφ, ← hψ]
  refine DFunLike.congr_fun (v.symbolGroup_hom_ext (φ := φ) (ψ := ψ) ht (fun u u' ↦ ?_)
    fun u ↦ ?_) x
  · rw [hφ, hψ, galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11,
      AddEquiv.symm_apply_apply, w.residueH2_explicitCup11_kummerMap_coe_kummerMap_coe hn,
      v.tameSymbolHom_symbol_coe_coe, toMul_zero, map_one, toAdd_one, neg_zero]
  · rw [hφ, hψ, galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11,
      AddEquiv.symm_apply_apply,
      w.residueH2_explicitCup11_kummerMap_coe_kummerMap_of_irreducible hn hϖ rfl,
      v.tameSymbolHom_symbol_coe_of_ord_eq_one u ht, toMul_ofMul]

end ValuationSubring.SepPlace
