/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.NatCastValuation

/-!
# Unramified Galois cohomology and the unramified local condition of an isogeny

Let `φ : W₁ → W₂` be an isogeny of elliptic curves over a nonarchimedean local field `K`. The
**unramified kernel cohomology**

```text
φ.unramifiedKerCohomology = unramifiedH1 K (ofIsogeny φ).KerCoeff ≤ H¹(G_K, E₁[φ])
```

consists of the degree-one classes vanishing on the inertia subgroup `I_K`. This is the isogeny
analogue of `WeierstrassCurve.unramifiedTorsionCohomology` and
`WeierstrassCurve.unramifiedOutsideTorsionCohomology` in
`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Unramified.lean`. Downstream, these
local identifications and order formulas feed finite-support ramification control for `Sel_φ`
(`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/Isogeny/Unramified.lean`) and
local Tate duality comparisons between `Sel_φ` and `Sel_φ̂` (such as Cassels' isogeny-invariance
formula for the Birch–Swinnerton-Dyer quotient).

Since `E₁(Kˢ)[φ]` is finite (`TauCeti.Isogeny.finite_kerCoeff_ofIsogeny`), the Frobenius order
formula (`TauCeti.natCard_unramifiedH1_eq_natCard_H0`) and the invariant identification
`H⁰(G_K, E₁[φ]) ≃+ E₁(K)[φ]` (`TauCeti.Isogeny.Hom.kerPointMapEquivInvariants`) give

```text
#φ.unramifiedKerCohomology = #E₁(K)[φ]
```

for every isogeny `φ`, with no separability, good-reduction, or residue-characteristic assumption
(`TauCeti.Isogeny.natCard_unramifiedKerCohomology_eq_natCard_ker`).

When `W₁` has good reduction over `𝒪[K]` and `deg φ` is prime to the residue characteristic, any
point `Q ∈ E₁(Kˢ)` with `φ(Q) = P ∈ E₂(K)` satisfies `deg φ • Q = φ̂(P) ∈ E₁(K)`, so inertia fixes
`Q` (`TauCeti.Isogeny.smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff`). Thus the local
Kummer image is unramified (`TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`).

Over any nonarchimedean local field `K`, if both `W₁` and `W₂` have elliptic integral models over
`𝒪[K]` and `(φ.degree : 𝓀[K]) ≠ 0`, transporting along `K ≃+* K_{maximalPrime K}` identifies the
local Kummer-cokernel index `[E₂(K) : φ(E₁(K))]` with `#E₁(K)[φ]`, matching
`#φ.unramifiedKerCohomology`. Hence the local Kummer condition **coincides** with the unramified
cohomology (`TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology` and
`TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`).

## Main definitions

* `TauCeti.Isogeny.unramifiedKerCohomology`: the subgroup `unramifiedH1 K E₁[φ]` of
  `H¹(G_K, E₁[φ])`.
* `TauCeti.Isogeny.unramifiedOutsideKerCohomology`: the global subgroup of `H¹(G_K, E₁[φ])`
  consisting of classes unramified at every prime `v ∉ S`.

## Main results

* `TauCeti.Isogeny.natCard_unramifiedKerCohomology_eq_natCard_ker`: `#H¹_ur(K, E₁[φ]) = #E₁(K)[φ]`.
* `TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`: at good reduction of `W₁` prime to
  `deg φ`, every Kummer class is unramified.
* `TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology`,
  `TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`: over a nonarchimedean local field
  `K`, when both `W₁` and `W₂` have elliptic integral models over `𝒪[K]` and
  `(φ.degree : 𝓀[K]) ≠ 0`, the local Kummer image equals `H¹_ur(K, E₁[φ])`.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Lemma 3.2 and §6.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  I.5 and I.6.
* E. F. Schaefer, *Class groups and Selmer groups*, J. Number Theory 56 (1996), 79–114, §3.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VIII.1.5 and X.4.
-/

public noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology _root_.ValuativeRel
open Hom (ofIsogeny)

section Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The unramified kernel cohomology `H¹_ur(K, E₁[φ])`**: the subgroup of `H¹(G_K, E₁[φ])`
consisting of classes whose restriction to the inertia subgroup vanishes. -/
def unramifiedKerCohomology :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  unramifiedH1 K (ofIsogeny φ).KerCoeff

/-- `unramifiedKerCohomology` is `TauCeti.unramifiedH1` on `(ofIsogeny φ).KerCoeff`. -/
theorem unramifiedKerCohomology_eq_unramifiedH1 :
    φ.unramifiedKerCohomology = unramifiedH1 K (ofIsogeny φ).KerCoeff :=
  (rfl)

/-- A class in `H¹(G_K, E₁[φ])` is unramified exactly when its restriction to inertia vanishes. -/
@[simp]
theorem mem_unramifiedKerCohomology_iff
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.unramifiedKerCohomology ↔
      explicitRes1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff
        (separableClosureInertiaSubgroup K) c = 0 := by
  rw [unramifiedKerCohomology_eq_unramifiedH1, mem_unramifiedH1_iff]

/-- `φ.unramifiedKerCohomology` is finite, since `(ofIsogeny φ).KerCoeff` is finite. -/
instance finite_unramifiedKerCohomology : Finite φ.unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  infer_instance

/-- **The unramified cohomology of `E₁[φ]` has the order of the rational kernel `E₁(K)[φ]`.** No
separability, good-reduction, or residue-characteristic assumption is needed. -/
theorem natCard_unramifiedKerCohomology_eq_natCard_ker [DecidableEq K] :
    Nat.card φ.unramifiedKerCohomology = Nat.card (ofIsogeny φ).pointMapHom.ker := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  exact (natCard_unramifiedH1_eq_natCard_H0 K (ofIsogeny φ).KerCoeff).trans
    (Nat.card_congr (ofIsogeny φ).kerPointMapEquivInvariants.symm.toEquiv)

/-- Inclusion `E₁[φ] → E₁[deg φ]` carries unramified classes to unramified classes. -/
theorem explicitCoeff1_kerCoeffToTorsionCoeff_mem_unramifiedTorsionCohomology
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    (hc : c ∈ φ.unramifiedKerCohomology) :
    explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c ∈
      W₁.unramifiedTorsionCohomology φ.degree := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1]
  rw [unramifiedKerCohomology_eq_unramifiedH1] at hc
  exact φ.kerCoeffToTorsionCoeff.explicitCoeff1_mem_unramifiedH1 continuous_of_discreteTopology hc

/-- Projection `E₁[deg φ] → E₂[φ̂]` carries unramified classes to unramified classes. -/
theorem explicitCoeff1_torsionCoeffToDualKerCoeff_mem_unramifiedKerCohomology
    {c : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)}
    (hc : c ∈ W₁.unramifiedTorsionCohomology φ.degree) :
    explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology c ∈
      φ.dual.unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  rw [unramifiedTorsionCohomology_eq_unramifiedH1] at hc
  exact φ.torsionCoeffToDualKerCoeff.explicitCoeff1_mem_unramifiedH1
    continuous_of_discreteTopology hc

/-- **Unramified kernel classes restrict to unramified classes** along any valuative extension of
nonarchimedean local fields, with no reduction hypothesis on `W₁` or `W₂`. -/
theorem kerRes_mem_unramifiedKerCohomology {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    (hc : c ∈ φ.unramifiedKerCohomology) :
    φ.kerRes τ c ∈ (φ.baseChange L).unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1] at hc ⊢
  rw [kerRes_eq_explicitMap1]
  exact τ.explicitMap1_mem_unramifiedH1 (φ.kerCoeffBaseChange τ) continuous_of_discreteTopology
    (φ.kerCoeffBaseChange_smul τ) hc

end Local

/-! ### Good reduction away from the degree -/

section GoodReduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

variable {φ} in
/-- **At good reduction of `W₁` prime to `deg φ`, inertia fixes every `φ`-preimage of a `K`-rational
point of `W₂`.** Indeed `φ̂ ∘ φ = [deg φ]` sends `Q` to the `K`-rational point `φ̂(P)`. -/
theorem smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  cases Subsingleton.elim ‹DecidableEq K› (fun a b ↦ Classical.propDecidable (a = b))
  classical
  have hdegQ : φ.degree • Q = W₁.basePointCoeff ((ofIsogeny φ.dual).pointMap P) := by
    rw [← φ.pointCoeffMap_dual_pointCoeffMap Q, hQ, Hom.pointCoeffMap_basePointCoeff]
  exact W₁.smul_pointCoeff_eq_self_of_mem_inertiaSubgroup hdeg hdegQ hσ

/-- **At good reduction of `W₁` prime to `deg φ`, inertia acts trivially on `E₁(Kˢ)[φ]`.** -/
theorem smul_kerCoeff_eq_self_of_mem_inertiaSubgroup (hdeg : (φ.degree : 𝓀[K]) ≠ 0)
    (Q : (ofIsogeny φ).KerCoeff) {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  classical
  have hQ : (ofIsogeny φ).pointCoeffMap (Q : W₁.PointCoeff) = W₂.basePointCoeff 0 := by
    rw [map_zero]
    exact Q.property
  exact Subtype.ext (smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ)

variable {φ} in
/-- The Kummer cocycle of a `φ`-preimage of a `K`-rational point vanishes on inertia when `W₁` has
good reduction and `deg φ` is prime to the residue characteristic. -/
theorem kummerCocycle_eq_zero_of_mem_inertiaSubgroup [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    Hom.kummerCocycle hQ (absoluteGaloisGroupRestrictEquiv K σ) = 0 := by
  apply Subtype.ext
  rw [Hom.coe_kummerCocycle,
    smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ, sub_self]
  rfl

/-- **At good reduction of `W₁` prime to `deg φ`, every Kummer class of `φ` is unramified.** -/
theorem kummerMap_mem_unramifiedKerCohomology [DecidableEq K]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) (P : W₂.toAffine.Point) :
    φ.kummerMap P ∈ φ.unramifiedKerCohomology := by
  obtain ⟨Q, hQ⟩ := φ.pointCoeffMap_ofIsogeny_surjective (W₂.basePointCoeff P)
  rw [unramifiedKerCohomology_eq_unramifiedH1, kummerMap_eq_H1pi hQ,
    QuotientAddGroup.mk'_apply]
  exact mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup
    (f := ⟨Hom.kummerCocycle hQ, Hom.kummerCocycle_mem_Z1 hQ⟩)
    fun _ hσ ↦ kummerCocycle_eq_zero_of_mem_inertiaSubgroup hdeg hQ hσ

/-- **At good reduction of `W₁` prime to `deg φ`, the local Kummer image lies in the unramified
cohomology.** -/
theorem range_kummerMap_le_unramifiedKerCohomology [DecidableEq K]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.kummerMap.range ≤ φ.unramifiedKerCohomology := by
  rintro _ ⟨P, rfl⟩
  exact φ.kummerMap_mem_unramifiedKerCohomology hdeg P

/-- **At good reduction of `W₁` prime to `deg φ`, the kernel of `H¹(G_K, E₁[φ]) → H¹(G_K, E₁)` is
contained in `H¹_ur(K, E₁[φ])`.** Unlike `range_kummerMap_le_unramifiedKerCohomology`, this form
needs no `DecidableEq K` or explicit separability instance. -/
theorem localKummerCondition_le_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition ≤
      φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  rw [← range_kummerMap]
  exact φ.range_kummerMap_le_unramifiedKerCohomology hdeg

end GoodReduction

/-! ### Equality with the local Kummer condition at good reduction -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  [IsIntegral 𝒪[K] W₂] [(integralModel 𝒪[K] W₂).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

private theorem index_range_eq_card_ker_of_isElliptic_integralModel_of_localField
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
    [IsIntegral 𝒪[K] W₂] [(integralModel 𝒪[K] W₂).IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    (ofIsogeny φ).pointMapHom.range.index = Nat.card (ofIsogeny φ).pointMapHom.ker := by
  classical
  let u := TauCeti.maximalPrime K
  have : Finite ((valuation K).valuationSubring ⧸ u.asIdeal) := inferInstanceAs (Finite 𝓀[K])
  let i := algebraMap K (u.adicCompletion K)
  let eO : 𝒪[K] ≃+* 𝒪[u.adicCompletion K] :=
    (RingEquiv.ofBijective _
      (TauCeti.bijective_algebraMap_adicCompletionIntegers_maximalPrime K)).trans
      u.integerEquivAdicCompletionIntegers.symm
  have heO (x : 𝒪[K]) : (eO x : u.adicCompletion K) = i (x : K) := by
    rw [← u.coe_integerEquivAdicCompletionIntegers (eO x)]
    simp only [eO, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
      RingEquiv.ofBijective_apply]
    -- `algebraMap 𝒪[K] (u.adicCompletionIntegers K) x` coerces to `i (x : K)` definitionally.
    rfl
  have hbase₁ : ((integralModel 𝒪[K] W₁).map eO.toRingHom).baseChange (u.adicCompletion K) =
      W₁.map i := by
    conv_rhs => rw [← baseChange_integralModel_eq 𝒪[K] W₁]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg _ (RingHom.ext heO)
  have hbase₂ : ((integralModel 𝒪[K] W₂).map eO.toRingHom).baseChange (u.adicCompletion K) =
      W₂.map i := by
    conv_rhs => rw [← baseChange_integralModel_eq 𝒪[K] W₂]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg _ (RingHom.ext heO)
  have : IsIntegral 𝒪[u.adicCompletion K] (W₁.map i) :=
    ⟨(integralModel 𝒪[K] W₁).map eO.toRingHom, hbase₁.symm⟩
  have : (integralModel 𝒪[u.adicCompletion K] (W₁.map i)).IsElliptic := by
    rw [integralModel_eq_of_baseChange_eq hbase₁]
    infer_instance
  have : IsIntegral 𝒪[u.adicCompletion K] (W₂.map i) :=
    ⟨(integralModel 𝒪[K] W₂).map eO.toRingHom, hbase₂.symm⟩
  have : (integralModel 𝒪[u.adicCompletion K] (W₂.map i)).IsElliptic := by
    rw [integralModel_eq_of_baseChange_eq hbase₂]
    infer_instance
  let f : Hom (W₁.map i).toAffine (W₂.map i).toAffine := (ofIsogeny φ).map i
  have hidx := Hom.index_range_eq_card_ker_of_isElliptic_integralModel f (by
    rw [Hom.degree_map, Hom.degree_ofIsogeny]
    exact TauCeti.natCast_notMem_maximalPrime hdeg)
  let eqv₁ := Affine.Point.mapAlongAddEquiv (W := W₁) i
    (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K)
  let eqv₂ := Affine.Point.mapAlongAddEquiv (W := W₂) i
    (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K)
  have hpt (P : W₁.toAffine.Point) :
      eqv₂ ((ofIsogeny φ).pointMapHom P) = f.pointMapHom (eqv₁ P) := by
    simpa only [eqv₁, eqv₂, Affine.Point.mapAlongAddEquiv_apply, Hom.pointMapHom_apply, f] using
      (Hom.pointMap_map (ofIsogeny φ) i P).symm
  have hrange : (ofIsogeny φ).pointMapHom.range.map (eqv₂ : _ →+ _) = f.pointMapHom.range := by
    ext Q
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨eqv₁ P, (hpt P).symm⟩
    · rintro ⟨Q', rfl⟩
      obtain ⟨P, rfl⟩ := eqv₁.surjective Q'
      exact ⟨(ofIsogeny φ).pointMapHom P, ⟨P, rfl⟩, hpt P⟩
  have hcardKer : Nat.card (ofIsogeny φ).pointMapHom.ker = Nat.card f.pointMapHom.ker :=
    Nat.card_congr (Equiv.subtypeEquiv eqv₁.toEquiv fun P ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, AddEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, ← hpt P, AddEquiv.map_eq_zero_iff])
  rw [← hrange, AddSubgroup.index_map_equiv] at hidx
  rw [hidx, hcardKer]

/-- Over any nonarchimedean local field `K`, if both `W₁` and `W₂` have elliptic integral models
over `𝒪[K]` and `(φ.degree : 𝓀[K]) ≠ 0`, then the local Selmer condition
`ker(H¹(G_K, E₁[φ]) → H¹(G_K, E₁))` equals `φ.unramifiedKerCohomology`. -/
theorem localKummerCondition_eq_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition = φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  refine AddSubgroup.eq_of_le_of_card_ge
    (φ.localKummerCondition_le_unramifiedKerCohomology hdeg) ?_
  rw [φ.natCard_unramifiedKerCohomology_eq_natCard_ker, ← range_kummerMap, natCard_range_kummerMap,
    index_range_eq_card_ker_of_isElliptic_integralModel_of_localField φ hdeg]

/-- Over any nonarchimedean local field `K`, if both `W₁` and `W₂` have elliptic integral models
over `𝒪[K]` and `(φ.degree : 𝓀[K]) ≠ 0`, then the image of the local Kummer map equals
`φ.unramifiedKerCohomology`. -/
theorem range_kummerMap_eq_unramifiedKerCohomology [DecidableEq K]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.kummerMap.range = φ.unramifiedKerCohomology := by
  rw [range_kummerMap]
  exact φ.localKummerCondition_eq_unramifiedKerCohomology hdeg

end LocalField

/-! ### Global classes unramified outside `S` -/

section Global

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The classes of `H¹(G_K, E₁[φ])` unramified outside `S`**: those whose restriction to `K_v`
along `τ v` is unramified for every height-one prime `v ∉ S`. Here `hfinite` supplies finite
residue fields `R ⧸ v.asIdeal` at every height-one prime `v ∉ S` (so the completions `K_v` outside
`S` are nonarchimedean local fields); no finiteness is required at primes in `S`. -/
def unramifiedOutsideKerCohomology (S : Set (HeightOneSpectrum R))
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
    letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
    ((φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology).comap (φ.kerRes (τ v))

/-- `unramifiedOutsideKerCohomology` is the infimum over `v ∉ S` of the pullbacks along `φ.kerRes`
of the local unramified kernel cohomology subgroups. -/
theorem unramifiedOutsideKerCohomology_def (S : Set (HeightOneSpectrum R))
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    φ.unramifiedOutsideKerCohomology τ S hfinite =
      ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        ((φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology).comap (φ.kerRes (τ v)) :=
  (rfl)

variable {φ τ} in
/-- A class in `H¹(G_K, E₁[φ])` is unramified outside `S` iff its restriction to every `K_v` with
`v ∉ S` lies in `(φ.baseChange K_v).unramifiedKerCohomology`. -/
@[simp]
theorem mem_unramifiedOutsideKerCohomology_iff {S : Set (HeightOneSpectrum R)}
    {hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)}
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.unramifiedOutsideKerCohomology τ S hfinite ↔
      ∀ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        φ.kerRes (τ v) c ∈ (φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology := by
  simp only [unramifiedOutsideKerCohomology, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Enlarging the exceptional set `S` enlarges `unramifiedOutsideKerCohomology`. -/
theorem unramifiedOutsideKerCohomology_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T)
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    φ.unramifiedOutsideKerCohomology τ S hfinite ≤
      φ.unramifiedOutsideKerCohomology τ T (fun v hv ↦ hfinite v fun hvS ↦ hv (hST hvS)) :=
  fun _ hc ↦ mem_unramifiedOutsideKerCohomology_iff.2 fun v hv ↦
    mem_unramifiedOutsideKerCohomology_iff.1 hc v (fun hvS ↦ hv (hST hvS))

end Global

end TauCeti.Isogeny
