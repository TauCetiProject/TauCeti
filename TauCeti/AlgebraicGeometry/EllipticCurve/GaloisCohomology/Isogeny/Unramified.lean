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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.Algebra.CharP.LocalRing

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

When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant (an
elliptic integral model) and `deg φ` is nonzero in `𝓀[K]`, any point `Q ∈ E₁(Kˢ)` with
`φ(Q) = P ∈ E₂(K)` satisfies `deg φ • Q = φ̂(P) ∈ E₁(K)`, so inertia fixes `Q`
(`TauCeti.Isogeny.smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff`). Thus the local
Kummer image is unramified (`TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`).

Over any nonarchimedean local field `K`, if both displayed equations `W₁` and `W₂` are integral
over `𝒪[K]` with unit discriminant (elliptic integral models) and `(φ.degree : 𝓀[K]) ≠ 0`,
transporting along `K ≃+* K_{maximalPrime K}` identifies the local Kummer-cokernel index
`[E₂(K) : φ(E₁(K))]` with `#E₁(K)[φ]`, matching `#φ.unramifiedKerCohomology`. Hence the local
Kummer condition **coincides** with the unramified cohomology
(`TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology` and
`TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`).

## Main definitions

* `TauCeti.Isogeny.unramifiedKerCohomology`: the subgroup `unramifiedH1 K E₁[φ]` of
  `H¹(G_K, E₁[φ])`.
* `TauCeti.Isogeny.unramifiedOutsideKerCohomology`: the global subgroup of `H¹(G_K, E₁[φ])`
  consisting of classes unramified at every prime `v ∉ S`.

## Main results

* `TauCeti.Isogeny.natCard_unramifiedKerCohomology_eq_natCard_ker`: `#H¹_ur(K, E₁[φ]) = #E₁(K)[φ]`.
* `TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`: when the displayed source equation
  `W₁` is integral over `𝒪[K]` with unit discriminant and `(φ.degree : 𝓀[K]) ≠ 0`, every Kummer
  class is unramified.
* `TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology`,
  `TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`: over a nonarchimedean local field
  `K`, when both displayed equations `W₁` and `W₂` are integral over `𝒪[K]` with unit discriminant
  and `(φ.degree : 𝓀[K]) ≠ 0`, the local Kummer image equals `H¹_ur(K, E₁[φ])`.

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

/-! ### Integral source model with unit discriminant and degree prime to residue characteristic -/

section GoodReduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

variable {φ} in
/-- **When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`, inertia fixes every `φ`-preimage of a `K`-rational point of `W₂`.**
Indeed `φ̂ ∘ φ = [deg φ]` sends `Q` to the `K`-rational point `φ̂(P)`. -/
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

/-- **When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`, inertia acts trivially on `E₁(Kˢ)[φ]`.** -/
theorem smul_kerCoeff_eq_self_of_mem_inertiaSubgroup (hdeg : (φ.degree : 𝓀[K]) ≠ 0)
    (Q : (ofIsogeny φ).KerCoeff) {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  classical
  have hQ : (ofIsogeny φ).pointCoeffMap (Q : W₁.PointCoeff) = W₂.basePointCoeff 0 := by
    rw [map_zero]
    exact Q.property
  exact Subtype.ext (smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ)

variable {φ} in
/-- The Kummer cocycle of a `φ`-preimage of a `K`-rational point vanishes on inertia when the
displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`. -/
theorem kummerCocycle_eq_zero_of_mem_inertiaSubgroup [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    Hom.kummerCocycle hQ (absoluteGaloisGroupRestrictEquiv K σ) = 0 := by
  apply Subtype.ext
  rw [Hom.coe_kummerCocycle,
    smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ, sub_self]
  rfl

/-- **When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`, every Kummer class of `φ` is unramified.** -/
theorem kummerMap_mem_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) (P : W₂.toAffine.Point) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap P ∈ φ.unramifiedKerCohomology := by
  intro _
  obtain ⟨Q, hQ⟩ := φ.pointCoeffMap_ofIsogeny_surjective (W₂.basePointCoeff P)
  rw [unramifiedKerCohomology_eq_unramifiedH1, kummerMap_eq_H1pi hQ,
    QuotientAddGroup.mk'_apply]
  exact mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup
    (f := ⟨Hom.kummerCocycle hQ, Hom.kummerCocycle_mem_Z1 hQ⟩)
    fun _ hσ ↦ kummerCocycle_eq_zero_of_mem_inertiaSubgroup hdeg hQ hσ

/-- **When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`, the local Kummer image lies in the unramified cohomology.** -/
theorem range_kummerMap_le_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap.range ≤ φ.unramifiedKerCohomology := by
  intro _
  rintro _ ⟨P, rfl⟩
  exact φ.kummerMap_mem_unramifiedKerCohomology hdeg P

/-- **When the displayed source equation `W₁` is integral over `𝒪[K]` with unit discriminant and
`(φ.degree : 𝓀[K]) ≠ 0`, the kernel of `H¹(G_K, E₁[φ]) → H¹(G_K, E₁)` is contained in
`H¹_ur(K, E₁[φ])`.** Unlike `range_kummerMap_le_unramifiedKerCohomology`, this form needs no
`DecidableEq K`. -/
theorem localKummerCondition_le_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition ≤
      φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  rw [← range_kummerMap]
  exact φ.range_kummerMap_le_unramifiedKerCohomology hdeg

end GoodReduction

/-! ### Equality with the local Kummer condition at integral models with unit discriminant -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  [IsIntegral 𝒪[K] W₂] [(integralModel 𝒪[K] W₂).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- Over any nonarchimedean local field `K`, if both displayed equations `W₁` and `W₂` are integral
over `𝒪[K]` with unit discriminant (elliptic integral models) and `(φ.degree : 𝓀[K]) ≠ 0`, then
the local Selmer condition `ker(H¹(G_K, E₁[φ]) → H¹(G_K, E₁))` equals
`φ.unramifiedKerCohomology`. -/
theorem localKummerCondition_eq_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition = φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  refine AddSubgroup.eq_of_le_of_card_ge
    (φ.localKummerCondition_le_unramifiedKerCohomology hdeg) ?_
  rw [φ.natCard_unramifiedKerCohomology_eq_natCard_ker, ← range_kummerMap, natCard_range_kummerMap,
    Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField (ofIsogeny φ)
      (by rwa [Hom.degree_ofIsogeny])]

/-- Over any nonarchimedean local field `K`, if both displayed equations `W₁` and `W₂` are integral
over `𝒪[K]` with unit discriminant (elliptic integral models) and `(φ.degree : 𝓀[K]) ≠ 0`, then
the image of the local Kummer map equals `φ.unramifiedKerCohomology`. -/
theorem range_kummerMap_eq_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap.range = φ.unramifiedKerCohomology := by
  intro _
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
