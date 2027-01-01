/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.LocalSubring
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
public import TauCeti.RingTheory.LocalRing.Localization
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Centres of local subrings on integral schemes

Let `X` be an irreducible scheme with function field `K = X.functionField`.  The local ring
`𝒪_{X,x}` maps to `K` with image `X.stalkSubring x`; `stalkLocalSubring x : LocalSubring K`
bundles this image as a local subring.  A *centre* of a local subring `T` of `K` on `X` is a point
`x` such that `T` dominates `𝒪_{X,x}`, i.e. `stalkLocalSubring x ≤ T` in Mathlib's domination
order on local subrings.  This is §0.5 of the LocalUniformization roadmap: it extends the uniqueness
of centres on a separated scheme from valuation rings to arbitrary local subrings, and describes the
affine-chart bijection between points and localizations inside the function field.

The definitions and their characteristic lemmas only require `[IrreducibleSpace X]`; the results on
centres require `[IsIntegral X]`, so that the stalk map to the function field is injective.

## Main definitions

* `TauCeti.AlgebraicGeometry.Scheme.stalkLocalSubring`: `LocalSubring.mk (X.stalkSubring x)`,
  the local ring `𝒪_{X,x}` as a local subring of `X.functionField`.  Membership in its underlying
  subring is `AlgebraicGeometry.Scheme.mem_stalkSubring_iff`, and `X.stalkSubringEquiv x` is the
  equivalence `𝒪_{X,x} ≃+* X.stalkSubring x`.
* `LocalSubring.IsCenter`: `T.IsCenter x` is `stalkLocalSubring x ≤ T`, with characteristic lemmas
  `LocalSubring.isCenter_iff` and `LocalSubring.isCenter_stalkLocalSubring` (and the projection
  `stalkLocalSubring_toSubring`).
* `AlgebraicGeometry.IsAffineOpen.stalkPrime`: for `x : U` on an affine open `U`, the prime of the
  section image `A := (X.germToFunctionField U).hom.range` whose localization in `K` is `𝒪_{X,x}`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.exists_isCenter_of_forall_mem` (available as
  `hU.exists_isCenter_of_forall_mem`): if `U` is a nonempty affine open and `Γ(X, U) ⊆ T`, then
  the point of `U` cut out by `m_T ∩ Γ(X, U)` is a centre of `T`.
* `TauCeti.AlgebraicGeometry.Scheme.isCenter_unique`: on a separated scheme a local subring has
  at most one centre.
* `AlgebraicGeometry.IsAffineOpen.stalkLocalSubring_eq_ofPrime`,
  `AlgebraicGeometry.IsAffineOpen.stalkLocalSubring_injective` and
  `AlgebraicGeometry.IsAffineOpen.range_stalkLocalSubring`: on a nonempty affine open `U`,
  `x ↦ 𝒪_{X,x}` is injective with range the localizations `LocalSubring.ofPrime A P` of the
  section image `A := (X.germToFunctionField U).hom.range` at its primes.
* `AlgebraicGeometry.IsAffineOpen.mem_of_forall_mem_of_isSeparated`: if `X` is separated and
  `Γ(X, U) ⊆ 𝒪_{X,x}` for a nonempty affine open `U`, then `x ∈ U`.

The affine-open localization used in the proofs is Mathlib's
`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk` (and its variant
`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk'`), and the chart isomorphism
`AlgebraicGeometry.IsAffineOpen.isoSpec` has a bijective underlying map
`hU.isoSpec.hom.homeomorph.bijective`.

## References

* [The Stacks Project](https://stacks.math.columbia.edu/), Tags 01J7, 01KM.
* The LocalUniformization roadmap, §0.5.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The local ring `𝒪_{X,x}` at `x`, viewed as a local subring of the function field `K(X)`.
This is TauCeti's stalk subring `X.stalkSubring x`, bundled as a `LocalSubring`. -/
noncomputable abbrev stalkLocalSubring (x : X) : LocalSubring X.functionField :=
  LocalSubring.mk (X.stalkSubring x)

@[simp]
theorem stalkLocalSubring_toSubring (x : X) :
    (stalkLocalSubring x).toSubring = X.stalkSubring x := rfl

end TauCeti.AlgebraicGeometry.Scheme

namespace LocalSubring

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- A point `x` is a **centre** of the local subring `T` of the function field when `T` dominates
the local ring `𝒪_{X,x}`, i.e. `𝒪_{X,x} ≤ T` in the domination order on local subrings. -/
def IsCenter (T : LocalSubring X.functionField) (x : X) : Prop :=
  TauCeti.AlgebraicGeometry.Scheme.stalkLocalSubring x ≤ T

@[simp]
theorem isCenter_iff {T : LocalSubring X.functionField} {x : X} :
    T.IsCenter x ↔ TauCeti.AlgebraicGeometry.Scheme.stalkLocalSubring x ≤ T := Iff.rfl

theorem isCenter_stalkLocalSubring (x : X) :
    (TauCeti.AlgebraicGeometry.Scheme.stalkLocalSubring x).IsCenter x := le_rfl

/-- The domination relation underlying `IsCenter`. -/
theorem IsCenter.le {T : LocalSubring X.functionField} {x : X} (h : T.IsCenter x) :
    TauCeti.AlgebraicGeometry.Scheme.stalkLocalSubring x ≤ T := h

/-- A centre of `T` has `X.stalkSubring x ≤ T.toSubring`. -/
theorem IsCenter.stalkSubring_le {T : LocalSubring X.functionField} {x : X} (h : T.IsCenter x) :
    X.stalkSubring x ≤ T.toSubring := by
  exact h.le.1

/-- The inclusion of a stalk subring at a centre of `T` is local. -/
theorem IsCenter.isLocalHom_inclusion {T : LocalSubring X.functionField} {x : X}
    (h : T.IsCenter x) : IsLocalHom (Subring.inclusion h.stalkSubring_le) := by
  exact h.le.2

end LocalSubring

namespace TauCeti.AlgebraicGeometry.Scheme

open LocalSubring

variable [IsIntegral X]

private theorem iota_comp_fromSpecStalk {T : LocalSubring X.functionField} {x : X}
    (h : T.IsCenter x) :
    Spec.map (CommRingCat.ofHom (Subring.subtype T.toSubring)) ≫
      (Spec.map (CommRingCat.ofHom ((Subring.inclusion h.stalkSubring_le).comp
        (X.stalkSubringEquiv x).toRingHom)) ≫
          X.fromSpecStalk x) = X.fromSpecStalk (genericPoint X) := by
  rw [← Category.assoc, ← Spec.map_comp]
  have hmap : CommRingCat.ofHom ((Subring.inclusion h.stalkSubring_le).comp
      (X.stalkSubringEquiv x).toRingHom) ≫
      CommRingCat.ofHom (Subring.subtype T.toSubring) =
        X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Subring.subtype_apply, Subring.coe_inclusion, RingEquiv.coe_toRingHom,
      Scheme.coe_stalkSubringEquiv_apply]
    rw [← TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes
      ((genericPoint_spec X).specializes trivial) a, RingHom.algebraMap_toAlgebra]
    simp only [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply]
  rw [hmap]
  exact X.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes trivial)

/-- The `SpecToEquivOfLocalRing` witness attached to a centre `z` of `T`, together with the
compatibility of the resulting morphism `Spec T.toSubring ⟶ X` with the generic point. -/
private noncomputable def centreWitness {T : LocalSubring X.functionField} {z : X}
    (h : T.IsCenter z) :
    { w : Σ w : X, { f : X.presheaf.stalk w ⟶ CommRingCat.of T.toSubring //
        IsLocalHom f.hom } //
      Spec.map (CommRingCat.ofHom (algebraMap T.toSubring X.functionField)) ≫
        (SpecToEquivOfLocalRing X (CommRingCat.of T.toSubring)).symm w =
          X.fromSpecStalk (genericPoint X) } := by
  classical
  let e : X.presheaf.stalk z →+* T.toSubring :=
    (Subring.inclusion h.stalkSubring_le).comp (X.stalkSubringEquiv z).toRingHom
  have hloc : IsLocalHom e := by
    have hloc_equiv : IsLocalHom ((X.stalkSubringEquiv z).toRingHom :
        X.presheaf.stalk z →+* X.stalkSubring z) :=
      IsLocalHom.of_surjective _ (X.stalkSubringEquiv z).surjective
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h.isLocalHom_inclusion hloc_equiv
  have hloc' : IsLocalHom (CommRingCat.ofHom e).hom := by
    rw [CommRingCat.hom_ofHom]
    exact hloc
  refine ⟨⟨z, ⟨CommRingCat.ofHom e, hloc'⟩⟩, ?_⟩
  rw [SpecToEquivOfLocalRing_symm_apply]
  exact iota_comp_fromSpecStalk h

@[simp] private theorem centreWitness_fst {T : LocalSubring X.functionField} {z : X}
    (h : T.IsCenter z) : (centreWitness h).val.1 = z := rfl

/-- On a separated scheme, a local subring of the function field has at most one centre. -/
theorem isCenter_unique [X.IsSeparated] {T : LocalSubring X.functionField} {x y : X}
    (hx : T.IsCenter x) (hy : T.IsCenter y) : x = y := by
  classical
  let R := CommRingCat.of T.toSubring
  let e := SpecToEquivOfLocalRing X R
  let dx := (centreWitness hx).val
  let dy := (centreWitness hy).val
  let fx : Spec R ⟶ X := e.symm dx
  let fy : Spec R ⟶ X := e.symm dy
  let ι : Spec (CommRingCat.of X.functionField) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (Subring.subtype T.toSubring))
  have hdom : IsDominant ι :=
    ⟨RingHom.denseRange_comap_of_injective _ T.toSubring.subtype_injective⟩
  have hxι : ι ≫ fx = X.fromSpecStalk (genericPoint X) := (centreWitness hx).property
  have hyι : ι ≫ fy = X.fromSpecStalk (genericPoint X) := (centreWitness hy).property
  have hfg : fx = fy := by
    have : IsReduced (Spec R) := inferInstance
    exact ext_of_isDominant ι (hxι.trans hyι.symm)
  have hw : dx = dy := e.symm.injective hfg
  have hxy : dx.1 = dy.1 := congrArg Sigma.fst hw
  simpa only [dx, dy, centreWitness_fst] using hxy

end TauCeti.AlgebraicGeometry.Scheme








namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme

namespace IsAffineOpen

variable {X : Scheme.{u}} [IsIntegral X]

/-- **Existence of a centre on an affine open.**  If `U` is a nonempty affine open of the integral
scheme `X` and `Γ(X, U) ⊆ T` for a local subring `T` of `K(X)`, then the point of `U` cut out by
the prime `m_T ∩ Γ(X, U)` is a centre of `T`. -/
theorem exists_isCenter_of_forall_mem {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (T : LocalSubring X.functionField)
    (hT : ∀ r : Γ(X, U), X.germToFunctionField U r ∈ T.toSubring) :
    ∃ y : PrimeSpectrum Γ(X, U),
      hU.fromSpec y ∈ U ∧ T.IsCenter (hU.fromSpec y) ∧
        y.asIdeal = (IsLocalRing.maximalIdeal T.toSubring).comap
          ((X.germToFunctionField U).hom.codRestrict T.toSubring hT) := by
  classical
  let f : Γ(X, U) →+* T.toSubring :=
    (X.germToFunctionField U).hom.codRestrict T.toSubring hT
  let y : PrimeSpectrum Γ(X, U) := PrimeSpectrum.comap f (closedPoint T.toSubring)
  let l : Spec (CommRingCat.of T.toSubring) ⟶ X :=
    Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec
  have hl : Spec.map (CommRingCat.ofHom (algebraMap T.toSubring X.functionField)) ≫ l =
      Scheme.Hom.fromBaseFunctionField (𝟙 X) := by
    rw [Scheme.Hom.fromBaseFunctionField_id, AlgebraicGeometry.Scheme.fromSpecFunctionField_def]
    rw [← Category.assoc, ← Spec.map_comp]
    have hsub : CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap T.toSubring X.functionField) =
        X.germToFunctionField U := by
      ext r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, f,
        RingHom.codRestrict_apply, Algebra.algebraMap_ofSubsemiring_apply]
    rw [hsub]
    exact hU.fromSpecStalk_eq_fromSpecStalk (genericPoint_mem U)
  let z : X := l (closedPoint (CommRingCat.of T.toSubring))
  have hz : z = hU.fromSpec y := by
    have h1 := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom f)) hU.fromSpec
      (closedPoint (CommRingCat.of T.toSubring))
    have h2 := Spec.map_apply (CommRingCat.ofHom f) (closedPoint (CommRingCat.of T.toSubring))
    simp only [z, l, y, h1, h2, CommRingCat.hom_ofHom]
  have hle : Scheme.Hom.stalkSubringOver (𝟙 X) z ≤ T.toSubring :=
    Scheme.Hom.stalkSubringOver_le_of_lift (p := 𝟙 X) l hl
  have hloc : IsLocalHom (Subring.inclusion hle) := by
    refine IsLocalHom.mk fun a ha => ?_
    rw [Submonoid.isUnit_iff_and] at ha ⊢
    exact ⟨ha.1, Scheme.Hom.inv_mem_stalkSubringOver_of_isUnit (p := 𝟙 X) l hl a.property
      (by rw [Submonoid.isUnit_iff_and]; exact ha)⟩
  refine ⟨y, hU.fromSpec_mem y, ?_, rfl⟩
  rw [← hz]
  exact LocalSubring.isCenter_iff.mpr ⟨hle, hloc⟩

theorem germToFunctionField_range_le_stalkSubring {U : X.Opens} [Nonempty U] (x : U) :
    (X.germToFunctionField U).hom.range ≤ (stalkLocalSubring x.val).toSubring := by
  rintro a ⟨r, rfl⟩
  exact Scheme.germToFunctionField_mem_stalkSubring x.property r

/-- The range of the germ map `X.germToFunctionField U : Γ(X, U) →+* X.functionField` is
isomorphic as a ring to `Γ(X, U)` for a nonempty open `U`: the germ map is injective, and
`germRangeEquiv` is the ring equivalence `Γ(X, U) ≃+* (X.germToFunctionField U).hom.range`
induced by `RingHom.rangeRestrict`. -/
noncomputable def germRangeEquiv {U : X.Opens} [Nonempty U] :
    Γ(X, U) ≃+* (X.germToFunctionField U).hom.range :=
  RingEquiv.ofBijective (X.germToFunctionField U).hom.rangeRestrict
    -- `show` only states the two ring-hom values; injectivity is that of the germ map.
    ⟨fun a b h ↦ Scheme.germToFunctionField_injective X U
      (show (X.germToFunctionField U).hom a = (X.germToFunctionField U).hom b from
        congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

/-- The prime of the section image corresponding to a point of an affine open. -/
noncomputable def stalkPrime {U : X.Opens} [Nonempty U] (x : U) :
    PrimeSpectrum (X.germToFunctionField U).hom.range :=
  ⟨(IsLocalRing.maximalIdeal (stalkLocalSubring x.val).toSubring).comap
      (Subring.inclusion (germToFunctionField_range_le_stalkSubring x)),
    Ideal.IsPrime.comap _⟩

/-- If `X` is separated and `Γ(X, U) ⊆ 𝒪_{X,x}` for a nonempty affine open `U`, then `x ∈ U`. -/
theorem mem_of_forall_mem_of_isSeparated [X.IsSeparated] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {x : X}
    (hx : ∀ r : Γ(X, U), X.germToFunctionField U r ∈ (stalkLocalSubring x).toSubring) :
    x ∈ U := by
  obtain ⟨y, hyU, hy, -⟩ := exists_isCenter_of_forall_mem hU (stalkLocalSubring x) hx
  have hxcentre : (stalkLocalSubring x).IsCenter x := LocalSubring.isCenter_stalkLocalSubring x
  have hxy : x = hU.fromSpec y := isCenter_unique hxcentre hy
  rw [hxy]
  exact hyU

end IsAffineOpen

end AlgebraicGeometry

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme

namespace IsAffineOpen

variable {X : Scheme.{u}} [IsIntegral X]

/-- The prime of the section image at `x : U` is the prime of `Γ(X, U)` at `x`, transported
along the germ map into the function field. -/
theorem primeIdealOf_eq_comap_stalkPrime {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : U) :
    hU.primeIdealOf x =
      PrimeSpectrum.comap (X.germToFunctionField U).hom.rangeRestrict (stalkPrime x) := by
  apply PrimeSpectrum.ext
  have hq : (hU.primeIdealOf x).asIdeal =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x.val)).comap
        (algebraMap Γ(X, U) (X.presheaf.stalk x.val)) :=
    (@IsLocalization.AtPrime.under_maximalIdeal (Γ(X, U)) _
      (X.presheaf.stalk x.val) _ _ (hU.primeIdealOf x).asIdeal _
      (hU.isLocalization_stalk x) _).symm
  rw [hq, PrimeSpectrum.comap_asIdeal]
  apply Ideal.ext
  intro r
  rw [Ideal.mem_comap, Ideal.mem_comap]
  rw [TopCat.Presheaf.stalk_open_algebraMap]
  have hmem : ∀ t : X.presheaf.stalk x.val,
      t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x.val) ↔
        (X.stalkSubringEquiv x.val t : X.stalkSubring x.val) ∈
          IsLocalRing.maximalIdeal (X.stalkSubring x.val) := by
    intro t
    rw [← not_iff_not]
    rw [IsLocalRing.notMem_maximalIdeal, IsLocalRing.notMem_maximalIdeal]
    constructor
    · intro h
      exact h.map (X.stalkSubringEquiv x.val).toRingHom
    · intro h
      have := h.map (X.stalkSubringEquiv x.val).symm.toRingHom
      simpa using this
  rw [hmem]
  -- `stalkPrime` is definitionally the comap of the maximal ideal along the inclusion of `A`.
  rw [show (stalkPrime x).asIdeal =
      (IsLocalRing.maximalIdeal (stalkLocalSubring x.val).toSubring).comap
        (Subring.inclusion (germToFunctionField_range_le_stalkSubring x)) from rfl]
  rw [Ideal.mem_comap]
  have heq : (X.stalkSubringEquiv x.val (X.presheaf.germ U x.val x.property r) :
        (stalkLocalSubring x.val).toSubring) =
      Subring.inclusion (germToFunctionField_range_le_stalkSubring x)
        ((X.germToFunctionField U).hom.rangeRestrict r) := by
    apply Subtype.ext
    rw [Scheme.coe_stalkSubringEquiv_germ]
    rfl
  rw [heq]


/-- Membership in the local subring `LocalSubring.ofPrime A P` is membership in the image of the
localization of `A` at `P` inside the field. -/
private theorem mem_ofPrime_iff {A : Subring X.functionField} {P : Ideal A} [P.IsPrime]
    (y : X.functionField) :
    y ∈ (LocalSubring.ofPrime A P).toSubring ↔
      ∃ v : Localization.AtPrime P,
        IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
          (g := A.subtype) (by simp [Ideal.primeCompl, not_imp_not]) v = y := by
  rw [LocalSubring.ofPrime, LocalSubring.range_toSubring]
  exact RingHom.mem_range

/-- On a nonempty affine open, an element of `𝒪_{X,x}` is a fraction `a / s` of elements of the
section image with denominator outside the prime of `x`. -/
private theorem exists_mul_inv_of_mem_stalkSubring {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (x : U) {y : X.functionField}
    (hy : y ∈ (stalkLocalSubring x.val).toSubring) :
    ∃ (aA sA : (X.germToFunctionField U).hom.range),
      sA ∉ (stalkPrime x).asIdeal ∧
        y = (aA : X.functionField) * (sA : X.functionField)⁻¹ := by
  classical
  obtain ⟨t, ht⟩ := (Scheme.mem_stalkSubring_iff x.val y).mp hy
  let : Algebra Γ(X, U) (X.presheaf.stalk x.val) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x.val, x.property⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  obtain ⟨⟨a, s⟩, hsurj⟩ := IsLocalization.surj (hU.primeIdealOf x).asIdeal.primeCompl t
  have hK := congrArg (algebraMap (X.presheaf.stalk x.val) X.functionField) hsurj
  simp only [map_mul, TopCat.Presheaf.stalk_open_algebraMap,
    Scheme.algebraMap_germ_eq_germToFunctionField, ht] at hK
  let aA : (X.germToFunctionField U).hom.range :=
    (X.germToFunctionField U).hom.rangeRestrict a
  let sA : (X.germToFunctionField U).hom.range :=
    (X.germToFunctionField U).hom.rangeRestrict s.val
  have hmem_iff : ∀ r : Γ(X, U),
      r ∈ (hU.primeIdealOf x).asIdeal ↔
        (X.germToFunctionField U).hom.rangeRestrict r ∈ (stalkPrime x).asIdeal := by
    intro r
    rw [primeIdealOf_eq_comap_stalkPrime hU x, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  have hs_notin : sA ∉ (stalkPrime x).asIdeal := by
    intro hmem
    exact (Ideal.mem_primeCompl_iff.mp s.property)
      ((hmem_iff s.val).mpr (by simpa only [sA] using hmem))
  have hsA0 : (sA : X.functionField) ≠ 0 := by
    intro h0
    have : sA = 0 := Subtype.ext h0
    exact hs_notin (this ▸ (stalkPrime x).asIdeal.zero_mem)
  have hy_eq : y = (aA : X.functionField) * (sA : X.functionField)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hsA0]
    exact hK
  exact ⟨aA, sA, hs_notin, hy_eq⟩

/-- `B ≤ (ofPrime A P).toSubring` in the proof of `stalkLocalSubring_eq_ofPrime`: a fraction
`a / s` with `s ∉ P` lies in the localization, since `s` is a unit of the localization. -/
private theorem stalkLocalSubring_le_ofPrime {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (x : U) :
    (stalkLocalSubring x.val).toSubring ≤
      (LocalSubring.ofPrime (X.germToFunctionField U).hom.range
        (stalkPrime x).asIdeal).toSubring := by
  intro y hy
  obtain ⟨aA, sA, hs_notin, hy_eq⟩ := exists_mul_inv_of_mem_stalkSubring hU x hy
  let C := (LocalSubring.ofPrime (X.germToFunctionField U).hom.range
    (stalkPrime x).asIdeal).toSubring
  have hleC : (X.germToFunctionField U).hom.range ≤ C := LocalSubring.le_ofPrime _ _
  let sC : C := ⟨(sA : X.functionField), hleC sA.property⟩
  have hsUnitC : IsUnit sC :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (R := (X.germToFunctionField U).hom.range)
      C (stalkPrime x).asIdeal sA).mpr
      (by rw [Ideal.mem_primeCompl_iff]; exact hs_notin)
  obtain ⟨u, hu⟩ := hsUnitC
  have hsu : ((u : C) : X.functionField) = (sA : X.functionField) := by
    rw [hu]
  have hu_inv : (((u⁻¹ : Cˣ) : C) : X.functionField) =
      ((u : C) : X.functionField)⁻¹ := by
    have hmul : ((u : C) : X.functionField) *
        (((u⁻¹ : Cˣ) : C) : X.functionField) = 1 := by
      simpa only [map_mul, map_one, Subring.subtype_apply] using
        congrArg (Subring.subtype C) u.mul_inv
    exact eq_inv_of_mul_eq_one_right hmul
  let aC : C := ⟨(aA : X.functionField), hleC aA.property⟩
  have hz : ((aC * (u⁻¹ : Cˣ) : C) : X.functionField) = y := by
    simp only [Subring.coe_mul, hu_inv, hsu, hy_eq, aC]
  rw [← hz]
  exact (aC * (u⁻¹ : Cˣ)).property

/-- The denominator of a fraction from the stalk is a unit in the section image at its prime. -/
private theorem isUnit_germToFunctionField_range_subtype {U : X.Opens} [Nonempty U] (x : U)
    (y : (stalkPrime x).asIdeal.primeCompl) :
    IsUnit ((X.germToFunctionField U).hom.range.subtype y) := by
  rw [isUnit_iff_ne_zero]
  intro h0
  exact (Ideal.mem_primeCompl_iff.mp y.property) (by
    have hy0 : (y : (X.germToFunctionField U).hom.range) = 0 := Subtype.ext h0
    rw [hy0]
    exact (stalkPrime x).asIdeal.zero_mem)

/-- `(ofPrime A P).toSubring ≤ B` in the proof of `stalkLocalSubring_eq_ofPrime`: a fraction
`a / s` with `s ∉ P` lies in `B`, since `s` is a unit of `B`. -/
private theorem ofPrime_le_stalkLocalSubring {U : X.Opens} [Nonempty U]
    (x : U) :
    (LocalSubring.ofPrime (X.germToFunctionField U).hom.range (stalkPrime x).asIdeal).toSubring ≤
      (stalkLocalSubring x.val).toSubring := by
  classical
  let B := (stalkLocalSubring x.val).toSubring
  have hA : (X.germToFunctionField U).hom.range ≤ B :=
    germToFunctionField_range_le_stalkSubring x
  let hPprime : (stalkPrime x).asIdeal.IsPrime := (stalkPrime x).isPrime
  rintro y ⟨v, rfl⟩
  obtain ⟨⟨a, s⟩, hv⟩ := IsLocalization.surj (stalkPrime x).asIdeal.primeCompl v
  have hg : ∀ y : (stalkPrime x).asIdeal.primeCompl,
      IsUnit ((X.germToFunctionField U).hom.range.subtype y) :=
    isUnit_germToFunctionField_range_subtype x
  let L : Localization.AtPrime (R := (X.germToFunctionField U).hom.range)
    (P := (stalkPrime x).asIdeal) (hp := hPprime) →+* X.functionField :=
    IsLocalization.lift (M := (stalkPrime x).asIdeal.primeCompl)
      (S := Localization.AtPrime (R := (X.germToFunctionField U).hom.range)
        (P := (stalkPrime x).asIdeal) (hp := hPprime))
      (g := (X.germToFunctionField U).hom.range.subtype) hg
  have hL := congrArg L hv
  simp only [map_mul] at hL
  rw [IsLocalization.lift_eq hg, IsLocalization.lift_eq hg] at hL
  let aB : B := ⟨(a : X.functionField), hA a.property⟩
  let sB : B := ⟨(s : X.functionField), hA s.val.property⟩
  have hsunit : IsUnit sB := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact (Ideal.mem_primeCompl_iff.mp s.property) (Ideal.mem_comap.mpr hmem)
  have hs0 : (s : X.functionField) ≠ 0 := by
    intro h0
    have h : sB = 0 := Subtype.ext h0
    rw [h] at hsunit
    exact zero_ne_one (isUnit_zero_iff.mp hsunit)
  obtain ⟨u, hu⟩ := hsunit
  have hsu : ((u : B) : X.functionField) = (s : X.functionField) := by
    rw [hu]
  have hLv : L v = (a : X.functionField) * (s : X.functionField)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs0]
    exact hL
  have hu_inv : (((u⁻¹ : Bˣ) : B) : X.functionField) =
      ((u : B) : X.functionField)⁻¹ := by
    have hmul : ((u : B) : X.functionField) *
        (((u⁻¹ : Bˣ) : B) : X.functionField) = 1 := by
      simpa only [map_mul, map_one, Subring.subtype_apply] using
        congrArg (Subring.subtype B) u.mul_inv
    exact eq_inv_of_mul_eq_one_right hmul
  have hLvB : L v = ((aB * (u⁻¹ : Bˣ) : B) : X.functionField) := by
    simpa only [Subring.coe_mul, hu_inv, hsu, aB] using hLv
  rw [hLvB]
  exact (aB * (u⁻¹ : Bˣ)).property

/-- On a nonempty affine open `U`, the local ring `𝒪_{X,x}` is the localization of the section
image `A := (X.germToFunctionField U).hom.range` at the prime `stalkPrime x` of `x`. -/
theorem stalkLocalSubring_eq_ofPrime {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : U) :
    stalkLocalSubring x.val =
      LocalSubring.ofPrime (X.germToFunctionField U).hom.range (stalkPrime x).asIdeal := by
  rw [← LocalSubring.toSubring_inj]
  exact le_antisymm (stalkLocalSubring_le_ofPrime hU x) (ofPrime_le_stalkLocalSubring x)

/-- An element of a local ring lies in its maximal ideal exactly when it is not a unit. -/
private theorem mem_maximalIdeal_iff_not_isUnit {R : Type*} [CommSemiring R] [IsLocalRing R]
    (z : R) : z ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit z := by
  rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal]
  simp

/-- On an integral scheme, the maximal ideal of a stalk corresponds to the maximal ideal of its
subring of the function field, via `stalkSubringEquiv`. -/
private theorem mem_maximalIdeal_germ_iff {U : X.Opens} (z : X) (hz : z ∈ U) (r : Γ(X, U)) :
    (X.presheaf.germ U z hz r) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) ↔
      (X.stalkSubringEquiv z (X.presheaf.germ U z hz r) : X.stalkSubring z) ∈
        IsLocalRing.maximalIdeal (X.stalkSubring z) := by
  rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal, IsLocalRing.notMem_maximalIdeal]
  constructor
  · intro h
    exact h.map (X.stalkSubringEquiv z).toRingHom
  · intro h
    have := h.map (X.stalkSubringEquiv z).symm.toRingHom
    simpa using this

omit [IsIntegral X] in
/-- On an affine open, the prime of `Γ(X, U)` at a point is the preimage of the maximal ideal of
the stalk along the germ map. -/
private theorem primeIdealOf_asIdeal_eq_comap_maximalIdeal {U : X.Opens} (hU : IsAffineOpen U)
    (z : U) :
    (hU.primeIdealOf z).asIdeal =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z.val)).comap
        (algebraMap Γ(X, U) (X.presheaf.stalk z.val)) :=
  (@IsLocalization.AtPrime.under_maximalIdeal (Γ(X, U)) _
    (X.presheaf.stalk z.val) _ _ (hU.primeIdealOf z).asIdeal _
    (hU.isLocalization_stalk z) _).symm

/-- On a nonempty affine open `U`, the map `x ↦ 𝒪_{X,x}` from `U` to local subrings of the
function field is injective. -/
theorem stalkLocalSubring_injective {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (fun x : U => stalkLocalSubring x.val) := by
  intro x y hxy
  have hsub : X.stalkSubring x.val = X.stalkSubring y.val := by
    simpa only [stalkLocalSubring_toSubring] using congrArg LocalSubring.toSubring hxy
  have hmem_iff : ∀ r : Γ(X, U),
      r ∈ (hU.primeIdealOf x).asIdeal ↔ r ∈ (hU.primeIdealOf y).asIdeal := by
    intro r
    rw [primeIdealOf_asIdeal_eq_comap_maximalIdeal hU x,
      primeIdealOf_asIdeal_eq_comap_maximalIdeal hU y, Ideal.mem_comap, Ideal.mem_comap]
    rw [TopCat.Presheaf.stalk_open_algebraMap (X.presheaf) (U := U) x,
      TopCat.Presheaf.stalk_open_algebraMap (X.presheaf) (U := U) y]
    rw [mem_maximalIdeal_germ_iff x.val x.property r,
      mem_maximalIdeal_germ_iff y.val y.property r,
      mem_maximalIdeal_iff_not_isUnit, mem_maximalIdeal_iff_not_isUnit]
    apply not_congr
    rw [Submonoid.isUnit_iff_and, Submonoid.isUnit_iff_and]
    have hx : ((X.stalkSubringEquiv x.val (X.presheaf.germ U x.val x.property r) :
          X.stalkSubring x.val) : X.functionField) = X.germToFunctionField U r :=
      Scheme.coe_stalkSubringEquiv_germ x.property r
    have hy : ((X.stalkSubringEquiv y.val (X.presheaf.germ U y.val y.property r) :
          X.stalkSubring y.val) : X.functionField) = X.germToFunctionField U r :=
      Scheme.coe_stalkSubringEquiv_germ y.property r
    rw [hx, hy, hsub]
  have hq : hU.primeIdealOf x = hU.primeIdealOf y := by
    apply PrimeSpectrum.ext
    apply Ideal.ext
    exact hmem_iff
  have hxy' : x.val = y.val := by
    have := congrArg hU.fromSpec hq
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using this
  exact Subtype.ext hxy'

/-- On a nonempty affine open `U`, the range of `x ↦ 𝒪_{X,x}` is the set of localizations of the
section image `A := (X.germToFunctionField U).hom.range` at its primes. -/
theorem range_stalkLocalSubring {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Set.range (fun x : U => stalkLocalSubring x.val) =
      Set.range (fun P : PrimeSpectrum (X.germToFunctionField U).hom.range =>
        LocalSubring.ofPrime _ P.asIdeal) := by
  have hcomap_inj : Function.Injective
      (PrimeSpectrum.comap (X.germToFunctionField U).hom.rangeRestrict) := by
    intro P₁ P₂ h
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    obtain ⟨r, rfl⟩ := RingHom.rangeRestrict_surjective (X.germToFunctionField U).hom a
    have hmem : r ∈ (PrimeSpectrum.comap (X.germToFunctionField U).hom.rangeRestrict P₁).asIdeal ↔
        r ∈ (PrimeSpectrum.comap (X.germToFunctionField U).hom.rangeRestrict P₂).asIdeal := by
      rw [congrArg PrimeSpectrum.asIdeal h]
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using hmem
  ext T
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨stalkPrime x, ?_⟩
    exact (stalkLocalSubring_eq_ofPrime hU x).symm
  · rintro ⟨P, rfl⟩
    let q : PrimeSpectrum Γ(X, U) :=
      PrimeSpectrum.comap (X.germToFunctionField U).hom.rangeRestrict P
    let x : U := ⟨hU.fromSpec q, hU.fromSpec_mem q⟩
    have hq : hU.primeIdealOf x = q := hU.primeIdealOf_fromSpec q (hU.fromSpec_mem q)
    have hP : stalkPrime x = P := by
      apply hcomap_inj
      rw [← primeIdealOf_eq_comap_stalkPrime hU x, hq]
    -- Unfold the two `Set.range` predicates before rewriting.
    exact ⟨x, by dsimp only; rw [stalkLocalSubring_eq_ofPrime hU x, hP]⟩


end IsAffineOpen

end AlgebraicGeometry


