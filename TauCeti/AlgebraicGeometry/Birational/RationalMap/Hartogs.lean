/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Rational maps into affine schemes from normal schemes

A rational map `f : X ⤏ Y` from an integral scheme into an affine scheme `Y` is determined by the
ring homomorphism `Γ(Y, ⊤) → K(X)` of its morphism `Spec K(X) ⟶ Y` at the generic point. When `Y`
is locally of finite type over a separated base `S` and `f` is an `S`-rational map, `f` is defined
at a point `x` exactly when this homomorphism lands in the local ring `𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`): the morphism
`Spec 𝒪_{X,x} ⟶ Y` it then defines spreads out to a neighbourhood of `x`.

Combined with the algebraic Hartogs principle `𝒪_{X,x} = ⋂_{ht P = 1} (𝒪_{X,x})_P` at a point
with integrally closed local ring
(`TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint`),
this shows that the indeterminacy locus of a rational map from a locally Noetherian normal
integral scheme into an affine scheme has pure codimension one: a point outside the domain of
definition is a specialization of a codimension-one point outside it
(`AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain`).
In particular such a rational map which is defined at every codimension-one point is defined
everywhere (`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`).

This is the affine input of Weil's extension theorem for rational maps into group schemes, which
applies it to the rational difference map `(x, y) ↦ f(x) f(y)⁻¹` near the identity.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.exists_algebraMap_stalk_eq_of_mem_domain`: at a point of
  the domain of definition, the homomorphism `Γ(Y, ⊤) → K(X)` of a rational map lands in the
  local ring.
* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`: for an `S`-rational map into
  an affine scheme locally of finite type over a separated `S`, the converse.
* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_of_forall_codimensionOnePoint`: at a point with
  integrally closed local ring, a rational map into such an affine scheme is defined as soon as it
  is defined at the codimension-one generizations of the point.
* `AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain` and
  `AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`: on a normal
  scheme, the indeterminacy locus has pure codimension one.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 4.4, Theorem 1 and its proof.
* J. S. Milne, *Abelian Varieties* (2008), Lemma 3.3 and Theorem 3.1.
* The Stacks Project, Lemma 10.157.6 (Tag 031T).
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (CodimensionOnePoint IsNormalScheme)
open TauCeti.AlgebraicGeometry.Scheme (exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint)

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}} [IsIntegral X]

/-- At a point `y` of the domain of definition of a rational map `f : X ⤏ Y`, the ring
homomorphism `Γ(Y, ⊤) → K(X)` of the morphism `Spec K(X) ⟶ Y` of `f` takes values in the local
ring `𝒪_{X,y}`. -/
theorem RationalMap.exists_algebraMap_stalk_eq_of_mem_domain (f : X ⤏ Y) {y : X}
    (hy : y ∈ f.domain) (b : Γ(Y, ⊤)) :
    ∃ c : X.presheaf.stalk y, algebraMap (X.presheaf.stalk y) X.functionField c =
      (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b := by
  obtain ⟨g, hgy, rfl⟩ := RationalMap.mem_domain.mp hy
  refine ⟨((g.fromSpecStalkOfMem hgy).appTop ≫ (ΓSpecIso _).hom) b, ?_⟩
  rw [fromFunctionField_toRationalMap, ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem hgy,
    Hom.comp_appTop, Category.assoc, ΓSpecIso_naturality, ← Category.assoc]
  rfl

variable [IsAffine Y] (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [S.IsSeparated]

/-- The morphism `Spec 𝒪_{X,x} ⟶ Y` into an affine scheme given by a lift `ψ` of the ring
homomorphism `Γ(Y, ⊤) → K(X)` of a rational map to `𝒪_{X,x}`, precomposed with the
specialization from the generic point, is the morphism of the rational map at the generic
point. -/
private theorem SpecMap_stalkSpecializes_comp_eq (f : X ⤏ Y) {x : X}
    (ψ : Γ(Y, ⊤) ⟶ X.presheaf.stalk x)
    (hψ : ψ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ Spec.map ψ ≫
      Y.isoSpec.inv = f.fromFunctionField := by
  -- A morphism `Spec K(X) ⟶ Y` into an affine scheme is `Spec` of its map on global sections.
  have key : Spec.map (ΓSpecIso X.functionField).hom ≫ Spec.map f.fromFunctionField.appTop ≫
      Y.isoSpec.inv = f.fromFunctionField := by
    rw [isoSpec_inv_naturality, isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  conv_rhs => rw [← key]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hψ]

include sX sY in
/-- **Rational maps into affine schemes are defined where their coordinates are regular.** Let
`X` be an integral `S`-scheme and `Y` an affine scheme locally of finite type over a separated
`S`. An `S`-rational map `f : X ⤏ Y` is defined at a point `x` exactly when the ring homomorphism
`Γ(Y, ⊤) → K(X)` of its morphism `Spec K(X) ⟶ Y` takes values in the local ring `𝒪_{X,x}`. -/
theorem RationalMap.mem_domain_iff_of_isAffine (f : X ⤏ Y) [f.IsOver sX sY] {x : X} :
    x ∈ f.domain ↔ ∀ b : Γ(Y, ⊤), ∃ c : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField c =
        (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b := by
  refine ⟨fun hx ↦ f.exists_algebraMap_stalk_eq_of_mem_domain hx, fun h ↦ ?_⟩
  let ι := X.presheaf.stalkSpecializes (genericPoint_specializes x)
  have hι : Function.Injective ι.hom := IsFractionRing.injective (X.presheaf.stalk x) _
  -- Lift the homomorphism `Γ(Y, ⊤) → K(X)` to `𝒪_{X,x}` along the injective map `ι`.
  let e := RingEquiv.ofBijective ι.hom.rangeRestrict
    ⟨fun _ _ hab ↦ hι (congrArg Subtype.val hab), ι.hom.rangeRestrict_surjective⟩
  let ψ : Γ(Y, ⊤) ⟶ X.presheaf.stalk x := CommRingCat.ofHom <| e.symm.toRingHom.comp <|
    (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom).hom.codRestrict ι.hom.range
      fun b ↦ (h b).imp fun _ hc ↦ hc
  have hψ : ψ ≫ ι = f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hgen : Spec.map ι ≫ Spec.map ψ ≫ Y.isoSpec.inv = f.fromFunctionField :=
    SpecMap_stalkSpecializes_comp_eq f ψ hψ
  -- The morphism `Spec 𝒪_{X,x} ⟶ Y` of `ψ` is over `S`, as it is so at the generic point.
  have hover : (Spec.map ψ ≫ Y.isoSpec.inv) ≫ sY = X.fromSpecStalk x ≫ sX := by
    have : IsDominant (Spec.map ι) := ⟨RingHom.denseRange_comap_of_injective _ hι⟩
    refine ext_of_isDominant (Spec.map ι) ?_
    calc Spec.map ι ≫ (Spec.map ψ ≫ Y.isoSpec.inv) ≫ sY = f.fromFunctionField ≫ sY := by
          rw [← hgen]; simp only [Category.assoc]
      _ = X.fromSpecStalk (genericPoint X) ≫ sX := f.fromFunctionField_comp_over sX sY
      _ = Spec.map ι ≫ X.fromSpecStalk x ≫ sX :=
          (SpecMap_stalkSpecializes_fromSpecStalk_assoc _ _).symm
  -- It spreads out to a partial map defined at `x` which represents `f`.
  let g := PartialMap.ofFromSpecStalk sX sY _ hover
  have hx : x ∈ g.domain := PartialMap.mem_domain_ofFromSpecStalk sX sY _ hover
  refine RationalMap.mem_domain.mpr ⟨g, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [fromFunctionField_toRationalMap, ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem hx,
    PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, hgen]

variable [IsLocallyNoetherian X]

include sX sY in
/-- **Hartogs' principle for rational maps into affine schemes.** Let `X` be a locally Noetherian
integral `S`-scheme and `Y` an affine scheme locally of finite type over a separated `S`. At a
point `x` whose local ring is integrally closed, an `S`-rational map `f : X ⤏ Y` is defined as
soon as it is defined at every codimension-one generization of `x`. -/
theorem RationalMap.mem_domain_of_forall_codimensionOnePoint (f : X ⤏ Y) [f.IsOver sX sY]
    {x : X} [IsIntegrallyClosed (X.presheaf.stalk x)]
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → (y : X) ∈ f.domain) : x ∈ f.domain :=
  (f.mem_domain_iff_of_isAffine sX sY).mpr fun b ↦
    exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint fun y h ↦
      f.exists_algebraMap_stalk_eq_of_mem_domain (hf y h) b

include sX sY in
/-- **The indeterminacy locus of a rational map into an affine scheme has pure codimension one.**
Let `X` be a locally Noetherian integral `S`-scheme and `Y` an affine scheme locally of finite
type over a separated `S`. If an `S`-rational map `f : X ⤏ Y` is not defined at a point `x` whose
local ring is integrally closed, then it is not defined at some codimension-one generization of
`x`. -/
theorem RationalMap.exists_codimensionOnePoint_specializes_notMem_domain (f : X ⤏ Y)
    [f.IsOver sX sY] {x : X} [IsIntegrallyClosed (X.presheaf.stalk x)] (hx : x ∉ f.domain) :
    ∃ y : CodimensionOnePoint X, (y : X) ⤳ x ∧ (y : X) ∉ f.domain := by
  by_contra! h
  exact hx (f.mem_domain_of_forall_codimensionOnePoint sX sY h)

include sX sY in
/-- **Rational maps from normal schemes into affine schemes defined in codimension one are
defined everywhere.** Let `X` be a locally Noetherian normal integral `S`-scheme and `Y` an affine
scheme locally of finite type over a separated `S`. An `S`-rational map `f : X ⤏ Y` which is
defined at every codimension-one point of `X` is defined everywhere. -/
theorem RationalMap.domain_eq_top_of_forall_codimensionOnePoint [IsNormalScheme X] (f : X ⤏ Y)
    [f.IsOver sX sY] (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ f.domain) : f.domain = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ f.mem_domain_of_forall_codimensionOnePoint sX sY fun y _ ↦ hf y

end AlgebraicGeometry.Scheme
