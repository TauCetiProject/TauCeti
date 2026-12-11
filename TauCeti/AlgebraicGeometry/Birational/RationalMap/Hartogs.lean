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
ring homomorphism `Γ(Y, ⊤) → K(X)` of its morphism `Spec K(X) ⟶ Y` at the generic point, and `f`
is defined on every nonempty open `U` on which this homomorphism takes values in `Γ(X, U)`
(`AlgebraicGeometry.Scheme.RationalMap.le_domain_of_forall_exists_germToFunctionField_eq`).
When `Y` is locally of finite type over a separated base `S` and `f` is an `S`-rational map, `f` is
defined at a point `x` exactly when this homomorphism lands in the local ring `𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`): the morphism
`Spec 𝒪_{X,x} ⟶ Y` it then defines spreads out to a neighbourhood of `x`.

Combined with the algebraic Hartogs principle `𝒪_{X,x} = ⋂_{ht P = 1} (𝒪_{X,x})_P` at points
with integrally closed local rings
(`TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint`),
this shows that the indeterminacy locus of a rational map from a locally Noetherian normal
integral scheme into an arbitrary affine scheme has pure codimension one: a point outside the
domain of definition is a specialization of a codimension-one point outside it
(`AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain`).
Near a point, only finitely many codimension-one points lie outside the domain of definition, so
removing the closures of those not specializing to the point leaves a neighbourhood on which the
homomorphism takes values in the sections. In particular such a rational map which is defined at
every codimension-one point is defined everywhere
(`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`).

This is the affine input of Weil's extension theorem for rational maps into group schemes, which
applies it to the rational difference map `(x, y) ↦ f(x) f(y)⁻¹` near the identity.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.exists_algebraMap_stalk_eq_of_mem_domain`: at a point of
  the domain of definition, the homomorphism `Γ(Y, ⊤) → K(X)` of a rational map lands in the
  local ring.
* `AlgebraicGeometry.Scheme.RationalMap.le_domain_of_forall_exists_germToFunctionField_eq`: a
  rational map into an affine scheme is defined on every nonempty open over which its homomorphism
  `Γ(Y, ⊤) → K(X)` takes values in the sections.
* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`: for an `S`-rational map into
  an affine scheme locally of finite type over a separated `S`, the domain of definition consists
  of the points at whose local rings the homomorphism `Γ(Y, ⊤) → K(X)` takes values.
* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_of_forall_codimensionOnePoint`: at a point with
  a neighbourhood of integrally closed local rings, a rational map into an affine scheme is
  defined as soon as it is defined at the codimension-one generizations of the point.
* `AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain` and
  `AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`: on a normal
  scheme, the indeterminacy locus of a rational map into an affine scheme has pure codimension one.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 4.4, Theorem 1 and its proof.
* J. S. Milne, *Abelian Varieties* (2008), Lemma 3.3 and Theorem 3.1.
* The Stacks Project, Lemma 10.157.6 (Tag 031T).
-/

public section

open CategoryTheory TopologicalSpace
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

variable [IsAffine Y]

/-- A ring homomorphism `φ : A ⟶ K` whose values lie in the range of an injective ring
homomorphism `ι : R ⟶ K` factors through `ι`. -/
private theorem exists_comp_eq_of_injective {A R K : CommRingCat.{u}} (ι : R ⟶ K)
    (hι : Function.Injective ι.hom) (φ : A ⟶ K) (h : ∀ a, φ.hom a ∈ ι.hom.range) :
    ∃ ψ : A ⟶ R, ψ ≫ ι = φ := by
  let e := RingEquiv.ofBijective ι.hom.rangeRestrict
    ⟨fun _ _ hab ↦ hι (congrArg Subtype.val hab), ι.hom.rangeRestrict_surjective⟩
  refine ⟨CommRingCat.ofHom <| e.symm.toRingHom.comp <| φ.hom.codRestrict ι.hom.range h, ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The morphism `Spec R ⟶ Y` into an affine scheme given by a lift `ψ : Γ(Y, ⊤) ⟶ R` of the ring
homomorphism `Γ(Y, ⊤) → K(X)` of a rational map along a ring homomorphism `ι : R ⟶ K(X)`,
precomposed with `Spec ι`, is the morphism of the rational map at the generic point. -/
private theorem SpecMap_comp_eq (f : X ⤏ Y) {R : CommRingCat.{u}} (ι : R ⟶ X.functionField)
    (ψ : Γ(Y, ⊤) ⟶ R)
    (hψ : ψ ≫ ι = f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) :
    Spec.map ι ≫ Spec.map ψ ≫ Y.isoSpec.inv = f.fromFunctionField := by
  -- A morphism `Spec K(X) ⟶ Y` into an affine scheme is `Spec` of its map on global sections.
  have key : Spec.map (ΓSpecIso X.functionField).hom ≫ Spec.map f.fromFunctionField.appTop ≫
      Y.isoSpec.inv = f.fromFunctionField := by
    rw [isoSpec_inv_naturality, isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  conv_rhs => rw [← key]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hψ]

/-- **Rational maps into affine schemes are defined where their coordinates are regular.** Let
`U` be a nonempty open subset of an integral scheme `X` and `Y` an affine scheme. If the ring
homomorphism `Γ(Y, ⊤) → K(X)` of the morphism `Spec K(X) ⟶ Y` of a rational map `f : X ⤏ Y`
takes values in the sections `Γ(X, U)`, then `f` is defined on `U`. -/
theorem RationalMap.le_domain_of_forall_exists_germToFunctionField_eq (f : X ⤏ Y) (U : X.Opens)
    [Nonempty U] (h : ∀ b : Γ(Y, ⊤), ∃ a : Γ(X, U),
      X.germToFunctionField U a = (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b) :
    U ≤ f.domain := by
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_injective _ (X.germToFunctionField_injective U) _ h
  -- The morphism `U ⟶ Spec Γ(X, U) ⟶ Y` of `ψ` is a partial map which represents `f`.
  let g : X.PartialMap Y :=
    ⟨U, U.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›), U.toSpecΓ ≫ Spec.map ψ ≫ Y.isoSpec.inv⟩
  refine fun x hx ↦
    RationalMap.mem_domain.mpr ⟨g, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [fromFunctionField_toRationalMap]
  exact (Opens.fromSpecStalkOfMem_toSpecΓ_assoc _ _ _ _).trans (SpecMap_comp_eq f _ ψ hψ)

section Relative

variable (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [S.IsSeparated]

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
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_injective ι hι _ h
  have hgen : Spec.map ι ≫ Spec.map ψ ≫ Y.isoSpec.inv = f.fromFunctionField :=
    SpecMap_comp_eq f ι ψ hψ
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

end Relative

variable [IsLocallyNoetherian X]

omit [IsAffine Y] in
/-- Every point `x` of a locally Noetherian integral scheme has an open neighbourhood whose
codimension-one points outside a nonempty open `U` are all generizations of `x`: an affine
neighbourhood of `x` contains only finitely many codimension-one points outside `U`, and the
closures of those not specializing to `x` can be removed. -/
private theorem exists_mem_forall_codimensionOnePoint_notMem_specializes (U : X.Opens)
    [Nonempty U] (x : X) : ∃ W : X.Opens, x ∈ W ∧
      ∀ y : CodimensionOnePoint X, (y : X) ∈ W → (y : X) ∉ U → (y : X) ⤳ x := by
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace V.toScheme := noetherianSpace_of_isAffineOpen V hV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Nonempty (V.ι ⁻¹ᵁ U) := by
    obtain ⟨y, hyU, hyV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
      (Set.nonempty_coe_sort.mp ‹_›) ⟨x, hxV⟩
    exact ⟨⟨⟨y, hyV⟩, hyU⟩⟩
  -- The finitely many codimension-one points of `V` outside `U` not specializing to `x`.
  let T : Set X := (fun y : CodimensionOnePoint V ↦ V.ι y.val) ''
    {y : CodimensionOnePoint V | (y : V.toScheme) ∉ V.ι ⁻¹ᵁ U} ∩ {y | ¬ y ⤳ x}
  have hT : T.Finite := ((CodimensionOnePoint.finite_setOfPred_notMem _).image _).inter_of_left _
  refine ⟨⟨V ∩ (⋃ y ∈ T, closure {y})ᶜ,
    V.isOpen.inter (hT.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩,
    ⟨hxV, ?_⟩, fun y ⟨hyV, hy⟩ hyU ↦ ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun y hy hxy ↦ hy.2 (specializes_iff_mem_closure.mpr hxy)
  · by_contra hyx
    refine hy (Set.mem_iUnion₂.mpr ⟨y, ⟨⟨⟨⟨y, hyV⟩, ?_⟩, hyU, rfl⟩, hyx⟩, subset_closure rfl⟩)
    exact (coheight_eq_of_isOpenImmersion V.ι).symm.trans y.property

/-- **Hartogs' principle for rational maps into affine schemes.** Let `X` be a locally Noetherian
integral scheme and `Y` an affine scheme. At a point `x` with an open neighbourhood `U` at whose
points the local rings are integrally closed, for instance any point of a normal scheme, a
rational map `f : X ⤏ Y` is defined as soon as it is defined at every codimension-one
generization of `x`. -/
theorem RationalMap.mem_domain_of_forall_codimensionOnePoint (f : X ⤏ Y) {U : X.Opens} {x : X}
    (hxU : x ∈ U) (hU : ∀ y ∈ U, IsIntegrallyClosed (X.presheaf.stalk y))
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → (y : X) ∈ f.domain) : x ∈ f.domain := by
  have : Nonempty f.domain := ⟨⟨_, f.dense_domain.nonempty.choose_spec⟩⟩
  -- On a neighbourhood `W` of `x`, `f` is defined at every codimension-one point.
  obtain ⟨W, hxW, hW⟩ := exists_mem_forall_codimensionOnePoint_notMem_specializes f.domain x
  have hWf (y : CodimensionOnePoint X) (hy : (y : X) ∈ W) : (y : X) ∈ f.domain := by
    by_contra h
    exact h (hf y (hW y hy h))
  -- So by the algebraic Hartogs principle, `f` has regular coordinates on `W ⊓ U`.
  have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨x, hxW, hxU⟩⟩
  refine f.le_domain_of_forall_exists_germToFunctionField_eq (W ⊓ U) (fun b ↦
    TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun y hy ↦ ?_) ⟨hxW, hxU⟩
  have := hU y hy.2
  exact exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint fun z hz ↦
    f.exists_algebraMap_stalk_eq_of_mem_domain (hWf z (hz.mem_open W.isOpen hy.1)) b

/-- **The indeterminacy locus of a rational map into an affine scheme has pure codimension one.**
Let `X` be a locally Noetherian integral scheme and `Y` an affine scheme. If a rational map
`f : X ⤏ Y` is not defined at a point `x` with an open neighbourhood `U` at whose points the
local rings are integrally closed, then it is not defined at some codimension-one generization of
`x`. -/
theorem RationalMap.exists_codimensionOnePoint_specializes_notMem_domain (f : X ⤏ Y)
    {U : X.Opens} {x : X} (hxU : x ∈ U) (hU : ∀ y ∈ U, IsIntegrallyClosed (X.presheaf.stalk y))
    (hx : x ∉ f.domain) : ∃ y : CodimensionOnePoint X, (y : X) ⤳ x ∧ (y : X) ∉ f.domain := by
  by_contra! h
  exact hx (f.mem_domain_of_forall_codimensionOnePoint hxU hU h)

/-- **Rational maps from normal schemes into affine schemes defined in codimension one are
defined everywhere.** Let `X` be a locally Noetherian normal integral scheme and `Y` an affine
scheme. A rational map `f : X ⤏ Y` which is defined at every codimension-one point of `X` is
defined everywhere. -/
theorem RationalMap.domain_eq_top_of_forall_codimensionOnePoint [IsNormalScheme X] (f : X ⤏ Y)
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ f.domain) : f.domain = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ f.mem_domain_of_forall_codimensionOnePoint (U := ⊤) trivial
    (fun _ _ ↦ inferInstance) fun y _ ↦ hf y

end AlgebraicGeometry.Scheme
