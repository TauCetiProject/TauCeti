/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Analytification
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.UniversalProperty
public import TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.RingTheory.FiniteType.ULift
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The analytification of complex schemes locally of finite type

Every scheme `X` locally of finite type over `ℂ` has an analytification: a complex analytic space
`X^an` with a morphism `φ_X : X^an ⟶ X` of locally ringed spaces over `ℂ` through which every
morphism from a complex analytic space to `X` factors uniquely
(`TauCeti.ComplexAnalyticSpace.rightAdjointObjIsDefined_of_locallyOfFiniteType`). Indeed, `X` is
covered by open subschemes `Spec A` with `A` a finitely generated `ℂ`-algebra, `A` is isomorphic to
a quotient `ℂ[X₀, …, Xₙ₋₁] ⧸ I`, the affine analytic model of `I` is the analytification of
`Spec (ℂ[X] ⧸ I)` (`Ideal.toComplexAnalyticSpaceRepresentableBy`), and analytifications glue along
open covers
(`TauCeti.ComplexAnalyticSpace.rightAdjointObjIsDefined_iff_forall_exists_isOpenImmersion`).
Neither `I` nor the structure sheaf of `X` is replaced by its radical, so nilpotents are kept, and
no separatedness or quasi-compactness of `X` is needed.

Mathlib's partial right adjoint `CategoryTheory.Functor.partialRightAdjoint` of the inclusion of
complex analytic spaces into locally ringed spaces over `ℂ` then gives the analytification functor
`TauCeti.complexSchemeAnalytification` on the full subcategory of schemes over `Spec ℂ` whose
structure morphism is locally of finite type. It comes with the comparison
`TauCeti.complexSchemeAnalytification.comparison X : X^an ⟶ X`, natural in `X`, and the universal
property `TauCeti.complexSchemeAnalytification.homEquiv`, a bijection
`Hom(A, X^an) ≃ Hom_ℂ(A, X)` given by composition with the comparison and natural in both `A` and
`X`. By the results of `TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint`, the comparison is
injective on points with image the closed points of `X`, and identifies the points of `X^an` with
the complex points of `X` carrying their classical topology.

## Main definitions

* `TauCeti.complexSchemeAnalytification`: the analytification functor from complex schemes locally
  of finite type to complex analytic spaces.
* `TauCeti.complexSchemeAnalytification.comparison`: the natural comparison morphism
  `φ_X : X^an ⟶ X`.
* `TauCeti.complexSchemeAnalytification.homEquiv`: the universal property
  `Hom(A, X^an) ≃ Hom_ℂ(A, X)`.
* `TauCeti.complexSchemeAnalytification.complexPointHomeomorph`: the homeomorphism from `X^an` to
  the complex points of `X` with their classical topology.

## Main results

* `TauCeti.ComplexAnalyticSpace.rightAdjointObjIsDefined_of_locallyOfFiniteType`: a scheme locally
  of finite type over `ℂ` has an analytification.
* `TauCeti.complexSchemeAnalytification.map_comp_comparison`: the naturality equation
  `φ_Y ∘ f^an = f ∘ φ_X`.
* `TauCeti.complexSchemeAnalytification.range_comparison_base`: the image of `φ_X` is the set of
  closed points of `X`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti

namespace ComplexAnalyticSpace

attribute [local instance] ULift.algebra'

/-- **The spectrum of a finitely generated `ℂ`-algebra has an analytification.** For a finitely
generated algebra `A` over `ℂ`, lifted to universe `u`, the functor `T ↦ Hom_ℂ(T, Spec A)` on
complex analytic spaces is representable. -/
private theorem rightAdjointObjIsDefined_spec_of_finiteType (A : Type u) [CommRing A]
    [Algebra (ULift.{u} ℂ) A] [Algebra.FiniteType (ULift.{u} ℂ) A] :
    IsComplexAnalyticSpace.{u}.ι.rightAdjointObjIsDefined
      (Over.mk (Spec.algebraMap (ULift.{u} ℂ) A).toLRSHom) := by
  obtain ⟨n, I, ⟨e⟩⟩ := Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{0, u, u}
    (R := ℂ) A
  -- `Spec A` is isomorphic over `Spec ℂ` to `Spec (ℂ[X] ⧸ I)`, which has an analytification.
  let ψ : ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I) →+* A := e
  have hS := Ideal.rightAdjointObjIsDefined_specQuotient I
  rw [← Spec.algebraMap_ulift_toLRSHom ℂ (MvPolynomial (Fin n) ℂ ⧸ I)] at hS
  have hw : (Spec.map (CommRingCat.ofHom ψ)).toLRSHom ≫
      (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))).toLRSHom =
      (Spec.algebraMap (ULift.{u} ℂ) A).toLRSHom := by
    rw [← Scheme.Hom.comp_toLRSHom, Spec.map_algHom_comp_map_algebraMap e]
  have : IsIso (CommRingCat.ofHom ψ) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let j : Over.mk (Spec.algebraMap (ULift.{u} ℂ) A).toLRSHom ⟶ Over.mk
      (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))).toLRSHom :=
    Over.homMk _ hw
  -- `j.left` is `(Spec.map ψ).toLRSHom` (`Over.homMk_left`), which is
  -- `Scheme.forgetToLocallyRingedSpace.map (Spec.map ψ)` (`Scheme.forgetToLocallyRingedSpace_map`);
  -- `Spec.map ψ` is an isomorphism, hence an open immersion.
  have : LocallyRingedSpace.IsOpenImmersion j.left :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (Scheme.forgetToLocallyRingedSpace.map (Spec.map (CommRingCat.ofHom ψ))))
  exact rightAdjointObjIsDefined_of_isOpenImmersion j hS

/-- **Complex schemes locally of finite type have an analytification.** If `X` is a scheme over
`Spec ℂ` whose structure morphism `f` is locally of finite type, then the functor
`T ↦ Hom_ℂ(T, X)` on complex analytic spaces is representable. -/
theorem rightAdjointObjIsDefined_of_locallyOfFiniteType {X : Scheme.{u}}
    (f : X ⟶ Spec (.of (ULift.{u} ℂ))) [LocallyOfFiniteType f] :
    IsComplexAnalyticSpace.{u}.ι.rightAdjointObjIsDefined (Over.mk f.toLRSHom) := by
  refine rightAdjointObjIsDefined_iff_forall_exists_isOpenImmersion.mpr fun x ↦ ?_
  -- An affine open chart `g : Spec R ⟶ X` around `x` on which `f` is of finite type.
  obtain ⟨R, g, _, y, φ, hφ, hy, hfin⟩ := f.exists_isOpenImmersion_finiteType x
  let : Algebra (ULift.{u} ℂ) R := φ.hom.toAlgebra
  have : Algebra.FiniteType (ULift.{u} ℂ) R := hfin
  have hg : g.toLRSHom ≫ f.toLRSHom = (Spec.algebraMap (ULift.{u} ℂ) R).toLRSHom :=
    (Scheme.Hom.comp_toLRSHom g f).symm.trans (congrArg Scheme.Hom.toLRSHom hφ.symm)
  exact ⟨Over.mk (Spec.algebraMap (ULift.{u} ℂ) R).toLRSHom,
    (Over.homMk g.toLRSHom hg : Over.mk _ ⟶ Over.mk f.toLRSHom), ‹IsOpenImmersion g›, ⟨y, hy⟩,
    rightAdjointObjIsDefined_spec_of_finiteType R⟩

end ComplexAnalyticSpace

open ComplexAnalyticSpace

/-- **Complex schemes locally of finite type**: the full subcategory of schemes over `Spec ℂ` whose
structure morphism is locally of finite type. This is the domain of the analytification functor
`TauCeti.complexSchemeAnalytification`. -/
abbrev LocallyOfFiniteTypeComplexScheme : Type (u + 1) :=
  (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of (ULift.{u} ℂ)))).FullSubcategory

instance (X : LocallyOfFiniteTypeComplexScheme.{u}) : LocallyOfFiniteType X.obj.hom :=
  X.property

/-- The forgetful functor from complex schemes locally of finite type to locally ringed spaces over
`ℂ`: the inclusion into schemes over `Spec ℂ`, followed by `Over.post` of
`Scheme.forgetToLocallyRingedSpace`. -/
@[expose]
def LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace :
    LocallyOfFiniteTypeComplexScheme.{u} ⥤
      Over (Spec (.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
  ObjectProperty.ι _ ⋙ Over.post Scheme.forgetToLocallyRingedSpace

/-- The forgetful functor sends `X` to its structure morphism as a morphism of locally ringed
spaces. This is not a `simp` lemma: it would rewrite the types of the statements below. -/
theorem LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_obj
    (X : LocallyOfFiniteTypeComplexScheme.{u}) :
    forgetToLocallyRingedSpace.obj X = Over.mk X.obj.hom.toLRSHom :=
  rfl

/-- The forgetful functor sends `f` to its underlying morphism of locally ringed spaces. -/
@[simp]
theorem LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left
    {X Y : LocallyOfFiniteTypeComplexScheme.{u}} (f : X ⟶ Y) :
    (forgetToLocallyRingedSpace.map f).left = f.hom.left.toLRSHom :=
  rfl

/-- A complex scheme locally of finite type, as an object of the domain of the partial right adjoint
of the inclusion of complex analytic spaces into locally ringed spaces over `ℂ`. -/
private def toPartialRightAdjointSource :
    LocallyOfFiniteTypeComplexScheme.{u} ⥤ IsComplexAnalyticSpace.{u}.ι.PartialRightAdjointSource :=
  ObjectProperty.lift _ LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace fun X ↦
    rightAdjointObjIsDefined_of_locallyOfFiniteType X.obj.hom

/-- **The analytification functor.** It sends a scheme `X` over `Spec ℂ` whose structure morphism is
locally of finite type to its analytification `X^an`, the complex analytic space representing
`T ↦ Hom_ℂ(T, X)`. It is the partial right adjoint of the inclusion of complex analytic spaces into
locally ringed spaces over `ℂ`, restricted to such schemes. -/
def complexSchemeAnalytification :
    LocallyOfFiniteTypeComplexScheme.{u} ⥤ ComplexAnalyticSpace.{u} :=
  toPartialRightAdjointSource ⋙ IsComplexAnalyticSpace.ι.partialRightAdjoint

namespace complexSchemeAnalytification

open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

variable (X : LocallyOfFiniteTypeComplexScheme.{u}) (A : ComplexAnalyticSpace.{u})

/-- The comparison `φ_X : X^an ⟶ X` of the analytification of `X` with `X`, as a morphism of
locally ringed spaces over `ℂ`. -/
def comparison : (complexSchemeAnalytification.obj X).obj ⟶ forgetToLocallyRingedSpace.obj X :=
  IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv (Y := toPartialRightAdjointSource.obj X)
    (𝟙 _)

/-- **The universal property of analytification.** Composition with the comparison
`φ_X : X^an ⟶ X` is a bijection from morphisms of complex analytic spaces `A ⟶ X^an` to morphisms
`A ⟶ X` of locally ringed spaces over `ℂ`. -/
def homEquiv :
    (A ⟶ complexSchemeAnalytification.obj X) ≃ (A.obj ⟶ forgetToLocallyRingedSpace.obj X) :=
  IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv (Y := toPartialRightAdjointSource.obj X)

variable {X A} {Y : LocallyOfFiniteTypeComplexScheme.{u}} {B : ComplexAnalyticSpace.{u}}

/-- The bijection of the universal property is composition with the comparison. -/
@[simp]
theorem homEquiv_apply (l : A ⟶ complexSchemeAnalytification.obj X) :
    homEquiv X A l = l.hom ≫ comparison X :=
  (congrArg (homEquiv X A) (Category.comp_id l).symm).trans
    (IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv_comp (𝟙 _) l)

/-- The morphism to `X^an` attached to `g : A ⟶ X` lies over `g`. -/
@[reassoc (attr := simp)]
theorem homEquiv_symm_hom_comp_comparison (g : A.obj ⟶ forgetToLocallyRingedSpace.obj X) :
    ((homEquiv X A).symm g).hom ≫ comparison X = g := by
  rw [← homEquiv_apply, Equiv.apply_symm_apply]

/-- The morphism to `X^an` attached to `l ≫ φ_X` is `l`. -/
@[simp]
theorem homEquiv_symm_comp_comparison (l : A ⟶ complexSchemeAnalytification.obj X) :
    (homEquiv X A).symm (l.hom ≫ comparison X) = l := by
  rw [← homEquiv_apply, Equiv.symm_apply_apply]

/-- The comparison corresponds to the identity of `X^an` under the universal property. -/
@[simp]
theorem homEquiv_symm_comparison : (homEquiv X _).symm (comparison X) = 𝟙 _ := by
  rw [Equiv.symm_apply_eq, homEquiv_apply, ObjectProperty.FullSubcategory.id_hom,
    Category.id_comp]

/-- **Uniqueness in the universal property.** Two morphisms of complex analytic spaces to `X^an`
which agree after composition with the comparison are equal. -/
@[ext]
theorem hom_ext {l l' : A ⟶ complexSchemeAnalytification.obj X}
    (h : l.hom ≫ comparison X = l'.hom ≫ comparison X) : l = l' :=
  (homEquiv X A).injective (by rwa [homEquiv_apply, homEquiv_apply])

/-- The universal property is natural in the complex analytic space. -/
@[reassoc (attr := simp)]
theorem comp_homEquiv_symm (g : A.obj ⟶ forgetToLocallyRingedSpace.obj X) (k : B ⟶ A) :
    k ≫ (homEquiv X A).symm g = (homEquiv X B).symm (k.hom ≫ g) :=
  IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv_comp_symm
    (Y := toPartialRightAdjointSource.obj X) g k

/-- **Naturality of the comparison.** For a morphism `f : X ⟶ Y` of schemes over `ℂ`, the square
`φ_Y ∘ f^an = f ∘ φ_X` commutes. -/
@[reassoc (attr := simp)]
theorem map_comp_comparison (f : X ⟶ Y) :
    (complexSchemeAnalytification.map f).hom ≫ comparison Y =
      comparison X ≫ forgetToLocallyRingedSpace.map f := by
  rw [← homEquiv_apply]
  exact IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv_map
    (toPartialRightAdjointSource.map f)

/-- The universal property is natural in the scheme: composing with `f^an` corresponds to
composing with `f`. -/
theorem homEquiv_comp_map (l : A ⟶ complexSchemeAnalytification.obj X) (f : X ⟶ Y) :
    homEquiv Y A (l ≫ complexSchemeAnalytification.map f) =
      homEquiv X A l ≫ forgetToLocallyRingedSpace.map f :=
  IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv_map_comp l
    (toPartialRightAdjointSource.map f)

/-- The inverse of the universal property is natural in the scheme: the morphism to `Y^an`
attached to `g ≫ f` is the one attached to `g`, followed by `f^an`. -/
@[reassoc (attr := simp)]
theorem homEquiv_symm_comp_map (g : A.obj ⟶ forgetToLocallyRingedSpace.obj X) (f : X ⟶ Y) :
    (homEquiv X A).symm g ≫ complexSchemeAnalytification.map f =
      (homEquiv Y A).symm (g ≫ forgetToLocallyRingedSpace.map f) :=
  IsComplexAnalyticSpace.ι.partialRightAdjointHomEquiv_symm_comp
    (X := A) (Y := toPartialRightAdjointSource.obj X) g
    (toPartialRightAdjointSource.map f)

/-- The analytification of `f` is the unique morphism `X^an ⟶ Y^an` lying over `f`. -/
theorem map_eq_homEquiv_symm (f : X ⟶ Y) :
    complexSchemeAnalytification.map f =
      (homEquiv Y _).symm (comparison X ≫ forgetToLocallyRingedSpace.map f) := by
  rw [Equiv.eq_symm_apply, homEquiv_apply, map_comp_comparison]

/-- The comparison, as a natural transformation from analytification followed by the inclusion of
complex analytic spaces to the forgetful functor from complex schemes to locally ringed spaces over
`ℂ`. -/
def comparisonNatTrans : complexSchemeAnalytification.{u} ⋙ IsComplexAnalyticSpace.ι ⟶
    forgetToLocallyRingedSpace where
  app X := comparison X
  naturality _ _ f := map_comp_comparison f

/-- The components of the natural comparison are the comparisons `φ_X`. -/
@[simp]
theorem comparisonNatTrans_app (X : LocallyOfFiniteTypeComplexScheme.{u}) :
    comparisonNatTrans.app X = comparison X :=
  (rfl)

variable (X) in
/-- The comparison is the morphism attached to the identity of `X^an` by Mathlib's chosen
representation of `T ↦ Hom_ℂ(T, X)`. This holds by unfolding `Functor.partialRightAdjointHomEquiv`,
which is this representation's `homEquiv`, and bridges to the results of
`TauCeti.Geometry.ComplexAnalyticSpace.Analytification` and `ComplexPoint` stated for a
representation. -/
private theorem comparison_eq_representableBy_homEquiv :
    comparison X = (IsComplexAnalyticSpace.ι.op ⋙
      yoneda.obj (toPartialRightAdjointSource.obj X).obj).representableBy.homEquiv (𝟙 _) :=
  rfl

/-- Composition with the comparison is bijective on morphisms from every complex analytic space.
This is the hypothesis of the results of `TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint`. -/
theorem bijective_comp_comparison (A : ComplexAnalyticSpace.{u}) :
    Function.Bijective fun l : A ⟶ complexSchemeAnalytification.obj X ↦ l.hom ≫ comparison X := by
  rw [comparison_eq_representableBy_homEquiv]
  exact bijective_comp_homEquiv_of_representableBy _ A

/-- The comparison exhibits `X^an` as the analytification of `X`. -/
theorem isAnalytificationOn_comparison : IsAnalytificationOn (comparison X) ⊤ := by
  rw [comparison_eq_representableBy_homEquiv]
  exact isAnalytificationOn_top_of_representableBy _

/-! ### Points of the analytification

The results of `TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint` are stated for a structure
morphism `f` with target `Over.mk f.toLRSHom`. They are applied with `f := X.obj.hom` given
explicitly: `forgetToLocallyRingedSpace.obj X` unfolds to `Over.mk` of
`Scheme.forgetToLocallyRingedSpace.map X.obj.hom`, which unification would otherwise match with an
eta-expanded scheme morphism carrying no instances. -/

/-- The comparison is injective on points. -/
theorem comparison_base_injective : Function.Injective (comparison X).left.base :=
  base_injective_of_bijective_comp _ bijective_comp_comparison

/-- **The points of `X^an` are the closed points of `X`.** The image of the comparison is the set
of closed points of `X`. -/
theorem range_comparison_base :
    Set.range (comparison X).left.base = (closedPoints X.obj.left : Set X.obj.left) :=
  range_base_eq_closedPoints (f := X.obj.hom) _ bijective_comp_comparison

/-- **The underlying space of `X^an` is `X(ℂ)` with its classical topology.** Each point of `X^an`
gives a complex point of `X`, a section of the structure morphism, and this is a homeomorphism onto
the complex points of `X` with their classical topology. -/
def complexPointHomeomorph (X : LocallyOfFiniteTypeComplexScheme.{u}) :
    (complexSchemeAnalytification.obj X).obj.left ≃ₜ
      SchemePointTopology.Points (R := ULift.{u} ℂ) X.obj.hom :=
  ComplexAnalyticSpace.complexPointHomeomorph (f := X.obj.hom) _ bijective_comp_comparison

/-- The homeomorphism with the complex points sends a point to the complex point of `X` under it. -/
@[simp]
theorem complexPointHomeomorph_apply (x : (complexSchemeAnalytification.obj X).obj.left) :
    complexSchemeAnalytification.complexPointHomeomorph X x =
      complexPoint (f := X.obj.hom) (comparison X) x :=
  ComplexAnalyticSpace.complexPointHomeomorph_apply (f := X.obj.hom) _ bijective_comp_comparison x

/-- The analytification of a separated complex scheme is Hausdorff. -/
instance t2Space [IsSeparated X.obj.hom] : T2Space (complexSchemeAnalytification.obj X).obj.left :=
  t2Space_of_isSeparated (f := X.obj.hom) _ bijective_comp_comparison

local instance : IsTopologicalDivisionRing (ULift.{u} ℂ) where
  toContinuousInv₀ := ⟨fun {x} hx ↦
    continuous_uliftUp.continuousAt.comp
      ((continuousAt_inv₀ (show x.down ≠ 0 from fun h ↦ hx (ULift.ext h))).comp
        continuous_uliftDown.continuousAt)⟩

/-- The complex projective space of a finite coordinate type is compact, also when the
coordinate field is lifted to the scheme universe. Normalize by a coordinate of largest
complex absolute value. -/
private theorem compactSpace_points_projToSpec_ulift_complex {ι : Type u} [Finite ι] :
    CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ)
      (SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (ι → ULift.{u} ℂ))) := by
  classical
  have := Fintype.ofFinite ι
  let B := (ULift.down : ULift.{u} ℂ → ℂ) ⁻¹' Metric.closedBall 0 1
  have hB : IsCompact B :=
    Homeomorph.ulift.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let S : Set (ι → ULift.{u} ℂ) := (Set.univ.pi fun _ ↦ B) ∩ ⋃ k, {v | v k = 1}
  have hS : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ hB).inter_right
      (isClosed_iUnion_of_finite fun k ↦ isClosed_eq (continuous_apply k) continuous_const)
  have hS0 : S ⊆ {v | v ≠ 0} := by
    rintro v ⟨-, hv⟩ rfl
    obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hv
    exact zero_ne_one hk
  refine SchemePointTopology.compactSpace_points_projToSpec_of_compact_coordinates S hS hS0
    fun x ↦ ?_
  obtain ⟨v, hv, -, -, rfl⟩ := SchemePointTopology.exists_projPoint_eq x
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j : ι ↦ ‖(v j).down‖)
    ⟨i, Finset.mem_univ _⟩
  have hk0 : v k ≠ 0 := by
    intro h
    have h' := hk i (Finset.mem_univ _)
    rw [h] at h'
    change ‖(v i).down‖ ≤ ‖(0 : ℂ)‖ at h'
    rw [norm_zero] at h'
    exact hi (ULift.ext (norm_eq_zero.mp (le_antisymm h' (norm_nonneg _))))
  have hc : (v k)⁻¹ ≠ 0 := inv_ne_zero hk0
  refine ⟨⟨(v k)⁻¹ • v, smul_ne_zero hc hv⟩, ⟨fun j _ ↦ ?_,
    Set.mem_iUnion.2 ⟨k, ?_⟩⟩, SchemePointTopology.projPoint_smul hv hc⟩
  · change dist (((v k).down)⁻¹ * (v j).down) 0 ≤ 1
    rw [dist_zero_right, ← div_eq_inv_mul, norm_div]
    exact (div_le_one (norm_pos_iff.mpr (fun h ↦ hk0 (ULift.ext h)))).mpr
      (hk j (Finset.mem_univ _))
  · change (v k)⁻¹ * v k = 1
    exact inv_mul_cancel₀ hk0


private theorem compactSpace_points_projToSpec_complex {ι : Type} [Finite ι] :
    CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ)
      (SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (ι → ULift.{u} ℂ))) := by
  classical
  have : CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ)
      (SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (ULift.{u} ι → ULift.{u} ℂ))) :=
    compactSpace_points_projToSpec_ulift_complex
  let e : (ι → ULift.{u} ℂ) ≃ₗ[ULift.{u} ℂ] (ULift.{u} ι → ULift.{u} ℂ) :=
    LinearEquiv.piCongrLeft (ULift.{u} ℂ) (fun _ : ULift.{u} ι ↦ ULift.{u} ℂ)
      (Equiv.ulift.symm : ι ≃ ULift.{u} ι)
  let g := (Proj.symmetricAlgebraMapIso (ULift.{u} ℂ) e).hom
  have hg : g ≫ SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (ι → ULift.{u} ℂ) =
      SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (ULift.{u} ι → ULift.{u} ℂ) :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec _ e
  have : IsIso g := inferInstanceAs (IsIso (Proj.symmetricAlgebraMapIso (ULift.{u} ℂ) e).hom)
  refine Function.Surjective.compactSpace (SchemePointTopology.continuous_map g hg) fun y ↦ ?_
  refine ⟨⟨y.val ≫ inv g, ?_⟩, Subtype.ext ?_⟩
  · rw [Category.assoc, ← hg, IsIso.inv_hom_id_assoc, y.property]
  · simp

/-- **A proper morphism of complex schemes analytifies to a proper map.** Here properness is
for the underlying continuous map of the analytification. -/
theorem isProperMap_map (f : X ⟶ Y) [IsProper f.hom.left] :
    IsProperMap (fun x ↦ (complexSchemeAnalytification.map f).hom.left.base x) := by
  have : ∀ n : ℕ, CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ)
      (SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (Option (Fin n) → ULift.{u} ℂ))) :=
    fun _ ↦ compactSpace_points_projToSpec_complex
  have : IsLocallyNoetherian Y.obj.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  have heq : (complexPointHomeomorph Y) ∘
      (fun x ↦ (complexSchemeAnalytification.map f).hom.left.base x) =
      (SchemePointTopology.map f.hom.left (Over.w f.hom)) ∘ (complexPointHomeomorph X) := by
    funext x
    simp only [Function.comp_apply]
    rw [complexPointHomeomorph_apply, complexPointHomeomorph_apply]
    symm
    exact (ComplexAnalyticSpace.complexPoint_map (comparison X) f.hom.left (Over.w f.hom)
      ((complexSchemeAnalytification.map f).hom ≫ comparison Y)
      (congrArg (·.left) (map_comp_comparison f)) x).symm.trans
        (ComplexAnalyticSpace.complexPoint_comp _ _ x)
  have hp : IsProperMap ((complexPointHomeomorph Y) ∘
      (fun x ↦ (complexSchemeAnalytification.map f).hom.left.base x)) := by
    rw [heq]
    exact (SchemePointTopology.isProperMap_map_of_isProper (K := ULift.{u} ℂ)
      f.hom.left (Over.w f.hom)).comp (complexPointHomeomorph X).isProperMap
  exact isProperMap_of_comp_of_inj (complexSchemeAnalytification.map f).hom.left.base.hom.continuous
    (complexPointHomeomorph Y).continuous hp (complexPointHomeomorph Y).injective

/-- **The analytification of a proper complex scheme is compact.** -/
theorem compactSpace [IsProper X.obj.hom] :
    CompactSpace (complexSchemeAnalytification.obj X).obj.left := by
  have : ∀ n : ℕ, CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ)
      (SymmetricAlgebra.projToSpec (ULift.{u} ℂ) (Option (Fin n) → ULift.{u} ℂ))) :=
    fun _ ↦ compactSpace_points_projToSpec_complex
  have : CompactSpace (SchemePointTopology.Points (R := ULift.{u} ℂ) X.obj.hom) :=
    SchemePointTopology.compactSpace_of_isProper
  exact (complexPointHomeomorph X).symm.compactSpace

end complexSchemeAnalytification

end TauCeti
