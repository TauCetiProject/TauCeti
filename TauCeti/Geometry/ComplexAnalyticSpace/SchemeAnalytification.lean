/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Analytification
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.UniversalProperty
public import TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint
public import TauCeti.AlgebraicGeometry.Scheme.Stratification.Dimension

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.RingTheory.FiniteType.ULift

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

The algebraic smooth closed filtration of any closed support pulls back to an analytic
filtration. The image of the analytification of each smooth stratum is the difference of
successive supports, closed in the complement of the next term. The algebraic dimension bound
gives a termination bound on the analytic filtration.

## References

* [HodgeConjecture, SingularClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean#L285-L323)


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


/-! ### Smooth strata of a closed support -/

open TopologicalSpace Topology

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The analytic closed support at step `n` is the inverse image of the algebraic smooth
closed filtration under the comparison with the scheme. -/
@[expose] def smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    Closeds (complexSchemeAnalytification.obj X).obj.left :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  (X.obj.hom.smoothClosedFiltration S n).preimage (comparison X).left.base.hom.continuous

/-- The first support consists of the analytic points lying over the given closed set. -/
@[simp] theorem coe_smoothClosedFiltration_zero (S : Closeds X.obj.left) :
    (smoothClosedFiltration X S 0 : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹' (S : Set X.obj.left) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  change (comparison X).left.base ⁻¹' (X.obj.hom.smoothClosedFiltration S 0 : Set X.obj.left) = _
  rw [Scheme.Hom.smoothClosedFiltration_zero]

/-- Taking inverse images preserves the decreasing order of the filtration. -/
theorem smoothClosedFiltration_antitone (S : Closeds X.obj.left) :
    Antitone (smoothClosedFiltration X S) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  exact fun _ _ h _ hx ↦ X.obj.hom.smoothClosedFiltration_antitone S h hx

/-- A dimension bound on the algebraic support gives a termination bound on its analytic
filtration, without a quasi-compactness hypothesis. -/
theorem smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt
    {S : Closeds X.obj.left} {n : ℕ} (h : topologicalKrullDim (S : Set X.obj.left) < n) :
    smoothClosedFiltration X S n = ⊥ := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  apply SetLike.coe_injective
  change (comparison X).left.base ⁻¹' (X.obj.hom.smoothClosedFiltration S n : Set X.obj.left) = ∅
  let : PerfectField (ULift.{u} ℂ) := PerfectField.of_ringEquiv ULift.ringEquiv.symm
  rw [X.obj.hom.smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt h]
  exact Set.preimage_empty

/-- On a Noetherian scheme the analytic filtration terminates. -/
theorem exists_smoothClosedFiltration_eq_bot [NoetherianSpace X.obj.left]
    (S : Closeds X.obj.left) : ∃ n, smoothClosedFiltration X S n = ⊥ := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  let : PerfectField (ULift.{u} ℂ) := PerfectField.of_ringEquiv ULift.ringEquiv.symm
  obtain ⟨n, hn⟩ := X.obj.hom.exists_smoothClosedFiltration_eq_bot S
  refine ⟨n, SetLike.coe_injective ?_⟩
  change (comparison X).left.base ⁻¹' (X.obj.hom.smoothClosedFiltration S n : Set X.obj.left) = ∅
  rw [hn]
  exact Set.preimage_empty

/-- The smooth reduced stratum at a closed support, viewed as a complex scheme. -/
@[expose] def smoothStratum (S : Closeds X.obj.left) : LocallyOfFiniteTypeComplexScheme.{u} :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  ⟨Over.mk (X.obj.hom.smoothStratumι S ≫ X.obj.hom),
    inferInstanceAs (LocallyOfFiniteType (X.obj.hom.smoothStratumι S ≫ X.obj.hom))⟩

/-- The canonical stratum immersion over the complex base. -/
def smoothStratumι (S : Closeds X.obj.left) : smoothStratum X S ⟶ X :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  ObjectProperty.homMk (Over.homMk (X.obj.hom.smoothStratumι S) rfl)

/-- The stratum has smooth structure morphism. -/
instance (S : Closeds X.obj.left) : Smooth (smoothStratum X S).obj.hom := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  exact inferInstanceAs (Smooth (X.obj.hom.smoothStratumι S ≫ X.obj.hom))

/-- The stratum immersion is locally closed. -/
instance (S : Closeds X.obj.left) : IsImmersion (smoothStratumι X S).hom.left := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  exact inferInstanceAs (IsImmersion (X.obj.hom.smoothStratumι S))

/-- The image of the analytic stratum immersion is the difference of successive supports.
This uses the closed-point image of the algebraic stratum and naturality of comparison. -/
theorem range_smoothStratumι (S : Closeds X.obj.left) (n : ℕ) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    Set.range (complexSchemeAnalytification.map
      (smoothStratumι X (X.obj.hom.smoothClosedFiltration S n))).hom.left.base =
      (smoothClosedFiltration X S n : Set (complexSchemeAnalytification.obj X).obj.left) \
        (smoothClosedFiltration X S (n + 1) : Set _) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  let T := X.obj.hom.smoothClosedFiltration S n
  let j := smoothStratumι X T
  have : JacobsonSpace X.obj.left := LocallyOfFiniteType.jacobsonSpace X.obj.hom
  have : LocallyOfFiniteType j.hom.left := by
    change LocallyOfFiniteType (X.obj.hom.smoothStratumι T)
    infer_instance
  have he (x : (complexSchemeAnalytification.obj (smoothStratum X T)).obj.left) :
      (comparison X).left.base ((complexSchemeAnalytification.map j).hom.left.base x) =
        j.hom.left ((comparison (smoothStratum X T)).left.base x) :=
    congrArg (fun f ↦ f.left.base x) (map_comp_comparison j)
  have hr : Set.range j.hom.left =
      (T : Set X.obj.left) \ (X.obj.hom.smoothClosedFiltration S (n + 1) : Set X.obj.left) :=
    X.obj.hom.range_smoothStratumι_smoothClosedFiltration S n
  ext x
  change x ∈ Set.range (complexSchemeAnalytification.map j).hom.left.base ↔
    (comparison X).left.base x ∈ (T : Set X.obj.left) \
      (X.obj.hom.smoothClosedFiltration S (n + 1) : Set X.obj.left)
  rw [← hr]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (he y).symm⟩
  · intro hx
    have hc := (range_comparison_base (X := X)).le ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (j.hom.left.image_closedPoints_eq_range_inter_closedPoints).ge
      ⟨hx, hc⟩
    obtain ⟨z, rfl⟩ := (range_comparison_base (X := smoothStratum X T)).ge hy
    exact ⟨z, (comparison_base_injective (X := X)) ((he z).trans hyx)⟩

/-- Inside the complement of the next support, the stratum is relatively closed. -/
theorem isClosed_smoothStratum_in_complement (S : Closeds X.obj.left) (n : ℕ) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    let U : Set (complexSchemeAnalytification.obj X).obj.left :=
      (smoothClosedFiltration X S (n + 1) : Set _)ᶜ
    IsClosed (Subtype.val ⁻¹' Set.range (complexSchemeAnalytification.map
      (smoothStratumι X (X.obj.hom.smoothClosedFiltration S n))).hom.left.base : Set U) := by
  dsimp only
  rw [range_smoothStratumι]
  let A : Set (complexSchemeAnalytification.obj X).obj.left := smoothClosedFiltration X S n
  let B : Set (complexSchemeAnalytification.obj X).obj.left := smoothClosedFiltration X S (n + 1)
  have h : (Subtype.val ⁻¹' (A \ B) : Set ↥(Bᶜ)) = (Subtype.val ⁻¹' A : Set ↥(Bᶜ)) :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩
  change IsClosed (Subtype.val ⁻¹' (A \ B) : Set ↥(Bᶜ))
  rw [h]
  exact (smoothClosedFiltration X S n).isClosed.preimage continuous_subtypeVal

end complexSchemeAnalytification

end TauCeti
