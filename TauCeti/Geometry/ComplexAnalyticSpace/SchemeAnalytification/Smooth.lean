/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.OverComplex
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.EtaleCoordinates
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.HolomorphicFamily
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Smooth

/-!
# The analytification of a smooth scheme is its complex manifold of points

Let `X` be a scheme smooth of relative dimension `n` over `ℂ`. Its complex points form a complex
manifold `X(ℂ)`, with the étale coordinates as charts
(`TauCeti.SchemePointTopology.instIsManifoldPoints`). Its analytification `X^an` is a complex
analytic space, defined by a universal property. This file shows that `X^an` is the complex analytic
space of the manifold `X(ℂ)`, by an isomorphism which is the identity on complex points
(`TauCeti.complexSchemeAnalytification.ofManifoldIso`). In particular the holomorphic functions on
an open subset of `X(ℂ)` are the sections of the structure sheaf of `X^an`. The isomorphism is
natural in `X` (`TauCeti.complexSchemeAnalytification.ofManifoldHom_naturality`).

Regular functions are holomorphic on `X(ℂ)`, so the identity is a holomorphic family of points and
hence a morphism `X(ℂ) ⟶ X^an`. It is a homeomorphism, and on stalks it is bijective because étale
coordinates on `X` are local coordinates on both sides.

## Main definitions

* `TauCeti.complexSchemeAnalytification.ofManifoldHom f n`: the morphism `X(ℂ) ⟶ X^an`.
* `TauCeti.complexSchemeAnalytification.ofManifoldIso f n`: it is an isomorphism.

## Main results

* `TauCeti.complexSchemeAnalytification.complexPointHomeomorph_ofManifoldHom`: it is the identity on
  complex points.
* `TauCeti.complexSchemeAnalytification.ofManifoldHom_naturality`: it is natural.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §1 and
  Proposition 3.1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open TauCeti.SchemePointTopology TauCeti.ComplexAnalyticSpace
open TauCeti.LocallyOfFiniteTypeComplexScheme
open scoped Manifold ContDiff

namespace TauCeti.complexSchemeAnalytification

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {n : ℕ}

variable (f) in
/-- The complex points of `X` in the open subscheme `U`, as an open subset of `X(ℂ)`. -/
private def pointsOpens (U : X.Opens) : Opens (Points (R := ℂ) f) :=
  ⟨{p | p.val (closedPoint ℂ) ∈ U}, isOpen_setOf_apply_closedPoint_mem f
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).isOpen_range U⟩

/-- A complex point lies in `pointsOpens f U` exactly when its underlying point lies in `U`. -/
private theorem mem_pointsOpens {U : X.Opens} {p : Points (R := ℂ) f} :
    p ∈ pointsOpens f U ↔ p.val (closedPoint ℂ) ∈ U :=
  Iff.rfl

variable [SmoothOfRelativeDimension n f]

variable (f n) in
/-- The complex points of a smooth scheme are a holomorphic family parametrised by the manifold
`X(ℂ)`: regular functions are holomorphic. -/
private theorem isHolomorphicFamily_uliftPointEquiv :
    IsHolomorphicFamily 𝓘(ℂ, Fin n → ℂ) (uliftPointEquiv (f := f)) := by
  refine isHolomorphicFamily_iff.mpr fun U s p hp ↦ ?_
  refine (contMDiffAt_sectionValue s (uliftPointEquiv_closedPoint p ▸ hp)).congr_of_eventuallyEq
    (.of_forall fun q ↦ ?_)
  exact congrArg ULift.down (sectionValue_uliftPointEquiv q s)

variable [LocallyOfFiniteType f]

variable (n f) in
/-- The morphism of complex analytic spaces from the complex manifold `X(ℂ)` of a smooth scheme to
`X^an` which is the identity on complex points. -/
def ofManifoldHom : ofManifold.{0} 𝓘(ℂ, Fin n → ℂ) (Points (R := ℂ) f) ⟶
    complexSchemeAnalytification.obj (ofHom f) :=
  (isHolomorphicFamily_uliftPointEquiv f n).toAnalytification (X := ofHom f)

/-- The morphism `ofManifoldHom f n` sends a complex point `q` to a point of `X^an` lying over the
underlying point of `q`. -/
@[simp]
theorem comparison_ofManifoldHom_base (q : Points (R := ℂ) f) :
    (comparison (ofHom f)).left.base
      ((ofManifoldHom f n).hom.left.base (ULift.up q)) = q.val (closedPoint ℂ) :=
  ((isHolomorphicFamily_uliftPointEquiv f n).comparison_toAnalytification_base
    (X := ofHom f) q).trans (uliftPointEquiv_closedPoint q)

/-- The morphism `ofManifoldHom f n` restricts to a morphism from the complex points in an open
subscheme `U` to `U^an`, which is the identity on complex points. -/
private theorem exists_comp_map_ofRestrict_eq (U : X.Opens) :
    ∃ g : ofManifold.{0} 𝓘(ℂ, Fin n → ℂ) (pointsOpens f U) ⟶
      complexSchemeAnalytification.obj ((ofHom f).restrict U),
      g ≫ complexSchemeAnalytification.map ((ofHom f).ofRestrict U) =
        ofManifoldMap Subtype.val (contMDiff_subtypeVal (I := 𝓘(ℂ, Fin n → ℂ))) ≫
          ofManifoldHom f n ∧
      ∀ q : pointsOpens f U, U.ι ((comparison ((ofHom f).restrict U)).left.base
        (g.hom.left.base (ULift.up q))) = q.val.val (closedPoint ℂ) := by
  have hU (x) : ((ofHom f).ofRestrict U).hom.left x = U.ι x :=
    congrArg (fun k : (U : Scheme) ⟶ X ↦ k x) (ofRestrict_hom_left (ofHom f) U)
  let k : ofManifold.{0} 𝓘(ℂ, Fin n → ℂ) (pointsOpens f U) ⟶
      complexSchemeAnalytification.obj (ofHom f) :=
    ofManifoldMap Subtype.val contMDiff_subtypeVal ≫ ofManifoldHom f n
  have hk (q : pointsOpens f U) :
      (comparison (ofHom f)).left.base (k.hom.left.base (ULift.up q)) = q.val.val (closedPoint ℂ) :=
    (congrArg (fun p ↦ (comparison (ofHom f)).left.base ((ofManifoldHom f n).hom.left.base p))
      (ofManifoldMap_hom_left_base_apply _ _ q)).trans (comparison_ofManifoldHom_base q.val)
  have hj := (ofHom f).isOpenImmersion_ofRestrict U
  obtain ⟨g, hg⟩ := exists_comp_map_eq ((ofHom f).ofRestrict U) k (by
    rintro ⟨q⟩
    obtain ⟨w, hw⟩ := U.range_ι.ge (mem_pointsOpens.mp q.property)
    exact ⟨w, (hU w).trans (hw.trans (hk q).symm)⟩)
  refine ⟨g, hg, fun q ↦ ((hU _).symm.trans (comparison_base_map_base _ _).symm).trans ?_⟩
  exact (congrArg (comparison _).left.base (LocallyRingedSpace.base_base_apply_of_comp_eq
    (congrArg (fun k ↦ k.hom.left) hg) _)).trans (hk q)

variable (n) in
/-- The morphism from `X(ℂ)` to `X^an` is bijective on stalks, as étale coordinates exist
locally. -/
theorem stalkMap_ofManifoldHom_bijective (p : Points (R := ℂ) f) :
    Function.Bijective ((ofManifoldHom f n).hom.left.stalkMap (ULift.up p)).hom := by
  obtain ⟨U, z, -, hpU, hz⟩ :=
    SmoothOfRelativeDimension.exists_isEtaleCoordinates f n (p.val (closedPoint ℂ))
  obtain ⟨g, hg, hgq⟩ := exists_comp_map_ofRestrict_eq (f := f) (n := n) U
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have hx : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      fun (q : pointsOpens f U) (i : Fin n) ↦ q.val.val.sectionValue (z ⟨i⟩) := fun q ↦
    IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) q)
      (hg := isLocalDiffeomorphAt_sectionValue (z := fun i : Fin n ↦ z ⟨i⟩) hz
        (mem_pointsOpens.mp q.property))
  have hj := (ofHom f).isOpenImmersion_ofRestrict U
  exact LocallyRingedSpace.stalkMap_bijective_of_comp_eq_comp
    (congrArg (fun k ↦ k.hom.left) hg).symm
    (ofManifoldMap_hom_left_base_apply _ _ (⟨p, mem_pointsOpens.mpr hpU⟩ : pointsOpens f U))
    ((ConcreteCategory.isIso_iff_bijective _).mp (LocallyRingedSpace.IsOpenImmersion.stalk_iso _ _))
    (stalkMap_bijective_of_isEtaleCoordinates (z := fun i : Fin n ↦ z ⟨i⟩) hz g hgq hx.contMDiff
      (hx _))
    ((ConcreteCategory.isIso_iff_bijective _).mp (LocallyRingedSpace.IsOpenImmersion.stalk_iso _ _))

variable (f n)

/-- **The identity on complex points.** Under the identification of the points of `X^an` with the
complex points of `X`, the morphism `ofManifoldHom f n` is the identity. -/
theorem complexPointHomeomorph_ofManifoldHom (p : Points (R := ℂ) f) :
    complexPointHomeomorph (ofHom f)
      ((ofManifoldHom f n).hom.left.base (ULift.up p)) = uliftPointHomeomorph p :=
  ((isHolomorphicFamily_uliftPointEquiv f n).complexPointHomeomorph_toAnalytification
    (X := ofHom f) p).trans (uliftPointHomeomorph_apply p).symm

/-- The morphism from `X(ℂ)` to `X^an` is a homeomorphism. -/
theorem isHomeomorph_ofManifoldHom_base : IsHomeomorph (ofManifoldHom f n).hom.left.base := by
  let e := complexPointHomeomorph (ofHom f)
  let u : Points (R := ℂ) f ≃ₜ Points (R := ULift.{0} ℂ) (ofHom f).obj.hom :=
    uliftPointHomeomorph
  have h : ⇑(ofManifoldHom f n).hom.left.base = e.symm ∘ u ∘ ULift.down :=
    funext fun ⟨p⟩ ↦ e.eq_symm_apply.mpr (complexPointHomeomorph_ofManifoldHom f n p)
  rw [h]
  exact e.symm.isHomeomorph.comp (u.isHomeomorph.comp Homeomorph.ulift.isHomeomorph)

/-- **The analytification of a smooth scheme is a complex manifold.** The morphism from the complex
manifold `X(ℂ)` to `X^an` is an isomorphism. -/
instance isIso_ofManifoldHom : IsIso (ofManifoldHom f n) := by
  have h := isHomeomorph_ofManifoldHom_base f n
  have : LocallyRingedSpace.IsOpenImmersion (ofManifoldHom f n).hom.left :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ h.isOpenEmbedding
      (stalk_iso := fun ⟨p⟩ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
        (stalkMap_ofManifoldHom_bijective n p))
  have : Epi (ofManifoldHom f n).hom.left.base := (TopCat.epi_iff_surjective _).mpr h.surjective
  have : IsIso ((Over.forget _).map (ofManifoldHom f n).hom) :=
    LocallyRingedSpace.IsOpenImmersion.to_iso (ofManifoldHom f n).hom.left
  have : IsIso (ofManifoldHom f n).hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso (IsComplexAnalyticSpace.ι.map (ofManifoldHom f n)) := this
  exact isIso_of_reflects_iso _ IsComplexAnalyticSpace.ι

/-- **The complex manifold of a smooth scheme is its analytification.** For `f : X ⟶ Spec ℂ` smooth
of relative dimension `n`, the isomorphism from the complex analytic space of the manifold `X(ℂ)` to
`X^an` which is the identity on complex points. -/
def ofManifoldIso : ofManifold.{0} 𝓘(ℂ, Fin n → ℂ) (Points (R := ℂ) f) ≅
    complexSchemeAnalytification.obj (ofHom f) :=
  asIso (ofManifoldHom f n)

/-- The forward map of `ofManifoldIso f n` is `ofManifoldHom f n`. -/
@[simp]
theorem ofManifoldIso_hom : (ofManifoldIso f n).hom = ofManifoldHom f n :=
  (rfl)

variable {f n} {Y : Scheme.{0}} {g : Y ⟶ Spec (.of ℂ)} {m : ℕ} [SmoothOfRelativeDimension m g]
  [LocallyOfFiniteType g]

/-- **Naturality.** For a morphism `j` of smooth schemes over `ℂ`, the isomorphisms identify `j^an`
with the holomorphic map that `j` induces on complex points. -/
theorem ofManifoldHom_naturality (j : X ⟶ Y) (hj : j ≫ g = f) :
    ofManifoldHom f n ≫ complexSchemeAnalytification.map (ofHomMap j hj) =
      ofManifoldMap (map j hj) (contMDiff_map j hj) ≫ ofManifoldHom g m := by
  refine hom_ext (holomorphicStructureSheaf.hom_ext_of_base_eq ?_)
  ext ⟨p⟩ : 1
  have h₁ := (comparison_base_map_base (ofHomMap j hj) _).trans
    (congrArg (ofHomMap j hj).hom.left (comparison_ofManifoldHom_base (n := n) p))
  have h₂ := (congrArg (fun q ↦ (comparison (ofHom g)).left.base
    ((ofManifoldHom g m).hom.left.base q)) (ofManifoldMap_hom_left_base_apply
      (I := 𝓘(ℂ, Fin n → ℂ)) (J := 𝓘(ℂ, Fin m → ℂ)) _ (contMDiff_map j hj) p)).trans
        (comparison_ofManifoldHom_base (n := m) (map j hj p))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [ofHomMap_hom_left, map_val]
  exact (Scheme.Hom.comp_apply _ _ _).symm

end TauCeti.complexSchemeAnalytification
