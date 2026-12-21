/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.AlgebraicGeometry.Grassmannian.RankOne
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# The projection of a projective bundle

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) = Proj_S (Sym E) ⟶ S` its
projective bundle. Over an affine open `U` of `S`, the restriction of `π` is the coefficient
projection `Proj (Sym Γ(E, U)) ⟶ Spec Γ(S, U)` of the projective spectrum of the symmetric
algebra of the sections of `E` over `U` (`projection_morphismRestrict_iff`). This reduces
properties of `π` that are local on the base to the projective spectra of symmetric algebras of
modules.

When `Γ(E, U)` is free with a finite basis indexed by `κ`, that projective spectrum is the
projective space of relative dimension `#κ - 1` over `Γ(S, U)`, which is smooth. A finite locally
free sheaf has such frames of sections near every point. Hence the projective bundle of a finite
locally free sheaf of constant rank `d + 1` is smooth of relative dimension `d` over `S`, and the
projective bundle of any finite locally free sheaf is smooth, flat and proper over `S`. More
generally, the projective bundle of a module of finite type is proper, and that of a finitely
presented module is locally of finite presentation, since `Proj (Sym M)` is the Grassmannian of
rank-one quotients of `M`.

## Main results

* `ProjectiveBundles.projectiveBundle.projectionChartIso`: the preimage of an affine open `U`
  in `P(E)` is isomorphic to `Proj (Sym Γ(E, U))` over `Spec Γ(S, U)`.
* `ProjectiveBundles.projectiveBundle.projection_morphismRestrict_iff`: over an affine open `U`, a
  property of morphisms holds for the restricted projection of `P(E)` exactly when it holds for
  `Proj (Sym Γ(E, U)) ⟶ Spec Γ(S, U)`.
* `ProjectiveBundles.projectiveBundle.smoothOfRelativeDimension_projection_morphismRestrict`: if
  `Γ(E, U)` has a finite basis indexed by `κ`, then `P(E)` is smooth of relative dimension `#κ - 1`
  over `U`.
* `ProjectiveBundles.projectiveBundle.smoothOfRelativeDimension_projection`: the projective bundle
  of a vector bundle of constant rank `d + 1` is smooth of relative dimension `d`.
* `ProjectiveBundles.projectiveBundle.smooth_projection`: the projective bundle of a finite locally
  free sheaf is smooth, hence flat.
* `ProjectiveBundles.projectiveBundle.isSeparated_projection`: the projective bundle of a
  quasi-coherent module is separated.
* `ProjectiveBundles.projectiveBundle.isProper_projection`: the projective bundle of a
  quasi-coherent module of finite type is proper.
* `ProjectiveBundles.projectiveBundle.locallyOfFinitePresentation_projection`: the projective
  bundle of a finitely presented module is locally of finite presentation.

The affine charts and the smoothness argument are adapted from
`QPainleve.AlgebraicGeometry.RelativeProj.ProjectiveBundle` and
`QPainleve.AlgebraicGeometry.RelativeProj.Smooth` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §4.1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, §II.7, for the projective bundle
  of a locally free sheaf.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

section Chart

variable {E : S.Modules} [E.IsQuasicoherent] {U : S.Opens}

/-- Over an affine open `U`, the preimage of `U` in `P(E)` is canonically isomorphic to
`Proj (Sym Γ(E, U))`. -/
def projectionChartIso (hU : IsAffineOpen U) :
    (projection S E ⁻¹ᵁ U).toScheme ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj E)) := by
  let F : QuasicoherentSheaf S := ⟨E, inferInstance⟩
  have h := ((gradedSymmetricAlgebra S).obj F).obj.isPullback_relativeProjCover ⟨U, hU⟩
  rw [← projection_def] at h
  refine (isPullback_morphismRestrict (projection S E) U).isoIsPullback _ _ h ≪≫
    Proj.mapIso (gradedSymmetricAlgebraSectionsGradedHom F hU)
      (gradedSymmetricAlgebraSectionsGradedHomInv F hU) ?_ ?_
  · intro x
    rw [gradedSymmetricAlgebraSectionsGradedHom_apply F hU,
      gradedSymmetricAlgebraSectionsGradedHomInv_apply F hU, AlgEquiv.apply_symm_apply]
  · intro x
    rw [gradedSymmetricAlgebraSectionsGradedHomInv_apply F hU,
      gradedSymmetricAlgebraSectionsGradedHom_apply F hU, AlgEquiv.symm_apply_apply]

/-- The irrelevant ideal of the symmetric algebra of `Γ(F, U)` lies in the image of the
irrelevant ideal of the graded sections under the inverse sections map. -/
theorem irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv
    (F : QuasicoherentSheaf S) (hU : IsAffineOpen U) :
    HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
          ((Scheme.Modules.sectionsFunctor U).obj F.obj)) ≤
        (HomogeneousIdeal.irrelevant
          (((gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading U)).map
            (gradedSymmetricAlgebraSectionsGradedHomInv F hU) := by
  apply HomogeneousIdeal.irrelevant_le_map_of_surjective
  intro x
  exact ⟨gradedSymmetricAlgebraSectionsGradedHom F hU x, by
    rw [gradedSymmetricAlgebraSectionsGradedHomInv_apply,
      gradedSymmetricAlgebraSectionsGradedHom_apply, AlgEquiv.symm_apply_apply]⟩

/-- On an affine chart the inverse is induced by the graded sections isomorphism,
followed by the corresponding open immersion into the relative Proj. -/
theorem projectionChartIso_inv_ι (F : QuasicoherentSheaf S) (hU : IsAffineOpen U) :
      (projectionChartIso (E := F.obj) hU).inv ≫ (projection S F.obj ⁻¹ᵁ U).ι =
        Proj.map (gradedSymmetricAlgebraSectionsGradedHomInv F hU)
          (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv F hU) ≫
          ((gradedSymmetricAlgebra S).obj F).obj.relativeProjCover.f ⟨U, hU⟩ := by
  simp only [projectionChartIso, Iso.trans_inv, Proj.mapIso_inv, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact (isPullback_morphismRestrict (projection S F.obj) U).isoIsPullback_inv_snd _ _ _

/-- The affine chart identifies the restricted projective-bundle projection with the
coefficient projection of `Proj (Sym Γ(E, U))`, over `Spec Γ(S, U)`. -/
-- Apply the chart equation before simplifying the sections functor in the coefficient projection.
@[reassoc (attr := simp↓)]
theorem projectionChartIso_hom_comp_projToSpec (hU : IsAffineOpen U) :
    (projectionChartIso (E := E) hU).hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj E) = (projection S E ∣_ U) ≫ hU.isoSpec.hom := by
  rw [projectionChartIso, Iso.trans_hom, Category.assoc, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Proj.mapIso_hom, Proj.map_toSpecCoeff _ _ _
      (gradedSymmetricAlgebraSectionsGradedHom_algebraMap _ hU)]
  apply (cancel_mono hU.isoSpec.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (isPullback_morphismRestrict (projection S E) U).isoIsPullback_hom_fst _ _ _

/-- **The projective bundle over an affine open.** Over an affine open `U` of `S`, a property of
morphisms of schemes that respects isomorphisms holds for the restriction of the projection
`P(E) ⟶ S` to `U` exactly when it holds for the coefficient projection
`Proj (Sym Γ(E, U)) ⟶ Spec Γ(S, U)` of the symmetric algebra of the sections of `E` over `U`. -/
theorem projection_morphismRestrict_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hU : IsAffineOpen U) :
    P (projection S E ∣_ U) ↔ P (TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj E)) := by
  rw [← P.cancel_right_of_respectsIso (projection S E ∣_ U) hU.isoSpec.hom,
    ← projectionChartIso_hom_comp_projToSpec hU, P.cancel_left_of_respectsIso]

/-- **Projective bundles are smooth over a frame.** If the sections of `E` over an affine open `U`
are free with a finite basis indexed by `κ`, then the projective bundle `P(E)` is smooth of
relative dimension `#κ - 1` over `U`: it is the projective space `Proj (Sym Γ(E, U))` over
`Γ(S, U)`. -/
theorem smoothOfRelativeDimension_projection_morphismRestrict (hU : IsAffineOpen U)
    {κ : Type*} [Finite κ]
    (b : Module.Basis κ Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj E)) :
    SmoothOfRelativeDimension (Nat.card κ - 1) (projection S E ∣_ U) :=
  (projection_morphismRestrict_iff (@SmoothOfRelativeDimension (Nat.card κ - 1)) hU).mpr
    (TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_projToSpec _ b)

end Chart

/-- A finite locally free sheaf `E` admits, around every point `x`, an affine open `U` on which
the projection of `P(E)` is smooth of relative dimension `rank E x - 1`. -/
private theorem exists_smoothOfRelativeDimension_projection_morphismRestrict
    (E : FiniteLocallyFreeSheaf S) (x : S) :
    ∃ U : S.Opens, x ∈ U ∧
      SmoothOfRelativeDimension (E.rank x - 1) (projection S E.obj ∣_ U) := by
  obtain ⟨ι, _, hcard, V, hxV, t, ht⟩ := E.exists_bijective_linearCombination x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let i : U ⟶ V := homOfLE hUV
  -- the restrictions of the local frame `t` to `U` form a basis of the sections over `U`
  let b : Module.Basis ι Γ(S, U) Γ(E.obj, U) := .ofEquivFun
    (LinearEquiv.ofBijective (Fintype.linearCombination Γ(S, U)
      fun k ↦ E.obj.presheaf.map i.op (t k)) (ht U i)).symm
  refine ⟨U, hxU, ?_⟩
  have h := smoothOfRelativeDimension_projection_morphismRestrict hU b
  rwa [Nat.card_eq_fintype_card, hcard] at h

/-- **The projective bundle of a vector bundle of rank `d + 1` is smooth of relative dimension
`d`** over the base. -/
instance smoothOfRelativeDimension_projection {d : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank S (d + 1)) :
    SmoothOfRelativeDimension d (projection S E.obj.obj) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @SmoothOfRelativeDimension d) fun x ↦ ?_
  obtain ⟨U, hxU, h⟩ := exists_smoothOfRelativeDimension_projection_morphismRestrict E.obj x
  rw [E.rank_apply, Nat.add_sub_cancel] at h
  exact ⟨U, hxU, h⟩

/-- **The projective bundle of a finite locally free sheaf is smooth** over the base. -/
instance smooth_projection (E : FiniteLocallyFreeSheaf S) : Smooth (projection S E.obj) := by
  have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Smooth) fun x ↦ ?_
  obtain ⟨U, hxU, h⟩ := exists_smoothOfRelativeDimension_projection_morphismRestrict E x
  exact ⟨U, hxU, h.smooth⟩

/-- **The projective bundle of a quasi-coherent module is separated** over the base. -/
instance isSeparated_projection (E : S.Modules) [E.IsQuasicoherent] :
    IsSeparated (projection S E) := by
  rw [projection_def]
  exact CommMon.isSeparated_relativeProjToBase _

/-- **The projective bundle of a quasi-coherent module of finite type is proper** over the base. -/
instance isProper_projection (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    IsProper (projection S E) := by
  rw [projection_def]
  exact isProper_relativeProjToBase_gradedSymmetricAlgebra ⟨E, inferInstance⟩

/-- **The projective bundle of a finitely presented module is locally of finite presentation**
over the base. Over an affine open `U` it is `Proj (Sym Γ(E, U))` for the finitely presented
`Γ(S, U)`-module `Γ(E, U)`, which is the Grassmannian of its rank-one quotients. -/
instance locallyOfFinitePresentation_projection (E : S.Modules) [E.IsQuasicoherent]
    [E.IsFinitePresentation] : LocallyOfFinitePresentation (projection S E) := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hxU, (projection_morphismRestrict_iff _ hU).mpr ?_⟩
  have : Module.FinitePresentation Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj E) :=
    E.finitePresentation_sections_of_isAffineOpen U hU
  rw [← Module.Grassmannian.toProjIso_inv_toSpec]
  infer_instance

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
