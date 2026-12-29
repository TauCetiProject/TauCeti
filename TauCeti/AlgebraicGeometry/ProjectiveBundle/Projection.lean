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
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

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
* `ProjectiveBundles.projectiveBundle.projectionChartIso_hom_sectionsProjIso_hom_chart`:
  `projectionChartIso`, followed by `sectionsProjIso` and `chart`, is the inclusion of the preimage
  of `U` in `P(E)`.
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
* `AlgebraicGeometry.Scheme.Modules.isLocallyNoetherian_projectiveBundle`: the projective bundle of
  a quasi-coherent module of finite type over a locally Noetherian scheme is locally Noetherian.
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
    (sectionsProjIso F hU).symm

/-- The affine chart identifies the restricted projective-bundle projection with the
coefficient projection of `Proj (Sym Γ(E, U))`, over `Spec Γ(S, U)`. -/
-- Apply the chart equation before simplifying the sections functor in the coefficient projection.
@[reassoc (attr := simp↓)]
theorem projectionChartIso_hom_comp_projToSpec (hU : IsAffineOpen U) :
    (projectionChartIso (E := E) hU).hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj E) = (projection S E ∣_ U) ≫ hU.isoSpec.hom := by
  rw [projectionChartIso, Iso.trans_hom, Category.assoc, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Iso.symm_hom, ← sectionsProjIso_hom_toSpecCoeff ⟨E, inferInstance⟩ hU,
    Iso.inv_hom_id_assoc]
  apply (cancel_mono hU.isoSpec.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (isPullback_morphismRestrict (projection S E) U).isoIsPullback_hom_fst _ _ _

/-- The chart isomorphism, followed by `sectionsProjIso` and the chart `chart S E ⟨U, hU⟩` of `P(E)`
over `U`, is the inclusion of the preimage of `U` in `P(E)`. -/
-- Apply this equation before simplifying the sections functor, as above.
@[reassoc (attr := simp↓)]
theorem projectionChartIso_hom_sectionsProjIso_hom_chart (hU : IsAffineOpen U) :
    (projectionChartIso (E := E) hU).hom ≫ (sectionsProjIso ⟨E, inferInstance⟩ hU).hom ≫
      chart S E ⟨U, hU⟩ = (projection S E ⁻¹ᵁ U).ι := by
  rw [projectionChartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
  exact (isPullback_morphismRestrict (projection S E) U).isoIsPullback_hom_snd _ _ _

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
  obtain ⟨U, hU, hxU, _, ⟨b⟩⟩ := E.exists_isAffineOpen_basis_sections (W := ⊤) (x := x) trivial
  exact ⟨U, hxU, by simpa using smoothOfRelativeDimension_projection_morphismRestrict hU b⟩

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

/-- **The projective bundle of a quasi-coherent module of finite type over a locally Noetherian
scheme is locally Noetherian**: it is of finite type over the base. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isLocallyNoetherian_projectiveBundle
    [IsLocallyNoetherian S] (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    IsLocallyNoetherian (projectiveBundle S E) :=
  LocallyOfFiniteType.isLocallyNoetherian (projection S E)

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
