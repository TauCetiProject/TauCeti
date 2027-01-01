/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.SectionsOverField
import TauCeti.AlgebraicGeometry.RelativeSpec.AlgebraGenerators
import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.SectionsOverField

/-!
# The section scheme of an affine morphism over a proper scheme

On a quasi-compact quasi-separated scheme with the resolution property, an
affine scheme of finite type embeds in the total space of a vector bundle.
Over a proper scheme over a field, taking sections of that vector bundle
gives an affine space. The original section functor is the closed subscheme
of this affine space cut out by the equations of the immersion, using
closed Weil restriction.

See [Stacks Project, §99.3 (08JS)](https://stacks.math.columbia.edu/tag/08JS)
for representability of relative Hom functors of sheaves.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An affine morphism of finite type to a quasi-compact quasi-separated scheme
with the resolution property embeds as a closed subscheme of a vector bundle
over the target. -/
theorem exists_closedImmersion_totalSpace {X Y : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] [X.HasResolutionProperty]
    (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] :
    ∃ (E : FiniteLocallyFreeSheaf X)
      (j : Over.mk f ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)),
      IsClosedImmersion j.left := by
  let A := f.pushforwardStructureAlgebra
  have : LocallyOfFiniteType A.relativeSpecToBase := by
    rw [← f.relativeSpecFunctionsToScheme_comp]
    infer_instance
  obtain ⟨E, m, hm⟩ := A.exists_epi_symmetricAlgebraLift_of_hasResolutionProperty
  let e := (toQuasicoherent X).mapIso (evalIso E).symm
  let φ := symmetricAlgebraLift (e.hom.hom ≫ m)
  have : Epi φ.hom.hom := by
    have := QuasicoherentAlgebra.epi_hom_hom_hom_of_isIso ((symmetricAlgebra X).map e.hom)
    have h := congrArg (fun a ↦ a.hom.hom) (symmetricAlgebra_map_comp_lift e.hom m)
    exact h ▸ epi_comp _ _
  have hφ := CommMon.isClosedImmersion_relativeSpecMap_of_epi φ
  let j := f.relativeSpecFunctionsIso.inv ≫ CommMon.relativeSpecMap φ
  have hj : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (_ ≫ _))
  refine ⟨dual E, Over.homMk j ?_, hj⟩
  -- The projection is the structure map of the relative spectrum.
  exact (Category.assoc _ _ _).trans ((congrArg (f.relativeSpecFunctionsIso.inv ≫ ·)
    (CommMon.relativeSpecMap_relativeSpecToBase φ)).trans (by
      rw [← f.relativeSpecFunctionsToScheme_comp, ← f.relativeSpecFunctionsIso_hom,
        Iso.inv_hom_id_assoc]
      exact (Over.mk_hom f).symm))

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over

open AlgebraicGeometry

/-- An affine scheme of finite type over a proper scheme over a field with
the resolution property has a section functor represented by an affine
scheme of finite type over the field. Its points over a test scheme T are
sections of the pullback to the product of T and the proper scheme. -/
theorem exists_affine_representableBy_sections_of_isProper
    {k : Type u} [Field k] {X : Scheme.{u}} [X.HasResolutionProperty]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : Over X)
    [IsAffineHom A.hom] [LocallyOfFiniteType A.hom] :
    ∃ (R : Over (Spec (.of k))) (_ : IsAffineHom R.hom) (_ : LocallyOfFiniteType R.hom),
      Nonempty (((Over.pullback f).op ⋙ yoneda.obj A).RepresentableBy R) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨Y, g, rfl⟩ := Over.mk_surjective A
  have : IsAffineHom g := inferInstanceAs (IsAffineHom (Over.mk g).hom)
  have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (Over.mk g).hom)
  obtain ⟨E, j, hj⟩ := g.exists_closedImmersion_totalSpace
  obtain ⟨R, i, hi, e, _, h⟩ :=
    exists_closedImmersion_sectionScheme f j (totalSpaceEvaluation f E)
      (bijective_totalSpaceEvaluation f E)
  let b := pushforwardToField f E
  let V := ((MorphismProperty.Over.forget _ _ _).obj ((totalSpaceScheme _).obj b))
  have : ((toQuasicoherent _).obj (dual b)).obj.IsFinitePresentation :=
    inferInstanceAs (dual b).obj.IsFinitePresentation
  have : LocallyOfFinitePresentation V.hom :=
    locallyOfFinitePresentation_relativeSpecSymmetricAlgebra ((toQuasicoherent _).obj (dual b))
  have : IsAffineHom V.hom := inferInstanceAs (IsAffineHom (totalSpaceProj b))
  have hR : IsAffineHom R.hom :=
    Over.w i ▸ (inferInstance : IsAffineHom (i.left ≫ V.hom))
  have hf : LocallyOfFiniteType R.hom :=
    Over.w i ▸ (inferInstance : LocallyOfFiniteType (i.left ≫ V.hom))
  exact ⟨R, hR, hf, ⟨{
    homEquiv := fun {T} ↦ Equiv.ofBijective _ (h T)
    homEquiv_comp := fun a b ↦ by simp [Functor.map_comp, Category.assoc] }⟩⟩

end CategoryTheory.Over
