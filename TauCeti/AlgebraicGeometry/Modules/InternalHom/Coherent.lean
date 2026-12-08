/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Restriction.Closed
import TauCeti.CategoryTheory.Monoidal.Closed.Kernels

/-!
# Coherent internal Hom

On a locally Noetherian scheme, the sheaf of homomorphisms between coherent modules is
coherent. On an affine open a finite presentation describes internal Hom as the kernel of
a morphism between coherent sheaves.

## References

* The Stacks Project, [Lemma 17.22.6](https://stacks.math.columbia.edu/tag/01CQ)
  (internal Hom via a presentation) and [Lemma 30.9.2](https://stacks.math.columbia.edu/tag/01Y0)
  (kernels of coherent sheaves).
-/

public section

open CategoryTheory Limits MonoidalClosed

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M N : X.Modules)

/-- The sheaf of homomorphisms between coherent modules on a locally Noetherian scheme is
coherent. -/
instance isFinitePresentation_ihom
    [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation] :
    ((ihom (C := X.Modules) M).obj N).IsFinitePresentation := by
  let T := (ihom (C := X.Modules) M).obj N
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict T
    (fun V : X.affineOpens ↦ V.val) (iSup_affineOpens_eq_top X) fun V ↦ ?_
  let Y : Scheme := V.val
  let F := Scheme.Modules.restrictFunctor V.val.ι
  have : IsAffine Y := V.property
  have : IsLocallyNoetherian Y := inferInstanceAs (IsLocallyNoetherian V.val.toScheme)
  let : MonoidalCategory (SheafOfModules Y.ringCatSheaf) := Scheme.Modules.instMonoidalCategory Y
  let : MonoidalClosed (SheafOfModules Y.ringCatSheaf) := Scheme.Modules.instMonoidalClosed Y
  let M' : SheafOfModules Y.ringCatSheaf := F.obj M
  let N' : SheafOfModules Y.ringCatSheaf := F.obj N
  have : N'.IsFinitePresentation := inferInstanceAs (N.restrict V.val.ι).IsFinitePresentation
  obtain ⟨P, hP⟩ := exists_isFinite_presentation_of_isAffine (X := Y) M'
  have : Finite P.generators.I := hP.isFiniteType_generators.finite
  have : Finite P.relations.I := hP.isFiniteType_relations.finite
  have hfree (I : Type u) [Finite I] :
      ((ihom (SheafOfModules.free (R := Y.ringCatSheaf) I)).obj N').IsFinitePresentation := by
    let A : Y.Modules := SheafOfModules.free I
    have h := Scheme.Modules.isFinitePresentation_tensorObj Y A N'
    exact (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.ihomFreeIso (R := Y.sheaf) I N').symm h
  have := hfree P.generators.I
  have := hfree P.relations.I
  let f := P.relations.π ≫ kernel.ι P.generators.π
  let e := TauCeti.ihomIsoKernelOfIsColimit f P.generators.π (by simp [f]) P.isColimit N'
  exact (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
    ((asIso ((F.ihomComparison M).app N) ≪≫ e).symm)
    (Scheme.Modules.isFinitePresentation_kernel ((pre f).app N'))

end AlgebraicGeometry.Scheme.Modules
