/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Twisting classes on split projective space

The classes of the twisting sheaves on split projective space commute with coefficient change
and coordinate reindexing.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Proj CategoryTheory TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (ι : Type u)

/-- The line-bundle class of the degree `m` twist on projective space with coordinates `ι`. -/
@[expose]
def projectiveSpaceTwist (m : ℤ) :
    LineBundleClass (Proj (homogeneousSubmodule R (ι → R))) :=
  LineBundleClass.mk ⟨twistingSheaf (homogeneousSubmodule R (ι → R)) m, inferInstance⟩

private def pullbackTwistAlongCoordinateIso {S M N : Type u} [CommRing S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    (e : M ≃ₗ[S] N) (m : ℤ) :
    (Scheme.Modules.pullback (symmetricAlgebraMapIso S e).hom).obj
        (twistingSheaf (homogeneousSubmodule S M) m) ≅
      twistingSheaf (homogeneousSubmodule S N) m := by
  rw [symmetricAlgebraMapIso_hom]
  exact pullbackTwistingSheafIso _ _ (_root_.SymmetricAlgebra.ι S M)
    (ι_mem_homogeneousSubmodule S M) (iSup_basicOpen_ι_eq_top S M id (by simp)) m

/-- Coefficient extension and reindexing carry each twisting class to the same twist. -/
@[simp]
theorem pullback_projectiveSpaceTwist {S κ : Type u} [CommRing S] [Algebra R S] [Finite ι]
    (e : ι ≃ κ) (m : ℤ) :
    LineBundleClass.pullback (symmetricAlgebraPiBaseChangeMap R S ι κ e)
        (projectiveSpaceTwist R ι m) = projectiveSpaceTwist S κ m := by
  let l := TensorProduct.piBaseChangeEquiv (R₀ := R) (R₁ := S) ι κ e
  let a := (symmetricAlgebraMapIso S l).hom
  let b := (symmetricAlgebraScalarTensorIso R S (ι → R)).hom ≫
    baseChangeProjection (homogeneousSubmodule R (ι → R)) S
  rw [symmetricAlgebraPiBaseChangeMap_def, projectiveSpaceTwist, projectiveSpaceTwist,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj]
  exact ⟨((Scheme.Modules.pullbackComp a b).app _).symm ≪≫
    (Scheme.Modules.pullback a).mapIso (pullbackTwistingSheafSymmetricBaseChangeIso R S _ m) ≪≫
    pullbackTwistAlongCoordinateIso l m⟩

end

end TauCeti.AlgebraicGeometry
