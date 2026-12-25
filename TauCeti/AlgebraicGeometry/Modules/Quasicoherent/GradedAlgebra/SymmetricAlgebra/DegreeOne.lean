/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

/-!
# Generators of the graded symmetric algebra over affine opens

Let `F` be a quasi-coherent sheaf on a scheme `X` and `U` an affine open. The comparison
`Sym Γ(F, U) ≅ ⨁ n, Γ(Symⁿ F, U)`
(`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom`) sends the generator of
`Sym Γ(F, U)` attached to a section `m` of `F` to the image of `m` under the sheaf isomorphism
`F ≅ Sym¹ F` (`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_ι`). This is
the graded form of the same statement for the single symmetric power `Sym¹`
(`AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso_one_hom_ι`).
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} (F : QuasicoherentSheaf X)

/-- **The comparison of symmetric algebras on generators.** Over an affine open `U`, the
identification of `Sym Γ(F, U)` with the graded ring of sections of `Sym F` sends the generator
attached to a section `m` to the image of `m` under `F ≅ Sym¹ F`, in degree one. -/
theorem gradedSymmetricAlgebraSectionsGradedHom_ι {U : X.Opens} (hU : IsAffineOpen U)
    (m : Γ(F.obj, U)) :
    gradedSymmetricAlgebraSectionsGradedHom F hU
        (SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m) =
      DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso F).inv.app U m) := by
  let x : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
      ((Scheme.Modules.sectionsFunctor U).obj F.obj) 1 :=
    ⟨SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m,
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, U)
        ((Scheme.Modules.sectionsFunctor U).obj F.obj) m⟩
  refine (gradedSymmetricAlgebraSectionsGradedHom_apply F hU _).trans <|
    (gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU 1 x).trans ?_
  refine congrArg (DirectSum.of _ 1) ?_
  refine (congrArg _ (Scheme.Modules.symmetricPowerSectionsIso_one_hom_ι F.obj hU m)).trans ?_
  exact (congrArg (fun f : F.obj ⟶ _ ↦ Scheme.Modules.Hom.app f U m)
    (gradedSymmetricAlgebraXOneIso_inv F)).symm

end TauCeti.AlgebraicGeometry
