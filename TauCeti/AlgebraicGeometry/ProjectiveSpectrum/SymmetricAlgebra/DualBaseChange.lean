/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Projective spaces of scalar-extended duals

For a finite projective module `M` over `R` and an `R`-algebra `S`, the dual of `S ⊗[R] M` is
canonically the scalar extension of the dual of `M`
(`TauCeti.Module.Dual.baseChangeEvaluationEquiv`). Combining this with
`Proj.symmetricAlgebraScalarTensorIso` and `Proj.baseChangeProjection` gives a projection
from the projective space of the dual of `S ⊗[R] M` to that of the dual of `M`. The square it
forms with the structure morphisms is cartesian: the projective space of lines of `S ⊗[R] M` is
the base change of that of `M`.

## Main declarations

* `AlgebraicGeometry.Proj.symmetricAlgebraDualBaseChangeProjection`: the projection of projective
  spaces.
* `AlgebraicGeometry.Proj.isPullback_symmetricAlgebraDualBaseChangeProjection`: the projective
  space of the dual of `S ⊗[R] M` is the base change of that of the dual of `M`.
* `AlgebraicGeometry.Proj.symmetricAlgebraDualBaseChangeProjection_projToSpec`: the projection
  lies over `Spec S ⟶ Spec R`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective actions and homogeneous spaces.
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

open TauCeti

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]

/-- The projection of the projective space of the dual of `S ⊗[R] M` to the projective space
of the dual of `M`, through which projective constructions over `S ⊗[R] M` are compared with
those over `M`. -/
noncomputable def symmetricAlgebraDualBaseChangeProjection :
    Proj (SymmetricAlgebra.homogeneousSubmodule S (Module.Dual S (S ⊗[R] M))) ⟶
      Proj (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) :=
  (symmetricAlgebraMapIso S
      (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom ≫
    (symmetricAlgebraScalarTensorIso R S (Module.Dual R M)).hom ≫
    baseChangeProjection (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) S

/-- `symmetricAlgebraDualBaseChangeProjection` is the dual comparison, followed by the
scalar-tensor comparison and the base-change projection of projective spaces. -/
theorem symmetricAlgebraDualBaseChangeProjection_def :
    symmetricAlgebraDualBaseChangeProjection R S M =
      (symmetricAlgebraMapIso S
          (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom ≫
        (symmetricAlgebraScalarTensorIso R S (Module.Dual R M)).hom ≫
        baseChangeProjection (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) S :=
  (rfl)

/-- The projective space of the dual of `S ⊗[R] M` is the base change of the projective space of
the dual of `M` along `Spec S ⟶ Spec R`. -/
theorem isPullback_symmetricAlgebraDualBaseChangeProjection :
    IsPullback (SymmetricAlgebra.projToSpec S (Module.Dual S (S ⊗[R] M)))
      (symmetricAlgebraDualBaseChangeProjection R S M)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (SymmetricAlgebra.projToSpec R (Module.Dual R M)) := by
  have hiso : IsPullback (SymmetricAlgebra.projToSpec S (Module.Dual S (S ⊗[R] M)))
      (symmetricAlgebraMapIso S
        (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom
      (𝟙 _) (SymmetricAlgebra.projToSpec S (S ⊗[R] Module.Dual R M)) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  simpa only [Category.id_comp, symmetricAlgebraDualBaseChangeProjection_def] using
    hiso.paste_vert (isPullback_symmetricAlgebra_baseChange R S _).flip

/-- The projection `symmetricAlgebraDualBaseChangeProjection` lies over `Spec S ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraDualBaseChangeProjection_projToSpec :
    symmetricAlgebraDualBaseChangeProjection R S M ≫
        SymmetricAlgebra.projToSpec R (Module.Dual R M) =
      SymmetricAlgebra.projToSpec S (Module.Dual S (S ⊗[R] M)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  (isPullback_symmetricAlgebraDualBaseChangeProjection R S M).w.symm

end AlgebraicGeometry.Proj
