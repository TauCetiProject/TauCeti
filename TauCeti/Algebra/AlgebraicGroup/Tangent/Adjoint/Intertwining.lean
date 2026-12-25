/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom

/-!
# The differential as an intertwining map for the adjoint action

For a homomorphism of affine groups, the differential is a morphism of adjoint comodules
after corestricting the target. If the source coordinate algebra is flat, the kernel of
this morphism is a subcomodule. In particular for a parabolic and its projection to a Levi factor
one can use this kernel as a representation of the parabolic to compute the
determinant on the Lie algebra of the unipotent radical.
-/

public noncomputable section

namespace BialgHom

open TauCeti WithConv Derivation
open scoped TensorProduct

attribute [local instance] adjointComodule

universe u

variable {R H K : Type u} [CommRing R] [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R K)]
  [Module.Projective R (Bialgebra.CotangentSpace R K)]
  (φ : H →ₐc[R] K)

/-- The differential of a group homomorphism is equivariant for the adjoint coactions.
The target action is pulled back along the group homomorphism. If `K` is flat over `R`,
`φ.dualCotangentComoduleHom.ker` is the corresponding adjoint subcomodule. -/
def dualCotangentComoduleHom :
    letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H)) φ.toCoalgHom
    Comodule.Hom R K (Module.Dual R (Bialgebra.CotangentSpace R K))
      (Module.Dual R (Bialgebra.CotangentSpace R H)) := by
  letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H)) φ.toCoalgHom
  refine ⟨dualCotangentMap φ, LinearMap.ext fun x ↦ ?_⟩
  -- The universal point recovers the coaction up to a tensor flip.
  have h := φ.lTensor_dualCotangentMap_adjointAction (CommAlgCat.of R K)
    (toConv (AlgHom.id R K)) (1 ⊗ₜ[R] x)
  simp only [hom_adjointAction, mapDomain_apply, LinearMap.lTensor_tmul] at h
  rw [← adjointComodule_endOfPoint_eq_adjointActionHom,
    ← adjointComodule_endOfPoint_corestrict_eq_adjointActionHom φ] at h
  simp only [Comodule.endOfPoint_tmul, one_smul, AlgHom.toLinearMap_id,
    LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.lTensor_comm] at h
  exact (TensorProduct.comm R _ K).injective h

@[simp]
theorem toLinearMap_dualCotangentComoduleHom :
    letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H)) φ.toCoalgHom
    φ.dualCotangentComoduleHom.toLinearMap = dualCotangentMap φ :=
  (rfl)

@[simp]
theorem dualCotangentComoduleHom_apply (x : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    φ.dualCotangentComoduleHom x = dualCotangentMap φ x :=
  (rfl)

/-- The differential intertwines the action of the base points of the source group
with the adjoint action through their images in the target. Its kernel
`φ.dualCotangentIntertwiner.ker` is a subrepresentation without a flatness hypothesis. -/
def dualCotangentIntertwiner :
    Representation.IntertwiningMap
      (Comodule.basePointsRepresentation (H := K) (Module.Dual R (Bialgebra.CotangentSpace R K)))
      ((Comodule.basePointsRepresentation (H := H)
        (Module.Dual R (Bialgebra.CotangentSpace R H))).comp (mapDomain φ)) := by
  letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H)) φ.toCoalgHom
  refine ⟨φ.dualCotangentComoduleHom.toLinearMap, fun g ↦ ?_⟩
  have h := φ.dualCotangentComoduleHom.comp_basePointsRepresentation g
  rw [Comodule.basePointsRepresentation_corestrict φ] at h
  exact h

@[simp]
theorem toLinearMap_dualCotangentIntertwiner :
    φ.dualCotangentIntertwiner.toLinearMap = dualCotangentMap φ :=
  (rfl)

@[simp]
theorem dualCotangentIntertwiner_apply (x : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    φ.dualCotangentIntertwiner x = dualCotangentMap φ x :=
  (rfl)

end BialgHom
