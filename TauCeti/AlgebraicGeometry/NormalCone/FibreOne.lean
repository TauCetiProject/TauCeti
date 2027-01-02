/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.FibreOne
public import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# The fibre at one of the affine deformation to the normal cone

The evaluation map on the extended Rees algebra exhibits the original affine scheme
as the fibre of the deformation over the unit section of the affine line.

Adapted from Paul-Lez/GromovWitten (Apache-2.0), revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`,
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpaceGeometry.lean`, lines 224–234.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace Ideal.extendedReesAlgebra

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The fibre over the unit section of the affine parameter line is canonically
the original affine scheme, via evaluation at one. -/
theorem isPullback_evalOne :
    IsPullback (Spec.map (CommRingCat.ofHom (evalOne I).toRingHom))
      (𝟙 (Spec (.of R))) (Spec.map (CommRingCat.ofHom (aevalTInv I).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)))) := by
  have he : (evalOne I).comp (aevalTInv I) = Polynomial.aeval (1 : R) := by
    apply Polynomial.algHom_ext
    simp
  have he_apply (p : Polynomial R) : evalOne I (aevalTInv I p) = p.eval 1 := by
    simpa only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun he p
  have hsq : CommRingCat.ofHom (aevalTInv I).toRingHom ≫
      CommRingCat.ofHom (evalOne I).toRingHom =
        CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)) ≫ 𝟙 (CommRingCat.of R) := by
    exact CommRingCat.hom_ext <| RingHom.ext fun p => he_apply p
  have hker : Ideal.map (aevalTInv I).toRingHom
      (RingHom.ker (Polynomial.evalRingHom (1 : R))) = RingHom.ker (evalOne I).toRingHom := by
    calc
      Ideal.map (aevalTInv I).toRingHom (RingHom.ker (Polynomial.evalRingHom (1 : R))) =
          Ideal.span {tInv I - 1} := by
        rw [Polynomial.ker_evalRingHom]
        simp [Ideal.map_span, aevalTInv_X]
      _ = RingHom.ker (evalOne I).toRingHom := by
        simpa only [AlgHom.toRingHom_eq_coe] using (ker_evalOne I).symm
  simpa using AlgebraicGeometry.isPullback_SpecMap_of_surjective_of_map_ker_eq
    (CommRingCat.ofHom (evalOne I).toRingHom) (𝟙 (CommRingCat.of R))
    (CommRingCat.ofHom (aevalTInv I).toRingHom)
    (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)))
    (Function.LeftInverse.surjective (evalOne I).commutes)
    (Polynomial.eval_surjective (1 : R)) hsq hker

end Ideal.extendedReesAlgebra
