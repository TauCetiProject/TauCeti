/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.LinearAlgebra.Exact

/-!
# The adjoint determinant and the kernel of a differential

For a homomorphism to a commutative affine group, the induced map on Lie algebras
is invariant under conjugation. The action on its kernel has the same determinant
as the action on the entire Lie algebra. Applied to the projection from a Borel to
its torus quotient, this computes the determinant on the Lie algebra of the
unipotent radical without choosing coordinates on it.
-/

public noncomputable section

namespace BialgHom

open Derivation TauCeti WithConv

attribute [local instance] adjointComodule

variable {k H T : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommRing T] [HopfAlgebra k T]
  [Module.Finite k (Bialgebra.CotangentSpace k T)] [Coalgebra.IsCocomm k T]
  (φ : T →ₐc[k] H) (g : WithConv (H →ₐ[k] k))

/-- The adjoint determinant is computed on the Lie algebra of the kernel of any map to
a commutative affine group. No smoothness or surjectivity assumption on the map is needed. -/
theorem det_adjointRepresentation_eq_det_ker :
    LinearMap.det (adjointRepresentation k H k g) =
      LinearMap.det (M := ↥(φ.dualCotangentIntertwiner.ker.toSubmodule))
        (φ.dualCotangentIntertwiner.ker.toRepresentation g) := by
  have hdet : LinearMap.det (adjointRepresentation k H k g) =
      LinearMap.det (Comodule.basePointsRepresentation (H := H)
        (Module.Dual k (Bialgebra.CotangentSpace k H)) g) := by
    rw [adjointRepresentation_eq_conj_endOfPoint,
      Comodule.basePointsRepresentation_eq_conj_endOfPoint, LinearMap.det_conj',
      LinearMap.det_conj']
  rw [hdet]
  let d := φ.dualCotangentIntertwiner.toLinearMap
  let W := φ.dualCotangentIntertwiner.ker.toSubmodule
  have := Module.Free.of_divisionRing k W
  have := Module.Free.of_divisionRing k (LinearMap.range d)
  have he : Function.Exact W.subtype d.rangeRestrict :=
    LinearMap.exact_subtype_rangeRestrict d
  refine (LinearMap.det_eq_det_mul_det_of_exact (M' := W) (M'' := LinearMap.range d)
    (i := W.subtype) (p := d.rangeRestrict) W.injective_subtype he
    d.surjective_rangeRestrict
    (f'' := LinearMap.id) (f' := φ.dualCotangentIntertwiner.ker.toRepresentation g)
    ?_ ?_).trans ?_
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact (Subrepresentation.toRepresentation_apply_coe
      (ρ' := φ.dualCotangentIntertwiner.ker) (g := g) (v := x)).mp rfl
  · refine LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.rangeRestrict, LinearMap.codRestrict_apply,
      LinearMap.id_apply, d, toLinearMap_dualCotangentIntertwiner]
    simp [dualCotangentMap_basePointsRepresentation]
  · rw [LinearMap.det_id, mul_one]

end BialgHom
