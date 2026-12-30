/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Restrict
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.LinearAlgebra.Projection

/-!
# Weak-module projections along stable complements

The linear projection along a complement preserving every integer mode is a
weak-module endomorphism. No grading or conformal data is needed.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

open scoped VertexOperator

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] {A : FormalVertexAxioms R V}

/-- Projection onto a stable submodule along a stable complement intertwines every mode. -/
def projection (B : A.WeakModule M) {P Q : Submodule R M}
    (hP : B.IsStable P) (hQ : B.IsStable Q) (hPQ : IsCompl P Q) : Hom B B where
  toLinearMap := P.projection Q hPQ
  map_ncoeff_field_apply' a n x :=
    Submodule.projection_map_apply_of_mem hPQ hPQ ((B.field a)[[n]]).toAddMonoidHom
      ((B.isStable_iff P).mp hP a n) ((B.isStable_iff Q).mp hQ a n) x

/-- The linear map underlying the weak-module projection. -/
@[simp]
theorem toLinearMap_projection (B : A.WeakModule M) {P Q : Submodule R M}
    (hP : B.IsStable P) (hQ : B.IsStable Q) (hPQ : IsCompl P Q) :
    (projection B hP hQ hPQ).toLinearMap = P.projection Q hPQ := (rfl)

/-- The function underlying the weak-module projection. -/
@[simp]
theorem coe_projection (B : A.WeakModule M) {P Q : Submodule R M}
    (hP : B.IsStable P) (hQ : B.IsStable Q) (hPQ : IsCompl P Q) :
    ⇑(projection B hP hQ hPQ) = P.projection Q hPQ := by
  rw [← Hom.coe_toLinearMap, toLinearMap_projection]

end TauCeti.FormalVertexAxioms.WeakModule.Hom
