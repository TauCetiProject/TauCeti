/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Subquotients of a quotient of a submodule

Let `q` be a submodule of a module `M` and `r` a submodule of `q`. A submodule `A` of `q ⧸ r` has a
preimage in `q`, which is a submodule of `M`. A subquotient `B ⧸ A` of `q ⧸ r` is the subquotient of
`M` cut out by these preimages (`Submodule.quotientSubquotientEquiv`). This allows one to compare
subquotients of `q ⧸ r` for different `r` inside the fixed module `M`.

The equivalence combines `LinearMap.mapSubquotientEquivOfInjective` for the inclusion of `q` with
`LinearMap.comapSubquotientEquivOfSurjective` for the projection to `q ⧸ r`.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {q : Submodule R M}
  {r : Submodule R q} (A B : Submodule R (q ⧸ r))

/-- **Subquotients of `q ⧸ r` are subquotients of `M`.** For submodules `A` and `B` of `q ⧸ r`, the
subquotient of `M` cut out by the preimages of `A` and `B` in `q` is the subquotient cut out by `A`
and `B` themselves; for `A ≤ B` this is `B ⧸ A`. -/
noncomputable def quotientSubquotientEquiv :
    (↥((B.comap r.mkQ).map q.subtype) ⧸
      ((A.comap r.mkQ).map q.subtype).comap ((B.comap r.mkQ).map q.subtype).subtype) ≃ₗ[R]
      ↥B ⧸ A.comap B.subtype :=
  (q.subtype.mapSubquotientEquivOfInjective q.injective_subtype _ _).trans
    (r.mkQ.comapSubquotientEquivOfSurjective r.mkQ_surjective _ _)

/-- `Submodule.quotientSubquotientEquiv` sends the class of a vector of `q` to the class of its
class in `q ⧸ r`. -/
@[simp]
theorem quotientSubquotientEquiv_mk (w : B.comap r.mkQ) :
    quotientSubquotientEquiv A B (Quotient.mk ⟨w, mem_map_of_mem w.property⟩) =
      Quotient.mk ⟨Quotient.mk w, w.property⟩ :=
  (congrArg _ (LinearMap.mapSubquotientEquivOfInjective_apply _ _ _ _ w)).trans
    (LinearMap.comapSubquotientEquivOfSurjective_apply _ _ _ _ w)

/-- The inverse of `Submodule.quotientSubquotientEquiv` sends the class of the class in `q ⧸ r` of a
vector of `q` to the class of this vector. -/
@[simp]
theorem quotientSubquotientEquiv_symm_mk (w : B.comap r.mkQ) :
    (quotientSubquotientEquiv A B).symm (Quotient.mk ⟨Quotient.mk w, w.property⟩) =
      Quotient.mk ⟨w, mem_map_of_mem w.property⟩ := by
  rw [← quotientSubquotientEquiv_mk, LinearEquiv.symm_apply_apply]

end Submodule
