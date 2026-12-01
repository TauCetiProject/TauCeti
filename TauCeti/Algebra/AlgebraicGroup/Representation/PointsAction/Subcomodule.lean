/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Subcomodules from subspaces stable under base-valued points

For a reduced Hopf algebra of finite type over an algebraically closed field, base-valued points
separate the elements of the Hopf algebra, so a subspace stable under the action
`TauCeti.Comodule.basePointsRepresentation` of every base-valued point is a subcomodule
(`TauCeti.Subcomodule.ofBasePointsStable`). This recognizes invariant subspaces through the
rational points of a reduced affine group. A typical stable subspace is `N + k v`, for a
subcomodule `N` and a vector `v` that every point moves to a multiple of itself modulo `N`
(`TauCeti.Comodule.basePointsRepresentation_mem_sup_span_singleton`).

## Main declarations

* `TauCeti.Subcomodule.ofBasePointsStable`: a subspace stable under every base-valued point, as a
  subcomodule.
* `TauCeti.Comodule.basePointsRepresentation_mem_sup_span_singleton`: `N + k v` is stable when
  every base-valued point moves `v` to a multiple of `v` modulo the subcomodule `N`.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {k H M : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- If every base-valued point moves `v` to a multiple of `v` modulo the subcomodule `N`, then
`N + k v` is stable under base-valued points. -/
theorem basePointsRepresentation_mem_sup_span_singleton (N : Subcomodule k H M) {v : M}
    {χ : WithConv (H →ₐ[k] k) → k}
    (hv : ∀ g, basePointsRepresentation (H := H) M g v - χ g • v ∈ N)
    (g : WithConv (H →ₐ[k] k)) {m : M} (hm : m ∈ N.toSubmodule ⊔ k ∙ v) :
    basePointsRepresentation (H := H) M g m ∈ N.toSubmodule ⊔ k ∙ v := by
  refine Submodule.forall_mem_sup_span_singleton
    (P := fun m ↦ basePointsRepresentation (H := H) M g m ∈ N.toSubmodule ⊔ k ∙ v)
    (fun n hn ↦ Submodule.mem_sup_left (basePointsRepresentation_mem N g hn)) ?_
    (fun u w a hu hw ↦ by
      simpa only [map_add, map_smul] using add_mem hu (Submodule.smul_mem _ a hw)) m hm
  rw [← sub_add_cancel (basePointsRepresentation (H := H) M g v) (χ g • v)]
  exact Submodule.add_mem_sup (hv g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

end Comodule

namespace Subcomodule

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M] [Comodule k H M]

/-- A subspace stable under every base-valued point is a subcomodule, for a reduced Hopf algebra
of finite type over an algebraically closed field. -/
noncomputable def ofBasePointsStable (W : Submodule k M)
    (hW : ∀ (g : WithConv (H →ₐ[k] k)) {m : M}, m ∈ W →
      Comodule.basePointsRepresentation (H := H) M g m ∈ W) :
    Subcomodule k H M :=
  ofEndOfPointStable (K := k) W fun g m hm ↦ by
    rw [Comodule.endOfPoint_tmul, one_smul,
      Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
    exact Submodule.tmul_mem_baseChange_of_mem _ (hW (WithConv.toConv g) hm)

/-- The point-stable subcomodule has the prescribed underlying subspace. -/
@[simp]
theorem ofBasePointsStable_toSubmodule (W : Submodule k M)
    (hW : ∀ (g : WithConv (H →ₐ[k] k)) {m : M}, m ∈ W →
      Comodule.basePointsRepresentation (H := H) M g m ∈ W) :
    (ofBasePointsStable W hW).toSubmodule = W :=
  ofEndOfPointStable_toSubmodule _ _

end Subcomodule

end TauCeti
