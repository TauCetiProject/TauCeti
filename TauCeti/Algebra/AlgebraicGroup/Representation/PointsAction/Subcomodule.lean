/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.LinearAlgebra.BilinearForm.TotallyIsotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Subcomodules spanned by a subcomodule and a weight vector modulo it

For a subcomodule `N` and a vector `v` that every base-valued point moves to a multiple of itself
modulo `N`, the subspace `N + k v` is stable under base-valued points
(`TauCeti.Comodule.basePointsRepresentation_mem_sup_span_singleton`), hence a subcomodule
(`TauCeti.Subcomodule.ofBasePointsStable`) for a reduced Hopf algebra of finite type over an
algebraically closed field. For a reflexive form `B`, if `N` is totally isotropic and `v ∉ N` is
isotropic and orthogonal to `N`, this subcomodule is a larger totally isotropic one
(`LinearMap.BilinForm.IsRefl.exists_subcomodule_gt_le_orthogonal`). This is the step that enlarges
an invariant isotropic subspace in the construction of invariant Lagrangians and maximal isotropic
subspaces for connected solvable groups.

## Main declarations

* `TauCeti.Comodule.IsCompletelyReducible.isSemisimpleRepresentation_basePointsRepresentation`:
  base-valued points act semisimply on a completely reducible comodule.
* `TauCeti.Comodule.basePointsRepresentation_mem_sup_span_singleton`: `N + k v` is stable when
  every base-valued point moves `v` to a multiple of `v` modulo the subcomodule `N`.
* `LinearMap.BilinForm.IsRefl.exists_subcomodule_gt_le_orthogonal`: an isotropic weight vector
  modulo a totally isotropic subcomodule `N`, orthogonal to `N` and outside it, enlarges `N` to a
  larger totally isotropic subcomodule.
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

/-- The base-valued points of a reduced affine group of finite type over an algebraically closed
field act semisimply on a completely reducible comodule. -/
theorem IsCompletelyReducible.isSemisimpleRepresentation_basePointsRepresentation [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H] (h : IsCompletelyReducible k H M) :
    Representation.IsSemisimpleRepresentation (basePointsRepresentation (R := k) (H := H) M) where
  exists_isCompl W := by
    obtain ⟨Q, hQ⟩ := h.exists_isCompl
      (Subcomodule.ofBasePointsStable W.toSubmodule fun g _ hm ↦ W.apply_mem_toSubmodule g hm)
    rw [Subcomodule.ofBasePointsStable_toSubmodule] at hQ
    exact ⟨⟨Q.toSubmodule, fun g _ hm ↦ basePointsRepresentation_mem Q g hm⟩,
      Subrepresentation.isCompl_toSubmodule.1 hQ⟩

end Comodule

end TauCeti

namespace LinearMap.BilinForm

open TauCeti

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M] [Comodule k H M]

/-- For a reflexive form, an isotropic `v ⊥ N` outside the totally isotropic subcomodule `N`,
moved to a multiple of itself modulo `N` by every base-valued point, enlarges `N` to the larger
totally isotropic subcomodule `N + k v`. -/
theorem IsRefl.exists_subcomodule_gt_le_orthogonal {B : LinearMap.BilinForm k M} (hB : B.IsRefl)
    (N : Subcomodule k H M) (hN : N.toSubmodule ≤ B.orthogonal N.toSubmodule) {v : M}
    (hvN : v ∈ B.orthogonal N.toSubmodule) (hv : v ∉ N) (hvv : B v v = 0)
    {χ : WithConv (H →ₐ[k] k) → k}
    (hχ : ∀ g, Comodule.basePointsRepresentation (H := H) M g v - χ g • v ∈ N) :
    ∃ U : Subcomodule k H M, N.toSubmodule < U.toSubmodule ∧
      U.toSubmodule ≤ B.orthogonal U.toSubmodule := by
  refine ⟨Subcomodule.ofBasePointsStable _
    (Comodule.basePointsRepresentation_mem_sup_span_singleton N hχ), ?_, ?_⟩ <;>
    rw [Subcomodule.ofBasePointsStable_toSubmodule]
  · exact Submodule.lt_sup_iff_notMem.mpr hv
  · exact hB.sup_span_singleton_le_orthogonal hN hvN hvv

end LinearMap.BilinForm
