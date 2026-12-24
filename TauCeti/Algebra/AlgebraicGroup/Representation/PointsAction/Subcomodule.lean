/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.TotallyIsotropic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Subspaces stable under base-valued points

A base-valued point `g` acts on a comodule `M` over `R` and on `R ⊗ M`, and it preserves a submodule
`W` of `M` exactly when it preserves `R ⊗ W`
(`TauCeti.Comodule.mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation`).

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

* `TauCeti.Comodule.mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation`: stability of a
  submodule and of its scalar extension along the identity.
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

/-- A base-valued point preserves the scalar extension of a submodule along the identity exactly
when it preserves the submodule. -/
theorem mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation {R H M : Type*} [CommSemiring R]
    [Semiring H] [HopfAlgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M]
    (g : WithConv (H →ₐ[R] R)) (W : Submodule R M) :
    Set.MapsTo (endOfPoint M g.ofConv) (W.baseChange R) (W.baseChange R) ↔
      Set.MapsTo (basePointsRepresentation (H := H) M g) W W := by
  have hW (x : R ⊗[R] M) : x ∈ W.baseChange R ↔ TensorProduct.lid R M x ∈ W := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := hx
      induction t using TensorProduct.inductionOn with
      | tmul a w => simpa using W.smul_mem a w.property
      | add t t' ht ht' => simpa only [map_add] using W.add_mem ht ht'
    · rw [← (TensorProduct.lid R M).symm_apply_apply x, TensorProduct.lid_symm_apply]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hx
  have hg (x : R ⊗[R] M) : TensorProduct.lid R M (endOfPoint M g.ofConv x) =
      basePointsRepresentation (H := H) M g (TensorProduct.lid R M x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      rw [endOfPoint_tmul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [Set.MapsTo, SetLike.mem_coe, hW, hg, (TensorProduct.lid R M).surjective.forall]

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
