/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.FiniteDimension
-- Private: `LinearMap.SeparatingLeft.isClosedEmbedding` is used only inside a proof.
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The closed chamber of a family of linear forms

For linear forms `α_i` on a real vector space `V` and `X ∈ V`, the closed chamber of `X` is

`{p ∈ V | α_i(p) α_i(X) ≥ 0 for every i}`,

the set of points at which no `α_i` has the sign opposite to its sign at `X`. It is a pointed cone
containing `X` and every point at which all `α_i` vanish, and it is closed in a finite-dimensional
Hausdorff topological vector space. For the roots of a root-plane decomposition of a compact Lie
algebra and an `X` at which no root vanishes, it is the closed Weyl chamber containing `X`.

A closed chamber does not see directions on which all the forms vanish. If the `α_i` vanish on a
subspace `Z` with topological complement `S`, then `p ↦ (p_Z, p_S)` is a homeomorphism from the
closed chamber of `X` onto `Z` times the closed chamber of `X_S` for the restrictions of the forms
to `S`. For the roots of a compact Lie algebra, `Z` is the centre and `S` the semisimple part of
the torus, and this splits the closed Weyl chamber as the centre times the chamber of the
semisimple part.

## Main definitions

* `TauCeti.closedChamber`: the closed chamber of `X` for a family of linear forms `α_i`, as the
  dual pointed cone `PointedCone.dual` of the forms `α_i(X) α_i`, so that the `PointedCone` API
  (convexity, closure under addition and nonnegative scalars, the cone order) applies to it.

## Main results

* `TauCeti.isClosed_closedChamber`: the closed chamber is closed in finite dimension.
* `TauCeti.isClosed_closedChamber_of_continuous`: the closed chamber is closed for any topology in
  which the forms are continuous.
* `TauCeti.isCompact_closedChamber_inter_preimage`: the points of a closed chamber in a subspace
  whose covectors under a left-separating form lie in a compact set form a compact set.
* `TauCeti.closedChamberProdHomeomorph`: a closed chamber is homeomorphic to the product of a
  subspace on which the forms vanish with the closed chamber, in a topological complement, of the
  restricted forms.
* `TauCeti.mem_closedChamber_of_forall_eq_zero`, `TauCeti.self_mem_closedChamber`: basic
  memberships.
-/

public section

open Module

namespace TauCeti

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The closed chamber of `X`.** For linear forms `α_i` on a real vector space `V` and `X ∈ V`,
the pointed cone `{p | α_i(p) α_i(X) ≥ 0 for every i}` of the points at which no `α_i` has the sign
opposite to its sign at `X`, defined as the dual cone of the forms `α_i(X) α_i` under the evaluation
pairing. For the roots of a root-plane decomposition and an `X` at which no root vanishes, this is
the closed Weyl chamber containing `X`. -/
def closedChamber (α : ι → Dual ℝ V) (X : V) : PointedCone ℝ V :=
  PointedCone.dual LinearMap.id (Set.range fun i ↦ α i X • α i)

/-- Membership in the closed chamber of `X` is the sign condition on every form. -/
@[simp]
theorem mem_closedChamber {α : ι → Dual ℝ V} {X p : V} :
    p ∈ closedChamber α X ↔ ∀ i, 0 ≤ α i p * α i X := by
  simp [closedChamber, mul_comm]

/-- Every point at which all the forms vanish lies in every closed chamber. -/
theorem mem_closedChamber_of_forall_eq_zero {α : ι → Dual ℝ V} {X p : V} (hp : ∀ i, α i p = 0) :
    p ∈ closedChamber α X :=
  mem_closedChamber.mpr fun i ↦ by simp [hp i]

/-- `X` lies in its own closed chamber. -/
theorem self_mem_closedChamber (α : ι → Dual ℝ V) (X : V) : X ∈ closedChamber α X :=
  mem_closedChamber.mpr fun i ↦ mul_self_nonneg (α i X)

/-- The closed chamber of `X` is closed for any topology on `V` in which the forms are
continuous. -/
theorem isClosed_closedChamber_of_continuous [TopologicalSpace V] {α : ι → Dual ℝ V}
    (hα : ∀ i, Continuous (α i)) (X : V) : IsClosed (closedChamber α X : Set V) := by
  have : (closedChamber α X : Set V) = ⋂ i, {p | 0 ≤ α i p * α i X} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((hα i).mul continuous_const)

/-- The closed chamber of `X` is closed in a finite-dimensional Hausdorff topological vector
space. -/
theorem isClosed_closedChamber [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] (α : ι → Dual ℝ V) (X : V) :
    IsClosed (closedChamber α X : Set V) :=
  PointedCone.isClosed_dual fun f ↦ f.continuous_of_finiteDimensional

/-- **Compactness of the covector-image part of a closed chamber.** Let `B` be a left-separating
form on a finite-dimensional real Hausdorff topological vector space `V`, `t` a subspace, and
`K` a compact set of covectors, for the module topology on the algebraic dual. Then the set of
points `p` of the closed chamber of `X` in `t` whose covectors `B p` lie in `K` is compact. For
`K` the image `μ(M)` of a continuous moment map on a compact manifold, this is the image
`μ(M) ∩ t*₊` of its chamber map (`TauCeti.IsRootPlaneDecomposition.range_chamberMap`). -/
theorem isCompact_closedChamber_inter_preimage [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [TopologicalSpace (Dual ℝ V)]
    [IsModuleTopology ℝ (Dual ℝ V)] {t : Submodule ℝ V} {B : LinearMap.BilinForm ℝ V}
    (α : ι → Dual ℝ t) (X : t) (hsep : B.SeparatingLeft) {K : Set (Dual ℝ V)}
    (hK : IsCompact K) : IsCompact (closedChamber α X ∩ (fun p : t ↦ B p) ⁻¹' K) :=
  (t.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hsep.isClosedEmbedding.isCompact_preimage hK)).inter_left (isClosed_closedChamber α X)

/-! ### Splitting off a subspace on which the forms vanish -/

section Split

variable {α : ι → Dual ℝ V} {Z S : Submodule ℝ V}

/-- If the forms vanish on `Z`, then a point lies in the closed chamber of `X` exactly when its
projection to a complement `S` along `Z` lies in the closed chamber of the projection of `X`, for
the restrictions of the forms to `S`. -/
theorem projectionOnto_mem_closedChamber_domRestrict_iff (hZ : ∀ i, ∀ z ∈ Z, α i z = 0)
    (h : IsCompl Z S) {X p : V} :
    S.projectionOnto Z h.symm p ∈
        closedChamber (fun i ↦ (α i).domRestrict S) (S.projectionOnto Z h.symm X) ↔
      p ∈ closedChamber α X := by
  -- The forms do not see the component in `Z` of a point.
  have hproj (i : ι) (x : V) : α i (S.projection Z h.symm x) = α i x := by
    conv_rhs => rw [← Submodule.projection_add_projection_eq_self h x]
    rw [map_add, hZ i _ (Submodule.projection_apply_mem h x), zero_add]
  simp only [mem_closedChamber, LinearMap.domRestrict_apply, Submodule.coe_projectionOnto_apply,
    hproj]

/-- If the forms vanish on `Z`, then adding a point of `Z` to a point of a complement `S` lies in
the closed chamber of `X` exactly when the point of `S` lies in the closed chamber of the
projection of `X` to `S` along `Z`, for the restrictions of the forms to `S`. -/
theorem add_mem_closedChamber_iff (hZ : ∀ i, ∀ z ∈ Z, α i z = 0) (h : IsCompl Z S)
    {X : V} (z : Z) (s : S) :
    (z : V) + s ∈ closedChamber α X ↔
      s ∈ closedChamber (fun i ↦ (α i).domRestrict S) (S.projectionOnto Z h.symm X) := by
  rw [← projectionOnto_mem_closedChamber_domRestrict_iff hZ h, map_add,
    Submodule.projectionOnto_apply_right, Submodule.projectionOnto_apply_left, zero_add]

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- **A closed chamber splits off a subspace on which the forms vanish.** If the linear forms
`α_i` vanish on a subspace `Z` with topological complement `S`, then `p ↦ (p_Z, p_S)` is a
homeomorphism from the closed chamber of `X` onto the product of `Z` with the closed chamber of the
projection `X_S` of `X`, for the restrictions of the forms to `S`. The inverse is
`(z, s) ↦ z + s`. -/
noncomputable def closedChamberProdHomeomorph (hZ : ∀ i, ∀ z ∈ Z, α i z = 0)
    (h : Z.IsTopCompl S) (X : V) :
    closedChamber α X ≃ₜ
      Z × closedChamber (fun i ↦ (α i).domRestrict S) (S.projectionOnto Z h.isCompl.symm X) where
  toFun p := (Z.projectionOnto S h.isCompl p, ⟨S.projectionOnto Z h.isCompl.symm p,
    (projectionOnto_mem_closedChamber_domRestrict_iff hZ h.isCompl).mpr p.property⟩)
  invFun q := ⟨q.1 + q.2.val, (add_mem_closedChamber_iff hZ h.isCompl q.1 q.2).mpr q.2.property⟩
  left_inv p := Subtype.ext (Submodule.projection_add_projection_eq_self h.isCompl p)
  right_inv q := by
    refine Prod.ext ?_ (Subtype.ext ?_) <;>
      simp only [map_add, Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right,
        add_zero, zero_add]
  continuous_toFun :=
    (h.continuous_projectionOnto.comp continuous_subtypeVal).prodMk
      ((h.symm.continuous_projectionOnto.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

/-- The first component of `closedChamberProdHomeomorph` is the projection to `Z` along `S`. -/
@[simp]
theorem closedChamberProdHomeomorph_apply_fst (hZ : ∀ i, ∀ z ∈ Z, α i z = 0)
    (h : Z.IsTopCompl S) (X : V) (p : closedChamber α X) :
    (closedChamberProdHomeomorph hZ h X p).1 = Z.projectionOnto S h.isCompl p :=
  (rfl)

/-- The second component of `closedChamberProdHomeomorph` is the projection to `S` along `Z`. -/
@[simp]
theorem coe_closedChamberProdHomeomorph_apply_snd (hZ : ∀ i, ∀ z ∈ Z, α i z = 0)
    (h : Z.IsTopCompl S) (X : V) (p : closedChamber α X) :
    ((closedChamberProdHomeomorph hZ h X p).2 : S) = S.projectionOnto Z h.isCompl.symm p :=
  (rfl)

/-- The inverse of `closedChamberProdHomeomorph` adds the two components. -/
@[simp]
theorem coe_closedChamberProdHomeomorph_symm_apply (hZ : ∀ i, ∀ z ∈ Z, α i z = 0)
    (h : Z.IsTopCompl S) (X : V)
    (q : Z × closedChamber (fun i ↦ (α i).domRestrict S) (S.projectionOnto Z h.isCompl.symm X)) :
    ((closedChamberProdHomeomorph hZ h X).symm q : V) = q.1 + q.2.val :=
  (rfl)

end Split

end TauCeti
