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
-- Private: `LinearMap.SeparatingLeft.isClosedEmbedding` and the finite-dimensional duality
-- `Subspace.dualCoannihilator_dualAnnihilator_eq` are used only inside proofs.
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.Polyhedron.Irredundant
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

If no `α_i` vanishes at `X`, the lines through `0` in the closed chamber of `X` are exactly the
common zeros of the forms. So the chamber is pointed, containing no such line, exactly when the
forms have no common zero but `0`; in finite dimension, exactly when they span the dual space. A
chamber of the roots taken in the whole torus of a compact Lie algebra with nonzero centre is
therefore not pointed, while the chamber of the semisimple part is.

## Main definitions

* `TauCeti.closedChamber`: the closed chamber of `X` for a family of linear forms `α_i`, as the
  dual pointed cone `PointedCone.dual` of the forms `α_i(X) α_i`, so that the `PointedCone` API
  (convexity, closure under addition and nonnegative scalars, the cone order) applies to it.

## Main results

* `TauCeti.isClosed_closedChamber`: the closed chamber is closed in finite dimension.
* `TauCeti.isClosed_closedChamber_of_continuous`: the closed chamber is closed for any topology in
  which the forms are continuous.
* `TauCeti.eventually_mul_nonneg_of_mem_closedChamber`: the sign condition of a continuous form
  not vanishing at a point of the closed chamber holds near that point.
* `TauCeti.isCompact_closedChamber_inter_preimage`: the points of a closed chamber in a subspace
  whose covectors under a left-separating form lie in a compact set form a compact set.
* `TauCeti.closedChamberProdHomeomorph`: a closed chamber is homeomorphic to the product of a
  subspace on which the forms vanish with the closed chamber, in a topological complement, of the
  restricted forms.
* `TauCeti.mem_closedChamber_of_forall_eq_zero`, `TauCeti.self_mem_closedChamber`: basic
  memberships.
* `TauCeti.exists_pos_add_smul_mem_closedChamber`: a point of the closed chamber moves into the
  chamber in every direction on the right side of the walls through it.
* `TauCeti.exists_forall_apply_ne_zero_and_mem_closedChamber`: if some point lies on no wall, every
  point lies in the closed chamber of such a point.
* `TauCeti.lineal_closedChamber`: if no form vanishes at `X`, the lineality space of the closed
  chamber of `X` is the common kernel of the forms.
* `TauCeti.salient_closedChamber_iff`, `TauCeti.salient_closedChamber_iff_span_eq_top`: the
  closed chamber is pointed exactly when the forms have no common zero but `0`, that is, in finite
  dimension, when they span the dual.
-/

public section

open Module
open scoped Topology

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

/-- **Moving into the closed chamber.** For a finite family of forms, a point `p` of the closed
chamber of `X` stays in it for a small positive time in every direction `v` lying on the side of `X`
of the walls through `p`. -/
theorem exists_pos_add_smul_mem_closedChamber [Finite ι] {α : ι → Dual ℝ V} {X p v : V}
    (hp : p ∈ closedChamber α X) (hv : ∀ i, α i p = 0 → 0 ≤ α i v * α i X) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ closedChamber α X := by
  -- The closed chamber is the polyhedron of the forms `α_i(X) α_i`.
  have hmem (q : V) : q ∈ polyhedron (fun i ↦ α i X • α i) 0 ↔ q ∈ closedChamber α X := by
    simp [mul_comm]
  simp only [← hmem] at hp ⊢
  refine (exists_pos_add_smul_mem_polyhedron_iff hp).2 fun i hi ↦ ?_
  rw [mem_activeSet, LinearMap.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rcases hi with hX | hp0
  · rw [hX, mul_zero]
  · exact hv i hp0

/-- If finitely many forms do not vanish at some point `X`, every point `p` lies in the closed
chamber of a point at which no form vanishes, namely of `p + t • X` for small `t > 0`. -/
theorem exists_forall_apply_ne_zero_and_mem_closedChamber [Finite ι] {α : ι → Dual ℝ V} {X : V}
    (hX : ∀ i, α i X ≠ 0) (p : V) : ∃ Y, (∀ i, α i Y ≠ 0) ∧ p ∈ closedChamber α Y := by
  obtain ⟨t, ht0, ht⟩ := exists_pos_forall_pos_add_mul (fun i ↦ α i p * α i p)
    fun i ↦ α i p * α i X
  have hpos (i : ι) (hi : α i p ≠ 0) : 0 < α i p * α i (p + t • X) := by
    rw [map_add, map_smul, smul_eq_mul, mul_add, mul_left_comm]
    exact ht i (.inl (mul_self_pos.2 hi))
  refine ⟨p + t • X, fun i ↦ ?_, mem_closedChamber.2 fun i ↦ ?_⟩
  · by_cases hi : α i p = 0
    · rw [map_add, map_smul, smul_eq_mul, hi, zero_add]
      exact mul_ne_zero ht0.ne' (hX i)
    · exact right_ne_zero_of_mul (hpos i hi).ne'
  · by_cases hi : α i p = 0
    · rw [hi, zero_mul]
    · exact (hpos i hi).le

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

/-- **The closed chamber condition of a form not vanishing at a point persists nearby.** If `p`
lies in the closed chamber of `X` and the continuous form `α_i` does not vanish at `p`, then
`α_i(q) α_i(X) ≥ 0` for every `q` near `p`. -/
theorem eventually_mul_nonneg_of_mem_closedChamber [TopologicalSpace V] {α : ι → Dual ℝ V}
    {X p : V} {i : ι} (hα : Continuous (α i)) (hp : p ∈ closedChamber α X) (hi : α i p ≠ 0) :
    ∀ᶠ q in 𝓝 p, 0 ≤ α i q * α i X := by
  rcases (mem_closedChamber.1 hp i).eq_or_lt with h0 | h0
  · have hX : α i X = 0 := (mul_eq_zero.1 h0.symm).resolve_left hi
    exact .of_forall fun q ↦ by simp [hX]
  · exact ((hα.mul continuous_const).continuousAt.eventually_const_lt h0).mono fun _ ↦ le_of_lt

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

/-! ### Lines in a closed chamber -/

section Lineal

variable {α : ι → Dual ℝ V} {X : V}

/-- The common zeros of the forms span lines in every closed chamber: they lie in its lineality
space, the largest subspace the chamber contains. -/
theorem dualCoannihilator_le_lineal_closedChamber (α : ι → Dual ℝ V) (X : V) :
    (Submodule.span ℝ (Set.range α)).dualCoannihilator ≤ (closedChamber α X).lineal := by
  intro p hp
  have h (i : ι) : α i p = 0 := by
    rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span] at hp
    exact hp _ ⟨i, rfl⟩
  exact PointedCone.mem_lineal.mpr ⟨mem_closedChamber_of_forall_eq_zero h,
    mem_closedChamber_of_forall_eq_zero fun i ↦ by rw [map_neg, h i, neg_zero]⟩

/-- **The lines in a closed chamber.** If no form vanishes at `X`, the lineality space of the
closed chamber of `X`, the largest subspace it contains, is the common kernel of the forms: a point
`p` with `p` and `-p` in the chamber has `α_i(p) α_i(X) ≥ 0` and `-α_i(p) α_i(X) ≥ 0`, so
`α_i(p) = 0`. -/
theorem lineal_closedChamber (hX : ∀ i, α i X ≠ 0) :
    (closedChamber α X).lineal = (Submodule.span ℝ (Set.range α)).dualCoannihilator := by
  refine le_antisymm (fun p hp ↦ ?_) (dualCoannihilator_le_lineal_closedChamber α X)
  obtain ⟨hp, hnp⟩ := PointedCone.mem_lineal.mp hp
  rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
  rintro _ ⟨i, rfl⟩
  have h₁ := mem_closedChamber.mp hp i
  have h₂ := mem_closedChamber.mp hnp i
  rw [map_neg, neg_mul, neg_nonneg] at h₂
  exact (mul_eq_zero.mp (le_antisymm h₂ h₁)).resolve_right (hX i)

/-- **A closed chamber is pointed exactly when the forms have no common zero.** If no form
vanishes at `X`, the closed chamber of `X` contains no line through `0` exactly when the only
common zero of the forms is `0`. -/
theorem salient_closedChamber_iff (hX : ∀ i, α i X ≠ 0) :
    (closedChamber α X : ConvexCone ℝ V).Salient ↔
      (Submodule.span ℝ (Set.range α)).dualCoannihilator = ⊥ := by
  rw [← lineal_closedChamber hX, PointedCone.salient_iff_inter_neg_eq_singleton,
    Submodule.eq_bot_iff, Set.eq_singleton_iff_unique_mem]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_neg, PointedCone.mem_lineal]
  exact ⟨fun h p hp ↦ h.2 p hp, fun h ↦ ⟨⟨(closedChamber α X).zero_mem, by simp⟩, h⟩⟩

/-- In finite dimension, if no form vanishes at `X`, the closed chamber of `X` contains no line
through `0` exactly when the forms span the dual space. -/
theorem salient_closedChamber_iff_span_eq_top [FiniteDimensional ℝ V] (hX : ∀ i, α i X ≠ 0) :
    (closedChamber α X : ConvexCone ℝ V).Salient ↔ Submodule.span ℝ (Set.range α) = ⊤ := by
  rw [salient_closedChamber_iff hX]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.dualCoannihilator_top]⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (Set.range α)), h,
    Submodule.dualAnnihilator_bot]

end Lineal

end TauCeti
