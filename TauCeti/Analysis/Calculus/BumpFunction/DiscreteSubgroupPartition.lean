/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# A smooth partition of unity by the translates of a discrete subgroup

Let `Λ` be a discrete subgroup of a finite-dimensional real normed space `E`, with real span `V`.
There is a nonnegative smooth function `χ` with compact support on `V` whose translates by `Λ` sum
to `1`, because `Λ` is a full lattice in `V`.

If `E` is an inner product space, let `π : E → V` be the orthogonal projection. The function `χ ∘ π`
is supported in the tube `π ⁻¹' tsupport χ`, which is not compact unless `V = E`. The translates of
such a tube by `Λ` still have bounded overlap and are locally finite. The elements of `Λ` are called
periods, as in the applications to `Λ`-periodic functions on `E`.

## Main definitions

* `AddSubgroup.spanProjection`: the orthogonal projection `π` to the real span of `Λ`.
* `AddSubgroup.periodInSpan`: an element of `Λ`, as an element of the real span of `Λ`.

## Main results

* `AddSubgroup.exists_hasSum_translates_eq_one`: there is a nonnegative smooth function with compact
  support on `V` whose translates by `Λ` sum to `1`.
* `AddSubgroup.exists_encard_vadd_mem_preimage_spanProjection_le`: a point lies in boundedly many
  translates of the tube over a compact set.
* `AddSubgroup.finite_setOf_exists_spanProjection_sub_mem`: only finitely many translates of the
  tube over a compact set meet a compact set.
* `AddSubgroup.locallyFinite_support_translate`: the translates of `χ ∘ π` by `Λ` have locally
  finite supports.
-/

public section

open Function Set
open scoped ContDiff

namespace AddSubgroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : AddSubgroup E}

/-- A period, as an element of the span of the periods. -/
abbrev periodInSpan (a : Λ) : Submodule.span ℝ (Λ : Set E) :=
  ⟨a, Submodule.subset_span a.property⟩

variable (Λ) in
/-- **A smooth partition of unity by the translates of one function**: there is a nonnegative smooth
function with compact support on the span of a discrete group of periods whose translates by the
periods sum to `1`. -/
theorem exists_hasSum_translates_eq_one [FiniteDimensional ℝ E] [DiscreteTopology Λ] :
    ∃ χ : Submodule.span ℝ (Λ : Set E) → ℝ, ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ v, 0 ≤ χ v) ∧
        ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1 := by
  let L : Submodule ℤ E := Λ.toIntSubmodule
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology Λ)
  -- The periods, as a full lattice in their span. By definition `e a` is `periodInSpan a`.
  let M := ZLattice.comap ℝ L (Submodule.span ℝ (L : Set E)).subtype
  let e : Λ ≃ M :=
    { toFun := fun a ↦ ⟨periodInSpan a, a.property⟩
      invFun := fun m ↦ ⟨m, m.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨χ, hχ, hχc, hχ0, hsum⟩ := ZLattice.exists_hasSum_translates_eq_one M
  exact ⟨χ, hχ, hχc, hχ0, fun v ↦ e.hasSum_iff.2 (hsum v)⟩

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : AddSubgroup E)

/-- The orthogonal projection to the real span of the periods. -/
noncomputable abbrev spanProjection : E →L[ℝ] Submodule.span ℝ (Λ : Set E) :=
  (Submodule.span ℝ (Λ : Set E)).orthogonalProjectionOnto

variable {Λ}

/-- The projection to the span of the periods fixes the periods. -/
@[simp]
theorem spanProjection_coe (a : Λ) : spanProjection Λ (a : E) = periodInSpan a :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (periodInSpan a)

/-- Translating a point by a period translates its projection by the same period. -/
theorem spanProjection_sub (x : E) (a : Λ) :
    spanProjection Λ (x - a) = spanProjection Λ x - periodInSpan a := by
  rw [map_sub, spanProjection_coe]

variable [DiscreteTopology Λ] {K : Set (Submodule.span ℝ (Λ : Set E))}

variable (Λ) in
/-- A point lies in boundedly many translates of the tube over a compact set. -/
theorem exists_encard_vadd_mem_preimage_spanProjection_le (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : E, {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K}.encard ≤ N := by
  obtain ⟨N, hN⟩ := Λ.exists_forall_encard_vadd_mem_le (hK.image continuous_subtypeVal)
  refine ⟨N, fun x ↦ (encard_le_encard fun a ha ↦ ?_).trans (hN (spanProjection Λ x))⟩
  refine ⟨spanProjection Λ (a +ᵥ x), ha, ?_⟩
  rw [AddSubgroup.vadd_def, vadd_eq_add, map_add, spanProjection_coe, Submodule.coe_add,
    AddSubgroup.vadd_def, vadd_eq_add]

variable (Λ) in
/-- Only finitely many translates of the tube over a compact set meet a compact set. -/
theorem finite_setOf_exists_spanProjection_sub_mem (hK : IsCompact K) {B : Set E}
    (hB : IsCompact B) : {a : Λ | ∃ y ∈ B, spanProjection Λ (y - a) ∈ K}.Finite := by
  have hC : IsCompact ((fun p : E × E ↦ p.1 - p.2) ''
      (((fun y ↦ (spanProjection Λ y : E)) '' B) ×ˢ ((↑) '' K : Set E))) :=
    ((hB.image (continuous_subtypeVal.comp (spanProjection Λ).continuous)).prod
      (hK.image continuous_subtypeVal)).image continuous_sub
  refine (Λ.finite_preimage_coe_of_isCompact hC).subset ?_
  rintro a ⟨y, hy, hya⟩
  refine ⟨(_, _), ⟨⟨y, hy, rfl⟩, ⟨_, hya, rfl⟩⟩, ?_⟩
  rw [spanProjection_sub]
  simp

/-- If `χ` has compact support on the span of the periods, then the supports of the translates by
the periods of `χ ∘ π`, where `π` is the orthogonal projection to the span, form a locally finite
family. -/
theorem locallyFinite_support_translate {χ : Submodule.span ℝ (Λ : Set E) → ℝ}
    (hχc : HasCompactSupport χ) :
    LocallyFinite fun a : Λ ↦ support fun x ↦ χ (spanProjection Λ (x - a)) := fun x ↦ by
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (Λ.finite_setOf_exists_spanProjection_sub_mem hχc.isCompact
      (isCompact_closedBall x 1)).subset ?_⟩
  rintro a ⟨y, hy, hyB⟩
  exact ⟨y, hyB, subset_tsupport _ hy⟩

end InnerProductSpace

end AddSubgroup
