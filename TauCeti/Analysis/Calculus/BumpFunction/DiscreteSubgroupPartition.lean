/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Projection.DiscreteSubgroup
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

/-!
# A smooth partition of unity by the translates of a discrete subgroup

Let `Λ` be a discrete subgroup of a finite-dimensional real normed space `E`, with real span `V`.
There is a nonnegative smooth function `χ` with compact support on `V` whose translates by `Λ` sum
to `1`, because `Λ` is a full lattice in `V`.

If `E` is an inner product space, let `π : E → V` be the orthogonal projection
(`AddSubgroup.spanProjection`). The support of `χ ∘ π` lies in the tube `π ⁻¹' tsupport χ`, which is
not compact unless `V = E`, but the translates of `χ ∘ π` by `Λ` still have locally finite supports.
The elements of `Λ` are called periods, as in the applications to `Λ`-periodic functions on `E`.

## Main results

* `AddSubgroup.exists_hasSum_translates_eq_one`: there is a nonnegative smooth function with compact
  support on `V` whose translates by `Λ` sum to `1`.
* `AddSubgroup.locallyFinite_support_translate`: the translates of `χ ∘ π` by `Λ` have locally
  finite supports.
-/

public section

open Function Set
open scoped ContDiff

namespace AddSubgroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : AddSubgroup E)

/-- **A smooth partition of unity by the translates of one function**: there is a nonnegative smooth
function with compact support on the span of a discrete group of periods whose translates by the
periods sum to `1`. -/
theorem exists_hasSum_translates_eq_one [FiniteDimensional ℝ E] [DiscreteTopology Λ] :
    ∃ χ : Submodule.span ℝ (Λ : Set E) → ℝ, ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ v, 0 ≤ χ v) ∧
        ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1 := by
  let L : Submodule ℤ E := Λ.toIntSubmodule
  -- `L` is `Λ` as a `ℤ`-submodule. The coercions of `L` and `Λ` to sets, hence also their real
  -- spans, agree by definition (`AddSubgroup.coe_toIntSubmodule`).
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology Λ)
  -- The periods, as a full lattice in their span.
  let M := ZLattice.comap ℝ L (Submodule.span ℝ (L : Set E)).subtype
  have hM (v : Submodule.span ℝ (L : Set E)) : v ∈ M ↔ (v : E) ∈ Λ :=
    (ZLattice.mem_comap ..).trans (Set.ext_iff.1 Λ.coe_toIntSubmodule (v : E))
  let e : Λ ≃ M :=
    { toFun := fun a ↦ ⟨periodInSpan a, (hM _).2 a.property⟩
      invFun := fun m ↦ ⟨m, (hM _).1 m.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨χ, hχ, hχc, hχ0, hsum⟩ := ZLattice.exists_hasSum_translates_eq_one M
  exact ⟨χ, hχ, hχc, hχ0, fun v ↦ e.hasSum_iff.2 (hsum v)⟩

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E} [DiscreteTopology Λ]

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
