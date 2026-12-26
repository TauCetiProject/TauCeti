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
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# A smooth partition of unity by the translates of a discrete subgroup

Let `Λ` be a discrete subgroup of a finite-dimensional real normed space `E`, with real span `V`.
There is a nonnegative smooth function `χ` with compact support on `V` whose translates by `Λ` sum
to `1`, because `Λ` is a full lattice in `V`. The supports of the translates are locally finite, and
composing `χ` with a linear projection `E → V` gives a smooth function on `E` with the same two
properties.

If `E` is an inner product space, let `π : E → V` be the orthogonal projection
(`AddSubgroup.spanProjection`). The support of `χ ∘ π` lies in the tube `π ⁻¹' tsupport χ`, which is
not compact unless `V = E`, but the translates of `χ ∘ π` by `Λ` still have locally finite supports.
The elements of `Λ` are called periods, as in the applications to `Λ`-periodic functions on `E`.

## Main results

* `AddSubgroup.exists_hasSum_translates_eq_one`: there is a nonnegative smooth function with compact
  support on `V` whose translates by `Λ` sum to `1`.
* `AddSubgroup.locallyFinite_support_sub_periodInSpan`: the translates by `Λ` of a function with
  compact support on `V` have locally finite supports.
* `Submodule.exists_contDiff_locallyFinite_finsum_translates_eq_one`: there is a smooth function on
  `E` whose translates by `Λ` have locally finite supports and sum to `1`.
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

variable {Λ} in
/-- If `χ` has compact support on the span of a discrete group of periods, then the supports of its
translates by the periods form a locally finite family. -/
theorem locallyFinite_support_sub_periodInSpan [FiniteDimensional ℝ E] [DiscreteTopology Λ]
    {χ : Submodule.span ℝ (Λ : Set E) → ℝ} (hχc : HasCompactSupport χ) :
    LocallyFinite fun a : Λ ↦ support fun v ↦ χ (v - periodInSpan a) := fun x ↦ by
  -- The periods whose translates meet a closed ball lie in the difference of two compact sets.
  have hK := (((isCompact_closedBall x 1).prod hχc.isCompact).image continuous_sub).image
    continuous_subtypeVal
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (Λ.finite_preimage_coe_of_isCompact hK).subset ?_⟩
  rintro a ⟨y, hy, hyB⟩
  exact ⟨periodInSpan a, ⟨(y, y - periodInSpan a), ⟨hyB, subset_tsupport _ hy⟩,
    sub_sub_cancel y (periodInSpan a)⟩, rfl⟩

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E} [DiscreteTopology Λ]

/-- If `χ` has compact support on the span of the periods, then the supports of the translates by
the periods of `χ ∘ π`, where `π` is the orthogonal projection to the span, form a locally finite
family. -/
theorem locallyFinite_support_translate {χ : Submodule.span ℝ (Λ : Set E) → ℝ}
    (hχc : HasCompactSupport χ) :
    LocallyFinite fun a : Λ ↦ support fun x ↦ χ (spanProjection Λ (x - a)) := by
  simpa only [spanProjection_sub, ← support_comp_eq_preimage, comp_def] using
    (locallyFinite_support_sub_periodInSpan hχc).preimage_continuous (spanProjection Λ).continuous

end InnerProductSpace

end AddSubgroup

/-- **A partition of unity by translates.** For a discrete subgroup `L` of a finite-dimensional real
normed space there is a smooth function whose translates by `L` are locally finite and sum
to `1`. -/
theorem Submodule.exists_contDiff_locallyFinite_finsum_translates_eq_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (LocallyFinite fun a : L ↦ support fun z ↦ χ (z - a)) ∧
      ∀ z, ∑ᶠ a : L, χ (z - a) = 1 := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  obtain ⟨χ, hχ, hχc, -, hsum⟩ := L.toAddSubgroup.exists_hasSum_translates_eq_one
  -- Compose `χ` with a projection `p` to the real span `F` of `L`.
  let F := span ℝ (L.toAddSubgroup : Set V)
  obtain ⟨p₀, hp₀⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  let p : V →L[ℝ] F := p₀.toContinuousLinearMap
  have hp (a : L.toAddSubgroup) : p a = AddSubgroup.periodInSpan a :=
    LinearMap.congr_fun hp₀ (AddSubgroup.periodInSpan a)
  have hlf : LocallyFinite fun a : L.toAddSubgroup ↦ support fun z ↦ (χ ∘ p) (z - a) := by
    simpa only [comp_apply, map_sub, hp, ← support_comp_eq_preimage, comp_def] using
      (AddSubgroup.locallyFinite_support_sub_periodInSpan hχc).preimage_continuous p.continuous
  refine ⟨χ ∘ p, hχ.comp p.contDiff, hlf, fun z ↦ ?_⟩
  have h : HasSum (fun a : L.toAddSubgroup ↦ (χ ∘ p) (z - a)) 1 := by
    simpa only [comp_apply, map_sub, hp] using hsum (p z)
  exact (tsum_eq_finsum (L := .unconditional _) (hlf.point_finite z)).symm.trans h.tsum_eq
