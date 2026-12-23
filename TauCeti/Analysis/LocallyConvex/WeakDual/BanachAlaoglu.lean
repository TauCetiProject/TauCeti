/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.LocallyConvex.Polar
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Algebra.Equicontinuity
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# The Alaoglu–Bourbaki theorem for topological vector spaces

Mathlib proves the Banach–Alaoglu theorem (`WeakDual.isCompact_polar`) when the primal space is a
seminormed space. For general topological vector spaces — such as Fréchet spaces, projective
limits, and strong duals — the same compactness argument works because neighbourhoods of the
origin are absorbing and linear maps bounded on a neighbourhood of zero are continuous.

In a topological vector space the polars of neighbourhoods of zero are exactly the
equicontinuous sets of continuous linear functionals, up to taking subsets. Bourbaki's form of
the theorem says that equicontinuous sets are relatively weak-star compact; together with the
companion facts below, it lets later arguments pass between equicontinuity, weak-star compactness
and strong boundedness in the dual.

This file provides:

* `WeakDual.isClosed_image_coe_polar_of_mem_nhds`: the image in `E → 𝕜` of the weak-star polar
  `WeakDual.polar 𝕜 s` of a neighbourhood `s` of `0` is closed.
* `WeakDual.isCompact_polar_of_mem_nhds`: the **Banach–Alaoglu theorem** for topological vector
  spaces over proper nontrivially normed fields: `WeakDual.polar 𝕜 s` is weak-star compact for
  every neighbourhood `s` of `0`.
* `StrongDual.equicontinuous_iff_exists_range_subset_polar` and its weak-star form
  `WeakDual.equicontinuous_iff_exists_range_subset_polar`: a family of continuous linear
  functionals is equicontinuous if and only if it lies in the polar of a neighbourhood of `0`.
  The two directions are `StrongDual.exists_mem_nhds_range_subset_polar`, which needs only
  equicontinuity at `0` and no compatibility of the topology with the linear structure, and
  `StrongDual.equicontinuous_of_range_subset_polar`.
* `WeakDual.isCompact_closure_range_of_equicontinuous`: the **Alaoglu–Bourbaki theorem**, an
  equicontinuous family is relatively compact in the weak-star topology.
* `WeakDual.equicontinuous_closedAbsConvexHull_range`: over `ℝ` or `ℂ`, the weak-star closed
  absolutely convex hull of an equicontinuous family is equicontinuous.
* `StrongDual.isVonNBounded_range_of_equicontinuousAt`: an equicontinuous family is bounded in the
  strong dual.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §3, no. 4 (Banach–Alaoglu theorem).
* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter III, §4 (equicontinuous sets
  and the Alaoglu–Bourbaki theorem).
* G. Köthe, *Topological Vector Spaces I*, §20.
-/

public section

open Filter Set Topology

namespace WeakDual

section BanachAlaoglu

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- The image under `↑ : WeakDual 𝕜 E → (E → 𝕜)` of the polar `WeakDual.polar 𝕜 s` of a
neighbourhood `s` of `0` is closed in the product topology on `E → 𝕜`. -/
theorem isClosed_image_coe_polar_of_mem_nhds {s : Set E} (hs : s ∈ 𝓝 (0 : E)) :
    IsClosed (((↑) : WeakDual 𝕜 E → E → 𝕜) '' WeakDual.polar 𝕜 s) := by
  let S : Set (E → 𝕜) := ((↑) : WeakDual 𝕜 E → E → 𝕜) '' WeakDual.polar 𝕜 s
  refine isClosed_iff_clusterPt.2 fun g hg ↦ ?_
  have hg_mem : g ∈ closure S := mem_closure_iff_clusterPt.2 hg
  have hS_lin : S ⊆ Set.range ((↑) : (E →ₗ[𝕜] 𝕜) → E → 𝕜) := by
    rintro _ ⟨φ, _, rfl⟩
    exact ⟨(WeakDual.toStrongDual φ).toLinearMap, rfl⟩
  let gₗ : E →ₗ[𝕜] 𝕜 := linearMapOfMemClosureRangeCoe g (closure_mono hS_lin hg_mem)
  have hbound : ∀ x ∈ s, ‖g x‖ ≤ 1 := fun x hx ↦ by
    have hcl : IsClosed {f : E → 𝕜 | ‖f x‖ ≤ 1} := isClosed_Iic.preimage (continuous_apply x).norm
    refine closure_minimal (fun f hf ↦ ?_) hcl hg_mem
    rcases hf with ⟨φ, hφ, rfl⟩
    exact (polar_def 𝕜 s ▸ hφ) x hx
  have hcont : Continuous gₗ := by
    refine continuous_of_continuousAt_zero gₗ ?_
    have hp : ContinuousAt gₗ.toSeminorm 0 :=
      Seminorm.continuousAt_zero' (Filter.mem_of_superset hs fun x hx ↦
        (Seminorm.mem_closedBall_zero _).2 (hbound x hx))
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt, map_zero, LinearMap.coe_toSeminorm] using hp
  exact ⟨StrongDual.toWeakDual ⟨gₗ, hcont⟩, (polar_def 𝕜 s).symm ▸ hbound, rfl⟩

/-- **The Banach–Alaoglu theorem** for topological vector spaces: the polar `WeakDual.polar 𝕜 s` of
any neighbourhood `s` of `0` in a topological vector space over a proper nontrivially normed field
is weak-star compact. -/
theorem isCompact_polar_of_mem_nhds [ProperSpace 𝕜] {s : Set E} (hs : s ∈ 𝓝 (0 : E)) :
    IsCompact (WeakDual.polar 𝕜 s) := by
  have hemb : IsEmbedding ((↑) : WeakDual 𝕜 E → E → 𝕜) :=
    WeakDual.isWeak.isEmbedding ContinuousLinearMap.coe_injective
  refine hemb.isCompact_iff.2 ?_
  -- Every `x : E` is absorbed into `s` by some nonzero scalar `a`, bounding `‖φ x‖`.
  have habs : ∀ x : E, ∃ r : ℝ, ∀ φ ∈ WeakDual.polar 𝕜 s, ‖φ x‖ ≤ r := fun x ↦ by
    obtain ⟨a, ha, ha0⟩ :=
      ((absorbent_iff_eventually_nhdsNE_zero.mp (absorbent_nhds_zero (𝕜 := 𝕜) hs) x).and
        eventually_mem_nhdsWithin).exists
    refine ⟨‖a‖⁻¹, fun φ hφ ↦ ?_⟩
    have hle : ‖a‖ * ‖φ x‖ ≤ 1 := by
      have hφa : ‖φ (a • x)‖ ≤ 1 := (polar_def 𝕜 s ▸ hφ) (a • x) ha
      simpa only [map_smul, smul_eq_mul, norm_mul] using hφa
    simpa only [mul_one] using (le_inv_mul_iff₀ (norm_pos_iff.2 ha0)).2 hle
  choose r hr using habs
  have hcomp : IsCompact (Set.univ.pi fun x : E ↦ Metric.closedBall (0 : 𝕜) (r x)) :=
    isCompact_univ_pi fun x ↦ ProperSpace.isCompact_closedBall 0 (r x)
  refine hcomp.of_isClosed_subset (isClosed_image_coe_polar_of_mem_nhds hs) ?_
  rintro _ ⟨φ, hφ, rfl⟩ x _
  simpa only [Metric.mem_closedBall, dist_zero_right] using hr x φ hφ

end BanachAlaoglu

end WeakDual

namespace StrongDual

section Equicontinuous

variable {𝕜 E ι : Type*}

/-- A family of continuous linear functionals that is equicontinuous at zero lies in the polar of
some neighbourhood of zero. -/
theorem exists_mem_nhds_range_subset_polar [NormedField 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] {f : ι → StrongDual 𝕜 E} (hf : EquicontinuousAt ((↑) ∘ f) 0) :
    ∃ U ∈ 𝓝 (0 : E), range f ⊆ polar 𝕜 U := by
  refine ⟨_, Metric.equicontinuousAt_iff_right.1 hf 1 one_pos, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ((topDualPairing 𝕜 E).flip.polar_mem_iff _ _).2 fun x hx ↦ ?_
  simpa only [LinearMap.flip_apply, topDualPairing_apply, Function.comp_apply, map_zero,
    dist_zero_left] using (hx i).le

/-- A family of continuous linear functionals lying in the polar of a neighbourhood of zero is
equicontinuous. -/
theorem equicontinuous_of_range_subset_polar [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → StrongDual 𝕜 E} {U : Set E} (hU : U ∈ 𝓝 (0 : E)) (hf : range f ⊆ polar 𝕜 U) :
    Equicontinuous ((↑) ∘ f) := by
  refine equicontinuous_of_equicontinuousAt_zero f <| Metric.equicontinuousAt_iff_right.2
    fun ε hε ↦ ?_
  -- On `c • U` with `‖c‖ < ε`, every `f i` has norm at most `‖c‖ < ε`.
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
  filter_upwards [(set_smul_mem_nhds_zero_iff (norm_pos_iff.1 hc0)).2 hU]
  rintro _ ⟨u, hu, rfl⟩ i
  have hfu : ‖f i u‖ ≤ 1 := (mem_polar_iff 𝕜 U).1 (hf ⟨i, rfl⟩) u hu
  rw [Function.comp_apply, map_zero, dist_zero_left, map_smul, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg c) hfu).trans_lt hcε

/-- A family of continuous linear functionals on a topological vector space is equicontinuous if
and only if it lies in the polar of some neighbourhood of zero. -/
theorem equicontinuous_iff_exists_range_subset_polar [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → StrongDual 𝕜 E} :
    Equicontinuous ((↑) ∘ f) ↔ ∃ U ∈ 𝓝 (0 : E), range f ⊆ polar 𝕜 U :=
  ⟨fun hf ↦ exists_mem_nhds_range_subset_polar (hf 0), fun ⟨_, hU, hf⟩ ↦
    equicontinuous_of_range_subset_polar hU hf⟩

/-- A family of continuous linear functionals that is equicontinuous at zero, in particular an
equicontinuous family, is bounded in the strong dual. -/
theorem isVonNBounded_range_of_equicontinuousAt [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {f : ι → StrongDual 𝕜 E} (hf : EquicontinuousAt ((↑) ∘ f) 0) :
    Bornology.IsVonNBounded 𝕜 (range f) :=
  let ⟨_, hU, hfU⟩ := exists_mem_nhds_range_subset_polar hf
  (isVonNBounded_polar hU).subset hfU

end Equicontinuous

end StrongDual

namespace WeakDual

section Equicontinuous

variable {𝕜 E ι : Type*}

/-- A family of weak-star continuous linear functionals on a topological vector space is
equicontinuous if and only if it lies in the polar of some neighbourhood of zero. -/
theorem equicontinuous_iff_exists_range_subset_polar [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → WeakDual 𝕜 E} :
    Equicontinuous ((↑) ∘ f) ↔ ∃ U ∈ 𝓝 (0 : E), range f ⊆ polar 𝕜 U := by
  have hcoe : ((↑) ∘ toStrongDual ∘ f : ι → E → 𝕜) = (↑) ∘ f :=
    funext fun i ↦ coe_toStrongDual (f i)
  rw [← hcoe, StrongDual.equicontinuous_iff_exists_range_subset_polar, range_comp]
  simp only [image_subset_iff, polar]

/-- **The Alaoglu–Bourbaki theorem**: an equicontinuous family of continuous linear functionals
on a topological vector space over a proper nontrivially normed field is relatively compact in the
weak-star topology. -/
theorem isCompact_closure_range_of_equicontinuous [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {f : ι → WeakDual 𝕜 E} (hf : Equicontinuous ((↑) ∘ f)) :
    IsCompact (closure (range f)) :=
  let ⟨_, hU, hfU⟩ := equicontinuous_iff_exists_range_subset_polar.1 hf
  (isCompact_polar_of_mem_nhds hU).of_isClosed_subset isClosed_closure
    (closure_minimal hfU (isClosed_polar 𝕜 _))

open scoped ComplexOrder in
/-- The weak-star closed absolutely convex hull of an equicontinuous family of continuous linear
functionals is equicontinuous. -/
theorem equicontinuous_closedAbsConvexHull_range [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → WeakDual 𝕜 E} (hf : Equicontinuous ((↑) ∘ f)) :
    Equicontinuous fun g : closedAbsConvexHull 𝕜 (range f) ↦ ⇑(g : WeakDual 𝕜 E) := by
  obtain ⟨U, hU, hfU⟩ := equicontinuous_iff_exists_range_subset_polar.1 hf
  refine equicontinuous_iff_exists_range_subset_polar.2 ⟨U, hU, ?_⟩
  rw [Subtype.range_coe]
  -- `WeakDual.polar 𝕜 U` is the polar of `U` for the pairing `(topDualPairing 𝕜 E).flip`.
  exact closedAbsConvexHull_min hfU ((topDualPairing 𝕜 E).flip.absConvex_polar U)
    (isClosed_polar 𝕜 U)

end Equicontinuous

end WeakDual
