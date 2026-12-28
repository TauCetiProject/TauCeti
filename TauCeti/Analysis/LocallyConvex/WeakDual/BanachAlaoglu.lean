/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.LocallyConvex.Polar.Basic
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import Mathlib.Analysis.LocallyConvex.Basic

/-!
# The Alaoglu–Bourbaki theorem for topological vector spaces

Mathlib proves the Banach–Alaoglu theorem (`WeakDual.isCompact_polar`) when the primal space is a
seminormed space. For general topological vector spaces — such as Fréchet spaces, projective
limits, and strong duals — the same compactness argument works because neighbourhoods of the
origin are absorbing and linear maps bounded on a neighbourhood of zero are continuous.

In a topological vector space the polars of neighbourhoods of zero are exactly the
equicontinuous sets of continuous linear functionals, up to taking subsets. Bourbaki's form of
the theorem says that equicontinuous sets are relatively weak-star compact; together with the
companion facts below and in `TauCeti.Analysis.LocallyConvex.Polar.Basic`, it lets later arguments
pass between equicontinuity, weak-star compactness and strong boundedness in the dual.

This file provides:

* `WeakDual.isClosed_image_coe_polar_of_mem_nhds`: the image in `E → 𝕜` of the weak-star polar
  `WeakDual.polar 𝕜 s` of a neighbourhood `s` of `0` is closed.
* `WeakDual.isCompact_polar_of_mem_nhds`: the **Banach–Alaoglu theorem** for topological vector
  spaces over proper nontrivially normed fields: `WeakDual.polar 𝕜 s` is weak-star compact for
  every neighbourhood `s` of `0`.
* `LinearMap.isCompact_polar_of_mem_nhds`: the same for a compatible dual system
  `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`: the polar in `F` of a neighbourhood of `0` is `σ(F, E)`-compact.
* `WeakDual.equicontinuous_iff_exists_range_subset_polar`: the weak-star form of
  `StrongDual.equicontinuous_iff_exists_range_subset_polar` (in
  `TauCeti.Analysis.LocallyConvex.Polar.Basic`), a family in `WeakDual 𝕜 E` is equicontinuous if
  and only if it lies in the polar of a neighbourhood of `0`.
* `WeakDual.isCompact_closure_range_of_equicontinuous`: the **Alaoglu–Bourbaki theorem**, an
  equicontinuous family is relatively compact in the weak-star topology.
* `WeakDual.equicontinuous_closedAbsConvexHull_range`: over `ℝ` or `ℂ`, the weak-star closed
  absolutely convex hull of an equicontinuous family is equicontinuous.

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

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **The Banach–Alaoglu theorem** for a compatible dual system: if the continuous linear
functionals on `E` are exactly the `x ↦ B x y` and `F` carries the weak topology `σ(F, E)`, then the
polar `B.polar s ⊆ F` of a neighbourhood `s` of `0` in `E` is compact. -/
theorem isCompact_polar_of_mem_nhds (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsCompatibleDual] [B.flip.IsWeak]
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) : IsCompact (B.polar s) := by
  -- The polar is the preimage of the weak-star polar under the surjection `F → WeakDual 𝕜 E`.
  let e : F → WeakDual 𝕜 E := fun y ↦ StrongDual.toWeakDual (IsCompatibleDual.toStrongDual B y)
  have he : IsInducing e :=
    (IsWeak.isInducing (WeakDual.pairing 𝕜 E)).of_comp_iff.1 (IsWeak.isInducing B.flip)
  have hsurj : Function.Surjective e :=
    StrongDual.toWeakDual.surjective.comp (IsCompatibleDual.toStrongDual_surjective B)
  have hpre : B.polar s = e ⁻¹' WeakDual.polar 𝕜 s := by
    ext y
    simp [e, LinearMap.polar_mem_iff, WeakDual.polar_def]
  rw [hpre]
  exact he.isCompact_preimage' (WeakDual.isCompact_polar_of_mem_nhds hs)
    fun f _ ↦ hsurj f

end LinearMap

namespace WeakDual

section Equicontinuous

variable {𝕜 E ι : Type*}

/-- A family in `WeakDual 𝕜 E` of continuous linear functionals on a topological vector space `E`
is equicontinuous (for the topology of `E`) if and only if it lies in `WeakDual.polar 𝕜 U` for some
neighbourhood `U` of zero. -/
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
  exact closedAbsConvexHull_min hfU (absConvex_polar U) (isClosed_polar 𝕜 U)

end Equicontinuous

end WeakDual
