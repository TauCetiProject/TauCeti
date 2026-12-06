/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import Mathlib.Analysis.LocallyConvex.Basic

/-!
# The Banach–Alaoglu theorem for topological vector spaces

Mathlib proves the Banach–Alaoglu theorem (`WeakDual.isCompact_polar`) and continuity of
`StrongDual.toWeakDual` (`NormedSpace.Dual.toWeakDual_continuous`) when the primal space is a
seminormed space. For general topological vector spaces — such as Fréchet spaces, projective
limits, and strong duals — the same proofs work verbatim because any neighbourhood of the origin
is absorbing and any additive linear map bounded on a neighbourhood of zero is continuous.

This file provides:

* `WeakDual.continuous_toWeakDual`: `StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E` is
  continuous for any topological module `E`.
* `WeakDual.continuous_precomp`: precomposition with a continuous linear map `T : E →L[𝕜] F` is
  weak-star continuous on `WeakDual 𝕜 F`.
* `WeakDual.isClosed_image_coe_polar_of_mem_nhds`: the image in `E → 𝕜` of the weak-star polar
  `WeakDual.polar 𝕜 s` of a neighbourhood `s` of `0` is closed.
* `WeakDual.isCompact_polar_of_mem_nhds`: the **Banach–Alaoglu theorem** for topological vector
  spaces over proper nontrivially normed fields: `WeakDual.polar 𝕜 s` is weak-star compact for
  every neighbourhood `s` of `0`.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §3, no. 4 (Banach–Alaoglu theorem).
* H. H. Schaefer, *Topological Vector Spaces*, Chapter III, §4.3.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace WeakDual

section Continuity

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The canonical identity map `StrongDual 𝕜 E → WeakDual 𝕜 E` is continuous for any topological
module `E`. -/
@[fun_prop]
theorem continuous_toWeakDual [ContinuousSMul 𝕜 E] :
    Continuous (StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) :=
  continuous_of_continuous_eval fun z ↦ continuous_eval_const z

/-- Precomposition with a continuous linear map `T : E →L[𝕜] F` is weak-star continuous. -/
@[fun_prop]
theorem continuous_precomp (T : E →L[𝕜] F) :
    Continuous (fun φ : WeakDual 𝕜 F ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp T)) :=
  continuous_of_continuous_eval fun x ↦ continuous_eval continuous_id (T x)

end Continuity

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
  have hadd : ∀ x y : E, g (x + y) = g x + g y := fun x y ↦ by
    have hcl : IsClosed {f : E → 𝕜 | f (x + y) = f x + f y} :=
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    refine closure_minimal (fun f hf ↦ ?_) hcl hg_mem
    rcases hf with ⟨φ, _, rfl⟩
    exact map_add φ x y
  have hsmul : ∀ (c : 𝕜) (x : E), g (c • x) = c • g x := fun c x ↦ by
    have hcl : IsClosed {f : E → 𝕜 | f (c • x) = c • f x} :=
      isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c)
    refine closure_minimal (fun f hf ↦ ?_) hcl hg_mem
    rcases hf with ⟨φ, _, rfl⟩
    exact map_smul φ c x
  have hbound : ∀ x ∈ s, ‖g x‖ ≤ 1 := fun x hx ↦ by
    have hcl : IsClosed {f : E → 𝕜 | ‖f x‖ ≤ 1} := isClosed_Iic.preimage (continuous_apply x).norm
    refine closure_minimal (fun f hf ↦ ?_) hcl hg_mem
    rcases hf with ⟨φ, hφ, rfl⟩
    exact (polar_def 𝕜 s ▸ hφ) x hx
  let gₗ : E →ₗ[𝕜] 𝕜 := ⟨⟨g, hadd⟩, hsmul⟩
  have hcont : Continuous gₗ := by
    refine continuous_of_continuousAt_zero gₗ ?_
    rw [ContinuousAt, map_zero]
    intro t ht
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
    have hcs : c • s ∈ 𝓝 (0 : E) := (set_smul_mem_nhds_zero_iff (norm_pos_iff.1 hc0)).2 hs
    refine Filter.mem_map.2 (Filter.mem_of_superset hcs ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine hεt ?_
    simpa only [Metric.mem_ball, dist_zero_right, gₗ, LinearMap.coe_mk, AddHom.coe_mk,
      hsmul c x, smul_eq_mul, norm_mul] using
      (mul_le_of_le_one_right (norm_nonneg c) (hbound x hx)).trans_lt hcε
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
