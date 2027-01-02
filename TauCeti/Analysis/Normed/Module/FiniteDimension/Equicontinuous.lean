/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Spaces of functions with an equicontinuous unit ball

Let `V` be a vector space of continuous functions on a compact set `K`, with values in a
finite-dimensional normed space. If the functions in `V` bounded by `1` on `K` are equicontinuous on
`K`, then `V` is finite-dimensional. This is Riesz's theorem combined with the Arzelà–Ascoli
theorem; the direct proof is that a function in `V` vanishing at finitely many suitable points of
`K` is zero.

The functions may be defined on a larger space `X`, as long as they are determined by their
restrictions to `K`. This is the situation for functions on a space with an action of a group `Γ`
that transform in a prescribed way under `Γ`, if the translates of `K` by `Γ` cover the space.

## Main results

* `TauCeti.finiteDimensional_of_equicontinuousOn`.
-/

public section

open Set Topology

namespace TauCeti

/-- **A space of functions with an equicontinuous unit ball is finite-dimensional.** Let `T` map `V`
linearly to functions on `X` with values in a finite-dimensional space `F`. Suppose that the
functions `T v` are continuous on the compact set `K`, that `v = 0` if `T v` vanishes on `K`, and
that the functions `T v` bounded by `1` on `K` are equicontinuous on `K`. Then `V` is
finite-dimensional. -/
theorem finiteDimensional_of_equicontinuousOn {𝕜 X V F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {K : Set X} (hK : IsCompact K) (T : V →ₗ[𝕜] X → F) (hc : ∀ v, ContinuousOn (T v) K)
    (h0 : ∀ v, (∀ x ∈ K, T v x = 0) → v = 0)
    (hT : EquicontinuousOn (fun v : {v // ∀ x ∈ K, ‖T v x‖ ≤ 1} ↦ T v) K) :
    FiniteDimensional 𝕜 V := by
  obtain ⟨c, hc1⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : 0 < 1 / ‖c‖ := one_div_pos.2 (one_pos.trans hc1)
  -- Finitely many points `a ∈ t` of `K` such that every `T v` bounded by `1` on `K` varies by less
  -- than `1 / ‖c‖` near them.
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover'
    (fun a _ ↦ {x | ∀ v : {v // ∀ x ∈ K, ‖T v x‖ ≤ 1}, dist (T v a) (T v x) < 1 / ‖c‖})
    fun a ha ↦ hT a ha _ (Metric.dist_mem_uniformity hc0)
  -- Evaluation at these points is injective.
  let ev : V →ₗ[𝕜] t → F := LinearMap.pi fun a ↦ LinearMap.proj (a : X) ∘ₗ T
  refine .of_injective ev (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_))
  by_contra hne
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ K, T v y ≠ 0 := by
    by_contra! h
    exact hne (h0 v h)
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn ⟨y, hyK⟩ (hc v).norm
  -- A multiple of `v` is bounded by `1` on `K`, and has norm at least `1 / ‖c‖` at `x`.
  obtain ⟨d, -, hd1, hd, -⟩ :=
    rescale_to_shell hc1 one_pos (norm_pos_iff.1 ((norm_pos_iff.2 hy).trans_le (hx hyK)))
  let w : {v // ∀ x ∈ K, ‖T v x‖ ≤ 1} := ⟨d • v, fun z hz ↦ by
    rw [map_smul, Pi.smul_apply, norm_smul]
    rw [norm_smul] at hd1
    exact (mul_le_mul_of_nonneg_left (hx hz) (norm_nonneg d)).trans hd1.le⟩
  obtain ⟨a, ha, hax⟩ := mem_iUnion₂.1 (ht hxK)
  have hva : T v a = 0 := congrFun hv ⟨a, ha⟩
  have := hax w
  simp only [w, map_smul, Pi.smul_apply, hva, smul_zero, dist_zero_left] at this
  exact hd.not_gt this

end TauCeti
