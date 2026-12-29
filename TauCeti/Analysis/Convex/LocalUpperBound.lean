/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Local upper bounds of extended-real convex functions

Let `E` be a finite-dimensional real normed space and `f : E → EReal` a function with convex real
epigraph and effective domain `D = {x | f x ≠ ⊤}`. Then `f` is bounded above by a real number near
every interior point of `D`: a small simplex around the point lies in `D`, and by convexity `f` is
at most the largest of its values at the vertices there. No hypothesis on the value `⊥` is needed.
In a real topological vector space, a local upper bound implies upper semicontinuity at the
point. If such a bound holds somewhere and `f x < c`, every neighbourhood of `x` contains a
nonempty open set on which `f` is below `c`.

## Main results

* `Convex.upperSemicontinuousAt_of_eventually_le` and
  `Convex.interior_inter_sublevel_nonempty_of_eventually_le` give these two consequences.
* `Convex.exists_eventually_le_real_of_mem_interior`: in finite dimension a convex function is
  bounded above by a real number near every interior point of its domain.
-/

public section

open Set Filter Topology

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → EReal} {x x₀ : E} {M : ℝ}

/-- For large dilation factors, the inverse image of `x₀` lies inside the given neighbourhood
of the centre `x`, and dilation tends to `x₀` there. -/
theorem TauCeti.eventually_mem_nhds_and_tendsto_dilation (x₀ : E) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ T : ℝ in atTop, U ∈ 𝓝 (x + T⁻¹ • (x₀ - x)) ∧
      Tendsto (fun z ↦ x + T • (z - x)) (𝓝 (x + T⁻¹ • (x₀ - x))) (𝓝 x₀) := by
  have hy : Tendsto (fun T : ℝ ↦ x + T⁻¹ • (x₀ - x)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (x₀ - x))
  filter_upwards [hy.eventually (eventually_eventually_nhds.2 hU), eventually_gt_atTop 0]
    with T hT hT0
  refine ⟨hT, ?_⟩
  have h : Continuous fun z ↦ x + T • (z - x) := by
    simp only [sub_eq_add_neg]
    fun_prop
  simpa [smul_smul, hT0.ne'] using h.tendsto (x + T⁻¹ • (x₀ - x))

private theorem Convex.exists_inter_sublevel_mem_nhds_of_eventually_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M)
    {c : EReal} (hc : f x < c) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ T : ℝ, U ∩ {y | f y < c} ∈ 𝓝 (x + T⁻¹ • (x₀ - x)) := by
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨T, hT, hU', hcont⟩ :=
    ((TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).and
      (TauCeti.eventually_mem_nhds_and_tendsto_dilation x₀ hU)).exists
  refine ⟨T, inter_mem hU' ?_⟩
  filter_upwards [hcont.eventually hM] with z hz
  simpa only [mem_ofPred_eq, add_sub_cancel] using hT f hf x (z - x) hxr.le hz

/-- A convex function bounded above near a point is upper semicontinuous there. -/
theorem Convex.upperSemicontinuousAt_of_eventually_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) :
    UpperSemicontinuousAt f x := by
  intro c hc
  obtain ⟨T, hT⟩ := hf.exists_inter_sublevel_mem_nhds_of_eventually_le hM hc univ_mem
  simpa only [eventually_iff, gt_iff_lt, univ_inter, sub_self, smul_zero, add_zero] using hT

/-- If a convex function is bounded above near some point, every neighbourhood of a point in
a strict sublevel set contains a nonempty open subset of that sublevel set. -/
theorem Convex.interior_inter_sublevel_nonempty_of_eventually_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M)
    {c : EReal} (hc : f x < c) {U : Set E} (hU : U ∈ 𝓝 x) :
    (interior (U ∩ {y | f y < c})).Nonempty := by
  obtain ⟨T, hT⟩ := hf.exists_inter_sublevel_mem_nhds_of_eventually_le hM hc hU
  exact ⟨_, mem_interior_iff_mem_nhds.2 hT⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal} {x : E}

/-- **Convex functions are locally bounded above in finite dimension.** A function `f : E → EReal`
with convex real epigraph on a finite-dimensional real normed space is bounded above by a real
number near every interior point of its effective domain. No hypothesis on the value `⊥` is
needed. -/
theorem Convex.exists_eventually_le_real_of_mem_interior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hx : x ∈ interior {x | f x ≠ ⊤}) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  -- A simplex `convexHull ℝ (range b)` around `x` lies in the domain.
  obtain ⟨b, hxb, hbD⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 hx)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f (b i)).toReal
  refine ⟨M, mem_of_superset (mem_interior_iff_mem_nhds.1 hxb) (convexHull_min ?_ ?_)⟩
  · -- `f` is at most `M` at the vertices,
    rintro _ ⟨i, rfl⟩
    exact (EReal.le_coe_toReal (hbD (subset_convexHull ℝ _ ⟨i, rfl⟩))).trans
      (EReal.coe_le_coe_iff.2 (Finset.le_sup' (fun i ↦ (f (b i)).toReal) (Finset.mem_univ i)))
  · -- and the sublevel set `{y | f y ≤ M}` is convex.
    intro y₁ h₁ y₂ h₂ a c ha hc hac
    simpa [← add_mul, hac] using hf (x := (y₁, M)) (y := (y₂, M)) h₁ h₂ ha hc hac
