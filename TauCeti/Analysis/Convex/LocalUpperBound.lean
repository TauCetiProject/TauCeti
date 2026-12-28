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
point of any given dense set where `f` is below `c`.

## Main results

* `Convex.upperSemicontinuousAt_of_eventually_le` and
  `Convex.exists_mem_inter_apply_lt_of_dense_of_eventually_le` give these two consequences.
* `Convex.exists_eventually_le_real_of_mem_interior`: in finite dimension a convex function is
  bounded above by a real number near every interior point of its domain.
* `Convex.upperSemicontinuousAt_of_mem_interior`: in finite dimension a convex function is upper
  semicontinuous at every interior point of its domain.
* `Convex.exists_mem_inter_apply_lt_of_dense`: if the domain has nonempty interior and
  `f x < c`, every neighbourhood of `x` contains a point `d` of a given dense set with `f d < c`.
-/

public section

open Set Filter Topology

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → EReal} {x x₀ : E} {M : ℝ}

/-- A convex function bounded above near a point is upper semicontinuous there. -/
theorem Convex.upperSemicontinuousAt_of_eventually_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) :
    UpperSemicontinuousAt f x := by
  intro c hc
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨T, hT⟩ :=
    (TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).exists
  -- Points `z` near `x` are `x + d` with `x + T • d` still near `x`.
  have hcont : Tendsto (fun z ↦ x + T • (z - x)) (𝓝 x) (𝓝 x) := by
    have h : Continuous fun z ↦ x + T • (z - x) := by
      simp only [sub_eq_add_neg]
      fun_prop
    simpa using h.tendsto x
  filter_upwards [hcont.eventually hM] with z hz
  simpa only [add_sub_cancel] using hT f hf x (z - x) hxr.le hz

/-- If a convex function is bounded above near some point, every neighbourhood of a point in
a strict sublevel set meets any given dense set within that same sublevel set. -/
theorem Convex.exists_mem_inter_apply_lt_of_dense_of_eventually_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M)
    {D : Set E} (hD : Dense D) {c : EReal} (hc : f x < c) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ d ∈ D ∩ U, f d < c := by
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  -- Dilation about `x` sends a neighbourhood inside `U` into the bounded region near `x₀`.
  have hy : Tendsto (fun T : ℝ ↦ x + T⁻¹ • (x₀ - x)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (x₀ - x))
  obtain ⟨T, hT, hU', hT0⟩ :=
    ((TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).and
      ((hy.eventually (interior_mem_nhds.2 hU)).and (eventually_gt_atTop 0))).exists
  have hcont : Tendsto (fun z ↦ x + T • (z - x)) (𝓝 (x + T⁻¹ • (x₀ - x))) (𝓝 x₀) := by
    have h : Continuous fun z ↦ x + T • (z - x) := by
      simp only [sub_eq_add_neg]
      fun_prop
    simpa [smul_smul, hT0.ne'] using h.tendsto (x + T⁻¹ • (x₀ - x))
  obtain ⟨d, hdD, hdU, hdM⟩ := hD.inter_nhds_nonempty
    (inter_mem (mem_interior_iff_mem_nhds.1 hU') (hcont.eventually hM))
  exact ⟨d, ⟨hdD, hdU⟩, by simpa using hT f hf x (d - x) hxr.le hdM⟩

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

/-- **Convex functions are upper semicontinuous in the interior of their domain.** A function
`f : E → EReal` with convex real epigraph on a finite-dimensional real normed space is upper
semicontinuous at every interior point of its effective domain. -/
theorem Convex.upperSemicontinuousAt_of_mem_interior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hx : x ∈ interior {x | f x ≠ ⊤}) :
    UpperSemicontinuousAt f x := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_real_of_mem_interior hx
  exact hf.upperSemicontinuousAt_of_eventually_le hM

/-- If the effective domain of a finite-dimensional convex function has nonempty interior and
`f x < c`, every neighbourhood of `x` contains a point `d` of any dense set with `f d < c`. -/
theorem Convex.exists_mem_inter_apply_lt_of_dense (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hint : (interior {x | f x ≠ ⊤}).Nonempty) {D : Set E} (hD : Dense D) {c : EReal}
    (hc : f x < c) {U : Set E} (hU : U ∈ 𝓝 x) : ∃ d ∈ D ∩ U, f d < c := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_real_of_mem_interior hx₀
  exact hf.exists_mem_inter_apply_lt_of_dense_of_eventually_le hM hD hc hU
