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
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Local upper bounds of extended-real convex functions in finite dimension

Let `E` be a finite-dimensional real normed space and `f : E → EReal` a function with convex real
epigraph and effective domain `D = {x | f x ≠ ⊤}`. Then `f` is bounded above by a real number near
every interior point of `D`: a small simplex around the point lies in `D`, and by convexity `f` is
at most the largest of its values at the vertices there. No hypothesis on the value `⊥` is needed.
By the chord inequality along rays, such a function is then upper semicontinuous at every
interior point of `D`, and when `D` has nonempty interior every value `f x < c` is approached
from below `c` by values at points of any dense set near `x`.

## Main results

* `TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph`: a chord bound uniform in the
  function: if `r < c`, then for all large `T` every function with convex real epigraph that is
  at most `r` at `x` and at most `M` at `x + T • d` is below `c` at `x + d`.
* `Convex.exists_eventually_le_real_of_mem_interior`: in finite dimension a convex function is
  bounded above by a real number near every interior point of its domain.
* `Convex.upperSemicontinuousAt_of_mem_interior`: in finite dimension a convex function is upper
  semicontinuous at every interior point of its domain.
* `Convex.exists_mem_inter_apply_lt_of_dense`: if the domain has nonempty interior and
  `f x < c`, every neighbourhood of `x` contains a point `d` of a given dense set with `f d < c`.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- **A uniform chord bound.** If `r < c`, then for all large `T`, every function with convex real
epigraph that is at most `r` at `x` and at most `M` at `x + T • d` is below `c` at `x + d`. -/
theorem eventually_forall_apply_add_lt_of_convex_epigraph {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {r M : ℝ} {c : EReal} (hrc : (r : EReal) < c) :
    ∀ᶠ T : ℝ in atTop, ∀ f : V → EReal, Convex ℝ {p : V × ℝ | f p.1 ≤ p.2} →
      ∀ x d : V, f x ≤ r → f (x + T • d) ≤ M → f (x + d) < c := by
  -- The chord bound `(1 - 1 / T) * r + 1 / T * M` tends to `r` as `T → ∞`.
  have h : Tendsto (fun T : ℝ ↦ (((1 - 1 / T) * r + 1 / T * M : ℝ) : EReal)) atTop (𝓝 r) := by
    refine EReal.tendsto_coe.2 ?_
    have h0 := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa only [one_div, sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul (tendsto_const_nhds (x := r))).add
        (h0.mul (tendsto_const_nhds (x := M)))
  filter_upwards [h.eventually_lt_const hrc, eventually_ge_atTop 1] with T hT hT1 f hf x d hx hd
  simpa only [one_smul] using
    (hf.apply_add_smul_le_of_convex_epigraph hx hd zero_le_one hT1).trans_lt hT

end TauCeti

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
  intro c hc
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_real_of_mem_interior hx
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨T, hT⟩ :=
    (TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).exists
  -- Points `z` near `x` are `x + d` with `x + T • d` still near `x`.
  have hcont : Tendsto (fun z ↦ x + T • (z - x)) (𝓝 x) (𝓝 x) := by
    have h : Continuous fun z ↦ x + T • (z - x) := by fun_prop
    simpa using h.tendsto x
  filter_upwards [hcont.eventually hM] with z hz
  simpa only [add_sub_cancel] using hT f hf x (z - x) hxr.le hz

/-- **Values of a convex function are approached from a dense set.** Let `f : E → EReal` have
convex real epigraph on a finite-dimensional real normed space, with effective domain of nonempty
interior. If `f x < c`, then every neighbourhood of `x` contains a point `d` of any dense set with
`f d < c`. -/
theorem Convex.exists_mem_inter_apply_lt_of_dense (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hint : (interior {x | f x ≠ ⊤}).Nonempty) {D : Set E} (hD : Dense D) {c : EReal}
    (hc : f x < c) {U : Set E} (hU : U ∈ 𝓝 x) : ∃ d ∈ D ∩ U, f d < c := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  -- On the segment from `x` towards `x₀`, `f` lies below the chord, which tends to `r < c`.
  have hchord : Tendsto (fun t : ℝ ↦ (((1 - t) * r + t * (f x₀).toReal : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 r) := by
    refine EReal.tendsto_coe.2 (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h : Continuous fun t : ℝ ↦ (1 - t) * r + t * (f x₀).toReal := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨t, ⟨hU', hlt⟩, ht0, ht1⟩ :=
    (((TauCeti.tendsto_add_smul_nhdsWithin_zero (Ioi 0) x (x₀ - x)).eventually
      (interior_mem_nhds.2 hU)).and (hchord.eventually_lt_const hrc)).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) |>.exists
  set y := x + t • (x₀ - x)
  have hy : y ∈ interior {x | f x ≠ ⊤} :=
    (TauCeti.convex_setOf_ne_top hf).add_smul_sub_mem_interior'
      (subset_closure (hc.trans_le le_top).ne) hx₀ ⟨ht0, ht1.le⟩
  have hfy : f y ≤ (((1 - t) * r + t * (f x₀).toReal : ℝ) : EReal) := by
    simpa only [div_one] using hf.apply_add_smul_le_of_convex_epigraph (t := 1) hxr.le
      (by simpa using EReal.le_coe_toReal (interior_subset hx₀)) ht0.le ht1.le
  obtain ⟨d, hdD, hdU, hdc⟩ := hD.inter_nhds_nonempty
    (inter_mem (isOpen_interior.mem_nhds hU')
      (hf.upperSemicontinuousAt_of_mem_interior hy c (hfy.trans_lt hlt)))
  exact ⟨d, ⟨hdD, interior_subset hdU⟩, hdc⟩
