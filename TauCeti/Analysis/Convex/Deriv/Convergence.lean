/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# Convergence of convex derivatives at moving points

Suppose a family of real functions converges pointwise on a common neighborhood of `x` and is
eventually convex there. If the limit is differentiable at `x` and the approximating functions
are eventually differentiable at points `u i` tending to `x`, their derivatives at `u i` converge
to the derivative of the limit at `x`. This lets us pass to the limit in derivative formulas
whose evaluation points vary with the approximation.

## References

The PaperLib contributors prove the related fixed-point result
[`Convex.tendsto_deriv_of_convexOn`][paperlib-deriv] under the
[Apache License, Version 2.0][paperlib-license].

[paperlib-deriv]: https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/Analysis/Convex/ConvexConvergence.lean#L360-L395
[paperlib-license]: https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/LICENSE
-/

public section

open Filter Set

open scoped Topology

namespace TauCeti

/-- If a family of real functions is eventually convex on a neighborhood of `x` and converges
pointwise there to `g`, then its derivatives at points `u i` converging to `x` tend to
`deriv g x` whenever the family is eventually differentiable at `u i` and `g` is differentiable
at `x`. -/
theorem tendsto_deriv_of_eventually_convexOn {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {u : ι → ℝ} {x : ℝ} (hs : s ∈ 𝓝 x)
    (hconv : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ y ∈ s, Tendsto (fun i ↦ f i y) l (𝓝 (g y)))
    (hu : Tendsto u l (𝓝 x))
    (hfd : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (u i))
    (hgd : DifferentiableAt ℝ g x) :
    Tendsto (fun i ↦ deriv (f i) (u i)) l (𝓝 (deriv g x)) := by
  have hu_mem : ∀ᶠ i in l, u i ∈ s := hu.eventually hs
  have hmem (t : Set ℝ) : ∀ᶠ y in 𝓝[t] x, y ∈ s := mem_nhdsWithin_of_mem_nhds hs
  have hslope {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
      Tendsto (fun i ↦ slope (f i) a b) l (𝓝 (slope g a b)) := by
    simpa only [slope_def_field] using ((hfg b hb).sub (hfg a ha)).div_const (b - a)
  have hslopeWithin {a : ℝ} (hxa : x ≠ a) {t : Set ℝ} :
      Tendsto (slope g a) (𝓝[t] x) (𝓝 (slope g a x)) := by
    have hc : ContinuousAt (slope g a) x := by
      rw [slope_fun_def_field]
      exact (hgd.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hxa)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hgd.hasDerivAt
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨a, hax, ha, hpa⟩ : ∃ a < x, a ∈ s ∧ p < slope g x a :=
      (eventually_mem_nhdsWithin.and ((hmem _).and (hleft.eventually_const_lt hp))).exists
    rw [slope_comm g x a] at hpa
    have hIoo : ∀ᶠ b in 𝓝[<] x, b ∈ Ioo a x := Ioo_mem_nhdsLT hax
    obtain ⟨b, hab, hb, hpb⟩ :=
      (hIoo.and ((hmem _).and ((hslopeWithin hax.ne.symm).eventually_const_lt hpa))).exists
    filter_upwards [hconv, hu_mem, hfd, hu.eventually_const_lt hab.2,
      (hslope ha hb).eventually_const_lt hpb] with i hfi hui hdi hbi hpi
    calc
      p < slope (f i) a b := hpi
      _ ≤ slope (f i) b (u i) := by
        simpa only [slope_def_field] using hfi.slope_mono_adjacent ha hui hab.1 hbi
      _ ≤ deriv (f i) (u i) := hfi.slope_le_deriv hb hui hbi hdi
  · intro p hp
    obtain ⟨c, hxc, hc, hcp⟩ : ∃ c, x < c ∧ c ∈ s ∧ slope g x c < p :=
      (eventually_mem_nhdsWithin.and ((hmem _).and (hright.eventually_lt_const hp))).exists
    rw [slope_comm g x c] at hcp
    have hIoo : ∀ᶠ b in 𝓝[>] x, b ∈ Ioo x c := Ioo_mem_nhdsGT hxc
    obtain ⟨b, hbc, hb, hbp⟩ :=
      (hIoo.and ((hmem _).and ((hslopeWithin hxc.ne).eventually_lt_const hcp))).exists
    rw [slope_comm g c b] at hbp
    filter_upwards [hconv, hu_mem, hfd, hu.eventually_lt_const hbc.1,
      (hslope hb hc).eventually_lt_const hbp] with i hfi hui hdi hib hip
    calc
      deriv (f i) (u i) ≤ slope (f i) (u i) b := hfi.deriv_le_slope hui hb hib hdi
      _ ≤ slope (f i) b c := by
        simpa only [slope_def_field] using hfi.slope_mono_adjacent hui hc hib hbc.2
      _ < p := hip

end TauCeti
