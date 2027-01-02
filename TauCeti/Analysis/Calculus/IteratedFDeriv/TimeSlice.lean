/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Spatial jets of a parameterized family

The velocity prescribed at a single time near a spatial point determines the velocities of the
spatial jets there. To differentiate an evolution equation `m` times in space, one only needs
joint regularity of order `m + 1` at that point over the reals or complexes. Over general fields
we use `minSmoothness` for the interchange of mixed partial derivatives.
-/

public section

open Filter
open scoped ContDiff Topology

variable {𝕜 E V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If the velocity at `t` agrees with `k` near `y`, then the velocity of the spatial jet of
order `m` at `y` is the corresponding derivative of `k`. -/
theorem ContDiffAt.hasDerivAt_iteratedFDeriv_timeSlice {f : 𝕜 × E → V} {k : E → V}
    {t : 𝕜} {y : E} {m : ℕ} (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 (m + 1)) f (t, y))
    (hk : ∀ᶠ x in 𝓝 y, HasDerivAt (fun s ↦ f (s, x)) (k x) t) :
    HasDerivAt (fun s ↦ iteratedFDeriv 𝕜 m (fun x ↦ f (s, x)) y) (iteratedFDeriv 𝕜 m k y) t := by
  induction m generalizing y with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e := (continuousMultilinearCurryFin0 𝕜 E V).symm.toContinuousLinearEquiv
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hk.self_of_nhds
  | succ m ih =>
    have hj : ContDiffAt 𝕜 (minSmoothness 𝕜 2)
        (fun z : 𝕜 × E ↦ iteratedFDeriv 𝕜 m (fun x ↦ f (z.1, x)) z.2) (t, y) :=
      ContDiffAt.iteratedFDeriv_snd (f := fun s x ↦ f (s, x)) hf
        (by rw [← minSmoothness_add]; exact le_of_eq (by push_cast; ring_nf))
    have hlower := hf.of_le (minSmoothness_monotone
      (show (m : ℕ∞ω) + 1 ≤ ↑(m + 1 : ℕ) + (1 : ℕ∞ω) by simp))
    have hnear : ∀ᶠ x in 𝓝 y,
        HasDerivAt (fun s ↦ iteratedFDeriv 𝕜 m (fun v ↦ f (s, v)) x)
          (iteratedFDeriv 𝕜 m k x) t := by
      have hreg := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (hlower.eventually (by simp))
      exact (hreg.and hk.eventually_nhds).mono fun _ hx ↦ ih hx.1 hx.2
    have hd := hj.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hnear
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let e := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) ↦ E) V).symm
    exact e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
