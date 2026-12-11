/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation

/-!
# Extending maps on a half-cylinder to the whole cylinder

The ends of punctured domains, read in end coordinates, are maps `u : ℝ × ℝ → M` into a manifold
that are only `C^n` on a half-cylinder `s > a`, while many results about cylinders ask for maps that
are `C^n` on the whole cylinder. Reparametrizing `s` by the smooth lower truncation
(`TauCeti.smoothLowerTruncation`), which takes values in `(a, ∞)` and is the identity beyond a level
`m`, gives a map `u(θ(s), t)` that is `C^n` on the whole cylinder and agrees with `u` for `s > m`.
Two maps which agree beyond `m` have the same germ there, so the extension sees every local
quantity of `u` beyond `m`.

## Main results

* `TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`: a `C^n` map on the half-cylinder
  `s > a`, of period one in `t`, agrees beyond any level `m > a` with a `C^n` map on the whole
  cylinder of period one in `t`.
* `TauCeti.eventuallyEq_nhds_of_forall_lt_fst`: two maps which agree beyond the level `m` have the
  same germ at every point beyond `m`.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

/-- A `C^n` map on the half-cylinder `s > a`, of period one in `t`, agrees beyond any level `m > a`
with a `C^n` map on the whole cylinder of period one in `t`: reparametrize `s` by the smooth lower
truncation, which takes values in `(a, ∞)` and is the identity beyond `m`. -/
theorem exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod {E G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M]
    {n : ℕ∞} {u : ℝ × ℝ → M} {a m : ℝ} (ham : a < m)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u (Ioi a ×ˢ univ))
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) :
    ∃ u' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u' ∧
      (∀ s t, u' (s, t + 1) = u' (s, t)) ∧ ∀ z : ℝ × ℝ, m < z.1 → u' z = u z := by
  obtain ⟨m₁, ham₁, hm⟩ := exists_between ham
  refine ⟨fun z ↦ u (smoothLowerTruncation m₁ m z.1, z.2),
    hu.comp_contMDiff
      (((contDiff_smoothLowerTruncation m₁ m).comp contDiff_fst).prodMk contDiff_snd).contMDiff
      fun z ↦ ⟨ham₁.trans_le (le_smoothLowerTruncation hm.le _), mem_univ _⟩,
    fun s t ↦ hper _ t, fun z hz ↦ ?_⟩
  simp only [smoothLowerTruncation_of_right_le hm hz.le]

/-- Two maps which agree beyond the level `m` have the same germ at every point beyond `m`. -/
theorem eventuallyEq_nhds_of_forall_lt_fst {X : Type*} {u u' : ℝ × ℝ → X} {m : ℝ}
    (h : ∀ z : ℝ × ℝ, m < z.1 → u' z = u z) {z : ℝ × ℝ} (hz : m < z.1) : u' =ᶠ[𝓝 z] u :=
  eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz) h

end TauCeti
