/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities
import TauCeti.Geometry.Manifold.ContMDiff.SublevelExtension
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology

/-!
# Morse functions with the sublevels of a function smooth below a level

Let `f` be a continuous function on a compact boundaryless manifold which is smooth only on an open
sublevel `{f < c}`, such as an energy built from squared distances. The sublevels of `f` at regular
values below `c` are nevertheless sublevels of Morse functions defined on the whole manifold: for
finitely many regular values of `f` at most `b < c` there is a Morse function `g` with the same
closed and strict sublevels at each of them, as close to `f` on `{f ≤ b}` as desired
(`TauCeti.exists_isMorse_sublevel_eq_of_contMDiffOn`).

The function `f` agrees on `{f ≤ m}`, for some `m` between `b` and `c`, with a globally smooth
function that is greater than `m` elsewhere (`ContMDiffOn.exists_contMDiff_eqOn_setOf_le`), and `g`
is a Morse function with the regular sublevels of that function
(`TauCeti.exists_isMorse_isRegularValue_sublevel_eq`).

## Main results

* `TauCeti.exists_isMorse_sublevel_eq_of_contMDiffOn`: a Morse function with the sublevels of `f` at
  finitely many regular values below `c`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §§6 and 16.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ} {b c : ℝ}

/-- **A Morse function with the sublevels of a function smooth below a level.** Let `f` be a
continuous function on a compact boundaryless manifold which is smooth on `{f < c}`, let `b < c`,
and let `S` be a finite set of regular values of `f` at most `b`. For every `δ > 0` there is a Morse
function `g` on the whole manifold, within `δ` of `f` on `{f ≤ b}`, for which every `a ∈ S` is again
a regular value, with the same closed and strict sublevels `{g ≤ a} = {f ≤ a}` and
`{g < a} = {f < a}`. -/
theorem exists_isMorse_sublevel_eq_of_contMDiffOn (hf : Continuous f)
    (hfc : ContMDiffOn I 𝓘(ℝ) ∞ f {x | f x < c}) (hbc : b < c) {δ : ℝ} (hδ : 0 < δ) (S : Finset ℝ)
    (hSb : ∀ a ∈ S, a ≤ b) (hS : ∀ a ∈ S, IsRegularValue I 𝓘(ℝ) f a) :
    ∃ g : M → ℝ, IsMorse I g ∧ (∀ x, f x ≤ b → |g x - f x| < δ) ∧
      ∀ a ∈ S, IsRegularValue I 𝓘(ℝ) g a ∧ {x | g x ≤ a} = {x | f x ≤ a} ∧
        {x | g x < a} = {x | f x < a} := by
  obtain ⟨m, hbm, hmc⟩ := exists_between hbc
  obtain ⟨h, hh, heq, hlt⟩ := hfc.exists_contMDiff_eqOn_setOf_le hf hmc
  -- Below `m` the functions `h` and `f` have the same sublevels.
  have hle {x : M} (hx : h x ≤ m) : f x ≤ m := not_lt.1 fun hm ↦ (hlt x hm).not_ge hx
  have hreg : ∀ a ∈ S, IsRegularValue I 𝓘(ℝ) h a := by
    refine fun a ha ↦ isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨x, hcrit, hx⟩
    have ham : a < m := (hSb a ha).trans_lt hbm
    have hfx : f x = a := (heq (hle (hx.trans_le ham.le))).symm.trans hx
    have hnear : h =ᶠ[𝓝 x] f := by
      filter_upwards [(isOpen_lt hf continuous_const).mem_nhds (hfx.trans_lt ham)] with y hy
      exact heq (le_of_lt hy)
    refine isRegularValue_iff_notMem_image_criticalPoints.1 (hS a ha) ⟨x, ?_, hfx⟩
    rw [mem_criticalPoints, ← hnear.mvfderiv_eq]
    exact mem_criticalPoints.1 hcrit
  obtain ⟨g, hg, hgh, hgS⟩ :=
    exists_isMorse_isRegularValue_sublevel_eq hh hh.continuous.isProperMap hδ S hreg
  refine ⟨g, hg, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← heq (hx.trans hbm.le)]
    exact hgh x
  · obtain ⟨hga, hgle⟩ := hgS a ha
    have ham : a ≤ m := (hSb a ha).trans hbm.le
    have hsub : {x | g x ≤ a} = {x | f x ≤ a} := by
      rw [hgle]
      ext x
      exact ⟨fun hx ↦ (heq (hle (hx.trans ham))).symm.trans_le hx,
        fun hx ↦ (heq (hx.trans ham)).trans_le hx⟩
    -- The strict sublevels at a regular value are the interiors of the closed ones.
    refine ⟨hga, hsub, ?_⟩
    rw [← hga.interior_setOfPred_le (isOpen_lt hg.contMDiff.continuous continuous_const)
        fun _ _ ↦ BoundarylessManifold.isInteriorPoint, hsub,
      (hS a ha).interior_setOfPred_le (isOpen_lt hf continuous_const)
        fun _ _ ↦ BoundarylessManifold.isInteriorPoint]

end TauCeti
