/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Conformal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Analysis.InnerProductSpace.ConformalLinearMap
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The inverse of a conformal bijection

Let `f` be a `C^n` map, `n ≠ 0`, between real inner product spaces of the same finite dimension,
whose derivative at each point of an open set `s` is conformal: a nonzero multiple of a linear
isometry. If `f` maps `s` bijectively onto `t`, then its inverse is `C^n` on `t`, with conformal
derivative at each point of `t`.

## Main results

* `ContDiffOn.exists_openPartialHomeomorph_of_isConformalMap`: such a map is an open partial
  homeomorphism with source `s` and target `t`, whose inverse is `C^n` with conformal derivative.
-/

public section

open Module Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The inverse of a conformal bijection is conformal.** Let `f` be `C^n`, `n ≠ 0`, on an open
set `s`, with conformal derivative at every point of `s`, between spaces of the same finite
dimension. If `f` maps `s` bijectively onto `t`, then `f` is an open partial homeomorphism with
source `s` and target `t`, whose inverse is `C^n` on `t` with conformal derivative at every point
of `t`. -/
theorem ContDiffOn.exists_openPartialHomeomorph_of_isConformalMap {n : WithTop ℕ∞} {f : E → F}
    {s : Set E} {t : Set F} (hf : ContDiffOn ℝ n f s) (hn : n ≠ 0) (hs : IsOpen s)
    (hdim : finrank ℝ E = finrank ℝ F) (hconf : ∀ x ∈ s, IsConformalMap (fderiv ℝ f x))
    (hbij : BijOn f s t) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ e.source = s ∧ e.target = t ∧
      ContDiffOn ℝ n e.symm t ∧ ∀ y ∈ t, IsConformalMap (fderiv ℝ e.symm y) := by
  obtain ⟨e, rfl, rfl, he'⟩ := hf.exists_openPartialHomeomorph_source_eq hn hs hbij.injOn
    fun x hx => (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
      (hconf x hx).injective
  obtain rfl : e.target = t := by rw [← e.image_source_eq_target, hbij.image_eq]
  refine ⟨e, rfl, rfl, rfl, he', fun y hy => ?_⟩
  have hd := e.symm.differentiableAt_and_differentiableAt_symm_of_contDiffOn he' hf hn hy
  exact (hconf _ (e.map_target hy)).of_comp_eq_id (e.fderiv_comp_fderiv_symm hy hd.2 hd.1)
