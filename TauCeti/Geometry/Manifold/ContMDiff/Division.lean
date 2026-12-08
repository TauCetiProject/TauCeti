/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Division by a regular analytic equation on a manifold

Let `g` be a scalar function on a manifold modelled without boundary on a complete space, of class
`C^ω` at `y₀` with nonzero differential there, so that near `y₀` its zero set is a regular
analytic hypersurface (or empty). A `C^ω` function `f` with values in a complete space which
vanishes wherever `g` does near `y₀` is a multiple `g • h` of `g` near `y₀`, with `h` of class
`C^ω` at `y₀` (`ContMDiffAt.exists_eventuallyEq_smul`). This is Hadamard's lemma along a regular
hypersurface, `AnalyticAt.exists_eventuallyEq_smul`, read in the preferred chart at `y₀`.

Over `ℂ`, where `C^ω` is holomorphy, it says that a local holomorphic equation with nonzero
differential generates the ideal of holomorphic germs vanishing on the hypersurface it cuts out.
In particular two such equations of the same hypersurface differ by a holomorphic unit, which is
how the transition functions of the line bundle of a hypersurface arise.

## References

* R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, Prentice-Hall
  (1965), Chapter II, §B.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff

variable {𝕜 E F H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Division by a regular analytic equation.** Let `g` be a scalar function of class `C^ω` at
`y₀` with nonzero differential there. A function `f` of class `C^ω` at `y₀` which vanishes wherever
`g` does near `y₀` is `g • h` near `y₀`, for a function `h` of class `C^ω` at `y₀`. -/
theorem ContMDiffAt.exists_eventuallyEq_smul {f : M → F} {g : M → 𝕜} {y₀ : M}
    (hf : ContMDiffAt I 𝓘(𝕜, F) ω f y₀) (hg : ContMDiffAt I 𝓘(𝕜) ω g y₀)
    (hg' : mvfderiv I g y₀ ≠ 0) (hfg : ∀ᶠ y in 𝓝 y₀, g y = 0 → f y = 0) :
    ∃ h : M → F, ContMDiffAt I 𝓘(𝕜, F) ω h y₀ ∧ ∀ᶠ y in 𝓝 y₀, f y = g y • h y := by
  -- read `f` and `g` in the extended chart `e` at `y₀`
  set e := extChartAt I y₀
  have hsymm : Tendsto e.symm (𝓝 (e y₀)) (𝓝 y₀) := by
    have := (continuousAt_extChartAt_symm (I := I) y₀).tendsto
    rwa [extChartAt_to_inv] at this
  have hd : fderiv 𝕜 (g ∘ e.symm) (e y₀) ≠ 0 := by
    rwa [(hg.mdifferentiableAt (by simp)).mvfderiv, I.range_eq_univ, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at hg'
  obtain ⟨k, hk, hfk⟩ :=
    (TauCeti.contMDiffAt_omega_iff_analyticAt.1 hf).exists_eventuallyEq_smul
      (TauCeti.contMDiffAt_omega_iff_analyticAt.1 hg) hd (hsymm.eventually hfg)
  refine ⟨k ∘ e, hk.contDiffAt.comp_contMDiffAt contMDiffAt_extChartAt, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) y₀,
    (continuousAt_extChartAt y₀).eventually hfk] with y hy hyk
  rwa [Function.comp_apply, Function.comp_apply, e.left_inv hy] at hyk
