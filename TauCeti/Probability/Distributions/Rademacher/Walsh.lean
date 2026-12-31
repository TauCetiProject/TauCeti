/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Walsh characters as independent random signs

On the cube `ι → ZMod 2` with its uniform law, the Walsh characters at the singletons `{i}` are
independent real Rademacher variables: they carry the uniform law to the product of the laws
`TauCeti.Probability.rademacherMeasure` on `ι → ℝ` (`TauCeti.measurePreserving_walsh_singleton`).
This transfers integrals and `Lᵖ` norms between functions on the cube, where Fourier analysis is
available, and functions of independent random signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–14.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti

/-- The Walsh characters at singletons, evaluated at a uniform point of the cube, are independent
random signs. -/
theorem measurePreserving_walsh_singleton (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun (x : ι → ZMod 2) (i : ι) ↦ walsh {i} x) (uniformOn Set.univ)
      (Measure.pi fun _ ↦ rademacherMeasure) := by
  classical
  refine ⟨.of_discrete, ?_⟩
  have he := (signCubeEquiv ι).measurePreserving_uniformOn_univ .of_discrete
  rw [← he.map_eq, Measure.map_map .of_discrete he.measurable,
    ← uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  congr 1
  ext ε i
  simp only [Function.comp_apply, walsh_singleton_signCubeEquiv]

end TauCeti
