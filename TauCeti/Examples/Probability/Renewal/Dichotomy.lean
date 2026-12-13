/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Lattice.Basic

/-!
# Examples: the two ends of the lattice dichotomy

Worked boundary cases of `MeasureTheory.Measure.IsLattice` for laws on `ℝ≥0`.

* The point mass `δ₀` is lattice, every positive number is a span of it, and it has no greatest
  span: the maximal-span theory of the lattice renewal theorem needs `F {0} < 1`.
* A law whose image in `ℝ` is exponential of positive rate is nonlattice.
* The equal mixture of `δ₁` and the uniform law on `[0, 1]` is nonlattice although it has an atom,
  because its absolutely continuous part is nonzero. The criterion for atomless laws does not
  apply to it.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, §V.2 and Chapter XI.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Examples.LatticeDichotomy

/-! ### The point mass at zero -/

/-- The spans of `δ₀` are exactly the positive numbers. -/
example : {a : ℝ≥0 | (dirac (0 : ℝ≥0)).IsLatticeSpan a} = Ioi 0 := by
  ext
  simp

/-- `δ₀` is lattice but has no greatest span. -/
example : (dirac (0 : ℝ≥0)).IsLattice ∧
    ¬ ∃ g, IsGreatest {a : ℝ≥0 | (dirac (0 : ℝ≥0)).IsLatticeSpan a} g :=
  ⟨isLattice_dirac_zero, fun ⟨_, hg⟩ ↦
    measure_compl_singleton_zero_ne_zero_of_isGreatest_isLatticeSpan hg (by simp)⟩

/-! ### Exponential laws -/

/-- A law on `ℝ≥0` whose image in `ℝ` is exponential of positive rate is nonlattice. -/
example {F : Measure ℝ≥0} {r : ℝ} (hr : 0 < r) (hF : F.map ((↑) : ℝ≥0 → ℝ) = expMeasure r) :
    ¬ F.IsLattice := by
  have : NullSingletonClass F := ⟨fun x ↦ by
    have hx := measure_singleton (μ := expMeasure r) (x : ℝ)
    rw [← hF, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hx
    exact measure_mono_null (fun y hy ↦ by simp [mem_singleton_iff.1 hy]) hx⟩
  refine not_isLattice fun h0 ↦ ?_
  have := isProbabilityMeasure_expMeasure hr
  exact IsProbabilityMeasure.ne_zero (expMeasure r) (by simpa [h0] using hF.symm)

/-! ### A mixture with an atom -/

/-- The equal mixture of the atom `δ₁` and the uniform law on `[0, 1]` is nonlattice: a lattice
law is mutually singular with Lebesgue measure, which would force the uniform part to vanish. -/
example :
    ¬ ((2⁻¹ : ℝ≥0∞) • dirac (1 : ℝ≥0) + (2⁻¹ : ℝ≥0∞) • nnvolume.restrict (Iic 1)).IsLattice := by
  intro h
  set ν := (2⁻¹ : ℝ≥0∞) • nnvolume.restrict (Iic (1 : ℝ≥0))
  have hs : ν ⟂ₘ ν := ((MutuallySingular.add_left_iff.1 (h.mutuallySingular nnvolume)).2).mono_ac
    .rfl ((absolutelyContinuous_of_le restrict_le_self).smul_left _)
  have h1 := congrArg (· univ) ((MutuallySingular.self_iff ν).1 hs)
  simp [ν] at h1

end TauCeti.Examples.LatticeDichotomy
