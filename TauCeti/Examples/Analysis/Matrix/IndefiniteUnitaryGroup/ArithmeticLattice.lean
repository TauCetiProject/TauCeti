/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ArithmeticLattice
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BorelSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PSL2R
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ArithmeticLattice.SpecialLinearTwo
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Connected

/-!
# `PSL(2, ℤ)` as an arithmetic lattice in `PU(1, 1)`

The Cayley transform identifies `PSL(2, ℝ)` with `PU(1, 1)`. The image of `PSL(2, ℤ)` is an
arithmetic lattice, so it has an arithmetic witness and its quotient of the unit disc has finite
volume. The same holds for every subgroup commensurable with it, and for its conjugates.
-/

public section

open MeasureTheory Metric
open scoped ENNReal MatrixGroups

namespace TauCeti.ArithmeticLatticeExamples

open TauCeti.Matrix TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

/-- The image of `PSL(2, ℤ)` in `PU(1, 1)` under the Cayley transform. -/
noncomputable def modularGroup :
    Subgroup (TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) :=
  psl2zToPSL2R.range.map (pslEquivProjectiveIndefiniteUnitaryGroup : PSL(2, ℝ) →* _)

section

variable (μ : Measure (TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ))
  [μ.IsHaarMeasure]

/-- The image of `PSL(2, ℤ)` in `PU(1, 1)` is an arithmetic lattice. -/
theorem isArithmeticLattice_modularGroup : modularGroup.IsArithmeticLattice μ :=
  (pslEquivProjectiveIndefiniteUnitaryGroup.isArithmeticLattice_map_iff (μ := volume)).2
    Matrix.ProjectiveSpecialLinearGroup.isArithmeticLattice_range_psl2zToPSL2R

/-- A subgroup of finite index in a conjugate of the image of `PSL(2, ℤ)` is an arithmetic
lattice. -/
example (g : TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ)
    {Γ : Subgroup (TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ)}
    (hΓ : Γ ≤ modularGroup.map (MulAut.conj g : _ →* _))
    [Γ.IsFiniteRelIndex (modularGroup.map (MulAut.conj g : _ →* _))] :
    Γ.IsArithmeticLattice μ :=
  ((isArithmeticLattice_modularGroup μ).map_conj g).of_le hΓ

end

/-- The image of `PSL(2, ℤ)` in `PU(1, 1)` has an arithmetic witness. -/
theorem hasArithmeticWitness_modularGroup : modularGroup.HasArithmeticWitness :=
  (isArithmeticLattice_iff_hasArithmeticWitness_and_covolume_ball_lt_top.1
    (isArithmeticLattice_modularGroup (ballHaar (Fin 1)))).1

/-- The quotient of the unit disc by the image of `PSL(2, ℤ)` has finite volume. -/
example : covolume modularGroup (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) (ballVolume (Fin 1)) < ∞ :=
  (isArithmeticLattice_iff_hasArithmeticWitness_and_covolume_ball_lt_top.1
    (isArithmeticLattice_modularGroup (ballHaar (Fin 1)))).2

end TauCeti.ArithmeticLatticeExamples
