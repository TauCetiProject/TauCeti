/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Unimodular
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product

/-!
# Adelic unitary groups are unimodular

Let `E` be a CM field and `G(s) = G_∞(s) × G_f` the adelic unitary group of signs `s`. Every left
Haar measure on `G_∞(s)`, on `G_f` and on `G(s)` is right invariant. In particular integrals over
`Γ \ G(s)`, for a discrete subgroup `Γ`, are invariant under right translation.

At the infinite places this is the unimodularity of the unitary groups of hermitian matrices over
`ℂ`. The group `G_f` does not depend on `s`. For the signs `(1, …, 1)` the rational points of a
hermitian space form a discrete cocompact subgroup of it, and a group with a lattice is unimodular.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure`,
  `TauCeti.finiteAdelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure` and
  `TauCeti.adelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure`: Haar measures on `G_∞(s)`,
  `G_f` and `G(s)` are right invariant.

## Attribution

The argument for `G_f` and the product is that of the `IsMulRightInvariant` instances on `New.Gf`
and `New.G` in `src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory Measure NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- **The infinite adelic unitary group is unimodular**: every left Haar measure on `G_∞(s)` is
right invariant. -/
instance infiniteAdelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have h_unit := diagonal_intCast_units_mem_unitary (R := ℂ) s
  let ν : Measure (Matrix.unitaryGroupOf (Matrix.diagonal fun i ↦ ((s i : ℤ) : ℂ))) := haar
  have : ν.IsMulRightInvariant := Matrix.unitaryGroupOf.isMulRightInvariant_of_isHaarMeasure
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp))
    (IsUnit.of_mul_eq_one _ (Unitary.mul_star_self_of_mem h_unit)) ν
  have : MeasurableMul (Matrix.unitaryGroupOf (Matrix.diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
    ContinuousMul.measurableMul
  have := pi.isMulRightInvariant fun _ : InfinitePlace E ↦ ν
  have : (placeHaar E s).IsMulRightInvariant := by
    rw [placeHaar_def]
    exact isMulRightInvariant_map (placeEquiv E s).symm.toMulEquiv.toMulHom
      (placeEquiv E s).symm.continuous.measurable (placeEquiv E s).symm.surjective
  exact isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant μ (placeHaar E s)

/-- **The finite adelic unitary group is unimodular**: every left Haar measure on `G_f` is right
invariant. -/
instance finiteAdelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure
    (μ : Measure (finiteAdelicUnitaryGroup E ι)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  -- The rational points of the standard definite space are a cocompact lattice in `G_f`.
  Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
    (FramedHermitianSpace.standard E ι).finiteRationalPoints

/-- **The adelic unitary group is unimodular**: every left Haar measure on `G(s)` is right
invariant. -/
instance adelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure
    (μ : Measure (adelicUnitaryGroup E s)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let ν := infiniteAdelicUnitaryGroup.placeHaar E s
  have := prod.instIsMulRightInvariant (μ := ν) (ν := finiteAdelicUnitaryGroup.haar E ι)
  have : (prodHaar E s ν).IsMulRightInvariant := by
    rw [prodHaar_def]
    exact isMulRightInvariant_map (prodEquiv E s).symm.toMulEquiv.toMulHom
      (prodEquiv E s).symm.continuous.measurable (prodEquiv E s).symm.surjective
  exact isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant μ (prodHaar E s ν)

end TauCeti
