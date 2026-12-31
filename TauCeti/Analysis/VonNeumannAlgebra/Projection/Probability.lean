/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.NormalState
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Orthomodular
public import TauCeti.Order.Orthomodular.Probability
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive

/-!
# Orthomodular probabilities induced by normal states

Every normal state `ω : M.NormalState` on a concrete von Neumann algebra `M` is completely
additive on pairwise orthogonal families of projections in `M`
(`VonNeumannAlgebra.NormalState.hasSum_ofReal_re_iSup`), and therefore induces a countably
additive probability measure on the σ-orthomodular poset `M.Projection`
(`VonNeumannAlgebra.NormalState.toOrthomodularProbability`).

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Academic Press, 1983.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

open scoped ENNReal

universe u

namespace VonNeumannAlgebra.NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Complete additivity of a normal state evaluated on an arbitrarily indexed family of pairwise
orthogonal projections in `M`. -/
theorem hasSum_ofReal_re_iSup (ω : M.NormalState) {ι : Type*} {q : ι → M.Projection}
    (hq : Pairwise fun i j ↦ ((q i : H →L[ℂ] H) * q j) = 0) :
    HasSum (fun i ↦ ENNReal.ofReal (ω (q i).toNonneg).re)
      (ENNReal.ofReal (ω (⨆ i, q i : M.Projection).toNonneg).re) := by
  have hre : HasSum (fun i ↦ (ω (q i).toNonneg).re)
      (ω (⨆ i, q i : M.Projection).toNonneg).re := by
    simpa only [VonNeumannAlgebra.Projection.coe_toNonneg_val,
      NormalState.toLinearMap_apply] using
      Complex.hasSum_re (ω.isNormal_toLinearMap.hasSum_iSup hq)
  have hnn (i : ι) : 0 ≤ (ω (q i).toNonneg).re :=
    ω.map_re_nonneg (q i).toNonneg.val_nonneg
  refine CompleteLattice.summable.hasSum_iff.2 ?_
  rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hre.summable]

/-- Bundle evaluation of a normal state `ω` on projections of a concrete von Neumann algebra `M`
as a countably additive probability on `M.Projection`. -/
noncomputable def toOrthomodularProbability (ω : M.NormalState) :
    TauCeti.OrthomodularProbability M.Projection where
  toFun p := ENNReal.ofReal (ω p.toNonneg).re
  map_bot' := by
    rw [VonNeumannAlgebra.Projection.toNonneg_bot, Nonneg.coe_zero, map_zero]
    simp
  map_top' := by
    rw [VonNeumannAlgebra.Projection.toNonneg_top, Nonneg.coe_one, ω.map_one]
    simp
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    have hortho : Pairwise fun i j ↦ ((q i : H →L[ℂ] H) * q j) = 0 := fun _ _ hij ↦
      VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.1 (TauCeti.isOrtho_def.1 (hq hij))
    rw [hs.unique isLUB_iSup]
    exact ω.hasSum_ofReal_re_iSup hortho

@[simp]
theorem toOrthomodularProbability_apply (ω : M.NormalState) (p : M.Projection) :
    ω.toOrthomodularProbability p = ENNReal.ofReal (ω p.toNonneg).re :=
  (rfl)

end VonNeumannAlgebra.NormalState
