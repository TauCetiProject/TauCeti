/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormalGeneration
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Good reduction at the trivial valuation

Let `L` be a full lattice in a finite-dimensional complex normed space `V`, and let `1` be the
trivial valuation of `ℂ`, which is `1` on every nonzero number. The sizes
(`TauCeti.AppellHumbertData.thetaSize`) of a function `f : V → ℂ` at this valuation are `1` where
`f` does not vanish and `0` where it does, so a nonzero continuous function, which does not vanish
at every torsion point, has theta norm `1` in every degree. As a product of nonzero theta functions
is nonzero, the theta norm is then multiplicative, and every datum of ample type for `L` has good
reduction at the trivial valuation (`TauCeti.AppellHumbertData.HasGoodReduction`) with every level
`r ≥ 2`.

## Main results

* `TauCeti.AppellHumbertData.thetaNorm_one_eq_one`: a nonzero continuous function has theta norm
  `1` at the trivial valuation.
* `TauCeti.AppellHumbertData.mem_thetaBall_one`: at the trivial valuation, the ball of a nonzero
  continuous function consists of all theta functions.
* `TauCeti.AppellHumbertData.hasMultiplicativeThetaNorm_one`: the theta norm on a full lattice is
  multiplicative at the trivial valuation.
* `TauCeti.AppellHumbertData.IsAmpleType.hasGoodReduction_one`: a datum of ample type for a full
  lattice has good reduction at the trivial valuation with every level `r ≥ 2`.

## References

* Ported from `New.ThetaTori.PeriodMap.hasGoodReduction_one` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean), where it is stated for the datum of a
  polarized period map; here it is stated for every datum of ample type on a full lattice.
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] {B : V →L[ℝ] V →L[ℂ] ℂ}
  {f g : V → ℂ}

/-- At the trivial valuation, a nonzero continuous function has theta norm `1` in every degree. -/
theorem thetaNorm_one_eq_one (hf : Continuous f) (hf0 : f ≠ 0) : thetaNorm L 1 B f = 1 := by
  obtain ⟨x, hx⟩ : ∃ x : L.torsionPoints, f x ≠ 0 := by
    by_contra! h
    exact hf0 (hf.eq_zero_of_vanishes_on_torsionPoints h)
  refine le_antisymm (thetaNorm_le_iff.mpr fun _ ↦ ENNReal.coe_le_one_iff.mpr
    (by rw [thetaSize_apply]; exact Valuation.one_apply_le_one _))
    ((le_of_eq ?_).trans (thetaSize_le_thetaNorm f x))
  rw [thetaSize_apply, Valuation.one_apply_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hx),
    ENNReal.coe_one]

/-- At the trivial valuation, the ball of a nonzero continuous function `f` consists of all theta
functions. -/
theorem mem_thetaBall_one {D : AppellHumbertData L} (hf : Continuous f) (hf0 : f ≠ 0) :
    g ∈ D.thetaBall 1 f ↔ g ∈ D.thetaSpace := by
  refine mem_thetaBall.trans ⟨And.left, fun hg ↦ ⟨hg, ?_⟩⟩
  rw [thetaNorm_one_eq_one hf hf0]
  exact thetaNorm_le_iff.mpr fun _ ↦ ENNReal.coe_le_one_iff.mpr
    (by rw [thetaSize_apply]; exact Valuation.one_apply_le_one _)

/-- At the trivial valuation the theta norm on a full lattice is multiplicative. -/
theorem hasMultiplicativeThetaNorm_one : HasMultiplicativeThetaNorm L (1 : Valuation ℂ ℝ≥0) := by
  rw [hasMultiplicativeThetaNorm_iff]
  intro B C φ ψ hφ' hψ' hφ hψ
  obtain ⟨D, rfl, -, f, hf, rfl⟩ := mem_thetaSizes_iff.mp hφ'
  obtain ⟨D', rfl, -, g, hg, rfl⟩ := mem_thetaSizes_iff.mp hψ'
  have hf' := differentiable_of_mem_thetaSpace hf
  have hg' := differentiable_of_mem_thetaSpace hg
  refine ENNReal.coe_injective ?_
  have hb : BddAbove (range (thetaSize L 1 (D.form + D'.form) (f * g))) := by
    rw [thetaSize_add_mul]
    exact hφ.range_mul hψ
  rw [← thetaSize_add_mul]
  rw [ENNReal.coe_mul, ENNReal.coe_iSup hφ, ENNReal.coe_iSup hψ, ENNReal.coe_iSup hb,
    ← thetaNorm_def, ← thetaNorm_def, ← thetaNorm_def]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  -- `f g ≠ 0`, as entire functions on the connected space `V` have no zero divisors
  have hfg : f * g ≠ 0 := fun h ↦ by
    have h_or := AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero
      (fun _ _ ↦ hf'.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem)
      (fun _ _ ↦ hg'.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem)
      isPreconnected_univ isOpen_univ fun z _ ↦ congrFun h z
    rw [eqOn_univ, eqOn_univ] at h_or
    exact h_or.elim hf0 hg0
  rw [thetaNorm_one_eq_one hf'.continuous hf0, thetaNorm_one_eq_one hg'.continuous hg0,
    thetaNorm_one_eq_one (hf'.mul hg').continuous hfg, one_mul]

/-- **Good reduction at the trivial valuation.** A datum of ample type for a full lattice has good
reduction at the trivial valuation of `ℂ` with every level `r ≥ 2`. -/
theorem IsAmpleType.hasGoodReduction_one {D : AppellHumbertData L} (hD : D.IsAmpleType) {r : ℕ}
    (hr : 1 < r) : D.HasGoodReduction 1 r where
  toIsAmpleType := hD
  -- the index of `L` in its dual multiplies the dual into `L`
  exists_val_eq_one_nsmul_mem := ⟨_, Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr
      (D.riemannForm.relIndex_dualSubmodule_ne_zero hD.isPositive.nondegenerate L
        D.le_dualSubmodule)),
    fun _ ha ↦ L.toAddSubgroup.nsmul_relIndex_mem
      (K := (D.riemannForm.dualSubmodule L).toAddSubgroup) ha⟩
  val_level_eq_one := Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  one_lt_level := hr
  hasMultiplicativeThetaNorm := hasMultiplicativeThetaNorm_one

end TauCeti.AppellHumbertData
