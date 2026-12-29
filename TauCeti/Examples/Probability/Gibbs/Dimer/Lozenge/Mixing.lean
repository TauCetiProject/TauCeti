/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Mixing
public import TauCeti.Examples.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic
import TauCeti.Dynamics.Ergodic.Action.Mixing.Dirac

/-!
# Checks for the mixing of lozenge measures

* For the type-3 lozenges (direction `2`) at `0` and at `d ≠ 0`, the covariance under `μ^w` is
  `−w₃² G_w(d) G_w(−d)`, which tends to `0` as `d → ∞`.
* The point masses at the three frozen tilings are mixing along every filter.
* The average `ν₃ = (δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` is not mixing: the event `{M₁}` has mass `1/3`
  and `ν₃({M₁} ∩ τ_d {M₁}) = 1/3 ≠ 1/9` for every `d`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace TauCeti.Examples.LozengeMixing

open LozengeFrozen

section Liquid

variable {w : Fin 3 → ℝ}

/-- The probability of the type-3 lozenge at `v` under `μ^w`. -/
private theorem lozengeLiquidMeasure_real_setOf_two (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    (v : ℤ × ℤ) :
    (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ω ⟨v, 2⟩ = true} =
      w 2 * (lozengeKernel (w 0) (w 1) (w 2) 0).re := by
  have h := lozengeLiquidMeasure_real_setOf_apply_eq hw ⟨v, 2⟩
  simp only [TriEdge.blackFace_mk, TriEdge.whiteFace_mk, Fin.reduceEq, ↓reduceIte, sub_self] at h
  rw [← Complex.ofReal_re (Measure.real _ _), h, Complex.re_ofReal_mul]

/-- **The covariance of two type-3 lozenges** at `0` and `d ≠ 0` under `μ^w` is
`−w₃² G_w(d) G_w(−d)`. -/
theorem covariance_two (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {d : ℤ × ℤ} (hd : d ≠ 0) :
    (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real
        {ω | ω ⟨0, 2⟩ = true ∧ ω ⟨d, 2⟩ = true} -
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ω ⟨0, 2⟩ = true} *
        (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ω ⟨d, 2⟩ = true} =
      -(w 2) ^ 2 * (lozengeKernel (w 0) (w 1) (w 2) d).re *
        (lozengeKernel (w 0) (w 1) (w 2) (-d)).re := by
  have hinj {e e' : TriEdge} (hne : e ≠ e') : Function.Injective ![e, e'] := by
    simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using hne
  have h := lozengeLiquidMeasure_real_setOf_forall_eq_re hw
    (hinj (e := ⟨0, 2⟩) (e' := ⟨d, 2⟩) fun h => hd (congrArg TriEdge.v h).symm)
  simp only [Fin.forall_fin_two, Fin.prod_univ_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, TriEdge.blackFace_mk, TriEdge.whiteFace_mk,
    Fin.reduceEq, ↓reduceIte, sub_self, sub_zero, zero_sub] at h
  rw [h, lozengeLiquidMeasure_real_setOf_two hw 0, lozengeLiquidMeasure_real_setOf_two hw d]
  ring

end Liquid

/-- The point masses at the frozen tilings are mixing along every filter. -/
theorem addMixingAlong_dirac_frozen (k : Fin 3) (l : Filter (ℤ × ℤ)) :
    AddMixingAlong (ℤ × ℤ) (TriEdge → Bool) (Measure.dirac (frozen k)) l :=
  addMixingAlong_dirac _ l

/-- `ν₃({M₁}) = 1/3`. -/
theorem frozenAverage_real_singleton : frozenAverage.real {frozen 0} = 1 / 3 := by
  have h₁ : frozen 1 ≠ frozen 0 := decide_k_eq_injective.ne (by decide)
  have h₂ : frozen 2 ≠ frozen 0 := decide_k_eq_injective.ne (by decide)
  have h : frozenAverage {frozen 0} = 3⁻¹ := by
    simp only [frozenAverage_def, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_mem (mem_singleton (frozen 0)),
      indicator_of_notMem (notMem_singleton_iff.2 h₁),
      indicator_of_notMem (notMem_singleton_iff.2 h₂), Pi.one_apply, add_zero, mul_one]
  rw [measureReal_def, h]
  norm_num

/-- `ν₃({M₁} ∩ τ_d {M₁}) = 1/3` for every `d`, since `M₁` is fixed by the translations. -/
theorem frozenAverage_real_singleton_inter_vadd (d : ℤ × ℤ) :
    frozenAverage.real ({frozen 0} ∩ (d +ᵥ ({frozen 0} : Set (TriEdge → Bool)))) = 1 / 3 := by
  rw [vadd_set_singleton, vadd_decide_k_eq, inter_self, frozenAverage_real_singleton]

/-- **`ν₃` is not mixing** as `d → ∞`: the correlations of `{M₁}` with its translates are `1/3`,
not `1/9`. -/
theorem not_addMixingAlong_frozenAverage :
    ¬AddMixingAlong (ℤ × ℤ) (TriEdge → Bool) frozenAverage cofinite := by
  intro h
  have h' := h.tendsto (measurableSet_singleton (frozen 0)) (measurableSet_singleton (frozen 0))
  have hc (d : ℤ × ℤ) :
      frozenAverage.real ({frozen 0} ∩ (d +ᵥ ·) ⁻¹' {frozen 0}) = 1 / 3 := by
    rw [preimage_vadd_singleton_decide_k_eq d 0, inter_self, frozenAverage_real_singleton]
  rw [frozenAverage_real_singleton] at h'
  have := tendsto_nhds_unique (h'.congr hc) tendsto_const_nhds
  norm_num at this

end TauCeti.Examples.LozengeMixing
