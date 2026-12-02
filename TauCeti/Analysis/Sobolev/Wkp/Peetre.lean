/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Compactness
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# Peetre's argument on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`

If the value map `W^{1,p}(Ω) → Lᵖ(Ω)` is compact, an operator `T : W^{2,p}(Ω) → Y` into a normed
space with `‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on functions with zero boundary values is
bounded below there (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule`). The value map is
compact on a bounded Lipschitz domain (`TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomain`),
where this turns the a priori estimates of the Dirichlet problem with an `Lᵖ` term on the right
into estimates without it, once the problem is uniquely solvable.

The proof works in the Banach space `TauCeti.Wkp.firstOrderW1p0Submodule` of zero boundary values:
there `‖u‖ ≤ D' ‖T u‖ + ‖K u‖` with `K` compact, and an injective operator satisfying such an
estimate is bounded below (`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Wkp

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {U : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Peetre's argument on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`.** If the value map
`W^{1,p}(Ω) → Lᵖ(Ω)` is compact, as on a bounded Lipschitz domain
(`TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith`), an operator
`T : W^{2,p}(Ω) → Y` into a normed space with `‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on
functions with zero boundary values is bounded below there. -/
theorem exists_pos_mul_norm_le_of_mem_w1p0Submodule
    (hK : IsCompactOperator (W1p.valueL (mu := mu) (Omega := U) (p := p)))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Wkp mu U p 2 →L[ℝ] Y) {D : ℝ}
    (hest : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → ‖u‖ ≤ D * (‖T u‖ + ‖value 2 u‖))
    (hinj : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → T u = 0 → u = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → κ * ‖u‖ ≤ ‖T u‖ := by
  -- The Banach space `M` of zero boundary values.
  set M := firstOrderW1p0Submodule mu U p 1
  -- On `M`, `‖u‖ ≤ D' ‖T u‖ + ‖K u‖` with `K = D' • valueL 2` compact, `D' = max D 0`.
  have hKM : IsCompactOperator ((max D 0 • valueL 2).comp M.subtypeL) :=
    ((isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
      (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL hK 1)).smul (max D 0)).comp_clm _
  have hbound : ∀ w : M,
      ‖w‖ ≤ max D 0 * ‖T.comp M.subtypeL w‖ + ‖(max D 0 • valueL 2).comp M.subtypeL w‖ :=
    fun w => by
      have hn := mul_le_mul_of_nonneg_right (le_max_left D 0) (add_nonneg (norm_nonneg (T w))
        (norm_nonneg (value 2 (w : Wkp mu U p 2))))
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        smul_apply, valueL_apply 2 (w : Wkp mu U p 2), norm_smul,
        Real.norm_of_nonneg (le_max_right D 0), ← Submodule.norm_coe]
      linarith [hest w (mem_firstOrderW1p0Submodule.1 w.property)]
  have hker : Disjoint (T.comp M.subtypeL).ker ⊤ := by
    rw [disjoint_top, LinearMap.ker_eq_bot']
    intro w hw
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] at hw
    exact Subtype.ext (hinj w (mem_firstOrderW1p0Submodule.1 w.property) hw)
  obtain ⟨κ, hκ, hκb⟩ := (T.comp M.subtypeL).exists_pos_mul_norm_le_of_compact_estimate hKM hbound
    isClosed_univ hker
  refine ⟨κ, hκ, fun u hu0 => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe]
    using hκb ⟨u, mem_firstOrderW1p0Submodule.2 hu0⟩ trivial

end Wkp

end TauCeti

end
