/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Continuous linear functionals on sequence `ℓ²`

Every continuous linear functional on `ℓ²(α, 𝕜)` vanishes on the coordinate vectors
`lp.single 2 t 1` outside a countable set of indices, hence almost everywhere with respect to any
measure assigning zero mass to singletons (`StrongDual.comp_lpSingle_ae_eq_zero`).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace StrongDual

/-- Every continuous linear functional on `ℓ²(α, 𝕜)` vanishes almost everywhere relative to any
null-singleton measure when composed with `t ↦ lp.single 2 t 1`. -/
theorem comp_lpSingle_ae_eq_zero
    {α 𝕜 : Type*} [RCLike 𝕜] [DecidableEq α] [MeasurableSpace α]
    (ℓ : StrongDual 𝕜 (lp (fun _ : α => 𝕜) 2))
    (μ : Measure α := by volume_tac) [NullSingletonClass μ] :
    (fun t : α => ℓ (lp.single 2 t (1 : 𝕜))) =ᵐ[μ] 0 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hcnt : {t : α | ℓ (lp.single 2 t (1 : 𝕜)) ≠ 0}.Countable :=
    (ℓ.memℓp_lp_single (p := 2) (q := 2)).countable_dsupport ENNReal.ofNat_ne_top
  filter_upwards [compl_mem_ae_iff.2 (hcnt.measure_zero μ)] with t ht
  exact not_not.1 ht

end StrongDual
