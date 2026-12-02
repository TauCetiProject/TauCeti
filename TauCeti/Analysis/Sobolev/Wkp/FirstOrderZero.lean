/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.Sobolev.Wkp.Compactness

/-!
# The space `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`

The functions of `W^{k+1,p}(Ω)` whose first-order part lies in `W^{1,p}_0(Ω)` form a closed
subspace, the space on which the Dirichlet problem for a second-order operator is posed (for
`k = 1`). This file names it and proves the two functional-analytic steps of the `W^{2,p}` theory
that take place on it. No boundedness or boundary regularity of `Ω` is assumed.

## Main declarations

* `TauCeti.Wkp.firstOrderW1p0Submodule`: the closed subspace `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` of
  `W^{k+1,p}(Ω)`, a Banach space.
* `TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`:
  **Peetre's argument**: if the value map `W^{2,p}(Ω) → Lᵖ(Ω)` is compact, an operator
  `T : W^{2,p}(Ω) → Y` with `‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` is bounded below there.
* `TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`:
  **the method of continuity** on `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`: if every operator on the segment
  from `T₀` to `T₁` is bounded below there and `T₀` maps it onto `Y`, then `T₁ u = f` has exactly
  one solution there.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and the proof of Lemma 9.17.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {U : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (mu U p) in
/-- **The space `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`**: the functions of `W^{k+1,p}(Ω)` whose first-order
part lies in `W^{1,p}_0(Ω)`, the Sobolev form of zero boundary values for the Dirichlet problem of
order two. -/
def firstOrderW1p0Submodule (k : ℕ) : Submodule ℝ (Wkp mu U p (k + 1)) :=
  (w1p0Submodule mu U p).toSubmodule.comap (firstOrderL k).toLinearMap

/-- A function lies in `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` exactly when its first-order part lies in
`W^{1,p}_0(Ω)`. -/
theorem mem_firstOrderW1p0Submodule {k : ℕ} {u : Wkp mu U p (k + 1)} :
    u ∈ firstOrderW1p0Submodule mu U p k ↔ firstOrder k u ∈ w1p0Submodule mu U p := by
  rw [firstOrderW1p0Submodule, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    firstOrderL_apply, ClosedSubmodule.mem_toSubmodule_iff]

variable (mu U p) in
/-- `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` is closed in `W^{k+1,p}(Ω)`. -/
theorem isClosed_firstOrderW1p0Submodule (k : ℕ) :
    IsClosed (firstOrderW1p0Submodule mu U p k : Set (Wkp mu U p (k + 1))) :=
  (w1p0Submodule mu U p).isClosed.preimage (firstOrderL k).continuous

instance (k : ℕ) : CompleteSpace (firstOrderW1p0Submodule mu U p k) :=
  (isClosed_firstOrderW1p0Submodule mu U p k).completeSpace_coe

/-- **Peetre's argument on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, from compactness.** If the value map
`W^{2,p}(Ω) → Lᵖ(Ω)` is compact, an operator `T : W^{2,p}(Ω) → Y` into a normed space with
`‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on functions with zero boundary values is bounded
below there. Compactness of `W^{2,p}(Ω) → W^{1,p}(Ω)` implies it
(`TauCeti.Wkp.isCompactOperator_valueL_of_isCompactOperator_lowerOrderL`). -/
theorem exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator
    (hK : IsCompactOperator (valueL (mu := mu) (Omega := U) (p := p) 2))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Wkp mu U p 2 →L[ℝ] Y) {D : ℝ}
    (hest : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → ‖u‖ ≤ D * (‖T u‖ + ‖value 2 u‖))
    (hinj : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → T u = 0 → u = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → κ * ‖u‖ ≤ ‖T u‖ := by
  set M := firstOrderW1p0Submodule mu U p 1
  -- On `M`, `‖u‖ ≤ D' ‖T u‖ + ‖K u‖` with `K = D' • valueL 2` compact, `D' = max D 0`.
  have hK : IsCompactOperator ((max D 0 • valueL 2).comp M.subtypeL) :=
    (hK.smul (max D 0)).comp_clm _
  have hbound : ∀ w : M,
      ‖w‖ ≤ max D 0 * ‖T.comp M.subtypeL w‖ + ‖(max D 0 • valueL 2).comp M.subtypeL w‖ :=
    fun w => by
      have hn := mul_le_mul_of_nonneg_right (le_max_left D 0) (add_nonneg (norm_nonneg (T w))
        (norm_nonneg (value 2 (w : Wkp mu U p 2))))
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, smul_apply,
        valueL_apply 2 (w : Wkp mu U p 2), norm_smul, Real.norm_of_nonneg (le_max_right D 0),
        ← Submodule.norm_coe]
      linarith [hest w (mem_firstOrderW1p0Submodule.1 w.property)]
  have hker : Disjoint (T.comp M.subtypeL).ker ⊤ := by
    rw [disjoint_top, LinearMap.ker_eq_bot']
    intro w hw
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] at hw
    exact Subtype.ext (hinj w (mem_firstOrderW1p0Submodule.1 w.property) hw)
  obtain ⟨κ, hκ, hκb⟩ := (T.comp M.subtypeL).exists_pos_mul_norm_le_of_compact_estimate hK hbound
    isClosed_univ hker
  refine ⟨κ, hκ, fun u hu0 => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe]
    using hκb ⟨u, mem_firstOrderW1p0Submodule.2 hu0⟩ trivial

/-- **The method of continuity on `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`** (Gilbarg–Trudinger,
Theorem 5.2). Let `T₀, T₁ : W^{k+1,p}(Ω) → Y` be bounded operators such that each
`T_t = (1 - t) T₀ + t T₁`, `t ∈ [0, 1]`, is bounded below on the functions whose first-order part
lies in `W^{1,p}_0(Ω)`. If `T₀` maps these functions onto `Y`, then for every `f ∈ Y` exactly one
of them solves `T₁ u = f`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap {k : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T₀ T₁ : Wkp mu U p (k + 1) →L[ℝ] Y}
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ u, firstOrder k u ∈ w1p0Submodule mu U p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hT₀ : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U p ∧ T₀ u = g) (f : Y) :
    ∃! u, firstOrder k u ∈ w1p0Submodule mu U p ∧ T₁ u = f := by
  -- The segment `t ↦ (1 - t) T₀ + t T₁` on the Banach space `M`, with a uniform bound below.
  set M := firstOrderW1p0Submodule mu U p k
  set T : ℝ → M →L[ℝ] Y := fun t => (AffineMap.lineMap T₀ T₁ t).comp M.subtypeL
  have hTc : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hTc.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := hT t ht
      exact ⟨C, fun u => hC u (mem_firstOrderW1p0Submodule.1 u.property)⟩
  -- `T 0 = T₀` is onto, and by the method of continuity so is `T 1 = T₁`.
  have hsurj₀ : Function.Surjective (T 0) := fun g => by
    obtain ⟨u, hu0, hu⟩ := hT₀ g
    exact ⟨⟨u, mem_firstOrderW1p0Submodule.2 hu0⟩, by simpa [T] using hu⟩
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hTc.continuousOn hC
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  have hTu : T₁ u = f := by simpa [T] using hu
  refine ⟨u, ⟨mem_firstOrderW1p0Submodule.1 u.property, hTu⟩, fun v ⟨hv0, hTv⟩ => ?_⟩
  -- Uniqueness: `v - u ∈ M` and `T₁ (v - u) = 0`.
  have h := hC 1 (right_mem_Icc.2 zero_le_one)
    ⟨v - u, M.sub_mem (mem_firstOrderW1p0Submodule.2 hv0) u.property⟩
  simp only [T, AffineMap.lineMap_apply_one, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_sub, hTv, hTu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

end TauCeti.Wkp
