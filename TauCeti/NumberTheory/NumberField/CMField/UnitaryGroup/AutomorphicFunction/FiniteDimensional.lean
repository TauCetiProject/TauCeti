/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum

import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion

/-!
# Forms of a type at a level span a finite-dimensional space

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, let `μ` be a left invariant, locally finite measure on
`G_∞(s)`, `e` an integrable function on `G_∞(s)` and `K` an open subgroup of `G_f`. Godement's
argument shows that the forms of a type at a level make up a finite-dimensional space when they
decay uniformly in the cusp; for a definite space, one whose signs are all equal, the height is
one.

## Main results

* `TauCeti.FramedHermitianSpace.finiteDimensional_formsOfTypeOfLevel_of_decay`: `𝒜(V, e, K)` is
  finite-dimensional when its forms decay uniformly in the cusp.
* `TauCeti.FramedHermitianSpace.finiteDimensional_formsOfTypeOfLevel_of_definite`: `𝒜(V, e, K)`
  is finite-dimensional for a definite space, one of signs `(1, …, 1)` or `(-1, …, -1)`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean`, declaration `New.Space.finite_levelSpace`.
There the decay of forms is proved for a cusp kernel; here it is a hypothesis.
-/

public section

noncomputable section

open MeasureTheory Filter Topology NumberField

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

namespace FramedHermitianSpace

open adelicUnitaryGroup

section Decay

variable {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **Forms of a type at a level make up a finite-dimensional space, given their decay.** Let `e`
be integrable and `K` an open subgroup of `G_f`. If there is `R` with `‖F g‖ · ht_V(g) ≤ ‖F‖ · R`
for every form `F` of type `e` and level `K` and every `g`, then the forms of type `e` and level `K`
make up a finite-dimensional space. -/
theorem finiteDimensional_formsOfTypeOfLevel_of_decay (V : FramedHermitianSpace E s)
    (he : Integrable e μ) (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (R : ℝ)
    (h : ∀ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, ‖F g‖ * V.height g ≤ ‖F‖ * R) :
    FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K) := by
  borelize ↥(adelicUnitaryGroup E s)
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_setOf_height_le_subset_rationalPoints_mul (2 * R)
  have hU := eventually_norm_infiniteConv_sub_le he K one_half_pos (μ := μ)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates hC
    ⟨1, mem_interior_iff_mem_nhds.2 hU⟩
  -- A form vanishing at the points `a⁻¹`, `a ∈ t`, is zero.
  have key (F : V.BoundedAutomorphicFunction) (hF : F ∈ V.formsOfTypeOfLevel μ e K)
      (hev : ∀ a ∈ t, F a⁻¹ = 0) : F = 0 := by
    have hFe := (mem_formsOfType_iff F).1 ((mem_formsOfTypeOfLevel_iff _ F).1 hF).1 he
    have hFK := ((mem_formsOfTypeOfLevel_iff _ F).1 hF).2
    have hFC g : ‖F g‖ ≤ ‖F‖ := F.val.norm_coe_le_norm g
    -- A form exceeds half its sup norm only at height at most `2 R`, so near some `a⁻¹`.
    have hhalf g : ‖F g‖ ≤ 1 / 2 * ‖F‖ := by
      by_contra! hg
      have hht : V.height g ≤ 2 * R := by nlinarith [V.height_pos g, h F hF g, hFC g]
      obtain ⟨γ, hγ, c, hc, rfl⟩ := hΓC hht
      obtain ⟨a, ha, hac⟩ := Set.mem_iUnion₂.1 (ht hc)
      have hnear := hac F ‖F‖ F.continuous.measurable hFC hFK (a⁻¹ : adelicUnitaryGroup E s)
      rw [hFe, hFe, inv_mul_cancel_left, hev a ha, sub_zero] at hnear
      rw [F.rationalPoint_mul hγ] at hg
      exact hg.not_ge hnear
    have : ‖F‖ ≤ 1 / 2 * ‖F‖ := (F.val.norm_le (by positivity)).2 hhalf
    exact norm_le_zero_iff.1 (by linarith)
  -- So evaluation at these points is injective.
  let ev : V.formsOfTypeOfLevel μ e K →ₗ[ℂ] t → ℂ :=
    { toFun F a := F.val (a : adelicUnitaryGroup E s)⁻¹
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact .of_injective ev (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun F (hF : ev F = 0) ↦
    Submodule.coe_eq_zero.1 (key F F.property fun a ha ↦ congrFun hF ⟨a, ha⟩)))

end Decay

/-- **Forms of a type at a level on a definite space make up a finite-dimensional space.** For a
space whose signs are all equal, that is `(1, …, 1)` or `(-1, …, -1)`, an integrable `e` and an
open subgroup `K` of `G_f`, the forms of type `e` and level `K` make up a finite-dimensional
space. -/
theorem finiteDimensional_formsOfTypeOfLevel_of_definite {s : ι → ℤˣ}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (V : FramedHermitianSpace E s) {u : ℤˣ} (hs : ∀ i, s i = u) (he : Integrable e μ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :
    FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K) :=
  V.finiteDimensional_formsOfTypeOfLevel_of_decay he K 1 fun F _ g ↦ by
    -- The height is the reciprocal first minimum of a definite space, so it is one.
    rw [height_def, firstMinimum_eq_one_of_forall_eq _ hs, inv_one, mul_one, mul_one]
    exact F.val.norm_coe_le_norm g

end FramedHermitianSpace

end TauCeti
