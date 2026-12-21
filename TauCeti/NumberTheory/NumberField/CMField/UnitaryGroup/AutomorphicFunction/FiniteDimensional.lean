/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum

import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion

/-!
# Forms of a type at a level are finite in number

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, let `μ` be a left invariant, locally finite measure on
`G_∞(s)` and `e` an integrable function on `G_∞(s)`. Right convolution over the real points
`R(e)F(g) = ∫ e(z) F(g (z, 1)) dμ(z)` is uniformly equicontinuous on the bounded measurable
functions of a given level `K ⊆ G_f` with a given bound.

Godement's argument then shows that the space `𝒜(V, e, K)` of forms of type `e` and level `K` is
finite-dimensional as soon as its forms decay uniformly in the cusp: if
`‖F g‖ · ht_V(g) ≤ ‖F‖ · R` for every form `F` of type `e` and level `K`, then a form takes values
of more than half its sup norm only at height at most `2R`, that is (Mahler's criterion) on `Γ_V C`
for a compact `C`. Covering `C` by finitely many translates of a neighbourhood of `1` on which
every such form varies by at most half its sup norm, a form vanishing at finitely many points has
sup norm at most half its sup norm, so it is zero. For a definite space the height is one, so the
decay holds with `R = 1`.

## Main results

* `TauCeti.adelicUnitaryGroup.eventually_norm_infiniteConv_sub_le`: uniform equicontinuity of
  `R(k)F` over the bounded measurable `F` of level `K`.
* `TauCeti.FramedHermitianSpace.finiteDimensional_formsOfTypeOfLevel_of_decay`: `𝒜(V, e, K)` is
  finite-dimensional when its forms decay uniformly in the cusp.
* `TauCeti.FramedHermitianSpace.finiteDimensional_formsOfTypeOfLevel_of_definite`: `𝒜(V, e, K)`
  is finite-dimensional for a definite space.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean`, declarations
`New.eventually_norm_realConv_sub_le` and `New.Space.finite_levelSpace`. There the decay of forms
is proved for a cusp kernel; here it is a hypothesis.
-/

public section

noncomputable section

open MeasureTheory Filter Topology NumberField

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}

variable [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]

namespace adelicUnitaryGroup

/-- **Uniform equicontinuity of right convolution over the real points.** For integrable `k`, an
open subgroup `K` of `G_f` and `ε > 0`, for all `z` close enough to `1`, every measurable `F` of
level `K` bounded by `C` satisfies `‖R(k)F(g z) - R(k)F(g)‖ ≤ ε C` for all `g`. -/
theorem eventually_norm_infiniteConv_sub_le [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Integrable k μ) (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 1, ∀ (F : adelicUnitaryGroup E s → ℂ) (C : ℝ), Measurable F →
      (∀ g, ‖F g‖ ≤ C) → (∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) →
      ∀ g, ‖infiniteConv μ k F (g * z) - infiniteConv μ k F g‖ ≤ ε * C := by
  -- Near `1`, `z = (1, a) (u, 1)` with `a ∈ K`, which drops out, and `u` close to `1`.
  have hu := (hk.tendsto_integral_norm_comp_inv_mul_sub.comp
    (by simpa using (continuous_infinitePart (E := E) s).tendsto 1)).eventually (gt_mem_nhds hε)
  filter_upwards [hu, (continuous_finitePart (E := E) s).continuousAt.preimage_mem_nhds
    (by simpa using K.mem_nhds_one)] with z hzu hz F C hF hC hK g
  have hsplit : g * z = g * ofInfinite E s (infinitePart E s z) * ofFinite E s (finitePart E s z) :=
    by rw [mul_assoc, ofInfinite_mul_ofFinite, ofFinite_finitePart_mul_ofInfinite_infinitePart]
  rw [hsplit, infiniteConv_mul_ofFinite_eq_of_forall hK _ hz]
  exact (norm_infiniteConv_mul_ofInfinite_sub_le hk hF hC g _).trans
    (mul_le_mul_of_nonneg_right hzu.le ((norm_nonneg _).trans (hC 1)))

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **Forms of a type at a level are finite in number, given their decay.** Let `e` be integrable
and `K` an open subgroup of `G_f`. If there is `R` with `‖F g‖ · ht_V(g) ≤ ‖F‖ · R` for every form
`F` of type `e` and level `K` and every `g`, then the forms of type `e` and level `K` make up a
finite-dimensional space. -/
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
    have hFC g : ‖F g‖ ≤ ‖F‖ := by
      rw [← Submodule.norm_coe]
      exact F.val.norm_coe_le_norm g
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
    have h0 : ‖F‖ ≤ 0 := by
      have := (F.val.norm_le (by positivity)).2 fun g ↦ hhalf g
      rw [Submodule.norm_coe] at this
      linarith
    exact norm_le_zero_iff.1 h0
  -- So evaluation at these points is injective.
  let ev : V.formsOfTypeOfLevel μ e K →ₗ[ℂ] t → ℂ :=
    { toFun F a := F.val (a : adelicUnitaryGroup E s)⁻¹
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine Module.Finite.of_injective ev fun F₁ F₂ hF ↦ Subtype.ext (sub_eq_zero.1
    (key _ (sub_mem F₁.property F₂.property) fun a ha ↦ ?_))
  rw [AddSubgroupClass.coe_sub, sub_apply, sub_eq_zero]
  exact congrFun hF ⟨a, ha⟩

/-- **Forms of a type at a level on a definite space are finite in number.** For a space of signs
`(1, …, 1)`, an integrable `e` and an open subgroup `K` of `G_f`, the forms of type `e` and level
`K` make up a finite-dimensional space. -/
theorem finiteDimensional_formsOfTypeOfLevel_of_definite
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))]
    {μ : Measure (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))} [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] {e : infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ) → ℂ}
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (he : Integrable e μ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :
    FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K) :=
  V.finiteDimensional_formsOfTypeOfLevel_of_decay he K 1 fun F _ g ↦ by
    -- The height is the reciprocal first minimum of a definite space, so it is one.
    rw [height_def, firstMinimum_eq_one_of_definite, inv_one, mul_one, mul_one,
      ← Submodule.norm_coe]
    exact F.val.norm_coe_le_norm g

end FramedHermitianSpace

end TauCeti
