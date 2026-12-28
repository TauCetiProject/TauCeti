/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution

import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

/-!
# Small oscillation of the functions fixed by a cusp kernel

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G(s) = G_∞(s) × G_f` the adelic unitary group
(`TauCeti.adelicUnitaryGroup`) and `‖v‖ = ∏_w ‖v_w‖` the size of `v ∈ G_∞(s)`
(`TauCeti.infiniteAdelicUnitaryGroup.size`). Let `e` be a cusp kernel (`TauCeti.IsCuspKernel`) for
a left invariant, locally finite measure `μ` on `G_∞(s)`, and `R(e)` right convolution over the
real points (`TauCeti.adelicUnitaryGroup.infiniteConv`).

For every `j : ℕ` and `ε > 0` there is `δ₀ > 0` such that the following holds
(`TauCeti.IsCuspKernel.exists_norm_mul_ofInfinite_sub_le`). If `F` is bounded, measurable and
fixed by `R(e)`, and `‖F(g v)‖ ≤ C ‖v‖ ^ j` for all real `v`, then `‖F(g u) - F(g)‖ ≤ ε C` for
every real `u` whose components at all infinite places are within `δ₀` of the identity. The kernel
`e` is reproduced by a continuous compactly supported `α`, so `F = R(α)R(e)F = R(α)F`
(`TauCeti.adelicUnitaryGroup.infiniteConv_infiniteConv_of_integral_mul_eq`). Translating `α` by `u`
near `1` changes it by little in `L¹(μ)`, and only at points of bounded size
(`TauCeti.adelicUnitaryGroup.norm_infiniteConv_mul_ofInfinite_sub_le_of_ne`).

This is the step that is iterated, with `ε = 1 / 2`, in the proof of the rapid decay of the forms
of a cusp kernel in the cusps: the boxes about `1` are a basis of neighbourhoods
(`TauCeti.infiniteAdelicUnitaryGroup.hasBasis_nhds_one_norm_proj_sub_one_le`), and conjugating
by `z` enlarges them by at most `‖z‖ ^ 2`
(`TauCeti.infiniteAdelicUnitaryGroup.norm_proj_conj_sub_one_le`).

## Main results

* `TauCeti.IsCuspKernel.exists_norm_mul_ofInfinite_sub_le`: small oscillation of the
  functions fixed by a cusp kernel that grow at most like `C ‖v‖ ^ j`.

## Provenance

`New.exists_norm_sub_le_half` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There `δ₀` bounds the distance to `1` in the product of the
complex unitary groups and `F` is continuous; here it bounds the operator norms of `u_w - 1` at
all infinite places, `F` need only be measurable, and the measure is a parameter.
-/

public section

open MeasureTheory Filter Topology NumberField
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E s)]
  [BorelSpace (adelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsMulLeftInvariant]

open infiniteAdelicUnitaryGroup adelicUnitaryGroup

/-- **Small oscillation.** For a cusp kernel `e`, `j : ℕ` and `ε > 0` there is `δ₀ > 0` with the
following property. If `F` is bounded, measurable and fixed by `R(e)`, and `‖F(g v)‖ ≤ C ‖v‖ ^ j`
for all real `v`, with `‖v‖` the size, then `‖F(g u) - F(g)‖ ≤ ε C` for every real `u` whose
components at all infinite places are within `δ₀` of the identity. -/
theorem IsCuspKernel.exists_norm_mul_ofInfinite_sub_le [Nonempty ι] {B : ℕ}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e) (j : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (F : adelicUnitaryGroup E s → ℂ) (T C : ℝ)
      (g : adelicUnitaryGroup E s) (u : infiniteAdelicUnitaryGroup E s), Measurable F →
      (∀ x, ‖F x‖ ≤ T) → infiniteConv μ e F = F →
      (∀ v, ‖F (g * ofInfinite E s v)‖ ≤ C * size v ^ j) →
      (∀ w, ‖((proj s w u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ₀) →
      ‖F (g * ofInfinite E s u) - F g‖ ≤ ε * C := by
  -- `α` reproduces `e`, so `F = R(α) F`. The size is at most `c` on the support of `α`, and near
  -- `1` translation moves `α` by less than `ε (2 c) ^ (-j)` in `L¹`.
  have := he.isLocallyFiniteMeasure
  obtain ⟨α, hα⟩ := he.exists_integral_mul_eq
  have hαi : Integrable α μ := α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport
  obtain ⟨c, one_le_c, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ y ∈ size '' tsupport α, y ≤ c :=
    (α.hasCompactSupport.isCompact.image continuous_size).isBounded.bddAbove.exists_ge 1
  have hε' : 0 < ε * ((2 * c) ^ j)⁻¹ := by positivity
  have hU : {u : infiniteAdelicUnitaryGroup E s | size u < 2 ∧
      ∫ x, ‖α (u⁻¹ * x) - α x‖ ∂μ < ε * ((2 * c) ^ j)⁻¹} ∈ 𝓝 1 :=
    ((continuous_size.tendsto 1).eventually (gt_mem_nhds (by rw [size_one]; norm_num))).and
      (hαi.tendsto_integral_norm_comp_inv_mul_sub.eventually (gt_mem_nhds hε'))
  obtain ⟨δ₀, hδ₀, hδU⟩ := hasBasis_nhds_one_norm_proj_sub_one_le.mem_iff.mp hU
  refine ⟨δ₀, hδ₀, fun F T C g u hF hT hfix hgrowth hu ↦ ?_⟩
  obtain ⟨hu2, huα⟩ := hδU hu
  have hC : 0 ≤ C := by
    simpa [size_one] using (norm_nonneg _).trans (hgrowth 1)
  have hfixα : infiniteConv μ α F = F := by
    funext x
    have := infiniteConv_infiniteConv_of_integral_mul_eq hαi he.integrable hα hF hT x
    rwa [hfix] at this
  -- Where `α (u⁻¹ v) ≠ α v`, `v` or `u⁻¹ v` is in the support of `α`, so `‖v‖ ≤ 2 c`.
  have hle (v : infiniteAdelicUnitaryGroup E s) (hv : α (u⁻¹ * v) ≠ α v) :
      ‖F (g * ofInfinite E s v)‖ ≤ C * (2 * c) ^ j := by
    refine (hgrowth v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg v) ?_ j) hC)
    rcases hv.ne_or_ne 0 with h | h
    · calc size v = size (u * (u⁻¹ * v)) := by rw [mul_inv_cancel_left]
        _ ≤ size u * size (u⁻¹ * v) := size_mul_le _ _
        _ ≤ 2 * c := mul_le_mul hu2.le (hc _ ⟨_, subset_tsupport _ h, rfl⟩) (size_nonneg _)
            zero_le_two
    · exact (hc _ ⟨_, subset_tsupport _ h, rfl⟩).trans
        (le_mul_of_one_le_left (by linarith) one_le_two)
  calc ‖F (g * ofInfinite E s u) - F g‖ =
        ‖infiniteConv μ α F (g * ofInfinite E s u) - infiniteConv μ α F g‖ := by rw [hfixα]
    _ ≤ (∫ x, ‖α (u⁻¹ * x) - α x‖ ∂μ) * (C * (2 * c) ^ j) :=
        norm_infiniteConv_mul_ofInfinite_sub_le_of_ne hαi hF hT g u hle
    _ ≤ ε * ((2 * c) ^ j)⁻¹ * (C * (2 * c) ^ j) := by gcongr
    _ = ε * C := by field_simp

end TauCeti
