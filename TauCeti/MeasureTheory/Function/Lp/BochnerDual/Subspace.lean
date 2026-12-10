/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Bochner duality with a norming subspace of the dual

If a linear subspace `Y` of `X⋆` norms `X`, its Bochner space `L^q(μ; Y)` norms
`Lᵖ(μ; X)` for conjugate exponents. This holds for arbitrary measures when `p < ∞`,
and for all conjugate exponents on a σ-finite measure space. Closedness of `Y` is
not needed for the norming statement.

We use `Y.lp q μ`, the ambient `L^q` classes with values in `Y` almost everywhere,
which is already isometrically identified with `L^q(μ; Y)` by `Submodule.lpEquiv`.
The pairing is the restriction of `TauCeti.bochnerDualMap` along its subtype inclusion.
On σ-finite measures its isometry follows by composing
`TauCeti.isometry_bochnerDualMap` with `isometry_subtypeVal`. When `Y` is closed,
`Submodule.isClosed_lp` makes this a complete domain, so its image is closed as well.
The results here establish that this restricted image is norming.
Equivalently, flipping the restricted pairing embeds `Lᵖ(μ; X)` isometrically into
the dual of `Y.lp q μ` (`TauCeti.norm_flip_bochnerDualMap_comp_subtypeL`).

The norm bounds are reduced to the existing simple-function norming theorems,
which allow tests from a prescribed norming subspace. Thus no separability or
completeness of `X`, or separability of `Y`, is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, Proposition 1.3.1 and Corollary 1.3.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- A bound on the pairing with the Bochner subspace applies to every integrable simple
function with values in that subspace. -/
private theorem enorm_integral_apply_le_of_submodule_pairing_bound (f : Lp X p μ) {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ g : Y.lp q μ,
      ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤ C * ‖g‖)
    (g : SimpleFunc S (StrongDual 𝕜 X)) (hgY : ∀ s, g s ∈ Y) (hg : Integrable g μ) :
    ‖∫ s, g s (f s) ∂μ‖ₑ ≤ ENNReal.ofReal C * eLpNorm g q μ := by
  have hgm : MemLp g q μ :=
    SimpleFunc.memLp_of_finite_measure_preimage q (SimpleFunc.integrable_iff.1 hg)
  have hmem : hgm.toLp g ∈ Y.lp q μ :=
    (Y.mem_lp_iff _).2 (hgm.coeFn_toLp.mono fun s hs ↦ hs ▸ hgY s)
  have hb := ENNReal.ofReal_le_ofReal (hbound ⟨hgm.toLp g, hmem⟩)
  simp only [← Submodule.norm_coe] at hb
  simp only [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_toLp] at hb
  rwa [bochnerDualMap_apply_of_ae_eq hgm.coeFn_toLp .rfl] at hb

/-- A norming linear subspace of `X⋆` gives a norming Bochner subspace at every finite
exponent `p`, for an arbitrary measure. The tests are the ambient `L^q` classes taking
values in the subspace almost everywhere; equivalently they are `L^q(μ; Y)`. -/
theorem norm_le_of_submodule_dual_pairing_bound_of_ne_top
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (hp : p ≠ ∞) (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Y.lp q μ,
      ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  have hnorm := (Lp.memLp f).eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top
    hY (q' := q) hp (enorm_integral_apply_le_of_submodule_pairing_bound f hC hbound)
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm

/-- On a σ-finite measure space a norming linear subspace of `X⋆` gives a norming
Bochner subspace for every conjugate pair, including `p = ∞`. -/
theorem norm_le_of_submodule_dual_pairing_bound [SigmaFinite μ]
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Y.lp q μ,
      ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  have hnorm := (Lp.aestronglyMeasurable f).eLpNorm_le_of_forall_enorm_integral_apply_le
    hY (q := p) (q' := q) (enorm_integral_apply_le_of_submodule_pairing_bound f hC hbound)
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm

/-- Restricting the Bochner pairing to a norming subspace of the dual gives an isometric
embedding of `Lᵖ(μ; X)` into the dual of that subspace's `L^q` space. At `p = ∞` the measure
is assumed σ-finite; for finite `p` it is arbitrary. -/
@[simp]
theorem norm_flip_bochnerDualMap_comp_subtypeL
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (hμ : p ≠ ∞ ∨ SigmaFinite μ) (f : Lp X p μ) :
    ‖((bochnerDualMap 𝕜 X μ p q).comp (Y.lp q μ).subtypeL).flip f‖ = ‖f‖ := by
  let T : Lp X p μ →L[𝕜] StrongDual 𝕜 (Y.lp q μ) :=
    ((bochnerDualMap 𝕜 X μ p q).comp (Y.lp q μ).subtypeL).flip
  have hT (g : Y.lp q μ) :
      T f g = bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f := by
    simp only [T, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
  have hbound (g : Y.lp q μ) :
      ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤ ‖T f‖ * ‖g‖ := by
    rw [← hT]
    exact (T f).le_opNorm g
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound (T f) (norm_nonneg f) fun g ↦ ?_) ?_
  · rw [hT]
    calc
      ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤
          ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ)‖ * ‖f‖ :=
        (bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ)).le_opNorm f
      _ ≤ ‖(g : Lp (StrongDual 𝕜 X) q μ)‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_right (norm_bochnerDualMap_apply_le _) (norm_nonneg f)
      _ = ‖f‖ * ‖g‖ := by rw [Submodule.norm_coe, mul_comm]
  · rcases hμ with hp | hμ
    · exact norm_le_of_submodule_dual_pairing_bound_of_ne_top hY hp f (norm_nonneg (T f)) hbound
    · exact norm_le_of_submodule_dual_pairing_bound hY f (norm_nonneg (T f)) hbound

end TauCeti
