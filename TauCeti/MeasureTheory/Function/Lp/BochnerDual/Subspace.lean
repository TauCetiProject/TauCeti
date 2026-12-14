/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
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

On an arbitrary measure space the same holds at the support-restricted infinity endpoint:
`L¹(μ; Y)` norms `L∞_σ(μ; X) = TauCeti.linftySigma 𝕜 X μ`, and the `Y`-valued classes of
`L∞_σ(μ; X⋆)` norm `L¹(μ; X)`. Flipping the restricted pairings again gives isometric
embeddings into the corresponding duals. These endpoint statements follow those of the closed
Tau Ceti PR [#55120](https://github.com/TauCetiProject/TauCeti/pull/55120) by MatyMal.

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

/-- A bound on the pairing of `f` with the class of an `L^q` function `g` is a bound on the
integral pairing of `f` with `g`. -/
private theorem enorm_integral_apply_le_of_pairing_bound (f : Lp X p μ)
    {g : S → StrongDual 𝕜 X} (hg : MemLp g q μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ‖bochnerDualMap 𝕜 X μ p q (hg.toLp g) f‖ ≤ C * ‖hg.toLp g‖) :
    ‖∫ s, g s (f s) ∂μ‖ₑ ≤ ENNReal.ofReal C * eLpNorm g q μ := by
  have hb := ENNReal.ofReal_le_ofReal hbound
  simp only [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_toLp] at hb
  rwa [bochnerDualMap_apply_of_ae_eq hg.coeFn_toLp .rfl] at hb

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
  exact enorm_integral_apply_le_of_pairing_bound f hgm hC
    (hbound ⟨hgm.toLp g, (Y.toLp_mem_lp_iff hgm).2 (ae_of_all _ hgY)⟩)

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
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hC hnorm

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
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hC hnorm

/-- Restricting the Bochner pairing to any subspace `T` of `L^q(μ; X⋆)` and flipping it gives a
contraction from `Lᵖ(μ; X)` into the dual of `T`. -/
private theorem norm_flip_bochnerDualMap_comp_subtypeL_le
    (T : Submodule 𝕜 (Lp (StrongDual 𝕜 X) q μ)) (f : Lp X p μ) :
    ‖((bochnerDualMap 𝕜 X μ p q).comp T.subtypeL).flip f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g ↦ ?_
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  calc
    ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤
        ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ)‖ * ‖f‖ :=
      (bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ)).le_opNorm f
    _ ≤ ‖(g : Lp (StrongDual 𝕜 X) q μ)‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_bochnerDualMap_apply_le _) (norm_nonneg f)
    _ = ‖f‖ * ‖g‖ := by rw [Submodule.norm_coe, mul_comm]

/-- The pairing of `f` with an element of a subspace `T` of `L^q(μ; X⋆)` is bounded by the norm
of the flipped restricted pairing at `f`. -/
private theorem norm_bochnerDualMap_apply_le_norm_flip_comp_subtypeL
    (T : Submodule 𝕜 (Lp (StrongDual 𝕜 X) q μ)) (f : Lp X p μ) (g : T) :
    ‖bochnerDualMap 𝕜 X μ p q (g : Lp (StrongDual 𝕜 X) q μ) f‖ ≤
      ‖((bochnerDualMap 𝕜 X μ p q).comp T.subtypeL).flip f‖ * ‖g‖ := by
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using
      (((bochnerDualMap 𝕜 X μ p q).comp T.subtypeL).flip f).le_opNorm g

/-- Restricting the Bochner pairing to a norming subspace of the dual gives an isometric
embedding of `Lᵖ(μ; X)` into the dual of that subspace's `L^q` space. At `p = ∞` the measure
is assumed σ-finite; for finite `p` it is arbitrary. -/
@[simp]
theorem norm_flip_bochnerDualMap_comp_subtypeL
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (hμ : p ≠ ∞ ∨ SigmaFinite μ) (f : Lp X p μ) :
    ‖((bochnerDualMap 𝕜 X μ p q).comp (Y.lp q μ).subtypeL).flip f‖ = ‖f‖ := by
  refine le_antisymm (norm_flip_bochnerDualMap_comp_subtypeL_le _ f) ?_
  have hbound := norm_bochnerDualMap_apply_le_norm_flip_comp_subtypeL (Y.lp q μ) f
  rcases hμ with hp | hμ
  · exact norm_le_of_submodule_dual_pairing_bound_of_ne_top hY hp f (by positivity) hbound
  · exact norm_le_of_submodule_dual_pairing_bound hY f (by positivity) hbound

section LinftySigma

/-! ### The support-restricted infinity endpoint

On an arbitrary measure space, `L¹(μ; Y)` need not norm the whole native space `L∞(μ; X)`, but
it norms the support-restricted space `L∞_σ(μ; X) = TauCeti.linftySigma 𝕜 X μ`. Dually, the
`Y`-valued classes of `L∞_σ(μ; X⋆)`, that is `Y.lp ∞ μ ⊓ linftySigma 𝕜 X⋆ μ`, norm `L¹(μ; X)`.
-/

/-- **`L¹(μ; Y)` norms the support-restricted infinity space.** On an arbitrary measure space,
let `Y` be a linear subspace of `X⋆` that norms `X`. For `f` in
`L∞_σ(μ; X) = TauCeti.linftySigma 𝕜 X μ` and a constant `C ≥ 0`, if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖₁`
for every `g ∈ L¹(μ; X⋆)` with values in `Y`, then `‖f‖_∞ ≤ C`. -/
theorem norm_le_of_submodule_dual_pairing_bound_linftySigma
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (f : linftySigma 𝕜 X μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Y.lp 1 μ,
      ‖bochnerDualMap 𝕜 X μ ∞ 1 (g : Lp (StrongDual 𝕜 X) 1 μ) (f : Lp X ∞ μ)‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  have hnorm := (mem_linftySigma_iff.1 f.property).eLpNorm_le_of_forall_enorm_integral_apply_le
    hY (q := ∞) (q' := 1) (enorm_integral_apply_le_of_submodule_pairing_bound _ hC hbound)
  rw [← Submodule.norm_coe, Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hC hnorm

/-- **The `Y`-valued part of `L∞_σ(μ; X⋆)` norms `L¹(μ; X)`.** On an arbitrary measure space,
let `Y` be a linear subspace of `X⋆` that norms `X`. For `f ∈ L¹(μ; X)` and a constant `C ≥ 0`,
if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖_∞` for every `g` in `L∞_σ(μ; X⋆)` with values in `Y`, then
`‖f‖₁ ≤ C`. -/
theorem norm_le_of_linftySigma_submodule_pairing_bound
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (f : Lp X 1 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : ↥(Y.lp ∞ μ ⊓ linftySigma 𝕜 (StrongDual 𝕜 X) μ),
      ‖bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ) f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  have hnorm := (Lp.memLp f).eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY
    (q' := ∞) ENNReal.one_ne_top (C := ENNReal.ofReal C) fun g hgY hg ↦ ?_
  · rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hC hnorm
  -- An integrable simple test function is a support-restricted class with values in `Y`.
  have hgm : MemLp g ∞ μ := g.memLp_top μ
  have hmem : hgm.toLp g ∈ Y.lp ∞ μ ⊓ linftySigma 𝕜 (StrongDual 𝕜 X) μ :=
    ⟨(Y.toLp_mem_lp_iff hgm).2 (ae_of_all _ hgY),
      (mem_linftySigma_iff_of_ae_eq hgm.coeFn_toLp).2 hg.aefinStronglyMeasurable⟩
  exact enorm_integral_apply_le_of_pairing_bound f hgm hC (hbound ⟨_, hmem⟩)

/-- Restricting the Bochner pairing `L¹(μ; X⋆) → (L∞(μ; X))⋆` to a norming subspace `Y` of the
dual and flipping it embeds `L∞_σ(μ; X)` isometrically into the dual of `L¹(μ; Y)`, on an
arbitrary measure space. -/
@[simp]
theorem norm_flip_bochnerDualMap_comp_subtypeL_linftySigma
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) (f : linftySigma 𝕜 X μ) :
    ‖((bochnerDualMap 𝕜 X μ ∞ 1).comp (Y.lp 1 μ).subtypeL).flip (f : Lp X ∞ μ)‖ = ‖f‖ := by
  refine le_antisymm ((norm_flip_bochnerDualMap_comp_subtypeL_le _ _).trans_eq
    (Submodule.norm_coe f)) ?_
  exact norm_le_of_submodule_dual_pairing_bound_linftySigma hY f (by positivity)
    (norm_bochnerDualMap_apply_le_norm_flip_comp_subtypeL (Y.lp 1 μ) _)

/-- Restricting the Bochner pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` to the `Y`-valued part of
`L∞_σ(μ; X⋆)`, for a norming subspace `Y` of the dual, and flipping it embeds `L¹(μ; X)`
isometrically into the dual of that part, on an arbitrary measure space. -/
@[simp]
theorem norm_flip_bochnerDualMap_comp_subtypeL_inf_linftySigma
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) (f : Lp X 1 μ) :
    ‖((bochnerDualMap 𝕜 X μ 1 ∞).comp
      (Y.lp ∞ μ ⊓ linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL).flip f‖ = ‖f‖ :=
  le_antisymm (norm_flip_bochnerDualMap_comp_subtypeL_le _ f)
    (norm_le_of_linftySigma_submodule_pairing_bound hY f (by positivity)
      (norm_bochnerDualMap_apply_le_norm_flip_comp_subtypeL _ f))

end LinftySigma

end TauCeti
