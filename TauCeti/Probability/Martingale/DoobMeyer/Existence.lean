/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.Local.Compensator.Basic

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Grid.Cadlag
import TauCeti.Probability.Martingale.DoobMeyer.PredictableLimit
import TauCeti.Probability.Martingale.DoobMeyer.RestrictIcc
import TauCeti.Probability.Martingale.Local.ClassD
import TauCeti.Probability.Martingale.Local.Decomposition
import TauCeti.Probability.Martingale.Local.FiniteVariation
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.IntegrableSup.Variation
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Existence of the Doob–Meyer decomposition

Under the usual conditions and for a finite measure, a real submartingale `X` of class DL with
càdlàg paths is the sum `X = M + A` of a martingale `M` with càdlàg paths and of a strongly
predictable process `A` with càdlàg nondecreasing paths and `A ⊥ = 0`. A real local submartingale
with càdlàg paths is likewise the sum of a local martingale and of such a process `A`, which has
locally integrable supremum. The two parts are chosen once and for all as
`IsLocalSubmartingale.martingalePart` and `IsLocalSubmartingale.predictablePart`, and the latter is
a compensator of `X`. In particular every real local submartingale, whose paths are only almost
surely càdlàg, has a compensator with almost surely nondecreasing paths.

The time index is a conditionally complete linear order with a least element and a second-countable
order topology, such as `ℕ`, `ℝ≥0` or a compact interval. A process of class D is of class DL
(`TauCeti.IsClassD.isClassDL`), so the first result covers class D. Uniqueness of the two parts is
`MeasureTheory.doob_meyer_unique_of_integrable` and, in the local case,
`ProbabilityTheory.doob_meyer_unique_of_isLocalMartingale`.

The decomposition on `[⊥, b]` is obtained from forward convex combinations of the discrete Doob
compensators of `X` along finer and finer grids, whose limit is predictable
(Beiglböck–Schachermayer–Veliyev). The intervals are then glued, and local submartingales are
reduced to submartingales of class D by localization.

## Main definitions

* `ProbabilityTheory.IsLocalSubmartingale.martingalePart`,
  `ProbabilityTheory.IsLocalSubmartingale.predictablePart`: the two parts of the decomposition of a
  local submartingale with càdlàg paths.

## Main results

* `TauCeti.IsClassDL.exists_doob_meyer`: the decomposition of a submartingale of class DL.
* `ProbabilityTheory.IsLocalSubmartingale.exists_doob_meyer`: the decomposition of a local
  submartingale.
* `ProbabilityTheory.IsLocalSubmartingale.predictablePart_indist_of_isLocalMartingale`: the
  predictable part is the only strongly predictable process with paths of locally bounded variation,
  almost surely `0` at `⊥`, which differs from `X` by a local martingale, up to
  indistinguishability.
* `ProbabilityTheory.IsLocalSubmartingale.isPredictableCompensator_predictablePart`,
  `ProbabilityTheory.IsLocalSubmartingale.compensator_indist_predictablePart`: the predictable part
  is a compensator, and is indistinguishable from the chosen compensator.
* `ProbabilityTheory.IsLocalSubmartingale.isPredictableCompensator_compensator`: a local
  submartingale has a compensator.
* `ProbabilityTheory.IsLocalSubmartingale.ae_monotone_compensator`: the compensator of a local
  submartingale has almost surely nondecreasing paths.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.

## Provenance

The existence theorems are also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, whose strategy is followed here:
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, and `DoobMeyerClassDL.lean` and `DoobMeyerLocal.lean` in the
same directory by Rémy Degenne. No code was copied.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [ℱ.IsComplete P]
  {X : ι → Ω → ℝ}

namespace TauCeti.IsClassDL

omit [ℱ.IsRightContinuous] [ℱ.IsComplete P] in
/-- Let the grids `g m` go from `⊥` to `b` and eventually contain each time in `[⊥, b]` of a dense
set `D` which contains the times isolated on the right. At a bounded stopping time `τ`, the
expectations of forward convex combinations of the compensators of `X` along the grids converge to
that of `X - M` stopped at `min τ b`. -/
private theorem tendsto_integral_stoppedValue_comp_min (hD : IsClassDL X ℱ P)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {M : ι → Ω → ℝ} (hM : Martingale M ℱ P)
    (hMc : ∀ ω, IsRightContinuous (M · ω)) (hM0 : M ⊥ =ᵐ[P] X ⊥) {D : Set ι} (hDd : Dense D)
    (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) {b : ι} {g : ℕ → ℕ → ι} (hg : ∀ m, Monotone (g m))
    {N : ℕ → ℕ} (hg0 : ∀ m, g m 0 = ⊥) (hgN : ∀ m, g m (N m) = b)
    (hgD : ∀ t ∈ D ∩ Icc ⊥ b, ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) {η : ℕ → StdSimplex ℝ ℕ}
    (hη : ∀ n, ∀ m < n, (η n).weights m = 0) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ)
    {T : ι} (hτT : ∀ ω, τ ω ≤ T) :
    Tendsto (fun n ↦ ∫ ω, stoppedValue
        ((η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m)) τ ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue (fun t ↦ (X - M) (min t b)) τ ω ∂P)) := by
  -- stopping a process frozen after `b` at `τ` is stopping it at `min τ b`
  have hstop (Y : ι → Ω → ℝ) : stoppedValue (fun t ↦ Y (min t b)) τ =
      stoppedValue Y fun ω ↦ min (τ ω) b := by
    funext ω
    rw [← funext (stoppedProcess_const_coe Y b)]
    exact stoppedValue_stoppedProcess_apply (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω))
  -- the compensators along the grids are constant after `b`
  have hfrozen (n : ℕ) :
      (fun t ↦ (η n).weights.sum (fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m)) (min t b)) =
        (η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m) := by
    funext t ω
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      (hg _).gridPredictablePart_min (hgN _).le]
  have hfine : ∀ s t, ⊥ ≤ s → s < t → t ≤ b → ∀ᶠ m in atTop, ∃ k, g m k ∈ Set.Ico s t := by
    intro s t _ hst htb
    obtain ⟨d, hd, hdst, -⟩ :=
      hDd.exists_mem_Ico_apply_mem (f := id) (hDi s) hst continuousWithinAt_id univ_mem
    refine (hgD d ⟨hd, bot_le, hdst.2.le.trans htb⟩).mono ?_
    rintro m ⟨k, -, rfl⟩
    exact ⟨k, hdst⟩
  have hstopB (n : ℕ) :=
    hstop ((η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m))
  simp only [hfrozen] at hstopB
  rw [hstop]
  simp only [hstopB]
  exact hD.tendsto_integral_stoppedValue_sum_smul_gridPredictablePart_sub hXrc hM
    (.of_forall hMc) (integral_congr_ae hM0) hg hg0 hgN hfine hη (hτ.min_const b)
    (fun _ ↦ le_min bot_le (WithTop.coe_le_coe.2 bot_le)) fun _ ↦ min_le_right _ _

/-- The decomposition of a submartingale of class DL frozen at a deterministic time `b`. -/
private theorem exists_doob_meyer_comp_min (hD : IsClassDL X ℱ P) (hX : Submartingale X ℱ P)
    (hXc : ∀ ω, IsCadlag (X · ω)) (b : ι) :
    ∃ M A : ι → Ω → ℝ, (fun t ↦ X (min t b)) = M + A ∧ Martingale M ℱ P ∧
      (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
      (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 := by
  borelize ι
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω) := .of_forall fun ω ↦ (hXc ω).isRightContinuous
  obtain ⟨D, hDc, hDd, hDi⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  -- grids from `⊥` to `b` which exhaust the times of `D` before `b`
  obtain ⟨g, N, hg, hg0, hgN, hgD⟩ := (hDc.mono inter_subset_left
    ).exists_monotone_grid_exhaustion_of_subset_Icc (bot_le : ⊥ ≤ b) (inter_subset_right (s := D))
  replace hgD : ∀ t ∈ D ∩ Icc ⊥ b, ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t :=
    fun t ht ↦ eventually_atTop.2 (hgD t ht)
  obtain ⟨η, hη, M, hM, hMc, -, hM0, -, hconv⟩ :=
    hD.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart hX hXrc hDc hDd
      (fun t _ ↦ hDi t) hg hg0 hgN hgD
  set B : ℕ → ι → Ω → ℝ := fun n ↦
    (η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m) with hBdef
  have hB_apply (n : ℕ) (t : ι) (ω : Ω) : B n t ω =
      (η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m) t ω := by
    simp only [hBdef, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  refine StronglyAdapted.exists_doob_meyer_of_tendsto_integral_stoppedValue
    (S := fun t ↦ X (min t b)) (M := fun t ↦ M (min t b)) (B := B) (D := D)
    (fun t ↦ (hX.stronglyAdapted (min t b)).mono (ℱ.mono (min_le_left _ _)))
    (fun _ ↦ hX.integrable _) (fun ω ↦ (hXc ω).comp_min_const b)
    (by simpa only [min_comm] using hM.const_min b)
    (fun ω ↦ ((hMc ω).comp_min_const b).isRightContinuous)
    (by simpa only [bot_le, min_eq_left] using hM0.symm) hDd hDi
    (fun n ↦ isStronglyPredictable_sum_smul_gridPredictablePart)
    (fun n t ↦ ?_) (fun n ↦ ?_) (fun d hd ↦ ?_) fun T τ hτ hτT ↦
      tendsto_integral_stoppedValue_comp_min hD hXrc hM (fun ω ↦ (hMc ω).isRightContinuous) hM0
        hDd hDi hg hg0 hgN hgD hη hτ hτT
  · rw [funext (hB_apply n t)]
    exact integrable_finsetSum _ fun m _ ↦ (integrable_gridPredictablePart t).fun_smul _
  · simpa only [hB_apply] using hX.monotone_sum_smul_gridPredictablePart hg N (η n).nonneg
  · have hgrid : ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = min d b := by
      rcases le_total d b with hdb | hbd
      · rw [min_eq_left hdb]
        exact hgD d ⟨hd, bot_le, hdb⟩
      · rw [min_eq_right hbd]
        exact .of_forall fun m ↦ ⟨N m, le_rfl, hgN m⟩
    filter_upwards [hconv _ hgrid] with ω hω
    refine hω.congr fun n ↦ ?_
    rw [hB_apply]
    simp only [(hg _).gridPredictablePart_min (hgN _).le]

/-- **Doob–Meyer decomposition** of a submartingale of class DL. Under the usual conditions, a
real submartingale `X` of class DL with càdlàg paths is the sum of a martingale `M` with càdlàg
paths and of a strongly predictable process `A` with càdlàg nondecreasing paths and `A ⊥ = 0`. -/
theorem exists_doob_meyer (hD : IsClassDL X ℱ P) (hX : Submartingale X ℱ P)
    (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∃ M A : ι → Ω → ℝ, X = M + A ∧ Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 := by
  refine exists_doob_meyer_iff_forall_restrictIcc.2 fun b ↦ ?_
  have hmin (t : Icc ⊥ b) : min (t : ι) b = t := min_eq_left t.property.2
  -- the decomposition of the frozen process, restricted to `[⊥, b]`, is one of `X`
  simpa only [hmin] using
    exists_doob_meyer_iff_forall_restrictIcc.1 (exists_doob_meyer_comp_min hD hX hXc b) b

end TauCeti.IsClassDL

namespace ProbabilityTheory.IsLocalSubmartingale

/-- **Doob–Meyer decomposition** of a local submartingale. Under the usual conditions, a real
local submartingale `X` with càdlàg paths is the sum of a local martingale `M` with càdlàg paths
and of a strongly predictable process `A` with càdlàg nondecreasing paths, `A ⊥ = 0` and locally
integrable supremum. -/
theorem exists_doob_meyer [MeasurableSpace ι] [BorelSpace ι] (hX : IsLocalSubmartingale X ℱ P)
    (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∃ M A : ι → Ω → ℝ, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 ∧
      TauCeti.HasLocallyIntegrableSup A ℱ P :=
  (TauCeti.exists_doob_meyer_hasLocallyIntegrableSup_iff_locally hXc).2 <|
    Locally.mono (fun _ ⟨⟨hY, hYc⟩, hYD⟩ ↦ ⟨hY, hYD.isClassDL.exists_doob_meyer hY hYc⟩)
      (isLocalSubmartingale_iff_locally_submartingale_isCadlag_isClassD.1 hX)

section Parts

variable (X) (hX : IsLocalSubmartingale X ℱ P) (hXc : ∀ ω, IsCadlag (X · ω))

/-- The **predictable part** of the Doob–Meyer decomposition of a local submartingale `X` with
càdlàg paths, chosen once and for all among the processes of
`ProbabilityTheory.IsLocalSubmartingale.exists_doob_meyer`. -/
noncomputable def predictablePart : ι → Ω → ℝ :=
  letI := borel ι
  haveI : BorelSpace ι := ⟨rfl⟩
  (hX.exists_doob_meyer hXc).choose_spec.choose

/-- The **martingale part** of the Doob–Meyer decomposition of a local submartingale `X` with
càdlàg paths: the difference of `X` and of its predictable part. -/
noncomputable def martingalePart : ι → Ω → ℝ :=
  X - predictablePart X hX hXc

/-- A local submartingale is the sum of its martingale part and of its predictable part. -/
@[simp]
theorem martingalePart_add_predictablePart :
    martingalePart X hX hXc + predictablePart X hX hXc = X :=
  sub_add_cancel _ _

/-- The properties of the two parts which come from their choice, with the Borel σ-algebra on the
time index. -/
private theorem parts_spec :
    letI := borel ι
    IsLocalMartingale (martingalePart X hX hXc) ℱ P ∧
      (∀ ω, IsCadlag (martingalePart X hX hXc · ω)) ∧
      IsStronglyPredictable ℱ (predictablePart X hX hXc) ∧
      (∀ ω, IsCadlag (predictablePart X hX hXc · ω)) ∧
      (∀ ω, Monotone (predictablePart X hX hXc · ω)) ∧ predictablePart X hX hXc ⊥ = 0 ∧
      TauCeti.HasLocallyIntegrableSup (predictablePart X hX hXc) ℱ P := by
  borelize ι
  obtain ⟨hXMA, h⟩ := (hX.exists_doob_meyer hXc).choose_spec.choose_spec
  have hM : martingalePart X hX hXc = (hX.exists_doob_meyer hXc).choose := sub_eq_of_eq_add hXMA
  rw [hM]
  exact h

/-- The martingale part of a local submartingale is a local martingale. -/
theorem isLocalMartingale_martingalePart : IsLocalMartingale (martingalePart X hX hXc) ℱ P := by
  exact (parts_spec X hX hXc).1

/-- The martingale part of a local submartingale has càdlàg paths. -/
theorem isCadlag_martingalePart (ω : Ω) : IsCadlag (martingalePart X hX hXc · ω) := by
  exact (parts_spec X hX hXc).2.1 ω

/-- The predictable part of a local submartingale is strongly predictable. -/
theorem isStronglyPredictable_predictablePart :
    IsStronglyPredictable ℱ (predictablePart X hX hXc) := by
  exact (parts_spec X hX hXc).2.2.1

/-- The predictable part of a local submartingale has càdlàg paths. -/
theorem isCadlag_predictablePart (ω : Ω) : IsCadlag (predictablePart X hX hXc · ω) := by
  exact (parts_spec X hX hXc).2.2.2.1 ω

/-- The predictable part of a local submartingale has nondecreasing paths. -/
theorem monotone_predictablePart (ω : Ω) : Monotone (predictablePart X hX hXc · ω) := by
  exact (parts_spec X hX hXc).2.2.2.2.1 ω

/-- The predictable part of a local submartingale has finite variation. -/
theorem hasFiniteVariation_predictablePart :
    TauCeti.HasFiniteVariation (predictablePart X hX hXc) :=
  TauCeti.hasFiniteVariation_of_monotone (monotone_predictablePart X hX hXc)
    fun ω ↦ (isCadlag_predictablePart X hX hXc ω).isRightContinuous

/-- The predictable part of a local submartingale vanishes at `⊥`. -/
@[simp]
theorem predictablePart_bot : predictablePart X hX hXc ⊥ = 0 := by
  exact (parts_spec X hX hXc).2.2.2.2.2.1

/-- The martingale part of a local submartingale has the same initial value as the process. -/
@[simp]
theorem martingalePart_bot : martingalePart X hX hXc ⊥ = X ⊥ := by
  rw [martingalePart, Pi.sub_apply, predictablePart_bot, sub_zero]

/-- The predictable part of a local submartingale has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_predictablePart [MeasurableSpace ι] [BorelSpace ι] :
    TauCeti.HasLocallyIntegrableSup (predictablePart X hX hXc) ℱ P := by
  obtain rfl := ‹BorelSpace ι›.measurable_eq
  exact (parts_spec X hX hXc).2.2.2.2.2.2

/-- The predictable part of a local submartingale is a compensator of it. -/
theorem isPredictableCompensator_predictablePart :
    IsPredictableCompensator X (predictablePart X hX hXc) ℱ P := by
  borelize ι
  have hA := isStronglyPredictable_predictablePart X hX hXc
  have hAfv := hasFiniteVariation_predictablePart X hX hXc
  exact ⟨hA, hAfv, (hasLocallyIntegrableSup_predictablePart X hX hXc).hasLocallyIntegrableVariation
    hA.stronglyAdapted hAfv, predictablePart_bot X hX hXc,
    isLocalMartingale_martingalePart X hX hXc⟩

/-- **Characterization of the predictable part**: a strongly predictable process `A` whose paths
have locally bounded variation, almost surely `0` at `⊥`, such that `X - A` is a local martingale,
is indistinguishable from the predictable part of `X`. In particular this applies to `A` with
nondecreasing paths. -/
theorem predictablePart_indist_of_isLocalMartingale {A : ι → Ω → ℝ} (hA : IsStronglyPredictable ℱ A)
    (hAbv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) (hA0 : A ⊥ =ᵐ[P] 0)
    (hXA : IsLocalMartingale (X - A) ℱ P) : predictablePart X hX hXc ≡ᵐ[P] A := by
  -- `predictablePart X - A` is the difference of `X - A` and of the martingale part of `X`
  have hsub := hXA.sub (isLocalMartingale_martingalePart X hX hXc)
  rw [martingalePart, sub_sub_sub_cancel_left] at hsub
  exact hsub.indist_of_isStronglyPredictable_sub
    ((isStronglyPredictable_predictablePart X hX hXc).sub hA)
    (hasFiniteVariation_predictablePart X hX hXc).locallyBoundedVariationOn hAbv
    (by simpa only [predictablePart_bot] using hA0.symm)

end Parts

omit [SecondCountableTopology ι] [IsFiniteMeasure P] [ℱ.IsRightContinuous] in
/-- Up to a local martingale, a local submartingale has càdlàg paths. -/
private theorem exists_isCadlag_isLocalMartingale_sub (hX : IsLocalSubmartingale X ℱ P) :
    ∃ Y, IsLocalSubmartingale Y ℱ P ∧ (∀ ω, IsCadlag (Y · ω)) ∧ IsLocalMartingale (X - Y) ℱ P := by
  obtain ⟨Y, -, hYc, hY, hXY⟩ := hX.exists_stronglyAdapted_isCadlag_indist
  -- almost every path of `X - Y` vanishes
  refine ⟨Y, hY, hYc, isLocalMartingale_iff.2 <| Locally.mono (fun Z hZ ↦ ?_) <|
    locally_of_ae (p := (· = 0)) (X := X - Y)
      (hXY.mono fun ω hω ↦ funext fun t ↦ by simp [hω t]) rfl⟩
  obtain rfl : Z = 0 := funext fun t ↦ funext fun ω ↦ congrFun (hZ ω) t
  exact ⟨martingale_zero ℝ ℱ P, fun _ ↦ IsCadlag.const⟩

/-- A real local submartingale has a compensator, under the usual conditions. -/
theorem isPredictableCompensator_compensator (hX : IsLocalSubmartingale X ℱ P) :
    IsPredictableCompensator X (compensator X ℱ P) ℱ P := by
  obtain ⟨Y, hY, hYc, hXY⟩ := hX.exists_isCadlag_isLocalMartingale_sub
  refine isPredictableCompensator_compensator_of_exists ⟨predictablePart Y hY hYc, ?_⟩
  simpa only [add_sub_cancel] using
    (isPredictableCompensator_predictablePart Y hY hYc).add_isLocalMartingale hXY

/-- The compensator of a real local submartingale has almost surely nondecreasing paths, under the
usual conditions. -/
theorem ae_monotone_compensator (hX : IsLocalSubmartingale X ℱ P) :
    ∀ᵐ ω ∂P, Monotone (compensator X ℱ P · ω) := by
  obtain ⟨Y, hY, hYc, hXY⟩ := hX.exists_isCadlag_isLocalMartingale_sub
  -- the compensator of `X` differs from `Y` by a local martingale
  have hC := hX.isPredictableCompensator_compensator
  have hYC : IsLocalMartingale (Y - compensator X ℱ P) ℱ P := by
    simpa only [sub_sub_sub_cancel_left] using hC.isLocalMartingale_sub.sub hXY
  filter_upwards [predictablePart_indist_of_isLocalMartingale Y hY hYc hC.isStronglyPredictable
    hC.hasFiniteVariation.locallyBoundedVariationOn (by rw [hC.bot_eq_zero]) hYC] with ω hω
  simpa only [← hω] using monotone_predictablePart Y hY hYc ω

/-- The compensator of a local submartingale with càdlàg paths is indistinguishable from its
predictable part. -/
theorem compensator_indist_predictablePart
    (hX : IsLocalSubmartingale X ℱ P) (hXc : ∀ ω, IsCadlag (X · ω)) :
    compensator X ℱ P ≡ᵐ[P] predictablePart X hX hXc := by
  have hC := hX.isPredictableCompensator_compensator
  filter_upwards [predictablePart_indist_of_isLocalMartingale X hX hXc hC.isStronglyPredictable
    hC.hasFiniteVariation.locallyBoundedVariationOn (by rw [hC.bot_eq_zero])
    hC.isLocalMartingale_sub] with ω hω t
  exact (hω t).symm

end ProbabilityTheory.IsLocalSubmartingale
