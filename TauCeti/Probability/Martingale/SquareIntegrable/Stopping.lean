/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Probability.Martingale.SquareIntegrable.Complete
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Stopping square-integrable martingales

Stopping at a stopping time `τ`, possibly infinite, is a linear map `X ↦ X^τ` of the space `ℳ²(E)`
of square-integrable martingales into itself, which does not increase norms and is idempotent.

If `E` is a Hilbert space, an idempotent linear map of `ℳ²(E)` which does not increase norms is an
orthogonal projection. So stopping is symmetric, `⟪X^τ, Y⟫ = ⟪X, Y^τ⟫`, and `X^τ` is orthogonal to
the part `Y - Y^τ` of `Y` after `τ`. The corresponding statements about strong orthogonality, for
instance that `⟪X^τ, Y - Y^τ⟫` is a martingale, do not need martingales bounded in `L²`; they are in
`TauCeti.Probability.Martingale.StronglyOrthogonal`.

A sequence converging in `ℳ²(E)` has a subsequence whose paths converge almost surely, uniformly in
time, and these paths are right-continuous. So the paths can be evaluated along random times which
converge from above, and a relation `X n = (Y n)^(ρ n)` between square-integrable martingales passes
to the limit in `X`, in `Y` and in `ρ` simultaneously. This extends stopping identities from simple
integrands and stopping times with finitely many values.

## Main declarations

* `MeasureTheory.IsStoppingTime.stopSquareIntegrable`: stopping at `τ`, as a continuous linear map
  of `ℳ²(E)`, with norm at most `1`
  (`MeasureTheory.IsStoppingTime.norm_stopSquareIntegrable_le_one`).
* `MeasureTheory.IsStoppingTime.stopSquareIntegrable_stopSquareIntegrable`: stopping twice is
  stopping at the minimum of the two times.
* `MeasureTheory.IsStoppingTime.stopSquareIntegrable_eq_self_iff` and
  `MeasureTheory.IsStoppingTime.mem_range_stopSquareIntegrable_iff`: the fixed points of stopping,
  which form its range, are the martingales which are stopped at `τ`.
* `MeasureTheory.IsStoppingTime.isSymmetricProjection_stopSquareIntegrable`: for values in a Hilbert
  space, stopping is an orthogonal projection of `ℳ²(E)`.
* `Filter.Tendsto.indist_stoppedProcess_of_tendsto`: the relation `X = Y^τ`, up to
  indistinguishability, passes to the limit.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The operator `IsStoppingTime.stopSquareIntegrable`, with `stopSquareIntegrable_mk` and
`coeFn_stopSquareIntegrable`, is adapted from the operator `SquareIntegrable.stop` of
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/IntegralStopping.lean` by Rémy Degenne, which also proves that
`⟪M - M^τ, M^τ⟫` is a martingale (`IsSquareIntegrable.martingale_inner_sub_stoppedProcess`). The
description of stopping as an orthogonal projection and the proofs based on it are not from there.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped InnerProductSpace

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ}

/-! ### Limits of stopped martingales -/

section Banach

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The relation `X = Y^τ`, up to indistinguishability, passes to the limit in `ℳ²(E)`, jointly in
`X`, in `Y` and in the random time, if almost surely, for every time `t`, the times `min t (ρ n)`
converge to `min t τ` from above. The random times need not be stopping times. -/
theorem Filter.Tendsto.indist_stoppedProcess_of_tendsto {X Y : ℕ → SquareIntegrable E P 𝓕}
    {X' Y' : SquareIntegrable E P 𝓕} (hX : Tendsto X atTop (𝓝 X')) (hY : Tendsto Y atTop (𝓝 Y'))
    {ρ : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hρ : ∀ᵐ ω ∂P, ∀ t : ι, Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
      (𝓝[≥] min (t : WithTop ι) (τ ω)))
    (h : ∀ n, X n ≡ᵐ[P] stoppedProcess (Y n) (ρ n)) : X' ≡ᵐ[P] stoppedProcess Y' τ := by
  obtain ⟨φ, hφ, hφX⟩ := hX.exists_subseq_ae_tendstoUniformly
  obtain ⟨ψ, hψ, hψY⟩ := (hY.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformly
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  filter_upwards [hφX, hψY, ae_all_iff.2 h, hρ] with ω hωX hωY hω hωρ t
  refine tendsto_nhds_unique ((hωX.tendsto_at t).comp hψ.tendsto_atTop) ?_
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 (hωρ t)
  -- the paths of `Y'` are right-continuous, and those of `Y` converge uniformly
  have h₁ : Tendsto (fun n ↦ stoppedProcess Y' (ρ (φ (ψ n))) t ω) atTop
      (𝓝 (stoppedProcess Y' τ t ω)) := by
    simp only [stoppedProcess_eq_stoppedValue_apply]
    exact tendsto_stoppedValue_of_tendsto_of_le Y'
      (σ := fun n ω ↦ min (t : WithTop ι) (ρ (φ (ψ n)) ω))
      (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) (hlim.comp hφψ)
      (hφψ.eventually hle)
      (continuousWithinAt_Ioi_iff_Ici.1 ((Y'.isSquareIntegrable.isCadlag ω).isRightContinuous _))
  simp only [stoppedProcess_apply] at h₁
  refine (hωY.tendsto_apply_iff.2 h₁).congr fun n ↦ ?_
  simp only [Function.comp_apply, hω, stoppedProcess_apply]

namespace TauCeti

variable {X : ι → Ω → E} {σ τ : Ω → WithTop ι}

/-! ### Stopping as a continuous linear map -/

/-- A process indistinguishable from a square-integrable martingale, stopped at a stopping time, is
indistinguishable from a square-integrable martingale. -/
protected theorem IsAESquareIntegrable.stoppedProcess (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsAESquareIntegrable (stoppedProcess X τ) 𝓕 P :=
  let ⟨_, hY, hXY⟩ := isAESquareIntegrable_def.1 hX
  (hY.stoppedProcess hτ).isAESquareIntegrable.congr (hXY.symm.stoppedProcess τ)

omit [Nonempty ι] [IsFiniteMeasure P] in
/-- A process indistinguishable from a square-integrable martingale, stopped at a stopping time `τ`
and restricted to `{⊥ < τ}`, is indistinguishable from a square-integrable martingale. -/
protected theorem IsAESquareIntegrable.stopIndicator [OrderBot ι] [SigmaFiniteFiltration P 𝓕]
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsAESquareIntegrable (stopIndicator τ X) 𝓕 P :=
  let ⟨_, hY, hXY⟩ := isAESquareIntegrable_def.1 hX
  (hY.stopIndicator hτ).isAESquareIntegrable.congr (hXY.symm.stopIndicator τ)

end TauCeti

namespace MeasureTheory.IsStoppingTime

variable {X : ι → Ω → E} {σ τ : Ω → WithTop ι}

/-- Stopping at the stopping time `τ`, as a continuous linear map `X ↦ X^τ` of the space `ℳ²(E)` of
square-integrable martingales. -/
noncomputable def stopSquareIntegrable (hτ : IsStoppingTime 𝓕 τ) :
    SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕 :=
  LinearMap.mkContinuous
    { toFun X := .mk (MeasureTheory.stoppedProcess X τ)
        (X.isSquareIntegrable.isAESquareIntegrable.stoppedProcess hτ)
      map_add' X Y := by
        rw [SquareIntegrable.mk_add_mk, SquareIntegrable.mk_eq_mk, ← stoppedProcess_add]
        exact (SquareIntegrable.coeFn_add X Y).stoppedProcess τ
      map_smul' c X := by
        rw [RingHom.id_apply, SquareIntegrable.smul_mk, SquareIntegrable.mk_eq_mk,
          ← stoppedProcess_const_smul]
        exact (SquareIntegrable.coeFn_smul c X).stoppedProcess τ }
    1 fun X ↦ by
      rw [one_mul, ← toReal_eNorm, ← toReal_eNorm X]
      refine ENNReal.toReal_mono eNorm_ne_top ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, SquareIntegrable.eNorm_mk, SquareIntegrable.eNorm_def]
      exact iSup_mono fun t ↦ X.isSquareIntegrable.eLpNorm_stoppedProcess_le hτ t

/-- Stopping `X` gives the class of the stopped process `X^τ`. -/
theorem stopSquareIntegrable_apply (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    hτ.stopSquareIntegrable X = .mk (MeasureTheory.stoppedProcess X τ)
      (X.isSquareIntegrable.isAESquareIntegrable.stoppedProcess hτ) := (rfl)

/-- The representative of `hτ.stopSquareIntegrable X` is indistinguishable from the stopped process
`X^τ`. -/
theorem coeFn_stopSquareIntegrable (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    hτ.stopSquareIntegrable X ≡ᵐ[P] MeasureTheory.stoppedProcess X τ := by
  rw [stopSquareIntegrable_apply]
  exact SquareIntegrable.coeFn_mk _ _

/-- Stopping the class of `X` gives the class of `X^τ`. -/
@[simp]
theorem stopSquareIntegrable_mk (hτ : IsStoppingTime 𝓕 τ) (hX : IsAESquareIntegrable X 𝓕 P) :
    hτ.stopSquareIntegrable (.mk X hX) =
      .mk (MeasureTheory.stoppedProcess X τ) (hX.stoppedProcess hτ) := by
  rw [stopSquareIntegrable_apply, SquareIntegrable.mk_eq_mk]
  exact (SquareIntegrable.coeFn_mk X hX).stoppedProcess τ

/-- The operator norm of stopping is at most `1`. -/
theorem norm_stopSquareIntegrable_le_one (hτ : IsStoppingTime 𝓕 τ) :
    ‖(hτ.stopSquareIntegrable : SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Stopping does not increase norms: `‖X^τ‖ ≤ ‖X‖` in `ℳ²(E)`. -/
theorem norm_stopSquareIntegrable_apply_le (hτ : IsStoppingTime 𝓕 τ)
    (X : SquareIntegrable E P 𝓕) : ‖hτ.stopSquareIntegrable X‖ ≤ ‖X‖ :=
  (hτ.stopSquareIntegrable.le_of_opNorm_le hτ.norm_stopSquareIntegrable_le_one X).trans_eq
    (one_mul _)

/-- Stopping at `τ` and then at `σ` is stopping at the minimum of `σ` and `τ`. -/
@[simp]
theorem stopSquareIntegrable_stopSquareIntegrable (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    hσ.stopSquareIntegrable (hτ.stopSquareIntegrable X) = (hσ.min hτ).stopSquareIntegrable X := by
  rw [hτ.stopSquareIntegrable_apply, stopSquareIntegrable_mk, stopSquareIntegrable_apply]
  simp only [stoppedProcess_stoppedProcess']

/-- Stopping twice at `τ` is stopping once at `τ`. -/
theorem stopSquareIntegrable_stopSquareIntegrable_self (hτ : IsStoppingTime 𝓕 τ)
    (X : SquareIntegrable E P 𝓕) :
    hτ.stopSquareIntegrable (hτ.stopSquareIntegrable X) = hτ.stopSquareIntegrable X := by
  simp only [stopSquareIntegrable_stopSquareIntegrable, min_self]

/-- A square-integrable martingale `X` is fixed by stopping at `τ` if and only if it is
indistinguishable from the stopped process `X^τ`. -/
theorem stopSquareIntegrable_eq_self_iff (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    hτ.stopSquareIntegrable X = X ↔ X ≡ᵐ[P] MeasureTheory.stoppedProcess X τ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    SquareIntegrable.ext ((hτ.coeFn_stopSquareIntegrable X).trans h.symm)⟩
  have h' := hτ.coeFn_stopSquareIntegrable X
  rwa [h] at h'

/-- The range of stopping at `τ` consists of the square-integrable martingales which are stopped at
`τ`, up to indistinguishability. -/
theorem mem_range_stopSquareIntegrable_iff (hτ : IsStoppingTime 𝓕 τ)
    (X : SquareIntegrable E P 𝓕) :
    X ∈ (hτ.stopSquareIntegrable :
        SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕).range ↔
      X ≡ᵐ[P] MeasureTheory.stoppedProcess X τ := by
  rw [← hτ.stopSquareIntegrable_eq_self_iff]
  exact LinearMap.IsIdempotentElem.mem_range_iff
    (LinearMap.ext hτ.stopSquareIntegrable_stopSquareIntegrable_self)

/-- Stopping at the infinite time changes nothing. -/
@[simp]
theorem _root_.TauCeti.SquareIntegrable.stopSquareIntegrable_top (X : SquareIntegrable E P 𝓕) :
    (isStoppingTime_top 𝓕).stopSquareIntegrable X = X := by
  simp only [stopSquareIntegrable_apply, stoppedProcess_const_top, SquareIntegrable.mk_coeFn]

end MeasureTheory.IsStoppingTime

end Banach

/-! ### Stopping is an orthogonal projection -/

namespace MeasureTheory.IsStoppingTime

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ : Ω → WithTop ι}

/-- **Stopping is an orthogonal projection** of the space `ℳ²(E)` of square-integrable martingales
with values in a Hilbert space `E`. Its range consists of the martingales which are stopped at
`τ` (`MeasureTheory.IsStoppingTime.mem_range_stopSquareIntegrable_iff`). -/
theorem isSymmetricProjection_stopSquareIntegrable (hτ : IsStoppingTime 𝓕 τ) :
    (hτ.stopSquareIntegrable :
      SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕).IsSymmetricProjection :=
  (LinearMap.IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le
    (LinearMap.ext hτ.stopSquareIntegrable_stopSquareIntegrable_self)).2
    hτ.norm_stopSquareIntegrable_apply_le

/-- Stopping is symmetric: `⟪X^τ, Y⟫ = ⟪X, Y^τ⟫` in `ℳ²(E)`. -/
theorem inner_stopSquareIntegrable_left (hτ : IsStoppingTime 𝓕 τ)
    (X Y : SquareIntegrable E P 𝓕) :
    ⟪hτ.stopSquareIntegrable X, Y⟫_ℝ = ⟪X, hτ.stopSquareIntegrable Y⟫_ℝ :=
  hτ.isSymmetricProjection_stopSquareIntegrable.isSymmetric X Y

/-- A stopped martingale `X^τ` is orthogonal in `ℳ²(E)` to the part `Y - Y^τ` of a martingale after
`τ`. -/
@[simp]
theorem inner_stopSquareIntegrable_sub_stopSquareIntegrable (hτ : IsStoppingTime 𝓕 τ)
    (X Y : SquareIntegrable E P 𝓕) :
    ⟪hτ.stopSquareIntegrable X, Y - hτ.stopSquareIntegrable Y⟫_ℝ = 0 := by
  rw [inner_stopSquareIntegrable_left, map_sub, stopSquareIntegrable_stopSquareIntegrable_self,
    sub_self, inner_zero_right]

end MeasureTheory.IsStoppingTime
