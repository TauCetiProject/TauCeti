/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Martingale.StronglyOrthogonal
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.MeasureTheory.Function.L2Space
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
the part `Y - Y^τ` of `Y` after `τ`. Applied to the martingales stopped at a bounded stopping time,
this orthogonality of terminal values gives strong orthogonality: `⟪X^τ, Y - Y^τ⟫` is a martingale.
Hence two strongly orthogonal square-integrable martingales remain strongly orthogonal when either
of them is stopped.

A sequence converging in `ℳ²(E)` has a subsequence whose paths converge almost surely, uniformly in
time, and these paths are right-continuous. So the paths can be evaluated along random times which
converge from above, and a relation `X n = (Y n)^(ρ n)` between square-integrable martingales passes
to the limit in `X`, in `Y` and in `ρ` simultaneously. This extends stopping identities from simple
integrands and stopping times with finitely many values.

## Main declarations

* `TauCeti.SquareIntegrable.stop`: stopping at `τ`, as a continuous linear map of `ℳ²(E)`, with
  norm at most `1` (`TauCeti.SquareIntegrable.norm_stop_le_one`).
* `TauCeti.SquareIntegrable.stop_stop`: stopping twice is stopping at the minimum of the two times.
* `TauCeti.SquareIntegrable.isSymmetricProjection_stop`: for values in a Hilbert space, stopping is
  an orthogonal projection of `ℳ²(E)`.
* `TauCeti.IsSquareIntegrable.isStronglyOrthogonal_stoppedProcess_sub`: `M^τ` and `N - N^τ` are
  strongly orthogonal.
* `TauCeti.IsStronglyOrthogonal.stoppedProcess_stoppedProcess`: strongly orthogonal
  square-integrable martingales remain strongly orthogonal when stopped at two stopping times.
* `Filter.Tendsto.indist_stoppedProcess_of_tendsto`: the relation `X = Y^τ`, up to
  indistinguishability, passes to the limit.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The operator `SquareIntegrable.stop`, with `stop_mk` and `coeFn_stop`, is adapted from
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

namespace SquareIntegrable

/-- Stopping at the stopping time `τ`, as a continuous linear map `X ↦ X^τ` of the space `ℳ²(E)` of
square-integrable martingales. -/
noncomputable def stop (hτ : IsStoppingTime 𝓕 τ) :
    SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕 :=
  LinearMap.mkContinuous
    { toFun X := mk (stoppedProcess X τ)
        (X.isSquareIntegrable.isAESquareIntegrable.stoppedProcess hτ)
      map_add' X Y := by
        rw [mk_add_mk, mk_eq_mk, ← stoppedProcess_add]
        exact (coeFn_add X Y).stoppedProcess τ
      map_smul' c X := by
        rw [RingHom.id_apply, smul_mk, mk_eq_mk, ← stoppedProcess_const_smul]
        exact (coeFn_smul c X).stoppedProcess τ }
    1 fun X ↦ by
      rw [one_mul, ← toReal_eNorm, ← toReal_eNorm X]
      refine ENNReal.toReal_mono eNorm_ne_top ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, eNorm_mk, eNorm_def]
      exact iSup_mono fun t ↦ X.isSquareIntegrable.eLpNorm_stoppedProcess_le hτ t

theorem stop_def (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    stop hτ X = mk (stoppedProcess X τ)
      (X.isSquareIntegrable.isAESquareIntegrable.stoppedProcess hτ) := (rfl)

/-- The representative of `stop hτ X` is indistinguishable from the stopped process `X^τ`. -/
theorem coeFn_stop (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    stop hτ X ≡ᵐ[P] stoppedProcess X τ := by
  rw [stop_def]
  exact coeFn_mk _ _

/-- Stopping the class of `X` gives the class of `X^τ`. -/
@[simp]
theorem stop_mk (hτ : IsStoppingTime 𝓕 τ) (hX : IsAESquareIntegrable X 𝓕 P) :
    stop hτ (mk X hX) = mk (stoppedProcess X τ) (hX.stoppedProcess hτ) := by
  rw [stop_def, mk_eq_mk]
  exact (coeFn_mk X hX).stoppedProcess τ

/-- The operator norm of stopping is at most `1`. -/
theorem norm_stop_le_one (hτ : IsStoppingTime 𝓕 τ) :
    ‖(stop hτ : SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Stopping does not increase norms: `‖X^τ‖ ≤ ‖X‖` in `ℳ²(E)`. -/
theorem norm_stop_apply_le (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    ‖stop hτ X‖ ≤ ‖X‖ :=
  ((stop hτ).le_of_opNorm_le (norm_stop_le_one hτ) X).trans_eq (one_mul _)

/-- Stopping at `τ` and then at `σ` is stopping at the minimum of `σ` and `τ`. -/
theorem stop_stop (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (X : SquareIntegrable E P 𝓕) : stop hσ (stop hτ X) = stop (hσ.min hτ) X := by
  rw [stop_def hτ, stop_mk, stop_def]
  simp only [stoppedProcess_stoppedProcess']

/-- Stopping twice at `τ` is stopping once at `τ`. -/
@[simp]
theorem stop_stop_self (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    stop hτ (stop hτ X) = stop hτ X := by
  simp only [stop_stop, min_self]

/-- Stopping at the infinite time changes nothing. -/
@[simp]
theorem stop_top (X : SquareIntegrable E P 𝓕) : stop (isStoppingTime_top 𝓕) X = X := by
  simp only [stop_def, stoppedProcess_const_top, mk_coeFn]

end SquareIntegrable

end TauCeti

end Banach

/-! ### Stopping is an orthogonal projection -/

namespace TauCeti

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {σ τ : Ω → WithTop ι} {M N : ι → Ω → E}

namespace SquareIntegrable

/-- **Stopping is an orthogonal projection** of the space `ℳ²(E)` of square-integrable martingales
with values in a Hilbert space `E`. Its range consists of the martingales which are stopped at
`τ`. -/
theorem isSymmetricProjection_stop (hτ : IsStoppingTime 𝓕 τ) :
    (stop hτ : SquareIntegrable E P 𝓕 →L[ℝ] SquareIntegrable E P 𝓕).IsSymmetricProjection :=
  (LinearMap.IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le
    (LinearMap.ext (stop_stop_self hτ))).2 (norm_stop_apply_le hτ)

/-- Stopping is symmetric: `⟪X^τ, Y⟫ = ⟪X, Y^τ⟫` in `ℳ²(E)`. -/
theorem inner_stop_left (hτ : IsStoppingTime 𝓕 τ) (X Y : SquareIntegrable E P 𝓕) :
    ⟪stop hτ X, Y⟫_ℝ = ⟪X, stop hτ Y⟫_ℝ :=
  (isSymmetricProjection_stop hτ).isSymmetric X Y

/-- A stopped martingale `X^τ` is orthogonal in `ℳ²(E)` to the part `Y - Y^τ` of a martingale after
`τ`. -/
theorem inner_stop_sub_stop (hτ : IsStoppingTime 𝓕 τ) (X Y : SquareIntegrable E P 𝓕) :
    ⟪stop hτ X, Y - stop hτ Y⟫_ℝ = 0 := by
  rw [inner_stop_left, map_sub, stop_stop_self, sub_self, inner_zero_right]

/-- **Pythagoras at a stopping time**: `‖X‖² = ‖X^τ‖² + ‖X - X^τ‖²` in `ℳ²(E)`. -/
theorem norm_sq_eq_add_norm_sub_stop_sq (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable E P 𝓕) :
    ‖X‖ ^ 2 = ‖stop hτ X‖ ^ 2 + ‖X - stop hτ X‖ ^ 2 :=
  (isSymmetricProjection_stop hτ).norm_sq_eq_add_norm_sub_apply_sq X

end SquareIntegrable

/-! ### Strong orthogonality and stopping -/

/-- For square-integrable martingales `M` and `N`, a stopping time `τ` and a stopping time `ρ`
bounded by a fixed time, `E⟪M_{τ ∧ ρ}, N_ρ - N_{τ ∧ ρ}⟫ = 0`. This is the orthogonality in `ℳ²(E)`
of `(M^ρ)^τ` and `N^ρ - (N^ρ)^τ`. -/
private theorem IsSquareIntegrable.integral_inner_stoppedValue_stoppedProcess_sub
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) {t : ι} (hρt : ∀ ω, ρ ω ≤ t) :
    ∫ ω, ⟪stoppedValue (stoppedProcess M τ) ρ ω,
      stoppedValue (N - stoppedProcess N τ) ρ ω⟫_ℝ ∂P = 0 := by
  let A := SquareIntegrable.mk _ (hM.stoppedProcess hρ).isAESquareIntegrable
  let B := SquareIntegrable.mk _ (hN.stoppedProcess hρ).isAESquareIntegrable
  have hA : A ≡ᵐ[P] stoppedProcess M ρ := SquareIntegrable.coeFn_mk _ _
  have hB : B ≡ᵐ[P] stoppedProcess N ρ := SquareIntegrable.coeFn_mk _ _
  have hA' := (SquareIntegrable.coeFn_stop hτ A).trans (hA.stoppedProcess τ)
  have hB' := (SquareIntegrable.coeFn_sub B (SquareIntegrable.stop hτ B)).trans
    (hB.sub ((SquareIntegrable.coeFn_stop hτ B).trans (hB.stoppedProcess τ)))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (SquareIntegrable.inner_stop_sub_stop hτ A B ▸ SquareIntegrable.tendsto_integral_inner _ _)
  filter_upwards [eventually_ge_atTop t] with s hts
  refine integral_congr_ae ?_
  filter_upwards [hA', hB'] with ω h₁ h₂
  have hs : ρ ω ≤ s := (hρt ω).trans (WithTop.coe_le_coe.2 hts)
  have hstop (Z : ι → Ω → E) :
      stoppedProcess (stoppedProcess Z ρ) τ s ω = stoppedValue (stoppedProcess Z τ) ρ ω := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess,
      stoppedProcess_eq_of_ge hs]
    rfl
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hstop, hstop, stoppedProcess_eq_of_ge hs]
  rfl

open scoped Classical in
/-- **A stopped martingale is strongly orthogonal to what happens after the stopping time**: for
square-integrable martingales `M` and `N` and a stopping time `τ`, `⟪M^τ, N - N^τ⟫` is a
martingale. -/
theorem IsSquareIntegrable.isStronglyOrthogonal_stoppedProcess_sub
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) 𝓕 P := by
  have hMτ := hM.stoppedProcess hτ
  have hNτ := hN.sub (hN.stoppedProcess hτ)
  refine hMτ.martingale.stronglyAdapted
    |>.isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise
      hNτ.martingale.stronglyAdapted (fun t ↦ (hMτ.memLp_two t).integrable_inner (hNτ.memLp_two t))
      (c := 0) fun s t hst A hA ↦ ?_
  exact hM.integral_inner_stoppedValue_stoppedProcess_sub hN hτ
    (isStoppingTime_piecewise_const hst hA) (t := t)
    (piecewise_le (fun _ _ ↦ WithTop.coe_le_coe.2 hst) fun _ _ ↦ le_rfl)

namespace IsStronglyOrthogonal

/-- If two square-integrable martingales `M` and `N` are strongly orthogonal, then so are `M^τ` and
`N`, for every stopping time `τ`. -/
theorem stoppedProcess_left (h : IsStronglyOrthogonal M N 𝓕 P) (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) N 𝓕 P := by
  borelize ι
  simpa only [add_sub_cancel] using (h.stoppedProcess hM.isStronglyProgressive
    hN.isStronglyProgressive (.of_forall fun ω ↦ (hM.isCadlag ω).isRightContinuous)
    (.of_forall fun ω ↦ (hN.isCadlag ω).isRightContinuous) hτ).add_right
    (hM.isStronglyOrthogonal_stoppedProcess_sub hN hτ)

/-- If two square-integrable martingales `M` and `N` are strongly orthogonal, then so are `M` and
`N^τ`, for every stopping time `τ`. -/
theorem stoppedProcess_right (h : IsStronglyOrthogonal M N 𝓕 P) (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyOrthogonal M (stoppedProcess N τ) 𝓕 P :=
  (h.symm.stoppedProcess_left hN hM hτ).symm

/-- If two square-integrable martingales `M` and `N` are strongly orthogonal, then so are `M^σ` and
`N^τ`, for all stopping times `σ` and `τ`. -/
theorem stoppedProcess_stoppedProcess (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyOrthogonal (stoppedProcess M σ) (stoppedProcess N τ) 𝓕 P :=
  (h.stoppedProcess_left hM hN hσ).stoppedProcess_right (hM.stoppedProcess hσ) hN hτ

end IsStronglyOrthogonal

end TauCeti
