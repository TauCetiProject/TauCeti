/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.GoodIntegrator.Basic
public import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Probability.Process.GoodIntegrator.Maximal
import TauCeti.Probability.Process.SimpleProcess.Stopping

/-!
# Stopped good integrators

Let `X` be a strongly adapted good integrator and let `τ` be a random time, which need not be a
stopping time, nor even be measurable. For a second countable time index with its order topology, if
the paths of `X` are almost surely right-continuous, this file shows that the process `X^τ` stopped
at `τ` and the process `X^{τ-}` stopped strictly before `τ` are good integrators. The paths need not
have left limits, and the measure is arbitrary. Stopping strictly before `τ` is used to reduce to
bounded processes: if `X` is càdlàg and `τ` is the infimum of the times at which the norm of
`X - X ⊥` exceeds a level, with `τ = ⊤` if there are none, then `(X - X ⊥)^{τ-}` is bounded,
whatever the size of the jump of `X` at `τ`.

Both results follow from the maximal inequality for the elementary integral over a whole interval of
times, because `V ●[B] X^τ = (V ●[B] X)^τ` and, for paths with a left limit at `τ`,
`V ●[B] X^{τ-} = (V ●[B] X)^{τ-}`. Along a path without a left limit at `τ`, the convention for the
left value gives `X^{τ-} = X^τ`.

If `X^{τ-}` is bounded in probability on each `[⊥, t]`, it is a good integrator without any
assumption on the time index, which needs no topology, nor on the paths. Indeed the elementary
integral of `V` against `X^{τ-}` at time `T` is, along each path, the value of `V ●[B] X` at a time
of a finite set which depends only on `V` and `T`, up to a single increment of `X^{τ-}` paired with
a value of `V` (`TauCeti.SimpleProcess.exists_norm_integral_stoppedProcessBefore_sub_le`), and the
maximal inequality along a finite set of times suffices.

## Main statements

* `ContinuousLinearMap.IsGoodIntegrator.stoppedProcess`: for a second countable time index with its
  order topology and almost surely right-continuous paths, `X^τ` is a good integrator.
* `ContinuousLinearMap.IsGoodIntegrator.stoppedProcessBefore_of_exists_measure_le`: `X^{τ-}` is a
  good integrator if, on each `[⊥, t]`, its norm exceeds a large level with small probability. No
  topology on the time index, no path regularity and no hypothesis on the measure are needed.
* `ContinuousLinearMap.IsGoodIntegrator.stoppedProcessBefore_of_norm_le`: the special case in which
  `X^{τ-}` is almost surely bounded, uniformly on each `[⊥, t]`.
* `ContinuousLinearMap.IsGoodIntegrator.stoppedProcessBefore`: for a second countable time index
  with its order topology and almost surely right-continuous paths, `X^{τ-}` is a good integrator.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

That `X^{τ-}` is a good integrator if it is bounded is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Theorem.lean` by Rémy Degenne. The decomposition of the
integral at the last grid time before `τ` is the same; the proofs here were written for this file.
-/

public section

open Filter MeasureTheory TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap.IsGoodIntegrator

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω}

/-- For a second countable time index with its order topology, a strongly adapted good integrator
with almost surely right-continuous paths, stopped at any random time, is a good integrator. The
random time need not be a stopping time, nor be measurable. -/
protected theorem stoppedProcess [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hX : IsGoodIntegrator B X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsGoodIntegrator B (stoppedProcess X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hX.exists_measure_lt_iSup_eNorm_integral_le hXa hXrc 1 t hε
  refine ⟨C + 1, fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans (hC V hV)⟩
  rw [Set.mem_ofPred_eq, ← V.stoppedProcess_integral, stoppedProcess_apply] at hω
  have hle : (min (t : WithTop ι) (τ ω)).untopA ≤ t := WithTop.untopA_le (min_le_left _ _)
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(V ●[B] X) u ω‖ₑ) _ hle)
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀).2 ((lt_add_one C).trans_le hω)

/-- A strongly adapted good integrator `X`, stopped strictly before a random time `τ`, is a good
integrator if, for every time `t`, the norm of `X^{τ-}` exceeds a large level on `[⊥, t]` with
probability as small as wanted. The random time need not be a stopping time, and the paths of `X`
are arbitrary. -/
theorem stoppedProcessBefore_of_exists_measure_le (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (τ : Ω → WithTop ι)
    (h : ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ,
      P {ω | ¬ ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c} ≤ ε) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC⟩ := isGoodIntegrator_iff.1 hX t (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨c, hc⟩ := h t (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨C + 2 * ‖B‖ * 1 * c, fun V hV ↦ ?_⟩
  have hS : (insert ⊥ (insert t (V.endpoints : Set ι))).Countable :=
    (V.endpoints.countable_toSet.insert t).insert ⊥
  calc P {ω | C + 2 * ‖B‖ * 1 * c ≤ ‖(V ●[B] stoppedProcessBefore X τ) t ω‖}
      ≤ P ({ω | ∃ u ∈ insert ⊥ (insert t (V.endpoints : Set ι)), u ≤ t ∧
            C ≤ ‖(V ●[B] X) u ω‖} ∪
          {ω | ¬ ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c}) := by
        refine measure_mono fun ω hω ↦ or_iff_not_imp_right.2 fun hω' ↦ ?_
        obtain ⟨u, huS, hut, hu⟩ := V.exists_norm_integral_stoppedProcessBefore_sub_le (B := B)
          (fun s _ ↦ hV s ω) (not_not.1 hω')
        refine ⟨u, huS, hut, ?_⟩
        rw [Set.mem_ofPred_eq] at hω
        linarith [norm_le_norm_add_norm_sub' ((V ●[B] stoppedProcessBefore X τ) t ω)
          ((V ●[B] X) u ω)]
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans
        (add_le_add (hXa.measure_exists_le_norm_integral_le hC V hV hS) hc)
    _ = ε := ENNReal.add_halves ε

/-- A strongly adapted good integrator `X`, stopped strictly before a random time `τ`, is a good
integrator if `X^{τ-}` is almost surely bounded on each `[⊥, t]`, by a constant which may depend on
`t`. The random time need not be a stopping time, and the paths of `X` are arbitrary. -/
theorem stoppedProcessBefore_of_norm_le (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ι}
    (hc : ∀ t, ∃ c, ∀ᵐ ω ∂P, ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P :=
  hX.stoppedProcessBefore_of_exists_measure_le hXa τ fun t _ _ ↦
    (hc t).imp fun _ hc ↦ (ae_iff.1 hc).le.trans zero_le

/-- For a second countable time index with its order topology, a strongly adapted good integrator
with almost surely right-continuous paths, stopped strictly before any random time, is a good
integrator. The paths need not have left limits, the random time need not be a stopping time, nor be
measurable, and the measure is arbitrary. -/
protected theorem stoppedProcessBefore [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hX : IsGoodIntegrator B X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hX.exists_measure_lt_iSup_eNorm_integral_le hXa hXrc 1 t hε
  refine ⟨C + 1, fun V hV ↦ (measure_mono fun ω hCω ↦ ?_).trans (hC V hV)⟩
  by_contra hsup
  rw [Set.mem_ofPred_eq, not_lt] at hsup
  have hle (s : ι) (hs : s ≤ t) : ‖(V ●[B] X) s ω‖ ≤ C := by
    have := (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(V ●[B] X) u ω‖ₑ) s hs).trans hsup
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC₀] at this
  refine (lt_add_one C).not_ge (le_trans hCω ?_)
  by_cases hlim : ∀ r : ι, τ ω = r → ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)
  · rw [← V.stoppedProcessBefore_integral hlim]
    rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
    · exact (stoppedProcessBefore_of_lt (X := V ●[B] X) ht) ▸ hle t le_rfl
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
    have hrt : r ≤ t := WithTop.coe_le_coe.1 (hr ▸ ht)
    rw [stoppedProcessBefore_of_eq_coe hr.symm hrt]
    exact leftLimProcess_mem_of_isClosed_of_forall_le (A := {x | ‖x‖ ≤ C})
      (isClosed_le continuous_norm continuous_const) fun s hs ↦ hle s (hs.trans hrt)
  · -- without a left limit at `τ`, stopping strictly before `τ` is stopping at `τ`
    push Not at hlim
    obtain ⟨r, hr, hX⟩ := hlim
    rw [V.integral_apply_congr fun s _ ↦ stoppedProcessBefore_of_not_tendsto hr
      (not_exists.2 hX) s, ← V.stoppedProcess_integral, stoppedProcess_apply]
    exact hle _ (WithTop.untopA_le (min_le_left _ _))

end ContinuousLinearMap.IsGoodIntegrator
