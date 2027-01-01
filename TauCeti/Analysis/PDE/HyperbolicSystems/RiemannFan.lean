/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Elementary waves and Riemann fans of hyperbolic systems

For a system `∂ₜu + ∂ₓf(u) = 0` with states in `Fin m → ℝ`, the flux `f` is *strictly hyperbolic*
on an open set `U` of states, with characteristic speeds `lam 0 < ⋯ < lam (m - 1)` and right
eigenvectors `r k`, when `f` is `C²`, the speeds and eigenvectors are `C¹` on `U`, and at each
`u ∈ U` the vector `r k u` is an eigenvector of `Df(u)` with eigenvalue `lam k u`. The `k`-th
field is *genuinely nonlinear* when `∇λ_k · r_k > 0` and *linearly degenerate* when
`∇λ_k · r_k = 0`.

A *Riemann fan* from a left state `a` to a right state `b` is a profile `W` of the speed
`ξ = x / t`, made of elementary waves of the families `0, …, m - 1` in increasing order of speed,
separated by constant states; whenever one connects `a` to `b`, it gives a weak solution of the
Riemann problem with these states. This file does not construct fans. An elementary `k`-wave
from `p` to `q` is a jump at a single speed `σ` (a Lax shock or a contact discontinuity, or no
wave at all) or a rarefaction fan on an interval `[σ, τ]` of speeds, along which
`lam k (W ξ) = ξ` and `W'(ξ)` is parallel to `r k (W ξ)`. Differentiating `lam k (W ξ) = ξ` shows
that `∇λ_k · r_k ≠ 0` along a rarefaction fan, so a linearly degenerate field has no rarefaction
fans (`TauCeti.IsLinearlyDegenerateOn.not_isRarefactionFan`).

The main theorem says that `u(t, x) = W(x / t)` is then a weak solution with Riemann data. It
writes `u` as the state `a` plus a superposition of jumps: the jump `q - p` at the speed of each
shock, contact or trivial wave, and the infinitesimal jumps `W'(η) dη` at the speeds `η` of each
rarefaction fan. The flux `f(u)` is likewise `f a` plus the corresponding flux jumps, by the
Rankine–Hugoniot condition at the shocks and by `Df(W) W' = lam k (W) W' = η W'` in the fans.
Each of these jumps satisfies the Rankine–Hugoniot condition for its flux jump, so
`TauCeti.isWeakConservationLaw_of_ae_eq_integral` applies.

## Main definitions

* `TauCeti.IsStrictlyHyperbolicOn f U lam r`: strict hyperbolicity on `U`.
* `TauCeti.IsGenuinelyNonlinearOn lam r k U`, `TauCeti.IsLinearlyDegenerateOn lam r k U`: the
  `k`-th field is genuinely nonlinear, or linearly degenerate.
* `TauCeti.IsLaxShock f lam k a b s`, `TauCeti.IsContactDiscontinuity f lam k a b s`: a Lax
  `k`-shock, or a `k`-contact discontinuity, from `a` to `b` with speed `s`.
* `TauCeti.IsRarefactionFan lam r k W σ τ`: a `k`-rarefaction fan on `[σ, τ]`.
* `TauCeti.IsElementaryWave f lam r k W a b σ τ`: an elementary `k`-wave.
* `TauCeti.IsRiemannFanWith f lam r U u σ τ W`: a Riemann fan with intermediate states `u` and
  waves on the speeds `[σ k, τ k]`.
* `TauCeti.IsRiemannFan f lam r U a b W`: a Riemann fan from `a` to `b` with states in `U`.

## Main statements

* `TauCeti.isWeakConservationLaw_of_isRiemannFan`: a Riemann fan `W` of a strictly hyperbolic
  flux gives a weak solution `W(x / t)` of the Riemann problem.
* `TauCeti.IsRarefactionFan.hasDerivWithinAt`: along a `k`-rarefaction fan `∇λ_k · r_k ≠ 0` and
  `W' = (∇λ_k · r_k)⁻¹ r_k`.
* `TauCeti.IsLinearlyDegenerateOn.not_isRarefactionFan`: a linearly degenerate field has no
  rarefaction fans.
* `TauCeti.IsGenuinelyNonlinearOn.not_isLinearlyDegenerateOn`: on a nonempty set, a field is not
  both genuinely nonlinear and linearly degenerate.

## Provenance

The definitions correspond to `LaxShock`, `ContactDiscontinuity`, `IsRarefactionConnection` and
`IsElementaryConnection` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/System/WaveCurve.lean`, Apache-2.0, which parametrize a
rarefaction by its integral curve rather than by its self-similar profile. The proof that fans are
weak solutions is new; PDEAtlas glues the waves of a fan along their sectors
(`PDE/Hyperbolic/ConservationLaw/System/Riemann/WeakSolution.lean`), while here a fan is a
superposition of jumps.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Applied Mathematical Sciences 152, Springer, 2015, Chapter 5, Definition 5.13, p. 248.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter I, §§ 3–4.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §§ 11.1–11.2.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

variable {m : ℕ}

/-- The flux `f` is **strictly hyperbolic** on the open set `U` of states, with characteristic
speeds `lam k` (written `λ_k`) and right eigenvectors `r k`: `f` is `C²` and the speeds and
eigenvectors are `C¹` on `U`, and at each state of `U` the speeds are strictly increasing in `k`
and `r k u` is a nonzero eigenvector of the Jacobian `Df(u)` with eigenvalue `lam k u`. Since the
`m` speeds are distinct, they are all the eigenvalues of `Df(u)`. -/
structure IsStrictlyHyperbolicOn (f : (Fin m → ℝ) → Fin m → ℝ) (U : Set (Fin m → ℝ))
    (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) : Prop where
  /-- The set of states is open. -/
  isOpen : IsOpen U
  /-- The flux is `C²`. -/
  contDiffOn_flux : ContDiffOn ℝ 2 f U
  /-- The characteristic speeds are `C¹`. -/
  contDiffOn_speed (k : Fin m) : ContDiffOn ℝ 1 (lam k) U
  /-- The right eigenvectors are `C¹`. -/
  contDiffOn_eigenvector (k : Fin m) : ContDiffOn ℝ 1 (r k) U
  /-- The characteristic speeds are strictly increasing in `k`. -/
  strictMono_speed : ∀ u ∈ U, StrictMono fun k ↦ lam k u
  /-- `r k u` is an eigenvector of `Df(u)` with eigenvalue `lam k u`. -/
  hasEigenvector : ∀ u ∈ U, ∀ k,
    Module.End.HasEigenvector (fderiv ℝ f u).toLinearMap (lam k u) (r k u)

/-- The `k`-th field is **genuinely nonlinear** on `U`, normalized by `∇λ_k · r_k > 0`. -/
def IsGenuinelyNonlinearOn (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (U : Set (Fin m → ℝ)) : Prop :=
  ∀ u ∈ U, 0 < fderiv ℝ (lam k) u (r k u)

/-- The `k`-th field is **linearly degenerate** on `U`: `∇λ_k · r_k = 0`. -/
def IsLinearlyDegenerateOn (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (U : Set (Fin m → ℝ)) : Prop :=
  ∀ u ∈ U, fderiv ℝ (lam k) u (r k u) = 0

/-- A **Lax `k`-shock** from `a` to `b` with speed `s`: the Rankine–Hugoniot condition, the
compression `λ_k(b) < s < λ_k(a)` of the `k`-th family, and `λ_i(a) < s` for the slower families
`i < k`, `s < λ_i(b)` for the faster families `i > k`. -/
structure IsLaxShock (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ) (k : Fin m)
    (a b : Fin m → ℝ) (s : ℝ) : Prop where
  /-- The Rankine–Hugoniot condition. -/
  rankineHugoniot : f b - f a = s • (b - a)
  /-- The `k`-characteristics on the right run into the shock. -/
  speed_right_lt : lam k b < s
  /-- The `k`-characteristics on the left run into the shock. -/
  lt_speed_left : s < lam k a
  /-- The slower characteristics on the left leave the shock. -/
  speed_left_lt (i : Fin m) : i < k → lam i a < s
  /-- The faster characteristics on the right leave the shock. -/
  lt_speed_right (i : Fin m) : k < i → s < lam i b

/-- A **`k`-contact discontinuity** from `a` to `b` with speed `s`: the Rankine–Hugoniot
condition, with `s` the `k`-th characteristic speed on both sides. -/
structure IsContactDiscontinuity (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (k : Fin m) (a b : Fin m → ℝ) (s : ℝ) : Prop where
  /-- The Rankine–Hugoniot condition. -/
  rankineHugoniot : f b - f a = s • (b - a)
  /-- The speed is the `k`-th characteristic speed on the left. -/
  speed_left : lam k a = s
  /-- The speed is the `k`-th characteristic speed on the right. -/
  speed_right : lam k b = s

/-- A **`k`-rarefaction fan** on the interval `[σ, τ]` of speeds, `σ < τ`: along it
`λ_k(W ξ) = ξ`, and the derivative of `W` is parallel to `r_k(W ξ)`. -/
structure IsRarefactionFan (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (W : ℝ → Fin m → ℝ) (σ τ : ℝ) : Prop where
  /-- The fan occupies a nondegenerate interval of speeds. -/
  lt : σ < τ
  /-- The state at the speed `ξ` has `k`-th characteristic speed `ξ`. -/
  speed_eq : ∀ ξ ∈ Icc σ τ, lam k (W ξ) = ξ
  /-- The derivative of the profile is parallel to the `k`-th eigenvector. -/
  exists_hasDerivWithinAt : ∀ ξ ∈ Icc σ τ, ∃ c : ℝ, HasDerivWithinAt W (c • r k (W ξ)) (Icc σ τ) ξ

/-- An **elementary `k`-wave** from `a` to `b` occupying the speeds `[σ, τ]` of the profile `W`:
no wave, a Lax shock or a contact discontinuity at a single speed `σ = τ`, or a rarefaction fan
from `a` to `b`. -/
inductive IsElementaryWave (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) (k : Fin m) (W : ℝ → Fin m → ℝ) :
    (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → Prop
  /-- No wave: the states on the two sides agree. -/
  | trivial (a : Fin m → ℝ) (σ : ℝ) : IsElementaryWave f lam r k W a a σ σ
  /-- A Lax `k`-shock at the speed `σ`. -/
  | shock {a b : Fin m → ℝ} {σ : ℝ} (h : IsLaxShock f lam k a b σ) :
      IsElementaryWave f lam r k W a b σ σ
  /-- A `k`-contact discontinuity at the speed `σ`. -/
  | contact {a b : Fin m → ℝ} {σ : ℝ} (h : IsContactDiscontinuity f lam k a b σ) :
      IsElementaryWave f lam r k W a b σ σ
  /-- A `k`-rarefaction fan from `a = W σ` to `b = W τ`. -/
  | rarefaction {σ τ : ℝ} (h : IsRarefactionFan lam r k W σ τ) :
      IsElementaryWave f lam r k W (W σ) (W τ) σ τ

/-- `W` is a **Riemann fan** with states in `U`, intermediate states `u 0, …, u m` and the
`k`-th wave on the speeds `[σ k, τ k]`: there is an elementary `k`-wave from `u k` to `u (k + 1)`
on the speeds `[σ k, τ k]` for each family `k`, the intervals of speeds are in increasing order,
and the profile `W` is equal to `u 0` before the first wave, to `u m` after the last one, and to
`u (k + 1)` between the waves `k` and `k + 1`. -/
structure IsRiemannFanWith (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) (U : Set (Fin m → ℝ)) (u : Fin (m + 1) → Fin m → ℝ)
    (σ τ : Fin m → ℝ) (W : ℝ → Fin m → ℝ) : Prop where
  /-- The intermediate states lie in `U`. -/
  mem_states (i : Fin (m + 1)) : u i ∈ U
  /-- The profile takes values in `U`. -/
  mem (ξ : ℝ) : W ξ ∈ U
  /-- The waves are in increasing order of speed. -/
  le_of_lt (k k' : Fin m) : k < k' → τ k ≤ σ k'
  /-- The profile is the left state before the first wave. -/
  eq_left (ξ : ℝ) : (∀ k, ξ < σ k) → W ξ = u 0
  /-- The profile is the right state after the last wave. -/
  eq_right (ξ : ℝ) : (∀ k, τ k < ξ) → W ξ = u (Fin.last m)
  /-- The profile is the intermediate state between consecutive waves. -/
  eq_gap (k k' : Fin m) : k.val + 1 = k'.val → ∀ ξ, τ k < ξ → ξ < σ k' → W ξ = u k.succ
  /-- The `k`-th wave is an elementary `k`-wave from `u k` to `u (k + 1)`. -/
  isElementaryWave (k : Fin m) : IsElementaryWave f lam r k W (u k.castSucc) (u k.succ) (σ k) (τ k)

/-- A **Riemann fan** from `a` to `b` with states in `U`: a Riemann fan with some intermediate
states `a = u 0, …, u m = b` and some intervals of speeds of its waves. -/
def IsRiemannFan (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) (U : Set (Fin m → ℝ)) (a b : Fin m → ℝ)
    (W : ℝ → Fin m → ℝ) : Prop :=
  ∃ (u : Fin (m + 1) → Fin m → ℝ) (σ τ : Fin m → ℝ),
    u 0 = a ∧ u (Fin.last m) = b ∧ IsRiemannFanWith f lam r U u σ τ W

variable {f : (Fin m → ℝ) → Fin m → ℝ} {U : Set (Fin m → ℝ)} {lam : Fin m → (Fin m → ℝ) → ℝ}
  {r : Fin m → (Fin m → ℝ) → Fin m → ℝ} {k : Fin m} {W : ℝ → Fin m → ℝ} {σ τ : ℝ}

/-- Unfolds `TauCeti.IsGenuinelyNonlinearOn`. -/
theorem isGenuinelyNonlinearOn_iff :
    IsGenuinelyNonlinearOn lam r k U ↔ ∀ u ∈ U, 0 < fderiv ℝ (lam k) u (r k u) :=
  Iff.rfl

/-- Unfolds `TauCeti.IsLinearlyDegenerateOn`. -/
theorem isLinearlyDegenerateOn_iff :
    IsLinearlyDegenerateOn lam r k U ↔ ∀ u ∈ U, fderiv ℝ (lam k) u (r k u) = 0 :=
  Iff.rfl

/-- Unfolds `TauCeti.IsRiemannFan`. -/
theorem isRiemannFan_iff {a b : Fin m → ℝ} :
    IsRiemannFan f lam r U a b W ↔ ∃ (u : Fin (m + 1) → Fin m → ℝ) (σ τ : Fin m → ℝ),
      u 0 = a ∧ u (Fin.last m) = b ∧ IsRiemannFanWith f lam r U u σ τ W :=
  Iff.rfl

/-- An elementary wave occupies an interval of speeds. -/
theorem IsElementaryWave.le {a b : Fin m → ℝ} (h : IsElementaryWave f lam r k W a b σ τ) :
    σ ≤ τ := by
  cases h with
  | rarefaction h => exact h.lt.le
  | _ => exact le_rfl

/-- Each wave of a Riemann fan occupies an interval of speeds. -/
theorem IsRiemannFanWith.le {u : Fin (m + 1) → Fin m → ℝ} {σ τ : Fin m → ℝ}
    (h : IsRiemannFanWith f lam r U u σ τ W) (k : Fin m) : σ k ≤ τ k :=
  (h.isElementaryWave k).le

/-- A Riemann fan with intermediate states `u` is a Riemann fan from `u 0` to `u m`. -/
theorem IsRiemannFanWith.isRiemannFan {u : Fin (m + 1) → Fin m → ℝ} {σ τ : Fin m → ℝ}
    (h : IsRiemannFanWith f lam r U u σ τ W) : IsRiemannFan f lam r U (u 0) (u (Fin.last m)) W :=
  ⟨u, σ, τ, rfl, rfl, h⟩

/-- On a nonempty set, a field is not both genuinely nonlinear and linearly degenerate. -/
theorem IsGenuinelyNonlinearOn.not_isLinearlyDegenerateOn (h : IsGenuinelyNonlinearOn lam r k U)
    (hU : U.Nonempty) : ¬IsLinearlyDegenerateOn lam r k U := fun h' ↦
  (h _ hU.some_mem).ne' (h' _ hU.some_mem)

/-- A field with constant speed on an open set of states is linearly degenerate there, as in a
linear system `f(u) = A u`. -/
theorem isLinearlyDegenerateOn_of_forall_eq {c : ℝ} (hU : IsOpen U) (h : ∀ u ∈ U, lam k u = c) :
    IsLinearlyDegenerateOn lam r k U := fun u hu ↦ by
  have hev : lam k =ᶠ[nhds u] fun _ ↦ c :=
    Filter.eventually_of_mem (hU.mem_nhds hu) h
  simp [hev.fderiv_eq]

/-- An elementary wave on a nondegenerate interval of speeds is a rarefaction fan from `W σ` to
`W τ`. -/
theorem IsElementaryWave.isRarefactionFan_of_lt {a b : Fin m → ℝ}
    (h : IsElementaryWave f lam r k W a b σ τ) (hlt : σ < τ) :
    W σ = a ∧ W τ = b ∧ IsRarefactionFan lam r k W σ τ := by
  cases h with
  | rarefaction h => exact ⟨rfl, rfl, h⟩
  | _ => exact absurd hlt (lt_irrefl _)

section Rarefaction

/-- **The derivative of a rarefaction fan.** In a `k`-rarefaction fan, at a speed `ξ` where `λ_k`
is differentiable at `W ξ`, the `k`-th field is not degenerate, `∇λ_k · r_k ≠ 0` at `W ξ`, and
`W'(ξ) = (∇λ_k · r_k)⁻¹ r_k` there: differentiating `λ_k(W ξ) = ξ` along `W' = c r_k` gives
`c ∇λ_k · r_k = 1`. -/
theorem IsRarefactionFan.hasDerivWithinAt (hR : IsRarefactionFan lam r k W σ τ) {ξ : ℝ}
    (hξ : ξ ∈ Icc σ τ) (hlam : DifferentiableAt ℝ (lam k) (W ξ)) :
    fderiv ℝ (lam k) (W ξ) (r k (W ξ)) ≠ 0 ∧
      HasDerivWithinAt W ((fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ)) (Icc σ τ) ξ := by
  obtain ⟨c, hc⟩ := hR.exists_hasDerivWithinAt ξ hξ
  have h₁ := hlam.hasFDerivAt.comp_hasDerivWithinAt ξ hc
  have h₂ : HasDerivWithinAt (lam k ∘ W) 1 (Icc σ τ) ξ :=
    (hasDerivWithinAt_id ξ _).congr (fun η hη ↦ hR.speed_eq η hη) (hR.speed_eq ξ hξ)
  have hmul := (uniqueDiffOn_Icc hR.lt ξ hξ).eq_deriv _ h₁ h₂
  rw [map_smul, smul_eq_mul] at hmul
  refine ⟨right_ne_zero_of_mul_eq_one hmul, ?_⟩
  rwa [eq_inv_of_mul_eq_one_left hmul] at hc

/-- **A linearly degenerate field has no rarefaction fans** passing, at some speed `ξ` of the fan,
through a state of the set where it is linearly degenerate at which `λ_k` is differentiable. -/
theorem IsLinearlyDegenerateOn.not_isRarefactionFan (h : IsLinearlyDegenerateOn lam r k U)
    {ξ : ℝ} (hξ : ξ ∈ Icc σ τ) (hU : W ξ ∈ U) (hlam : DifferentiableAt ℝ (lam k) (W ξ)) :
    ¬IsRarefactionFan lam r k W σ τ := fun hR ↦
  (hR.hasDerivWithinAt hξ hlam).1 (h _ hU)

/-- **A field whose speed is constant along a profile has no rarefaction fan along it**: the speed
of a fan takes the values `σ < τ` at its ends. -/
theorem not_isRarefactionFan_of_forall_eq {c : ℝ} (h : ∀ ξ ∈ Icc σ τ, lam k (W ξ) = c) :
    ¬IsRarefactionFan lam r k W σ τ := fun hR ↦ by
  have hσ := left_mem_Icc.2 hR.lt.le
  have hτ := right_mem_Icc.2 hR.lt.le
  exact hR.lt.ne ((hR.speed_eq σ hσ).symm.trans ((h σ hσ).trans
    ((h τ hτ).symm.trans (hR.speed_eq τ hτ))))

/-- The derivative of a rarefaction fan is continuous on its interval of speeds, when the fan
lies in an open set where `λ_k` is `C¹` and `r_k` is continuous. -/
theorem IsRarefactionFan.continuousOn_derivWithin (hR : IsRarefactionFan lam r k W σ τ)
    (hU : IsOpen U) (hlam : ContDiffOn ℝ 1 (lam k) U) (hr : ContinuousOn (r k) U)
    (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) :
    ContinuousOn (fun ξ ↦ (fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ)) (Icc σ τ) := by
  have hdiff (ξ : ℝ) (hξ : ξ ∈ Icc σ τ) : DifferentiableAt ℝ (lam k) (W ξ) :=
    (hlam.differentiableOn one_ne_zero _ (hWU ξ hξ)).differentiableAt (hU.mem_nhds (hWU ξ hξ))
  have hW : ContinuousOn W (Icc σ τ) := fun ξ hξ ↦
    (hR.hasDerivWithinAt hξ (hdiff ξ hξ)).2.continuousWithinAt
  have hrW : ContinuousOn (fun ξ ↦ r k (W ξ)) (Icc σ τ) := hr.comp hW hWU
  have hD : ContinuousOn (fun ξ ↦ fderiv ℝ (lam k) (W ξ) (r k (W ξ))) (Icc σ τ) :=
    ((hlam.continuousOn_fderiv_of_isOpen hU le_rfl).comp hW hWU).clm_apply hrW
  exact (hD.inv₀ fun ξ hξ ↦ (hR.hasDerivWithinAt hξ (hdiff ξ hξ)).1).smul hrW

/-- The flux along a rarefaction fan has derivative `ξ W'(ξ)`, at a speed `ξ` where `f` and `λ_k`
are differentiable at `W ξ` and `r_k(W ξ)` is an eigenvector of `Df(W ξ)` with eigenvalue
`λ_k(W ξ) = ξ`. -/
theorem IsRarefactionFan.hasDerivWithinAt_flux (hR : IsRarefactionFan lam r k W σ τ) {ξ : ℝ}
    (hξ : ξ ∈ Icc σ τ) (hf : DifferentiableAt ℝ f (W ξ))
    (hlam : DifferentiableAt ℝ (lam k) (W ξ))
    (heig : fderiv ℝ f (W ξ) (r k (W ξ)) = lam k (W ξ) • r k (W ξ)) :
    HasDerivWithinAt (fun η ↦ f (W η))
      (ξ • ((fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ))) (Icc σ τ) ξ := by
  have h := hf.hasFDerivAt.comp_hasDerivWithinAt ξ (hR.hasDerivWithinAt hξ hlam).2
  rwa [map_smul, heig, hR.speed_eq ξ hξ, smul_comm] at h

end Rarefaction

section Waves

variable {E : Type*}

/-- The state of the elementary wave from `p` to `q` on the speeds `[σ, τ]` at the speed `ξ`:
`p` before the wave, `q` after it, and `W ξ` inside it. -/
private def waveState (p q : E) (W : ℝ → E) (σ τ ξ : ℝ) : E :=
  if ξ < σ then p else if τ < ξ then q else W ξ

/-- One step of `sum_waveState_sub`: the increment of `h` along the wave `k` is the increment
of `h` between the states seen after the waves `0, …, k - 1` and after the waves `0, …, k`. -/
private theorem waveState_step {G : Type*} [AddCommGroup G] (h : E → G)
    {u : Fin (m + 1) → E} {σ τ : Fin m → ℝ} {W : ℝ → E} (hστ : ∀ k, σ k ≤ τ k)
    (hord : ∀ k k', k < k' → τ k ≤ σ k') (hleft : ∀ ξ, (∀ k, ξ < σ k) → W ξ = u 0)
    (hgap : ∀ k k' : Fin m, k.val + 1 = k'.val → ∀ ξ, τ k < ξ → ξ < σ k' → W ξ = u k.succ)
    (hσ : ∀ k, σ k < τ k → W (σ k) = u k.castSucc) {ξ : ℝ} (hξ : ∀ k, ξ ≠ σ k ∨ ξ ≠ τ k)
    (k : Fin m) :
    h (waveState (u k.castSucc) (u k.succ) W (σ k) (τ k) ξ) - h (u k.castSucc) =
      h (if ∀ k' : Fin m, k'.val < k.succ.val → τ k' < ξ then u k.succ else W ξ) -
        h (if ∀ k' : Fin m, k'.val < k.castSucc.val → τ k' < ξ then u k.castSucc else W ξ) := by
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hB : ∀ k' : Fin m, k'.val < k.val + 1 → τ k' < ξ
  · have hτ := hB k (Nat.lt_succ_self _)
    rw [ite_eq_left hB, ite_eq_left fun k' hk' ↦ hB k' (hk'.trans (Nat.lt_succ_self _)), waveState,
      ite_eq_right (not_lt.2 ((hστ k).trans hτ.le)), ite_eq_left hτ]
  by_cases hA : ∀ k' : Fin m, k'.val < k.val → τ k' < ξ
  · rw [ite_eq_right hB, ite_eq_left hA]
    have hτ : ξ ≤ τ k := not_lt.1 fun hτ ↦ hB fun k' hk' ↦
      (Nat.lt_succ_iff_lt_or_eq.1 hk').elim (hA k') fun he ↦ Fin.ext he ▸ hτ
    unfold waveState
    rw [ite_eq_right (not_lt.2 hτ)]
    split_ifs with hσk
    · congr 1
      rcases Nat.eq_zero_or_pos k.val with h0 | hpos
      · rw [hleft ξ fun k' ↦ hσk.trans_le ?_, show k.castSucc = 0 from Fin.ext h0]
        rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.2 (h0 ▸ Nat.zero_le k'.val)) with he | hlt
        · rw [he]
        · exact (hστ k).trans (hord k k' hlt)
      · have hlt : k.val - 1 < m := by omega
        rw [hgap ⟨k.val - 1, hlt⟩ k (show k.val - 1 + 1 = k.val by omega) ξ
            (hA _ (show k.val - 1 < k.val by omega)) hσk,
          show (⟨k.val - 1, hlt⟩ : Fin m).succ = k.castSucc from Fin.ext (by simp; omega)]
    · rfl
  · rw [ite_eq_right hB, ite_eq_right hA, sub_self, sub_eq_zero]
    simp only [not_forall, not_lt] at hA
    obtain ⟨k', hk', hτk'⟩ := hA
    have hσk : ξ ≤ σ k := hτk'.trans (hord k' k (Fin.lt_def.2 hk'))
    unfold waveState
    rcases hσk.lt_or_eq with hlt | heq
    · rw [ite_eq_left hlt]
    · have hστk : σ k < τ k := (hστ k).lt_of_ne fun he ↦ (hξ k).elim (· heq) (· (heq.trans he))
      rw [ite_eq_right (not_lt.2 heq.ge), ite_eq_right (not_lt.2 (heq.le.trans (hστ k))), heq,
        hσ k hστk]

/-- **The states of the waves of a fan telescope.** At a speed `ξ` that is not the speed of a
single-speed wave, the waves faster than `ξ` are at their left states and those slower than `ξ`
at their right states, so the increments of any function `h` along the waves add up to
`h (W ξ) - h (u 0)`. -/
private theorem sum_waveState_sub {G : Type*} [AddCommGroup G] (h : E → G)
    {u : Fin (m + 1) → E} {σ τ : Fin m → ℝ} {W : ℝ → E} (hστ : ∀ k, σ k ≤ τ k)
    (hord : ∀ k k', k < k' → τ k ≤ σ k') (hleft : ∀ ξ, (∀ k, ξ < σ k) → W ξ = u 0)
    (hright : ∀ ξ, (∀ k, τ k < ξ) → W ξ = u (Fin.last m))
    (hgap : ∀ k k' : Fin m, k.val + 1 = k'.val → ∀ ξ, τ k < ξ → ξ < σ k' → W ξ = u k.succ)
    (hσ : ∀ k, σ k < τ k → W (σ k) = u k.castSucc) {ξ : ℝ} (hξ : ∀ k, ξ ≠ σ k ∨ ξ ≠ τ k) :
    ∑ k, (h (waveState (u k.castSucc) (u k.succ) W (σ k) (τ k) ξ) - h (u k.castSucc)) =
      h (W ξ) - h (u 0) := by
  let V : Fin (m + 1) → E := fun j ↦ if ∀ k : Fin m, k.val < j.val → τ k < ξ then u j else W ξ
  have hV0 : V 0 = u 0 := ite_eq_left fun k hk ↦ absurd hk (Nat.not_lt_zero _)
  have hVm : V (Fin.last m) = W ξ := by
    by_cases hall : ∀ k : Fin m, k.val < (Fin.last m).val → τ k < ξ
    · simp only [V, ite_eq_left hall]
      exact (hright ξ fun k ↦ hall k k.isLt).symm
    · exact ite_eq_right hall
  rw [Finset.sum_congr rfl fun k _ ↦ waveState_step h hστ hord hleft hgap hσ hξ k,
    Fin.sum_univ_succ_sub_castSucc (fun j ↦ h (V j)), hVm, hV0]

end Waves

/-- The measure `ν` of speeds and the jumps `g` represent the elementary wave from `p` to
`q` on the speeds `[σ, τ]`: the jumps add up to `q - p`, and away from the speed of a
single-speed wave, the jumps at speeds `η ≤ ξ` add up to the state of the wave at `ξ` minus `p`,
and the flux jumps `η g η` to the corresponding difference of fluxes. -/
private structure IsWaveMeasure (f : (Fin m → ℝ) → Fin m → ℝ) (p q : Fin m → ℝ)
    (W : ℝ → Fin m → ℝ) (σ τ : ℝ) (ν : Measure ℝ) (g : ℝ → Fin m → ℝ) : Prop where
  integrable : Integrable g ν
  integrable_smul : Integrable (fun η ↦ η • g η) ν
  integral_eq : ∫ η, g η ∂ν = q - p
  integral_Iic : ∀ ξ, ξ ≠ σ ∨ ξ ≠ τ →
    ∫ η, (Iic ξ).indicator g η ∂ν = waveState p q W σ τ ξ - p ∧
    ∫ η, (Iic ξ).indicator (fun η ↦ η • g η) η ∂ν = f (waveState p q W σ τ ξ) - f p

/-- A jump at the single speed `σ` satisfying the Rankine–Hugoniot condition is the unit mass at
`σ` with jump `q - p`. -/
private theorem isWaveMeasure_dirac {p q : Fin m → ℝ} (hRH : f q - f p = σ • (q - p)) :
    IsWaveMeasure f p q W σ σ (.dirac σ) fun _ ↦ q - p := by
  refine ⟨integrable_const _, integrable_dirac'
    (continuous_id.smul continuous_const).stronglyMeasurable eNorm_lt_top, by simp,
    fun ξ hξ ↦ ?_⟩
  have hξσ : ξ ≠ σ := hξ.elim id id
  simp only [integral_dirac, waveState, indicator_apply, mem_Iic]
  rcases hξσ.lt_or_gt with h | h
  · simp [h, not_le.2 h]
  · simp [h, not_lt.2 h.le, h.le, hRH]

/-- A rarefaction fan of a strictly hyperbolic flux is Lebesgue measure on its interval of speeds,
with density `W'`. -/
private theorem IsRarefactionFan.isWaveMeasure (hhyp : IsStrictlyHyperbolicOn f U lam r)
    (hR : IsRarefactionFan lam r k W σ τ) (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) :
    IsWaveMeasure f (W σ) (W τ) W σ τ (volume.restrict (Icc σ τ))
      fun ξ ↦ (fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ) := by
  have hdiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (Fin m → ℝ) → F}
      {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g U) (hn : n ≠ 0)
      {ξ : ℝ} (hξ : ξ ∈ Icc σ τ) : DifferentiableAt ℝ g (W ξ) :=
    (hg.differentiableOn hn _ (hWU ξ hξ)).differentiableAt (hhyp.isOpen.mem_nhds (hWU ξ hξ))
  have hg := hR.continuousOn_derivWithin hhyp.isOpen (hhyp.contDiffOn_speed k)
    (hhyp.contDiffOn_eigenvector k).continuousOn hWU
  have hsg := continuousOn_id.smul hg
  have hW (ξ : ℝ) (hξ : ξ ∈ Icc σ τ) :=
    (hR.hasDerivWithinAt hξ (hdiff (hhyp.contDiffOn_speed k) one_ne_zero hξ)).2
  have hfW (ξ : ℝ) (hξ : ξ ∈ Icc σ τ) := hR.hasDerivWithinAt_flux hξ
    (hdiff hhyp.contDiffOn_flux two_ne_zero hξ) (hdiff (hhyp.contDiffOn_speed k) one_ne_zero hξ)
    (hhyp.hasEigenvector _ (hWU ξ hξ) k).apply_eq_smul
  -- FTC on `[σ, ζ]` for `ζ ∈ [σ, τ]`.
  have hftc {F F' : ℝ → Fin m → ℝ} (hF : ∀ η ∈ Icc σ τ, HasDerivWithinAt F (F' η) (Icc σ τ) η)
      (hF' : ContinuousOn F' (Icc σ τ)) {ζ : ℝ} (hζ : ζ ∈ Icc σ τ) :
      ∫ η in σ..ζ, F' η = F ζ - F σ :=
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivWithinAt_uIcc
      (fun η hη ↦ by
        rw [uIcc_of_le hζ.1] at hη ⊢
        exact (hF η ⟨hη.1, hη.2.trans hζ.2⟩).mono (Icc_subset_Icc_right hζ.2))
      ((hF'.mono (Icc_subset_Icc_right hζ.2)).intervalIntegrable_of_Icc hζ.1)
  have hclamp (ξ : ℝ) : max σ (min ξ τ) ∈ Icc σ τ :=
    ⟨le_max_left _ _, max_le hR.lt.le (min_le_right _ _)⟩
  have hstate (ξ : ℝ) : waveState (W σ) (W τ) W σ τ ξ = W (max σ (min ξ τ)) := by
    unfold waveState
    split_ifs with h₁ h₂
    · rw [max_eq_left ((min_le_left _ _).trans h₁.le)]
    · rw [min_eq_right h₂.le, max_eq_right hR.lt.le]
    · rw [min_eq_left (not_lt.1 h₂), max_eq_right (not_lt.1 h₁)]
  refine ⟨hg.integrableOn_Icc, hsg.integrableOn_Icc, ?_, fun ξ _ ↦ ?_⟩
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.lt.le,
      hftc hW hg (right_mem_Icc.2 hR.lt.le)]
  · rw [TauCeti.intervalIntegral.setIntegral_Icc_indicator_Iic _ _ _ _ Real.volume_singleton,
      TauCeti.intervalIntegral.setIntegral_Icc_indicator_Iic _ _ _ _ Real.volume_singleton, hstate,
      hftc hW hg (hclamp ξ), hftc hfW hsg (hclamp ξ)]
    exact ⟨rfl, rfl⟩

/-- **An elementary wave is a superposition of jumps**: a jump at a single speed `σ` is the unit
mass at `σ`, and a rarefaction fan is Lebesgue measure on its speeds with density `W'`. -/
private theorem IsElementaryWave.exists_isWaveMeasure (hhyp : IsStrictlyHyperbolicOn f U lam r)
    {p q : Fin m → ℝ} (hwave : IsElementaryWave f lam r k W p q σ τ) (hWU : ∀ ξ, W ξ ∈ U) :
    ∃ (ν : Measure ℝ) (g : ℝ → Fin m → ℝ), IsWaveMeasure f p q W σ τ ν g := by
  cases hwave with
  | trivial => exact ⟨_, _, isWaveMeasure_dirac (by simp)⟩
  | shock h => exact ⟨_, _, isWaveMeasure_dirac h.rankineHugoniot⟩
  | contact h => exact ⟨_, _, isWaveMeasure_dirac h.rankineHugoniot⟩
  | rarefaction h => exact ⟨_, _, h.isWaveMeasure hhyp fun ξ _ ↦ hWU ξ⟩

/-- Almost every point of the half-plane `t > 0` lies on none of the finitely many lines
`x = σ k * t`. -/
private theorem ae_ne_mul (σ : Fin m → ℝ) :
    ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)),
      0 < z.1 ∧ ∀ k, z.2 ≠ σ k * z.1 := by
  have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ ∀ k, z.2 ≠ σ k * z.1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.iInter fun k ↦
      (measurableSet_eq_fun measurable_snd (measurable_const.mul measurable_fst)).compl)
  rw [Measure.ae_prod_iff_ae_ae hS]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  filter_upwards [eventually_all.2 fun k ↦ Measure.ae_ne volume (σ k * t)] with x hx
  exact ⟨ht, hx⟩

/-- The jumps of the waves of a Riemann fan, `(k, η) ↦ g k η` for the measure
`∑ k, (ν k).map (Prod.mk k)`, superpose to the fan: at almost every `(t, x)` with `t > 0` the
state `W (x / t)` and its flux are the left state and its flux plus the jumps at the speeds at
most `x / t`. -/
private theorem IsRiemannFanWith.ae_eq_integral {u : Fin (m + 1) → Fin m → ℝ} {σ τ : Fin m → ℝ}
    (hW : IsRiemannFanWith f lam r U u σ τ W) {ν : Fin m → Measure ℝ}
    {g : Fin m → ℝ → Fin m → ℝ}
    (hνg : ∀ k, IsWaveMeasure f (u k.castSucc) (u k.succ) W (σ k) (τ k) (ν k) (g k)) :
    ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume),
      W (z.2 / z.1) = u 0 + ∫ i, (if z.2 < i.2 * z.1 then 0 else g i.1 i.2)
        ∂(∑ k, (ν k).map (Prod.mk k)) ∧
      f (W (z.2 / z.1)) = f (u 0) + ∫ i, (if z.2 < i.2 * z.1 then 0 else i.2 • g i.1 i.2)
        ∂(∑ k, (ν k).map (Prod.mk k)) := by
  have hσ (k : Fin m) (hlt : σ k < τ k) : W (σ k) = u k.castSucc :=
    ((hW.isElementaryWave k).isRarefactionFan_of_lt hlt).1
  filter_upwards [ae_ne_mul σ] with z ⟨hz, hzσ⟩
  have hξ (k : Fin m) : z.2 / z.1 ≠ σ k ∨ z.2 / z.1 ≠ τ k :=
    Or.inl fun h ↦ hzσ k (by rw [← h, div_mul_cancel₀ _ hz.ne'])
  have hind (F : Fin m → ℝ → Fin m → ℝ) (i : Fin m × ℝ) :
      (if z.2 < i.2 * z.1 then 0 else F i.1 i.2) = (Iic (z.2 / z.1)).indicator (F i.1) i.2 := by
    simp only [indicator_apply, mem_Iic, le_div_iff₀ hz, ← not_le, ite_not]
  simp only [hind g, hind fun k η ↦ η • g k η]
  rw [integral_sum_map_prodMk fun k _ ↦ (hνg k).integrable.indicator measurableSet_Iic,
    integral_sum_map_prodMk fun k _ ↦ (hνg k).integrable_smul.indicator measurableSet_Iic]
  simp only [fun k ↦ ((hνg k).integral_Iic _ (hξ k)).1, fun k ↦ ((hνg k).integral_Iic _ (hξ k)).2]
  have hid := sum_waveState_sub id hW.le hW.le_of_lt hW.eq_left hW.eq_right hW.eq_gap hσ hξ
  simp only [id] at hid
  rw [hid, sum_waveState_sub f hW.le hW.le_of_lt hW.eq_left hW.eq_right hW.eq_gap hσ hξ]
  exact ⟨by abel, by abel⟩

/-- **A Riemann fan is a weak solution of the Riemann problem.** For a strictly hyperbolic flux
and a Riemann fan `W` from `a` to `b`, `u(t, x) = W(x / t)` is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with the Riemann datum `riemannData a b`. -/
theorem isWeakConservationLaw_of_isRiemannFan (hhyp : IsStrictlyHyperbolicOn f U lam r)
    {a b : Fin m → ℝ} (hW : IsRiemannFan f lam r U a b W) :
    IsWeakConservationLaw f (riemannData a b) (fun t x ↦ W (x / t)) := by
  obtain ⟨u, σ, τ, rfl, rfl, hW⟩ := hW
  choose ν g hνg using fun k ↦ (hW.isElementaryWave k).exists_isWaveMeasure hhyp hW.mem
  have hc : Integrable (fun i ↦ g i.1 i.2) (∑ k, (ν k).map (Prod.mk k)) :=
    integrable_sum_map_prodMk_iff.2 fun k _ ↦ (hνg k).integrable
  have hsc : Integrable (fun i ↦ i.2 • g i.1 i.2) (∑ k, (ν k).map (Prod.mk k)) :=
    integrable_sum_map_prodMk_iff.2 fun k _ ↦ (hνg k).integrable_smul
  have htot : u 0 + ∫ i, g i.1 i.2 ∂(∑ k, (ν k).map (Prod.mk k)) = u (Fin.last m) := by
    rw [integral_sum_map_prodMk fun k _ ↦ (hνg k).integrable]
    simp only [fun k ↦ (hνg k).integral_eq]
    rw [Fin.sum_univ_succ_sub_castSucc u]
    abel
  simpa only [htot] using isWeakConservationLaw_of_ae_eq_integral (u := fun t x ↦ W (x / t)) f (u 0)
    measurable_snd.aemeasurable hc hsc (hW.ae_eq_integral hνg)

end TauCeti
