/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.BigOperators.Fin

/-!
# Elementary waves and Riemann fans of hyperbolic systems

For a system `∂ₜu + ∂ₓf(u) = 0` with states in `Fin m → ℝ`, the flux `f` is *strictly hyperbolic*
on an open set `U` of states, with characteristic speeds `lam 0 < ⋯ < lam (m - 1)` and right
eigenvectors `r k`, when `Df(u) (r k u) = lam k u • r k u` at each `u ∈ U`. The Riemann problem
with left state `a` and right state `b` is solved by a *Riemann fan*: a profile `W` of the speed
`ξ = x / t`, made of elementary waves of the families `0, …, m - 1` in increasing order of speed,
separated by constant states. An elementary `k`-wave from `p` to `q` is a jump at a single speed
`σ` (a Lax shock or a contact discontinuity, or no wave at all) or a rarefaction fan on an
interval `[σ, τ]` of speeds, along which `lam k (W ξ) = ξ` and `W'(ξ)` is parallel to
`r k (W ξ)`.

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
* `TauCeti.IsElementaryWave f lam r k a b W σ τ`: an elementary `k`-wave.
* `TauCeti.IsRiemannFan f lam r U a b W`: a Riemann fan from `a` to `b` with states in `U`.

## Main statements

* `TauCeti.isWeakConservationLaw_of_isRiemannFan`: a Riemann fan `W` gives the weak solution
  `W(x / t)` of the Riemann problem.
* `TauCeti.IsRarefactionFan.hasDerivWithinAt`: along a `k`-rarefaction fan `∇λ_k · r_k ≠ 0` and
  `W' = (∇λ_k · r_k)⁻¹ r_k`.

## Provenance

The definitions follow the roadmap's statements. They correspond to `LaxShock`,
`ContactDiscontinuity`, `IsRarefactionConnection` and `IsElementaryConnection` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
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
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

variable {m : ℕ}

/-- The flux `f` is **strictly hyperbolic** on the open set `U` of states, with characteristic
speeds `lam k` (written `λ_k`) and right eigenvectors `r k`: `f` is `C²` and the speeds and
eigenvectors are `C¹` on `U`, and at each state of `U` the speeds are strictly increasing in `k`
and `r k u` is a nonzero eigenvector of the Jacobian `Df(u)` with eigenvalue `lam k u`. -/
def IsStrictlyHyperbolicOn (f : (Fin m → ℝ) → Fin m → ℝ) (U : Set (Fin m → ℝ))
    (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧ (∀ k, ContDiffOn ℝ 1 (lam k) U ∧ ContDiffOn ℝ 1 (r k) U) ∧
    ∀ u ∈ U, StrictMono (fun k ↦ lam k u) ∧
      ∀ k, r k u ≠ 0 ∧ fderiv ℝ f u (r k u) = lam k u • r k u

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
def IsLaxShock (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ) (k : Fin m)
    (a b : Fin m → ℝ) (s : ℝ) : Prop :=
  f b - f a = s • (b - a) ∧ lam k b < s ∧ s < lam k a ∧ (∀ i, i < k → lam i a < s) ∧
    ∀ i, k < i → s < lam i b

/-- A **`k`-contact discontinuity** from `a` to `b` with speed `s`: the Rankine–Hugoniot
condition, with `s` the `k`-th characteristic speed on both sides. -/
def IsContactDiscontinuity (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (k : Fin m) (a b : Fin m → ℝ) (s : ℝ) : Prop :=
  f b - f a = s • (b - a) ∧ lam k a = s ∧ lam k b = s

/-- A **`k`-rarefaction fan** on the interval `[σ, τ]` of speeds, `σ < τ`: along it
`λ_k(W ξ) = ξ`, and the derivative of `W` is parallel to `r_k(W ξ)`. -/
def IsRarefactionFan (lam : Fin m → (Fin m → ℝ) → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (W : ℝ → Fin m → ℝ) (σ τ : ℝ) : Prop :=
  σ < τ ∧ ∀ ξ ∈ Icc σ τ, lam k (W ξ) = ξ ∧ ∃ c : ℝ, HasDerivWithinAt W (c • r k (W ξ)) (Icc σ τ) ξ

/-- An **elementary `k`-wave** from `a` to `b` occupying the speeds `[σ, τ]` of the profile `W`:
no wave (`a = b`) or a Lax shock or contact discontinuity at the single speed `σ = τ`, or a
rarefaction fan from `a` to `b`. -/
def IsElementaryWave (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) (k : Fin m) (a b : Fin m → ℝ) (W : ℝ → Fin m → ℝ)
    (σ τ : ℝ) : Prop :=
  (a = b ∧ σ = τ) ∨ (σ = τ ∧ (IsLaxShock f lam k a b σ ∨ IsContactDiscontinuity f lam k a b σ)) ∨
    (W σ = a ∧ W τ = b ∧ IsRarefactionFan lam r k W σ τ)

/-- A **Riemann fan** from `a` to `b` with states in `U`: intermediate states
`a = u 0, …, u m = b`, with an elementary `k`-wave from `u k` to `u (k + 1)` on the speeds
`[σ k, τ k]` for each family `k`, the intervals of speeds being in increasing order, and the
profile `W` equal to `a` before the first wave, to `b` after the last one, and to `u (k + 1)`
between the waves `k` and `k + 1`. -/
def IsRiemannFan (f : (Fin m → ℝ) → Fin m → ℝ) (lam : Fin m → (Fin m → ℝ) → ℝ)
    (r : Fin m → (Fin m → ℝ) → Fin m → ℝ) (U : Set (Fin m → ℝ)) (a b : Fin m → ℝ)
    (W : ℝ → Fin m → ℝ) : Prop :=
  ∃ (u : Fin (m + 1) → Fin m → ℝ) (σ τ : Fin m → ℝ),
    u 0 = a ∧ u (Fin.last m) = b ∧ (∀ i, u i ∈ U) ∧ (∀ ξ, W ξ ∈ U) ∧
    (∀ k, σ k ≤ τ k) ∧ (∀ k k', k < k' → τ k ≤ σ k') ∧
    (∀ ξ, (∀ k, ξ < σ k) → W ξ = a) ∧ (∀ ξ, (∀ k, τ k < ξ) → W ξ = b) ∧
    (∀ k k' : Fin m, k.val + 1 = k'.val → ∀ ξ, τ k < ξ → ξ < σ k' → W ξ = u k.succ) ∧
    ∀ k, IsElementaryWave f lam r k (u k.castSucc) (u k.succ) W (σ k) (τ k)

variable {f : (Fin m → ℝ) → Fin m → ℝ} {U : Set (Fin m → ℝ)} {lam : Fin m → (Fin m → ℝ) → ℝ}
  {r : Fin m → (Fin m → ℝ) → Fin m → ℝ} {k : Fin m} {W : ℝ → Fin m → ℝ} {σ τ : ℝ}

section Rarefaction

/-- **The derivative of a rarefaction fan.** In a `k`-rarefaction fan with states in `U`, the
`k`-th field is not degenerate along the fan, `∇λ_k · r_k ≠ 0` at `W ξ`, and
`W'(ξ) = (∇λ_k · r_k)⁻¹ r_k` there: differentiating `λ_k(W ξ) = ξ` along `W' = c r_k` gives
`c ∇λ_k · r_k = 1`. -/
theorem IsRarefactionFan.hasDerivWithinAt (hhyp : IsStrictlyHyperbolicOn f U lam r)
    (hR : IsRarefactionFan lam r k W σ τ) (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) {ξ : ℝ}
    (hξ : ξ ∈ Icc σ τ) :
    fderiv ℝ (lam k) (W ξ) (r k (W ξ)) ≠ 0 ∧
      HasDerivWithinAt W ((fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ)) (Icc σ τ) ξ := by
  obtain ⟨c, hc⟩ := (hR.2 ξ hξ).2
  have hlam : HasFDerivAt (lam k) (fderiv ℝ (lam k) (W ξ)) (W ξ) :=
    ((((hhyp.2.2.1 k).1.differentiableOn one_ne_zero) _ (hWU ξ hξ)).differentiableAt
      (hhyp.1.mem_nhds (hWU ξ hξ))).hasFDerivAt
  have h₁ := hlam.comp_hasDerivWithinAt ξ hc
  have h₂ : HasDerivWithinAt (lam k ∘ W) 1 (Icc σ τ) ξ :=
    (hasDerivWithinAt_id ξ _).congr (fun η hη ↦ (hR.2 η hη).1) (hR.2 ξ hξ).1
  have hmul := (uniqueDiffOn_Icc hR.1 ξ hξ).eq_deriv _ h₁ h₂
  rw [map_smul, smul_eq_mul] at hmul
  refine ⟨right_ne_zero_of_mul_eq_one hmul, ?_⟩
  rwa [eq_inv_of_mul_eq_one_left hmul] at hc

/-- The derivative of a rarefaction fan is continuous on its interval of speeds. -/
private theorem IsRarefactionFan.continuousOn_deriv (hhyp : IsStrictlyHyperbolicOn f U lam r)
    (hR : IsRarefactionFan lam r k W σ τ) (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) :
    ContinuousOn (fun ξ ↦ (fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ)) (Icc σ τ) := by
  have hW : ContinuousOn W (Icc σ τ) := fun ξ hξ ↦
    ((hR.hasDerivWithinAt hhyp hWU hξ).2).continuousWithinAt
  have hr : ContinuousOn (fun ξ ↦ r k (W ξ)) (Icc σ τ) :=
    (hhyp.2.2.1 k).2.continuousOn.comp hW hWU
  have hD : ContinuousOn (fun ξ ↦ fderiv ℝ (lam k) (W ξ) (r k (W ξ))) (Icc σ τ) :=
    (((hhyp.2.2.1 k).1.continuousOn_fderiv_of_isOpen hhyp.1 le_rfl).comp hW hWU).clm_apply hr
  exact (hD.inv₀ fun ξ hξ ↦ (hR.hasDerivWithinAt hhyp hWU hξ).1).smul hr

/-- The flux along a rarefaction fan has derivative `ξ W'(ξ)`, since `W'` is a `k`-th eigenvector
of `Df(W ξ)` and `λ_k(W ξ) = ξ`. -/
private theorem IsRarefactionFan.hasDerivWithinAt_flux (hhyp : IsStrictlyHyperbolicOn f U lam r)
    (hR : IsRarefactionFan lam r k W σ τ) (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) {ξ : ℝ}
    (hξ : ξ ∈ Icc σ τ) :
    HasDerivWithinAt (fun η ↦ f (W η))
      (ξ • ((fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ))) (Icc σ τ) ξ := by
  have hf : HasFDerivAt f (fderiv ℝ f (W ξ)) (W ξ) :=
    (((hhyp.2.1.differentiableOn (by norm_num)) _ (hWU ξ hξ)).differentiableAt
      (hhyp.1.mem_nhds (hWU ξ hξ))).hasFDerivAt
  convert hf.comp_hasDerivWithinAt ξ (hR.hasDerivWithinAt hhyp hWU hξ).2 using 1
  · rfl
  rw [map_smul, ((hhyp.2.2.2 _ (hWU ξ hξ)).2 k).2, (hR.2 ξ hξ).1, smul_comm]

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
  set V : Fin (m + 1) → E := fun j ↦ if ∀ k : Fin m, k.val < j.val → τ k < ξ then u j else W ξ
  have hV0 : V 0 = u 0 := ite_eq_left fun k hk ↦ absurd hk (Nat.not_lt_zero _)
  have hVm : V (Fin.last m) = W ξ := by
    by_cases hall : ∀ k : Fin m, k.val < (Fin.last m).val → τ k < ξ
    · rw [show V _ = _ from ite_eq_left hall, hright ξ fun k ↦ hall k k.isLt]
    · exact ite_eq_right hall
  rw [Finset.sum_congr rfl fun k _ ↦ waveState_step h hστ hord hleft hgap hσ hξ k,
    Fin.sum_univ_succ_sub_castSucc (fun j ↦ h (V j)), hVm, hV0]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fundamental theorem of calculus on a subinterval `[σ, ξ]` of `[σ, τ]`, for a function
with continuous derivative within `[σ, τ]`. -/
private theorem integral_eq_sub_of_hasDerivWithinAt_Icc [CompleteSpace E] {F F' : ℝ → E}
    (hF : ∀ η ∈ Icc σ τ, HasDerivWithinAt F (F' η) (Icc σ τ) η) (hF' : ContinuousOn F' (Icc σ τ))
    {ξ : ℝ} (hξ : ξ ∈ Icc σ τ) : ∫ η in σ..ξ, F' η = F ξ - F σ := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hξ.1
    (fun η hη ↦ (hF η ⟨hη.1, hη.2.trans hξ.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right hξ.2)) (fun η hη ↦ ?_)
    ((hF'.mono (Icc_subset_Icc_right hξ.2)).intervalIntegrable_of_Icc hξ.1)
  exact ((hF η ⟨hη.1.le, hη.2.le.trans hξ.2⟩).hasDerivAt
    (Icc_mem_nhds hη.1 (hη.2.trans_le hξ.2))).hasDerivWithinAt

/-- The steps of a superposition over `[σ, τ]` to the left of `ξ` add up to the integral up to `ξ`
clamped to `[σ, τ]`. -/
private theorem integral_ite_lt_restrict_Icc {G : ℝ → E} (hστ : σ ≤ τ) (ξ : ℝ) :
    ∫ η, (if ξ < η then 0 else G η) ∂(volume.restrict (Icc σ τ)) =
      ∫ η in σ..max σ (min ξ τ), G η := by
  have hind : (fun η ↦ if ξ < η then 0 else G η) = (Iic ξ).indicator G := by
    funext η
    by_cases h : ξ < η
    · simp [h, not_le.2 h]
    · simp [h, le_of_not_gt h]
  rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rcases lt_or_ge ξ σ with h | h
  · have hempty : Iic ξ ∩ Icc σ τ = ∅ :=
      eq_empty_of_forall_notMem fun η hη ↦ (hη.1.trans_lt h).not_ge hη.2.1
    rw [hempty, max_eq_left ((min_le_left _ _).trans h.le)]
    simp
  · have hset : Iic ξ ∩ Icc σ τ = Icc σ (min ξ τ) := by
      ext η
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [hset, max_eq_right (le_min h hστ), intervalIntegral.integral_of_le (le_min h hστ),
      integral_Icc_eq_integral_Ioc]

end Waves

/-- The finite measure `ν` of speeds and the jumps `g` represent the elementary wave from `p` to
`q` on the speeds `[σ, τ]`: the jumps add up to `q - p`, and away from the speed of a
single-speed wave, the jumps at speeds `η ≤ ξ` add up to the state of the wave at `ξ` minus `p`,
and the flux jumps `η g η` to the corresponding difference of fluxes. -/
private def IsWaveMeasure (f : (Fin m → ℝ) → Fin m → ℝ) (p q : Fin m → ℝ) (W : ℝ → Fin m → ℝ)
    (σ τ : ℝ) (ν : Measure ℝ) (g : ℝ → Fin m → ℝ) : Prop :=
  IsFiniteMeasure ν ∧ Integrable g ν ∧ Integrable (fun η ↦ η • g η) ν ∧ ∫ η, g η ∂ν = q - p ∧
    ∀ ξ, ξ ≠ σ ∨ ξ ≠ τ →
      ∫ η, (if ξ < η then 0 else g η) ∂ν = waveState p q W σ τ ξ - p ∧
      ∫ η, (if ξ < η then 0 else η • g η) ∂ν = f (waveState p q W σ τ ξ) - f p

/-- A jump at the single speed `σ` satisfying the Rankine–Hugoniot condition is the unit mass at
`σ` with jump `q - p`. -/
private theorem isWaveMeasure_dirac {p q : Fin m → ℝ} (hστ : σ = τ)
    (hRH : f q - f p = σ • (q - p)) : IsWaveMeasure f p q W σ τ (.dirac σ) fun _ ↦ q - p := by
  refine ⟨inferInstance, integrable_const _, integrable_dirac'
    (continuous_id.smul continuous_const).stronglyMeasurable eNorm_lt_top, by simp,
    fun ξ hξ ↦ ?_⟩
  have hξσ : ξ ≠ σ := hξ.elim id fun h ↦ hστ ▸ h
  simp only [integral_dirac, waveState, ← hστ]
  rcases hξσ.lt_or_gt with h | h
  · simp [h]
  · simp [h, not_lt.2 h.le, hRH]

/-- A rarefaction fan is Lebesgue measure on its interval of speeds, with density `W'`. -/
private theorem IsRarefactionFan.isWaveMeasure (hhyp : IsStrictlyHyperbolicOn f U lam r)
    (hR : IsRarefactionFan lam r k W σ τ) (hWU : ∀ ξ ∈ Icc σ τ, W ξ ∈ U) {p q : Fin m → ℝ}
    (hWσ : W σ = p) (hWτ : W τ = q) :
    IsWaveMeasure f p q W σ τ (volume.restrict (Icc σ τ))
      fun ξ ↦ (fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ) := by
  have hg := hR.continuousOn_deriv hhyp hWU
  have hsg : ContinuousOn (fun ξ ↦ ξ • (fderiv ℝ (lam k) (W ξ) (r k (W ξ)))⁻¹ • r k (W ξ))
      (Icc σ τ) := continuousOn_id.smul hg
  have hW := fun ξ hξ ↦ (hR.hasDerivWithinAt hhyp hWU (ξ := ξ) hξ).2
  have hfW := fun ξ hξ ↦ hR.hasDerivWithinAt_flux hhyp hWU (ξ := ξ) hξ
  have hclamp (ξ : ℝ) : max σ (min ξ τ) ∈ Icc σ τ :=
    ⟨le_max_left _ _, max_le hR.1.le (min_le_right _ _)⟩
  have hstate (ξ : ℝ) : waveState p q W σ τ ξ = W (max σ (min ξ τ)) := by
    unfold waveState
    split_ifs with h₁ h₂
    · rw [max_eq_left ((min_le_left _ _).trans h₁.le), hWσ]
    · rw [min_eq_right h₂.le, max_eq_right hR.1.le, hWτ]
    · rw [min_eq_left (not_lt.1 h₂), max_eq_right (not_lt.1 h₁)]
  refine ⟨inferInstance, hg.integrableOn_Icc, hsg.integrableOn_Icc, ?_, fun ξ _ ↦ ?_⟩
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.1.le,
      integral_eq_sub_of_hasDerivWithinAt_Icc hW hg (right_mem_Icc.2 hR.1.le), hWσ, hWτ]
  · rw [integral_ite_lt_restrict_Icc hR.1.le, integral_ite_lt_restrict_Icc hR.1.le, hstate,
      integral_eq_sub_of_hasDerivWithinAt_Icc hW hg (hclamp ξ),
      integral_eq_sub_of_hasDerivWithinAt_Icc hfW hsg (hclamp ξ), hWσ]
    exact ⟨rfl, rfl⟩

/-- **An elementary wave is a superposition of jumps**: a jump at a single speed `σ` is the unit
mass at `σ`, and a rarefaction fan is Lebesgue measure on its speeds with density `W'`. -/
private theorem IsElementaryWave.exists_isWaveMeasure (hhyp : IsStrictlyHyperbolicOn f U lam r)
    {p q : Fin m → ℝ} (hwave : IsElementaryWave f lam r k p q W σ τ) (hWU : ∀ ξ, W ξ ∈ U) :
    ∃ (ν : Measure ℝ) (g : ℝ → Fin m → ℝ), IsWaveMeasure f p q W σ τ ν g := by
  rcases hwave with ⟨rfl, hστ⟩ | ⟨hστ, hshock | hcontact⟩ | ⟨hWσ, hWτ, hR⟩
  · exact ⟨_, _, isWaveMeasure_dirac hστ (by simp)⟩
  · exact ⟨_, _, isWaveMeasure_dirac hστ hshock.1⟩
  · exact ⟨_, _, isWaveMeasure_dirac hστ hcontact.1⟩
  · exact ⟨_, _, hR.isWaveMeasure hhyp (fun ξ _ ↦ hWU ξ) hWσ hWτ⟩

/-- A step `η ↦ if ξ < η then 0 else g η` of an integrable `g` is integrable. -/
private theorem integrable_ite_lt {ν : Measure ℝ} {g : ℝ → Fin m → ℝ} (hg : Integrable g ν)
    (ξ : ℝ) : Integrable (fun η ↦ if ξ < η then 0 else g η) ν := by
  refine (hg.indicator (measurableSet_Iic (a := ξ))).congr (Eventually.of_forall fun η ↦ ?_)
  by_cases h : ξ < η
  · simp [h, not_le.2 h]
  · simp [h, le_of_not_gt h]

/-- Integrals against `∑ k, (ν k).map (Prod.mk k)` on `Fin m × ℝ` are sums over `k`. -/
private theorem integrable_and_integral_sum_map {ν : Fin m → Measure ℝ} {F : Fin m × ℝ → Fin m → ℝ}
    (hF : ∀ k, Integrable (fun η ↦ F (k, η)) (ν k)) :
    Integrable F (∑ k, (ν k).map (Prod.mk k)) ∧
      ∫ z, F z ∂(∑ k, (ν k).map (Prod.mk k)) = ∑ k, ∫ η, F (k, η) ∂(ν k) := by
  have hmap (k : Fin m) : Integrable F ((ν k).map (Prod.mk k)) :=
    ((measurableEmbedding_prodMk_left k).integrable_map_iff).2 (hF k)
  refine ⟨integrable_finsetSum_measure.2 fun k _ ↦ hmap k, ?_⟩
  rw [integral_finsetSum_measure fun k _ ↦ hmap k]
  exact Finset.sum_congr rfl fun k _ ↦ (measurableEmbedding_prodMk_left k).integral_map _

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

/-- **A Riemann fan is a weak solution of the Riemann problem.** For a strictly hyperbolic flux
and a Riemann fan `W` from `a` to `b`, `u(t, x) = W(x / t)` is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with the Riemann datum `riemannData a b`. -/
theorem isWeakConservationLaw_of_isRiemannFan (hhyp : IsStrictlyHyperbolicOn f U lam r)
    {a b : Fin m → ℝ} {W : ℝ → Fin m → ℝ} (hW : IsRiemannFan f lam r U a b W) :
    IsWeakConservationLaw f (riemannData a b) (fun t x ↦ W (x / t)) := by
  obtain ⟨u, σ, τ, rfl, rfl, -, hWU, hστ, hord, hleft, hright, hgap, hwave⟩ := hW
  choose ν g hνg using fun k ↦ (hwave k).exists_isWaveMeasure hhyp hWU
  have hσ (k : Fin m) (hlt : σ k < τ k) : W (σ k) = u k.castSucc := by
    rcases hwave k with ⟨-, he⟩ | ⟨he, -⟩ | ⟨hWσ, -⟩
    exacts [absurd he hlt.ne, absurd he hlt.ne, hWσ]
  have hinst (k : Fin m) : IsFiniteMeasure (ν k) := (hνg k).1
  have hc := integrable_and_integral_sum_map (F := fun i ↦ g i.1 i.2) fun k ↦ (hνg k).2.1
  have hsc := integrable_and_integral_sum_map (F := fun i ↦ i.2 • g i.1 i.2) fun k ↦ (hνg k).2.2.1
  have hkey : ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume),
      W (z.2 / z.1) = u 0 + ∫ i, (if z.2 < i.2 * z.1 then 0 else g i.1 i.2)
        ∂(∑ k, (ν k).map (Prod.mk k)) ∧
      f (W (z.2 / z.1)) = f (u 0) + ∫ i, (if z.2 < i.2 * z.1 then 0 else i.2 • g i.1 i.2)
        ∂(∑ k, (ν k).map (Prod.mk k)) := by
    filter_upwards [ae_ne_mul σ] with z ⟨hz, hzσ⟩
    have hξ (k : Fin m) : z.2 / z.1 ≠ σ k ∨ z.2 / z.1 ≠ τ k :=
      Or.inl fun h ↦ hzσ k (by rw [← h, div_mul_cancel₀ _ hz.ne'])
    simp_rw [← div_lt_iff₀ hz]
    rw [(integrable_and_integral_sum_map (F := fun i ↦ if z.2 / z.1 < i.2 then 0 else g i.1 i.2)
        fun k ↦ integrable_ite_lt (hνg k).2.1 _).2,
      (integrable_and_integral_sum_map
        (F := fun i ↦ if z.2 / z.1 < i.2 then 0 else i.2 • g i.1 i.2)
        fun k ↦ integrable_ite_lt (hνg k).2.2.1 _).2]
    simp only [fun k ↦ ((hνg k).2.2.2.2 _ (hξ k)).1, fun k ↦ ((hνg k).2.2.2.2 _ (hξ k)).2]
    have hid := sum_waveState_sub id hστ hord hleft hright hgap hσ hξ
    simp only [id] at hid
    rw [hid, sum_waveState_sub f hστ hord hleft hright hgap hσ hξ]
    exact ⟨by abel, by abel⟩
  have htot : u 0 + ∫ i, g i.1 i.2 ∂(∑ k, (ν k).map (Prod.mk k)) = u (Fin.last m) := by
    rw [hc.2]
    simp only [fun k ↦ (hνg k).2.2.2.1]
    rw [Fin.sum_univ_succ_sub_castSucc u]
    abel
  simpa only [htot] using isWeakConservationLaw_of_ae_eq_integral (u := fun t x ↦ W (x / t)) f (u 0)
    measurable_snd hc.1 hsc.1 hkey

end TauCeti
