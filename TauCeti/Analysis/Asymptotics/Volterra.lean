/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.ParametricIntegral.Improper
import TauCeti.Analysis.ODE.Gronwall.Tail
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Volterra integral equations with separable kernel bounds

For each `x > a` assume `K x` is almost everywhere strongly measurable on `(x, ∞)`.
For almost every `v > x` assume `‖K x v‖ ≤ P x * Q v` and `y ↦ K y v` is continuous
at `x`. The exceptional set may depend on `x`. Jumps in the integration variable are allowed.
Assume `P` is bounded on compact intervals in `(a, ∞)` and `J`, `ψ` and `Q` are almost everywhere
strongly measurable there. Suppose that for every `x > a` the integrals

* `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and
* `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`

converge. Then the Volterra integral equation

  `h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)`

has a solution `h`, continuous on `(a, ∞)`, with `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every
`x > a`.

This is the half-line case of Olver's theorem on Volterra integral equations (Chapter 6,
Theorem 10.1). If `Q * ‖ψ‖` is locally integrable on `(a, ∞)`, the solution is unique among
continuous solutions that are `O(P)` at infinity. This includes discontinuous coefficients,
for instance locally bounded step functions. For almost every `v > a`, suppose `x ↦ K x v`
tends to zero as `x` approaches `v` from below and has derivative `K₁ x v` on `(a, v)`.
Assume `x ↦ K₁ x v` is continuous on `(a, v)` for almost every `v > a`.
Let `‖K₁ x v‖ ≤ P₁ x * Q v` for each `x > a` and
almost every `v > x`, where `P₁` is bounded on compact intervals in `(a, ∞)`. Then the solution
is `C¹` with `‖h' x‖ ≤ P₁ x * Φ x * exp (Ψ x)`. Neither kernel is evaluated on the diagonal.

If `P` is a constant `P₀`, `‖J‖ ≤ ‖ψ‖` almost everywhere and `Q * ‖ψ‖` is integrable on every
tail, then every continuous solution bounded at infinity satisfies
`‖h x‖ ≤ exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1`, which sharpens the bound
`P x * Φ x * exp (Ψ x)` when `J = ψ`. More generally, for `P > 0` and a function `G` integrable
on `(x, ∞)` with `P * Q * ‖ψ‖ ≤ G` and `Q * ‖J‖ ≤ c * G` almost everywhere, a solution that is
`O(P)` satisfies
`‖h x‖ ≤ P x * c * (exp (∫ v in Ioi x, G v) - 1)`, and its derivative obeys the same bound with
`P₁` in place of `P x` when `‖K₁ x v‖ ≤ P₁ * Q v` (Olver, Chapter 6, Theorem 10.2).
The error bounds also hold, at a point `x > a`, for every solution on `[x, ∞)` that is `O(P)`
(respectively bounded) almost everywhere on `(x, ∞)`.
No continuity or measurability of that solution is needed.
The existence and error-bound theorems for
the Liouville–Green approximation and for the solutions of linear differential equations at an
irregular singularity of rank one (DLMF §§2.7, 2.8) reduce to equations of this form.

The kernel `K` and coefficient `ψ` take values in a seminormed additive group `𝕜`.
The forcing `J` and the unknown `h` take values in a real normed space `E`. The bounds use
a bounded scalar action that preserves zero. Existence and uniqueness also assume that the
action distributes over addition in `E`.
For `𝕜 = E = ℂ` the scalar multiplications are products of complex numbers.
The differentiability results use a normed real algebra `𝕜` acting compatibly on `E`.
For a given solution the parameter derivative assumption supplies the required continuity
of `K`. Neither existence nor differentiation needs joint continuity in `(x, v)`.

The analytic existence and differentiation results concern Banach spaces. Mathlib defines
every Bochner integral into an incomplete space to be zero
(`MeasureTheory.integral_of_not_completeSpace`). With this convention the statements extend to
incomplete `E`, where the equation forces `h` to vanish on `(a, ∞)` and the derivative is zero.

## Main results

* `TauCeti.exists_volterra_solution`: existence of a continuous solution with the bound
  `‖h x‖ ≤ P x * Φ x * exp (Ψ x)`.
* `TauCeti.volterra_solution_unique`: two continuous solutions that are `O(P)` at infinity agree
  on `(a, ∞)`, and every such solution satisfies the bound (`TauCeti.norm_volterra_solution_le`).
* `TauCeti.existsUnique_volterra_solution`: on `(a, ∞)` there is exactly one continuous solution
  that is `O(P)` at infinity.
* `TauCeti.norm_volterra_solution_le_exp_sub_one`: the bound
  `‖h x‖ ≤ exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1` for continuous `h` bounded at infinity,
  constant `P = P₀`, `‖J‖ ≤ ‖ψ‖` almost everywhere and `Q * ‖ψ‖` integrable on `(x, ∞)`.
  Bounds on compact intervals in `[x, ∞)` suffice in place of continuity.
* `TauCeti.norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae` and
  `TauCeti.norm_deriv_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae`: Olver's sharpened bounds
  `‖h x‖ ≤ P x * c * (exp (∫ v in Ioi x, G v) - 1)` and
  `‖h' x‖ ≤ P₁ * c * (exp (∫ v in Ioi x, G v) - 1)` with a variable weight `P > 0`, for a
  solution `h = O(P)` and `G` integrable on `(x, ∞)` with `P * Q * ‖ψ‖ ≤ G` and
  `Q * ‖J‖ ≤ c * G` almost everywhere.
* `TauCeti.exists_volterra_solution_exp_sub_one`: existence of a continuous solution with the
  sharper bound when `‖K x v‖ ≤ Q v`, `‖J‖ ≤ ‖ψ‖` almost everywhere and `Q * ‖ψ‖` has
  integrable tails.
* `TauCeti.norm_volterra_solution_le_of_isBigO_ae` and
  `TauCeti.norm_volterra_solution_le_exp_sub_one_of_isBigO_ae`: the two bounds at `x`
  for every solution on `[x, ∞)` that is `O(P)` (respectively bounded) a.e. on `(x, ∞)`.
* `TauCeti.volterra_solution_unique_of_integrableOn` and
  `TauCeti.volterra_solution_unique_of_aestronglyMeasurable`: uniqueness among solutions that are
  `O(P)` a.e. on `(x, ∞)` for every `x > a` and whose integrands are integrable, respectively
  which are almost everywhere strongly measurable for measurable data
  (via `TauCeti.integrableOn_volterra_of_isBigO`).
* `TauCeti.hasDerivAt_volterra_solution`, `TauCeti.contDiffOn_volterra_solution` and
  `TauCeti.norm_deriv_volterra_solution_le`: the derivative
  `h' x = ∫ v in Ioi x, K₁ x v • (J v + ψ v • h v)`, the `C¹` regularity of `h`, and the bound
  `‖h' x‖ ≤ P₁ x * Φ x * exp (Ψ x)`.

For complete `E`, sum the Picard increments (the Liouville–Neumann series).
The `k`-th increment is bounded by
`P x * Φ x * Ψ x ^ k / k!`, by the identity `∫ v in Ioi x, g v * Ψ v ^ k = Ψ x ^ (k + 1) / (k + 1)`
for `Ψ` the tail integral of `g` (`MeasureTheory.IntegrableOn.integral_Ioi_mul_pow_integral_Ioi`).
The bounds for an arbitrary solution on a ray come from Grönwall's inequality on a ray,
`TauCeti.le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi`, which iterates the same identity;
uniqueness follows by applying the bound with zero forcing to the difference of two solutions.
The derivative of
`x ↦ ∫ v in Ioi x, K x v • F v` is computed by writing its increments as iterated integrals and
exchanging the order of integration. The derivative bound rests on
`∫ v in Ioi x, g v * exp (Ψ v) = exp (Ψ x) - 1`
(`MeasureTheory.IntegrableOn.integral_Ioi_mul_exp_integral_Ioi`).
The discrete analogue is `TauCeti.existsUnique_discrete_volterra_solution`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §10.
* NIST Digital Library of Mathematical Functions, §2.7(iii), <https://dlmf.nist.gov/2.7.iii>.
-/

public section

open Asymptotics Filter Set MeasureTheory
open scoped Nat Topology

namespace TauCeti

variable {𝕜 E : Type*} {a : ℝ} {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}

/-! ### Growth estimates from tail integrals -/

section Growth

variable [Norm 𝕜] [Norm E] {G : Type*} [Norm G] {h : ℝ → G}

/-- The Volterra bound on `[x, ∞)` gives `h = O(P)` there if the forcing and coefficient
integrands are integrable on `(x, ∞)`. No integrability before `x` is needed. -/
theorem isBigO_principal_Ici_of_norm_le_volterra_bound {x : ℝ}
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hh : ∀ y ∈ Ici x, ‖h y‖ ≤ P y * (∫ v in Ioi y, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi y, P v * Q v * ‖ψ v‖)) :
    h =O[𝓟 (Ici x)] P :=
  isBigO_principal.2 ⟨(∫ u in Ioi x, ‖Q u * ‖J u‖‖) *
    Real.exp (∫ u in Ioi x, ‖P u * Q u * ‖ψ u‖‖), fun v (hv : x ≤ v) ↦ by
      refine (hh v hv).trans ((Real.le_norm_self _).trans ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm _ ‖P v‖,
        ← mul_assoc]
      gcongr
      · exact abs_le.2 (hΦ.integral_Ioi_mem_Icc hv)
      · exact (hΨ.integral_Ioi_mem_Icc hv).2⟩

/-- A function satisfying the bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` of `exists_volterra_solution`
for all sufficiently large `x`, where `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and
`Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`, is `O(P)` at infinity.
Both tails tend to zero even without integrability hypotheses,
since a nonintegrable tail has integral zero. -/
theorem isBigO_of_norm_le_volterra_bound
    (hh : ∀ᶠ x in atTop, ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖)) :
    h =O[atTop] P := by
  have hΦ : Tendsto (fun x ↦ ∫ v in Ioi x, Q v * ‖J v‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hΨ : Tendsto (fun x ↦ ∫ v in Ioi x, P v * Q v * ‖ψ v‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have ht := hΦ.mul hΨ.rexp
  rw [zero_mul, tendsto_zero_iff_norm_tendsto_zero] at ht
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hh, ht.eventually (gt_mem_nhds zero_lt_one)] with x hx hlt
  refine hx.trans ((Real.le_norm_self _).trans ?_)
  rw [mul_assoc, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg _)

/-- A function satisfying `‖h y‖ ≤ exp (∫ v in Ioi y, Q v * ‖ψ v‖) - 1` on `[x, ∞)` is
bounded there if `Q * ‖ψ‖` is integrable on `(x, ∞)`. -/
theorem isBigO_principal_Ici_one_of_norm_le_exp_sub_one {x : ℝ}
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x))
    (hh : ∀ y ∈ Ici x, ‖h y‖ ≤ Real.exp (∫ v in Ioi y, Q v * ‖ψ v‖) - 1) :
    h =O[𝓟 (Ici x)] fun _ ↦ (1 : ℝ) :=
  isBigO_principal.2 ⟨Real.exp (∫ v in Ioi x, ‖Q v * ‖ψ v‖‖) - 1, fun v (hv : x ≤ v) ↦ by
    rw [norm_one, mul_one]
    refine (hh v hv).trans ?_
    gcongr Real.exp ?_ - 1
    exact (hΦ.integral_Ioi_mem_Icc hv).2⟩

end Growth

/-! ### Normalizing the kernel weights

The kernel bound makes `P x * Q v` nonnegative for each `x > a` and almost every `v > x`.
The diagonal product `P v * Q v` is then nonnegative almost everywhere as well. Taking norms
of both weights preserves the kernel bound and both factors in the final estimate. -/

section Estimates

variable [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]

private lemma kernel_weight_eq {p q : ℝ} {z : 𝕜} (h : ‖z‖ ≤ p * q) :
    ‖p‖ * ‖q‖ = p * q := by
  rw [← norm_mul, Real.norm_of_nonneg ((norm_nonneg _).trans h)]

private lemma norm_kernel_le_norm_mul_norm {D : ℝ → Prop}
    (hKle : ∀ x, D x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (x : ℝ) (hx : D x) : ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ ‖P x‖ * ‖Q v‖ := by
  filter_upwards [hKle x hx] with v hv using hv.trans_eq (kernel_weight_eq hv).symm

private lemma forcing_factor_eq {x : ℝ}
    (hKle : ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v) :
    ‖P x‖ * (∫ v in Ioi x, ‖Q v‖ * ‖J v‖) = P x * ∫ v in Ioi x, Q v * ‖J v‖ := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hKle] with v hv
  rw [← mul_assoc, kernel_weight_eq hv, mul_assoc]

/-- Each sign mismatch set `s` is null. Above each of its points the kernel bound excludes
almost every further point of `s`, so Mathlib’s interval cover applies. -/
private lemma ae_notMem_sign_mismatch {x : ℝ}
    (hKle : ∀ u, x < u → ∀ᵐ v ∂volume.restrict (Ioi u), ‖K u v‖ ≤ P u * Q v)
    {s : Set ℝ} (hs : s ⊆ Ioi x) (hneg : ∀ u ∈ s, ∀ v ∈ s, P u * Q v < 0) :
    ∀ᵐ v ∂volume.restrict (Ioi x), v ∉ s := by
  refine ae_restrict_of_ae (ae_of_mem_of_ae_of_mem_inter_Ioo (s := s) (p := fun _ ↦ False) ?_)
  intro u w hu _ _
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 (hKle u (hs hu))] with v hv
  exact fun h ↦ (hneg u hu v h.1).not_ge ((norm_nonneg _).trans (hv h.2.1))

/-- Normalizing both weights preserves the coefficient tail integral. -/
private lemma coeff_tail_eq {x : ℝ}
    (hKle : ∀ u, x < u → ∀ᵐ v ∂volume.restrict (Ioi u), ‖K u v‖ ≤ P u * Q v) :
    (∫ v in Ioi x, ‖P v‖ * ‖Q v‖ * ‖ψ v‖) = ∫ v in Ioi x, P v * Q v * ‖ψ v‖ := by
  have hp : ∀ᵐ v ∂volume.restrict (Ioi x), v ∉ {v | x < v ∧ 0 < P v ∧ Q v < 0} :=
    ae_notMem_sign_mismatch hKle (fun _ h ↦ h.1) fun _ hu _ hv ↦ mul_neg_of_pos_of_neg hu.2.1 hv.2.2
  have hn : ∀ᵐ v ∂volume.restrict (Ioi x), v ∉ {v | x < v ∧ P v < 0 ∧ 0 < Q v} :=
    ae_notMem_sign_mismatch hKle (fun _ h ↦ h.1) fun _ hu _ hv ↦ mul_neg_of_neg_of_pos hu.2.1 hv.2.2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hp, hn] with v hv hpv hnv
  have h : 0 ≤ P v * Q v := le_of_not_gt fun hneg ↦ (mul_neg_iff.1 hneg).elim
    (fun h ↦ hpv ⟨hv, h⟩) (fun h ↦ hnv ⟨hv, h⟩)
  rw [← norm_mul, Real.norm_of_nonneg h]

private lemma integrableOn_forcing_norm {x : ℝ}
    (hf : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x)) :
    IntegrableOn (fun v ↦ ‖Q v‖ * ‖J v‖) (Ioi x) := by
  simpa only [IntegrableOn, norm_mul, Real.norm_of_nonneg (norm_nonneg _)] using hf.norm

private lemma integrableOn_coeff_norm {x : ℝ}
    (hf : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) :
    IntegrableOn (fun v ↦ ‖P v‖ * ‖Q v‖ * ‖ψ v‖) (Ioi x) := by
  simpa only [IntegrableOn, norm_mul, Real.norm_of_nonneg (norm_nonneg _)] using hf.norm

/-- The forcing weights `Q v * ‖J v‖` are nonnegative on `(x, ∞)` for every `x ≥ a`. -/
private lemma forcing_weight_nonneg (hQ0 : ∀ v ∈ Ioi a, 0 ≤ Q v) {x : ℝ} (hx : a ≤ x) :
    ∀ v ∈ Ioi x, 0 ≤ Q v * ‖J v‖ :=
  fun v hv ↦ mul_nonneg (hQ0 v (hx.trans_lt hv)) (norm_nonneg _)

/-- The coefficient weights `P v * Q v * ‖ψ v‖` are nonnegative on `(x, ∞)` for every `x ≥ a`. -/
private lemma coeff_weight_nonneg (hP0 : ∀ v ∈ Ioi a, 0 ≤ P v) (hQ0 : ∀ v ∈ Ioi a, 0 ≤ Q v)
    {x : ℝ} (hx : a ≤ x) : ∀ v ∈ Ioi x, 0 ≤ P v * Q v * ‖ψ v‖ :=
  fun v hv ↦ mul_nonneg (mul_nonneg (hP0 v (hx.trans_lt hv)) (hQ0 v (hx.trans_lt hv)))
    (norm_nonneg _)

/-- For `a < x ≤ v` and `f` monotone and nonnegative on `[0, ∞)`, the bound
`P v * Φ v * f (Ψ v)` at `v` is at most `Φ x * f (Ψ x) * P v`, where `Φ` and `Ψ` are the forcing
and coefficient tail integrals. -/
private lemma mul_tail_le_of_le
    (hP0 : ∀ x ∈ Ioi a, 0 ≤ P x) (hQ0 : ∀ x ∈ Ioi a, 0 ≤ Q x)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {x v : ℝ} (hx : a < x) (hv : x ≤ v) :
    P v * (∫ u in Ioi v, Q u * ‖J u‖) * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖) ≤
      (∫ u in Ioi x, Q u * ‖J u‖) * f (∫ u in Ioi x, P u * Q u * ‖ψ u‖) * P v := by
  have hva : a < v := hx.trans_le hv
  have hPv := hP0 v hva
  have hΦx := setIntegral_nonneg (μ := volume) measurableSet_Ioi
    (forcing_weight_nonneg (J := J) hQ0 hx.le)
  have hΨv := setIntegral_nonneg (μ := volume) measurableSet_Ioi
    (coeff_weight_nonneg (ψ := ψ) hP0 hQ0 hva.le)
  have hΨle := antitoneOn_integral_Ioi (coeff_weight_nonneg hP0 hQ0 le_rfl) hΨ hx hva hv
  have hfv := hf0 _ hΨv
  calc _ ≤ P v * (∫ u in Ioi x, Q u * ‖J u‖) * f (∫ u in Ioi x, P u * Q u * ‖ψ u‖) := by
        gcongr P v * ?_ * ?_
        · exact antitoneOn_integral_Ioi (forcing_weight_nonneg hQ0 le_rfl) hΦ hx hva hv
        · exact hf hΨv (hΨv.trans hΨle) hΨle
    _ = _ := by ring

/-! ### Integrability of kernel products and weighted integrands -/

section Weights

variable [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The two terms of the Volterra integrand have separate weighted norm bounds. -/
private lemma weight_add_le (q : ℝ) (u w : E) :
    ‖q‖ * ‖u + w‖ ≤ ‖q‖ * ‖u‖ + ‖q‖ * ‖w‖ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

/-- An a.e. growth estimate gives an integrable majorant even if the solution is not measurable.
A separate forcing majorant allows both the ordinary and sharper bounds. -/
private lemma exists_integrableOn_volterra_majorant {x : ℝ} {h : ℝ → E} {B : ℝ → ℝ}
    (hB : IntegrableOn B (Ioi x))
    (hJ : ∀ᵐ v ∂volume.restrict (Ioi x), ‖Q v‖ * ‖J v‖ ≤ B v)
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hh : h =O[ae (volume.restrict (Ioi x))] P) :
    ∃ M, IntegrableOn M (Ioi x) ∧
      ∀ᵐ v ∂volume.restrict (Ioi x), ‖Q v‖ * ‖J v + ψ v • h v‖ ≤ M v := by
  obtain ⟨C, hC⟩ := (hh.mul_norm_smul (Q := Q) (ψ := ψ)).bound
  refine ⟨_, hB.add (hΨ.norm.const_mul C), ?_⟩
  filter_upwards [hJ, hC] with v hv hCv
  rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)] at hCv
  exact (weight_add_le _ _ _).trans (add_le_add hv hCv)

/-- If `‖K x v‖ ≤ C * Q v` almost everywhere on `(x, ∞)` and the tails `Φ x`, `Ψ x` converge,
an a.e. growth bound `h = O(P)` there makes the Volterra integrand integrable as soon as it is
almost everywhere strongly measurable. The slice bound `C` is independent of `P x`. -/
theorem integrableOn_volterra_of_isBigO {x C : ℝ}
    (hKle : ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h : ℝ → E}
    (hm : AEStronglyMeasurable (fun v ↦ K x v • (J v + ψ v • h v)) (volume.restrict (Ioi x)))
    (hh : h =O[ae (volume.restrict (Ioi x))] P) :
    IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (Ioi x) := by
  obtain ⟨M, hM, hle⟩ := exists_integrableOn_volterra_majorant (J := J)
    (integrableOn_forcing_norm hΦ) (ae_of_all _ fun _ ↦ le_rfl) hΨ hh
  refine Integrable.mono_eNorm (hM.const_mul ‖C‖) hm ?_
  filter_upwards [hKle, hle] with v hv hMv
  refine eNorm_le_iff_norm_le.mpr (le_trans ?_ (Real.le_norm_self _))
  exact (norm_smul_le_of_norm_le_mul (hv.trans_eq (kernel_weight_eq hv).symm) _).trans
    (mul_le_mul_of_nonneg_left hMv (norm_nonneg _))

/-- If `‖F v‖ ≤ C * P v * f (Ψ v)` for `v > x`, where `f` is continuous and
`Ψ v = ∫ u in Ioi v, P u * Q u * ‖ψ u‖` is the coefficient tail integral, then the weighted
integral `∫ v in Ioi x, Q v * ‖ψ v • F v‖` is at most `C * ∫ v in Ioi x, g v * f (Ψ v)` for the
coefficient weight `g v = P v * Q v * ‖ψ v‖`. -/
private lemma integral_weight_smul_le_comp {x : ℝ} (hQ0 : ∀ v ∈ Ioi x, 0 ≤ Q v)
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    {F : ℝ → E} {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hFint : IntegrableOn (fun v ↦ Q v * ‖ψ v • F v‖) (Ioi x))
    (hFle : ∀ v ∈ Ioi x, ‖F v‖ ≤ C * P v * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖)) :
    ∫ v in Ioi x, Q v * ‖ψ v • F v‖ ≤
      C * ∫ v in Ioi x, P v * Q v * ‖ψ v‖ * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hFint ((hΨ.mul_comp_integral_Ioi hf.continuousOn).const_mul _)
    measurableSet_Ioi fun v (hv : x < v) ↦ ?_
  have hQv := hQ0 v hv
  grw [norm_smul_le]
  rw [← mul_assoc]
  calc Q v * ‖ψ v‖ * ‖F v‖
      ≤ Q v * ‖ψ v‖ * (C * P v * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖)) := by grw [hFle v hv]
    _ = _ := by ring

/-- If `‖F v‖ ≤ C * P v * Ψ v ^ k / k!` for `v > x`, where `Ψ v = ∫ u in Ioi v, P u * Q u * ‖ψ u‖`
is the coefficient tail integral, then the weighted integral
`∫ v in Ioi x, Q v * ‖ψ v • F v‖` is at most `C * Ψ x ^ (k + 1) / (k + 1)!`. -/
private lemma integral_weight_smul_le {x : ℝ} (hQ0 : ∀ v ∈ Ioi x, 0 ≤ Q v)
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    {F : ℝ → E} {C : ℝ} (k : ℕ)
    (hFint : IntegrableOn (fun v ↦ Q v * ‖ψ v • F v‖) (Ioi x))
    (hFle : ∀ v ∈ Ioi x, ‖F v‖ ≤ C * P v * (∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k / k !) :
    ∫ v in Ioi x, Q v * ‖ψ v • F v‖ ≤
      C * (∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)! := by
  calc ∫ v in Ioi x, Q v * ‖ψ v • F v‖
      ≤ C / k ! * ∫ v in Ioi x, P v * Q v * ‖ψ v‖ * (∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k :=
        integral_weight_smul_le_comp hQ0 hΨ (continuous_pow k) hFint
          fun v hv ↦ (hFle v hv).trans_eq (by ring)
    _ = C * (∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)! := by
        rw [hΨ.integral_Ioi_mul_pow_integral_Ioi k, Nat.factorial_succ]
        push_cast
        field_simp

end Weights

end Estimates

variable [SeminormedAddGroup 𝕜] [SeminormedAddCommGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] in
/-- If `F` is continuous on `(a, ∞)` and `O(P)` at infinity, then the weight
`‖Q‖ * ‖J + ψ • F‖` of the Volterra integrand is integrable on `(x, ∞)` for every `x > a`. -/
private lemma integrableOn_weight_add_of_isBigO {x : ℝ}
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {F : ℝ → E}
    (hF : ContinuousOn F (Ioi a)) (hFP : F =O[atTop] P) (hx : a < x) :
    IntegrableOn (fun v ↦ ‖Q v‖ * ‖J v + ψ v • F v‖) (Ioi x) := by
  have hloc := (hcoeff.norm_mul_norm_smul_of_locally_ae_bounded
    (hQ.norm.mul (hψ.smul (hF.aestronglyMeasurable measurableSet_Ioi)).norm)
    fun y hy ↦ (hF.norm y hy).tendsto.isBoundedUnder_le.mono inf_le_left).mono_set
    (Ici_subset_Ioi.2 hx)
  have hint := hFP.integrableOn_mul_norm_smul_atTop hloc
    ⟨Ioi x, Ioi_mem_atTop x, hΨ⟩
  refine Integrable.mono'
    ((integrableOn_forcing_norm hΦ).add (hint.mono_set Ioi_subset_Ici_self))
    ((hQ.norm.mul (hJ.add (hψ.smul (hF.aestronglyMeasurable measurableSet_Ioi))).norm).mono_set
      (Ioi_subset_Ioi hx.le)) ?_
  refine ae_of_all _ fun v ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact weight_add_le _ _ _

section Solutions

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Existence by Picard iteration -/

section Recurrence

variable [SMul 𝕜 E]

/-- The increments of the Picard iteration for the Volterra equation: the `0`-th is
`x ↦ ∫ v in Ioi x, K x v • J v`, and each further one applies
`F ↦ (x ↦ ∫ v in Ioi x, K x v • ψ v • F v)` to the previous one. -/
private noncomputable def picardTerm (K : ℝ → ℝ → 𝕜) (J : ℝ → E) (ψ : ℝ → 𝕜) : ℕ → ℝ → E
  | 0, x => ∫ v in Ioi x, K x v • J v
  | k + 1, x => ∫ v in Ioi x, K x v • ψ v • picardTerm K J ψ k v

private lemma picardTerm_zero :
    picardTerm K J ψ 0 = fun x ↦ ∫ v in Ioi x, K x v • J v := by
  funext x
  rw [picardTerm]

private lemma picardTerm_succ (k : ℕ) :
    picardTerm K J ψ (k + 1) = fun x ↦ ∫ v in Ioi x, K x v • ψ v • picardTerm K J ψ k v := by
  funext x
  rw [picardTerm]

end Recurrence

variable [SeminormedAddGroup 𝕜]

section Existence

variable [DistribSMul 𝕜 E]

/-- Data shared by the Picard estimates, after normalizing the weights. -/
private structure PicardData (a : ℝ) (K : ℝ → ℝ → 𝕜) (J : ℝ → E) (ψ : ℝ → 𝕜)
    (P Q : ℝ → ℝ) : Prop where
  hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x))
  hKc : ∀ x ∈ Ioi a, ∀ᵐ v ∂volume.restrict (Ioi x), ContinuousAt (fun y ↦ K y v) x
  hJ : AEStronglyMeasurable J (volume.restrict (Ioi a))
  hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a))
  hP : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P z‖ ≤ M
  hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a))
  hP0 : ∀ x ∈ Ioi a, 0 ≤ P x
  hQ0 : ∀ x ∈ Ioi a, 0 ≤ Q x
  hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v
  hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x)
  hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)

/-- At points `v ≥ x`, the `k`-th Picard increment is at most
`Φ x * (Ψ x ^ k / k!) * P v`, with the tail integrals `Φ` and `Ψ` taken at `x`. -/
private lemma norm_picardTerm_le_of_le (H : PicardData a K J ψ P Q) (k : ℕ)
    (hle : ∀ x ∈ Ioi a, ‖picardTerm K J ψ k x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      ((∫ v in Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !))
    {x v : ℝ} (hx : a < x) (hv : x ≤ v) :
    ‖picardTerm K J ψ k v‖ ≤ (∫ u in Ioi x, Q u * ‖J u‖) *
      ((∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ k / k !) * P v :=
  (hle v (hx.trans_le hv)).trans
    (mul_tail_le_of_le H.hP0 H.hQ0 H.hΦ H.hΨ (f := fun t ↦ t ^ k / k !)
      (fun s (hs : 0 ≤ s) _ _ hst ↦ by dsimp only; gcongr) (fun _ _ ↦ by positivity) hx hv)

variable [IsBoundedSMul 𝕜 E]

section Iteration

/-- The weighted integrands `Q * ‖ψ • T k‖` of the Picard increments `T k` are integrable on every
ray `(x, ∞)` with `x > a`. -/
private lemma integrableOn_weight_smul_picardTerm (H : PicardData a K J ψ P Q) (k : ℕ)
    (hc : ContinuousOn (picardTerm K J ψ k) (Ioi a))
    (hle : ∀ x ∈ Ioi a, ‖picardTerm K J ψ k x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      ((∫ v in Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !))
    {x : ℝ} (hx : a < x) :
    IntegrableOn (fun v ↦ Q v * ‖ψ v • picardTerm K J ψ k v‖) (Ioi x) :=
  have hsub : Ioi x ⊆ Ioi a := Ioi_subset_Ioi hx.le
  have hb : picardTerm K J ψ k =O[𝓟 (Ioi x)] P :=
    (isBigO_principal_iff_of_nonneg (fun v hv ↦ H.hP0 v (hx.trans hv))).2
      ⟨_, fun _ hv ↦ norm_picardTerm_le_of_le H k hle hx (le_of_lt hv)⟩
  (hb.mono (le_principal_iff.2 (ae_restrict_mem measurableSet_Ioi))).integrable_mul_norm_smul
    ((H.hQ.mul (H.hψ.smul (hc.aestronglyMeasurable measurableSet_Ioi)).norm).mono_set hsub)
    (H.hΨ x hx)

/-- Each Picard step integrates a fixed factor against the parameter slices of the kernel. -/
private lemma PicardData.continuousOn_step (H : PicardData a K J ψ P Q) {F : ℝ → E}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi a)))
    (hint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) :
    ContinuousOn (fun x ↦ ∫ v in Ioi x, K x v • F v) (Ioi a) :=
  continuousOn_integral_kernel_smul
    (fun x hx ↦ (H.hKm x hx).smul (hF.mono_set (Ioi_subset_Ioi (le_of_lt hx))))
    (fun x hx ↦ (H.hKc x hx).mono fun _ h ↦ h.fun_smul continuousAt_const) H.hKle H.hP hint

/-- The Picard increments are continuous on `(a, ∞)`, and the `k`-th is bounded by
`P x * Φ x * (Ψ x ^ k / k!)`. -/
private lemma picardTerm_spec (H : PicardData a K J ψ P Q) (k : ℕ) :
    ContinuousOn (picardTerm K J ψ k) (Ioi a) ∧ ∀ x ∈ Ioi a, ‖picardTerm K J ψ k x‖ ≤
      P x * (∫ v in Ioi x, Q v * ‖J v‖) *
        ((∫ v in Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !) := by
  induction k with
  | zero =>
    rw [picardTerm_zero]
    refine ⟨H.continuousOn_step H.hJ H.hΦ, fun x hx ↦ ?_⟩
    simpa using norm_integral_kernel_smul_le (H.hKle x hx) (H.hΦ x hx)
  | succ k ih =>
    rw [picardTerm_succ]
    obtain ⟨hcont, hle⟩ := ih
    have hFint := fun x (hx : x ∈ Ioi a) ↦
      integrableOn_weight_smul_picardTerm H k hcont hle hx
    refine ⟨H.continuousOn_step
      (H.hψ.smul (hcont.aestronglyMeasurable measurableSet_Ioi)) hFint, fun x hx ↦ ?_⟩
    set Φx := ∫ v in Ioi x, Q v * ‖J v‖
    -- bound the weighted integral through `∫ g * Ψ ^ k = Ψ x ^ (k + 1) / (k + 1)`
    have hint := integral_weight_smul_le (fun v hv ↦ H.hQ0 v (lt_trans hx hv)) (H.hΨ x hx)
      (C := Φx) k (hFint x hx)
      fun v (hv : x < v) ↦ by
        have hva : a < v := hx.trans hv
        have hΦle : ∫ u in Ioi v, Q u * ‖J u‖ ≤ Φx :=
          antitoneOn_integral_Ioi (forcing_weight_nonneg H.hQ0 le_rfl) H.hΦ hx hva hv.le
        have hΨv := setIntegral_nonneg (μ := volume) measurableSet_Ioi
          (coeff_weight_nonneg (ψ := ψ) H.hP0 H.hQ0 hva.le)
        calc ‖picardTerm K J ψ k v‖
            ≤ P v * (∫ u in Ioi v, Q u * ‖J u‖) *
              ((∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k / k !) := hle v hva
          _ ≤ P v * Φx * ((∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k / k !) := by
              have := H.hP0 v hva
              grw [hΦle]
          _ = _ := by ring
    refine (norm_integral_kernel_smul_le (H.hKle x hx) (hFint x hx)).trans ?_
    calc P x * ∫ v in Ioi x, Q v * ‖ψ v • picardTerm K J ψ k v‖
        ≤ P x * (Φx * (∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)!) :=
          mul_le_mul_of_nonneg_left hint (H.hP0 x hx)
      _ = P x * Φx * ((∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)!) := by ring

/-- The sum of the Picard increments is bounded by `P x * Φ x * exp (Ψ x)`. -/
private lemma norm_tsum_picardTerm_le (H : PicardData a K J ψ P Q) {x : ℝ} (hx : a < x) :
    ‖∑' k, picardTerm K J ψ k x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) :=
  tsum_of_norm_bounded (by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖)).mul_left
      (P x * ∫ v in Ioi x, Q v * ‖J v‖))
    fun k ↦ (picardTerm_spec H k).2 x hx

variable [CompleteSpace E]

/-- The summable exponential majorant for the integrated norms gives both integrability of
the sum and the interchange of summation and integration. -/
private lemma integrableOn_and_hasSum_integral_picardTerm (H : PicardData a K J ψ P Q)
    {x : ℝ} (hx : a < x) :
    IntegrableOn (fun v ↦ K x v • ψ v • ∑' k, picardTerm K J ψ k v) (Ioi x) ∧
    HasSum (fun k ↦ picardTerm K J ψ (k + 1) x)
      (∫ v in Ioi x, K x v • ψ v • ∑' k, picardTerm K J ψ k v) := by
  let T := picardTerm K J ψ
  have hspec := picardTerm_spec H
  set Φx := ∫ u in Ioi x, Q u * ‖J u‖
  set Ψx := ∫ u in Ioi x, P u * Q u * ‖ψ u‖
  have hTle : ∀ k, ∀ v, x ≤ v → ‖T k v‖ ≤ Φx * (Ψx ^ k / k !) * P v := fun k _ hv ↦
    norm_picardTerm_le_of_le H k (hspec k).2 hx hv
  have hFk : ∀ k, IntegrableOn (fun v ↦ K x v • ψ v • T k v) (Ioi x) := fun k ↦
    integrableOn_kernel_smul
      ((H.hKm x hx).smul ((H.hψ.smul ((hspec k).1.aestronglyMeasurable measurableSet_Ioi)).mono_set
        (Ioi_subset_Ioi hx.le))) (H.hKle x hx)
      (integrableOn_weight_smul_picardTerm H k (hspec k).1 (hspec k).2 hx)
  have hsum : Summable fun k ↦ ∫ v in Ioi x, ‖K x v • ψ v • T k v‖ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((Real.summable_pow_div_factorial Ψx).mul_left (P x * Φx * Ψx))
    refine (integral_mono_ae (hFk k).norm
      ((H.hΨ x hx).const_mul (P x * Φx * (Ψx ^ k / k !))) ?_).trans_eq
      (by rw [integral_const_mul]; ring)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, H.hKle x hx] with v (hv : x < v) hKv
    refine (norm_smul_le_of_norm_le_mul hKv _).trans ?_
    have := H.hP0 x hx
    have := H.hQ0 v (hx.trans hv)
    grw [norm_smul_le]
    calc P x * (Q v * (‖ψ v‖ * ‖T k v‖))
        ≤ P x * (Q v * (‖ψ v‖ * (Φx * (Ψx ^ k / k !) * P v))) := by grw [hTle k v hv.le]
      _ = P x * Φx * (Ψx ^ k / k !) * (P v * Q v * ‖ψ v‖) := by ring
  have hseries : ∀ᵐ v ∂volume.restrict (Ioi x), HasSum (fun k ↦ K x v • ψ v • T k v)
      (K x v • ψ v • ∑' k, T k v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : x < v)
    have hs : Summable fun k ↦ T k v :=
      ((Real.summable_pow_div_factorial Ψx).mul_left Φx).mul_right (P v)
        |>.of_norm_bounded fun k ↦ hTle k v hv.le
    exact (hs.hasSum.const_smul (ψ v)).const_smul (K x v)
  refine ⟨integrable_of_hasSum_of_summable_integral_norm hFk hsum hseries, ?_⟩
  rw [← integral_congr_ae (hseries.mono fun _ hv ↦ hv.tsum_eq)]
  simpa only [T, picardTerm_succ] using
    hasSum_integral_of_summable_integral_norm hFk hsum

/-- The sum of the Picard increments is continuous on `(a, ∞)`: near each `x₀ > a` the series
converges uniformly, being dominated by an exponential series. -/
private lemma continuousOn_tsum_picardTerm (H : PicardData a K J ψ P Q) :
    ContinuousOn (fun x ↦ ∑' k, picardTerm K J ψ k x) (Ioi a) := by
  intro x₀ (hx₀ : a < x₀)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨c, hac, hcx⟩ := exists_between hx₀
  obtain ⟨M, hM⟩ := H.hP c (x₀ + 1) hac
  refine (continuousOn_tsum
    (fun k ↦ (picardTerm_spec H k).1.mono
      fun x (hx : x ∈ Icc c (x₀ + 1)) ↦ hac.trans_le hx.1)
    ((Real.summable_pow_div_factorial (∫ v in Ioi c, P v * Q v * ‖ψ v‖)).mul_left
      ((∫ v in Ioi c, Q v * ‖J v‖) * M))
    fun k x (hx : x ∈ Icc c (x₀ + 1)) ↦ ?_).continuousAt (Icc_mem_nhds hcx (lt_add_one x₀))
  have := setIntegral_nonneg (μ := volume) measurableSet_Ioi
    (forcing_weight_nonneg (J := J) H.hQ0 hac.le)
  have := setIntegral_nonneg (μ := volume) measurableSet_Ioi
    (coeff_weight_nonneg (ψ := ψ) H.hP0 H.hQ0 hac.le)
  refine (norm_picardTerm_le_of_le H k (picardTerm_spec H k).2 hac hx.1).trans ?_
  calc _ ≤ (∫ u in Ioi c, Q u * ‖J u‖) * ((∫ u in Ioi c, P u * Q u * ‖ψ u‖) ^ k / k !) * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) (by positivity)
    _ = _ := by ring

/-- The sum of the Picard increments solves the Volterra equation. -/
private lemma tsum_picardTerm_eq (H : PicardData a K J ψ P Q) {x : ℝ} (hx : a < x) :
    ∑' k, picardTerm K J ψ k x = ∫ v in Ioi x,
      K x v • (J v + ψ v • ∑' k, picardTerm K J ψ k v) := by
  have hKJ : IntegrableOn (fun v ↦ K x v • J v) (Ioi x) :=
    integrableOn_kernel_smul ((H.hKm x hx).smul (H.hJ.mono_set (Ioi_subset_Ioi hx.le)))
      (H.hKle x hx) (H.hΦ x hx)
  obtain ⟨hKψh, htail⟩ := integrableOn_and_hasSum_integral_picardTerm H hx
  simp only [smul_add]
  rw [integral_add hKJ hKψh, tsum_eq_zero_add' (f := fun k ↦ picardTerm K J ψ k x) htail.summable,
    picardTerm_zero, htail.tsum_eq]

end Iteration

/-- **Volterra integral equations, existence.** For each `x > a` let `K x` be almost everywhere
strongly measurable on `(x, ∞)`. Assume `‖K x v‖ ≤ P x * Q v` and continuity of `y ↦ K y v`
at `x` for almost every `v > x`.
Suppose `P` is bounded on compact intervals in `(a, ∞)`, and `J`, `ψ` and `Q` are almost
everywhere strongly measurable there. Assume
`Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge for
every `x > a`. Then the Volterra integral equation
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has a solution, continuous on `(a, ∞)`, such
that `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x > a` (the existence part of Olver, Chapter 6,
Theorem 10.1). For incomplete `E` the integral is zero by definition, and we take `h = 0`. -/
theorem exists_volterra_solution
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hKc : ∀ x ∈ Ioi a, ∀ᵐ v ∂volume.restrict (Ioi x), ContinuousAt (fun y ↦ K y v) x)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hP : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P z‖ ≤ M)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) :
    ∃ h : ℝ → E, ContinuousOn h (Ioi a) ∧
      (∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ Ioi a, ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
        Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  have H : PicardData a K J ψ (fun x ↦ ‖P x‖) (fun x ↦ ‖Q x‖) :=
    ⟨hKm, hKc, hJ, hψ, by simpa only [norm_norm] using hP, hQ.norm,
      fun _ _ ↦ norm_nonneg _, fun _ _ ↦ norm_nonneg _,
      norm_kernel_le_norm_mul_norm hKle, fun x hx ↦ integrableOn_forcing_norm (hΦ x hx),
      fun x hx ↦ integrableOn_coeff_norm (hΨ x hx)⟩
  by_cases hE : CompleteSpace E
  · refine ⟨fun x ↦ ∑' k, picardTerm K J ψ k x,
      continuousOn_tsum_picardTerm H,
      fun _ hx ↦ tsum_picardTerm_eq H hx,
      fun x hx ↦ ?_⟩
    rw [← forcing_factor_eq (hKle x hx),
      ← coeff_tail_eq (fun u hu ↦ hKle u (lt_trans hx hu))]
    exact norm_tsum_picardTerm_le H hx
  · refine ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ (integral_of_not_completeSpace hE).symm,
      fun x hx ↦ ?_⟩
    rw [norm_zero, ← forcing_factor_eq (hKle x hx)]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _))) (Real.exp_pos _).le

end Existence

/-! ### Solutions on a ray

On a ray `[x, ∞)`, an a.e. bound `‖h v‖ ≤ C * ‖P v‖` gives an integrable majorant for
the weighted integrand. The equation upgrades this to a bound on the whole closed ray without
assuming measurability of `h`. The error estimate then follows from Grönwall's inequality
`TauCeti.le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi`. -/

section Ray

variable [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Grönwall's inequality with nonnegative weights. -/
private lemma norm_volterra_solution_le_of_nonneg {x : ℝ} (hQ0 : ∀ v ∈ Ioi x, 0 ≤ Q v)
    (hP0 : ∀ y ∈ Ici x, 0 ≤ P y)
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) (h_isBigO : h =O[𝓟 (Ici x)] P) :
    ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  obtain ⟨C, hC⟩ := (isBigO_principal_iff_of_nonneg hP0).1 h_isBigO
  have hΨ' : IntegrableOn (fun v ↦ P v * (Q v * ‖ψ v‖)) (Ioi x) := by
    simpa only [mul_assoc] using hΨ
  simpa only [mul_assoc] using le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi
    (u := fun y ↦ ‖h y‖)
    (A := ∫ v in Ioi x, Q v * ‖J v‖) hΨ' hC fun y (hy : x ≤ y) b hb hgb ↦ by
    have hJy := hΦ.mono_set (Ioi_subset_Ioi hy)
    rw [h_eq y hy]
    calc ‖∫ v in Ioi y, K y v • (J v + ψ v • h v)‖
        ≤ ∫ v in Ioi y, P y * (Q v * ‖J v‖ + Q v * ‖ψ v‖ * b v) := by
          refine norm_integral_le_of_norm_le ((hJy.add hgb).const_mul (P y)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hKle y hy] with v (hv : y < v) hKv
          have hQv := hQ0 v (hy.trans_lt hv)
          refine (norm_smul_le_of_norm_le_mul hKv _).trans ?_
          gcongr P y * ?_
          · exact hP0 y hy
          calc Q v * ‖J v + ψ v • h v‖ ≤ Q v * (‖J v‖ + ‖ψ v‖ * b v) := by
                gcongr
                exact (norm_add_le _ _).trans (by grw [norm_smul_le, hb v hv])
            _ = _ := by ring
      _ = P y * ((∫ v in Ioi y, Q v * ‖J v‖) + ∫ v in Ioi y, Q v * ‖ψ v‖ * b v) := by
          rw [integral_const_mul, integral_add hJy hgb]
      _ ≤ P y * ((∫ v in Ioi x, Q v * ‖J v‖) + ∫ v in Ioi y, Q v * ‖ψ v‖ * b v) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hP0 y hy)
          exact setIntegral_mono_set hΦ ((ae_restrict_iff' measurableSet_Ioi).2
            (ae_of_all _ fun v (hv : x < v) ↦ mul_nonneg (hQ0 v hv) (norm_nonneg _)))
            (Ioi_subset_Ioi hy).eventuallySubset

/-- A solution is `O(P)` on a closed ray whenever its weighted norm
`‖Q‖ * ‖J + ψ • h‖` admits an integrable majorant on the open ray. -/
private lemma isBigO_principal_Ici_of_volterra_solution {x : ℝ} {h : ℝ → E} {B : ℝ → ℝ}
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v)
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hint : IntegrableOn B (Ioi x))
    (hB : ∀ᵐ v ∂volume.restrict (Ioi x), ‖Q v‖ * ‖J v + ψ v • h v‖ ≤ B v) :
    h =O[𝓟 (Ici x)] P := by
  refine isBigO_principal.2 ⟨∫ v in Ioi x, ‖B v‖, fun y (hy : x ≤ y) ↦ ?_⟩
  rw [h_eq y hy, mul_comm]
  refine le_trans (b := ‖P y‖ * ∫ v in Ioi y, B v) ?_
    (mul_le_mul_of_nonneg_left (hint.integral_Ioi_mem_Icc hy).2 (norm_nonneg _))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hint.mono_set (Ioi_subset_Ioi hy)).const_mul _) ?_
  filter_upwards [norm_kernel_le_norm_mul_norm hKle y hy,
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hy) hB] with v hK hBv
  exact (norm_smul_le_of_norm_le_mul hK _).trans
    (mul_le_mul_of_nonneg_left hBv (norm_nonneg _))

private lemma norm_volterra_solution_le_of_pointwise_bound
    {x : ℝ} (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) (h_isBigO : h =O[𝓟 (Ici x)] P) :
    ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  rw [← forcing_factor_eq (hKle x le_rfl),
    ← coeff_tail_eq (fun u hu ↦ hKle u hu.le)]
  exact norm_volterra_solution_le_of_nonneg (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (norm_kernel_le_norm_mul_norm hKle) h_eq
    (integrableOn_forcing_norm hΦ) (integrableOn_coeff_norm hΨ) h_isBigO.norm_right

/-- **Volterra integral equations, bound on a ray.** Assume `‖K y v‖ ≤ P y * Q v` for each
`y ≥ x` and almost every `v > y`. Suppose `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and
`Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge. Every solution of
`h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v)` on `[x, ∞)` that is `O(P)` almost everywhere
on `(x, ∞)` satisfies `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` (Olver, Chapter 6, Theorem 10.1). -/
theorem norm_volterra_solution_le_of_isBigO_ae
    {x : ℝ} (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (h_isBigO : h =O[ae (volume.restrict (Ioi x))] P) :
    ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  obtain ⟨M, hM, hle⟩ := exists_integrableOn_volterra_majorant (J := J)
    (integrableOn_forcing_norm hΦ) (ae_of_all _ fun _ ↦ le_rfl) hΨ h_isBigO
  exact norm_volterra_solution_le_of_pointwise_bound hKle h_eq hΦ hΨ
    (isBigO_principal_Ici_of_volterra_solution hKle h_eq hM hle)

/-- **Volterra integral equations, bound.** Assume `‖K y v‖ ≤ P y * Q v` for each
`y ≥ x` and almost every `v > y`, and suppose the forcing and coefficient tails `Φ x` and `Ψ x`
converge. A solution on `[x, ∞)` that is
`O(P)` at infinity satisfies `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` if `‖Q‖ * ‖ψ • h‖` is locally
integrable on `[x, ∞)`, as happens when `Q`, `ψ` and `h` are continuous there. No measurability
assumption on `J` is needed beyond integrability of `Q * ‖J‖`. -/
theorem norm_volterra_solution_le {x : ℝ}
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v)
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h : ℝ → E}
    (hloc : LocallyIntegrableOn (fun v ↦ ‖Q v‖ * ‖ψ v • h v‖) (Ici x))
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] P) :
    ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) * Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  have hint := h_isBigO.integrableOn_mul_norm_smul_atTop hloc
    ⟨Ioi x, Ioi_mem_atTop x, hΨ⟩
  refine norm_volterra_solution_le_of_pointwise_bound hKle h_eq hΦ hΨ
    (isBigO_principal_Ici_of_volterra_solution hKle h_eq
      ((integrableOn_forcing_norm hΦ).add (hint.mono_set Ioi_subset_Ici_self)) ?_)
  exact ae_of_all _ fun _ ↦ weight_add_le _ _ _

end Ray

section Uniqueness

variable [DistribSMul 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- **Volterra integral equations, uniqueness among solutions with integrable integrands.** Let
`‖K x v‖ ≤ P x * Q v` for each `x > a` and almost every `v > x`, and let
`Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge for every `x > a`. Then two solutions `h₁`, `h₂`
of the Volterra equation `h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` on `(a, ∞)` whose
integrands are integrable on `(x, ∞)` and which are `O(P)` almost everywhere on `(x, ∞)` for
every `x > a` agree pointwise on `(a, ∞)`. -/
theorem volterra_solution_unique_of_integrableOn
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h₁ h₂ : ℝ → E}
    (h₁_int : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₁ v)) (Ioi x))
    (h₂_int : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₂ v)) (Ioi x))
    (h₁_eq : ∀ x ∈ Ioi a, h₁ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ Ioi a, h₂ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ Ioi a, h₁ =O[ae (volume.restrict (Ioi x))] P)
    (h₂_isBigO : ∀ x ∈ Ioi a, h₂ =O[ae (volume.restrict (Ioi x))] P) :
    EqOn h₁ h₂ (Ioi a) := by
  intro x₀ (hx₀ : a < x₀)
  -- the difference solves the homogeneous equation
  have hd : ∀ y ∈ Ici x₀, (h₁ - h₂) y =
      ∫ v in Ioi y, K y v • ((0 : ℝ → E) v + ψ v • (h₁ - h₂) v) := fun y (hy : x₀ ≤ y) ↦ by
    have hya := hx₀.trans_le hy
    rw [Pi.sub_apply, h₁_eq y hya, h₂_eq y hya, ← integral_sub (h₁_int y hya) (h₂_int y hya)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add, smul_sub, smul_add]
    abel
  -- so the bound with zero forcing gives `‖h₁ x₀ - h₂ x₀‖ ≤ 0`
  have hle := norm_volterra_solution_le_of_isBigO_ae
    (fun y hy ↦ hKle y (hx₀.trans_le hy)) hd (by simp)
    (hΨ x₀ hx₀) ((h₁_isBigO x₀ hx₀).sub (h₂_isBigO x₀ hx₀))
  simp only [Pi.zero_apply, norm_zero, mul_zero, integral_zero, zero_mul] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- **Volterra integral equations, uniqueness among measurable solutions.** Let
`‖K x v‖ ≤ P x * Q v` for each `x > a` and almost every `v > x`. Suppose `K x` is almost
everywhere strongly measurable on `(x, ∞)` for every `x > a` and `J`, `ψ` almost everywhere
strongly measurable on `(a, ∞)`. Let `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and
`Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge for every `x > a`. Then two solutions of the
Volterra equation `h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that are almost everywhere
strongly measurable on `(a, ∞)` and `O(P)` almost everywhere on `(x, ∞)` for every `x > a`
agree pointwise on `(a, ∞)`. This is the uniqueness part of Olver, Chapter 6, Theorem 10.1,
for measurable data. See also `volterra_solution_unique`. -/
theorem volterra_solution_unique_of_aestronglyMeasurable
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJm : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h₁ h₂ : ℝ → E}
    (h₁_meas : AEStronglyMeasurable h₁ (volume.restrict (Ioi a)))
    (h₂_meas : AEStronglyMeasurable h₂ (volume.restrict (Ioi a)))
    (h₁_eq : ∀ x ∈ Ioi a, h₁ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ Ioi a, h₂ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ Ioi a, h₁ =O[ae (volume.restrict (Ioi x))] P)
    (h₂_isBigO : ∀ x ∈ Ioi a, h₂ =O[ae (volume.restrict (Ioi x))] P) :
    EqOn h₁ h₂ (Ioi a) := by
  have hint {h : ℝ → E} (hm : AEStronglyMeasurable h (volume.restrict (Ioi a)))
      (hh : ∀ x ∈ Ioi a, h =O[ae (volume.restrict (Ioi x))] P) (x : ℝ) (hx : x ∈ Ioi a) :
      IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (Ioi x) :=
    have hsub : Ioi x ⊆ Ioi a := Ioi_subset_Ioi (le_of_lt hx)
    integrableOn_volterra_of_isBigO (hKle x hx) (hΦ x hx) (hΨ x hx)
      ((hKm x hx).smul ((hJm.add (hψm.smul hm)).mono_set hsub)) (hh x hx)
  exact volterra_solution_unique_of_integrableOn hKle hΨ (hint h₁_meas h₁_isBigO)
    (hint h₂_meas h₂_isBigO) h₁_eq h₂_eq h₁_isBigO h₂_isBigO

/-- **Volterra integral equations, uniqueness.** Suppose `J`, `ψ` and `Q` are almost everywhere
strongly measurable on `(a, ∞)` with `Q * ‖ψ‖` locally integrable there, and `K x` is almost
everywhere strongly measurable on `(x, ∞)` for every `x > a`. Assume the kernel bound and
tail integrability of `exists_volterra_solution`. Then two continuous solutions that are
`O(P)` at infinity coincide on `(a, ∞)`. -/
theorem volterra_solution_unique
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h₁ h₂ : ℝ → E}
    (h₁_cont : ContinuousOn h₁ (Ioi a)) (h₂_cont : ContinuousOn h₂ (Ioi a))
    (h₁_eq : ∀ x ∈ Ioi a, h₁ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ Ioi a, h₂ x = ∫ v in Ioi x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : h₁ =O[atTop] P) (h₂_isBigO : h₂ =O[atTop] P) : EqOn h₁ h₂ (Ioi a) := by
  have hray {h : ℝ → E} (hc : ContinuousOn h (Ioi a)) (hO : h =O[atTop] P)
      (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)) (x : ℝ) (hx : a < x) :
      h =O[ae (volume.restrict (Ioi x))] P :=
    (isBigO_principal_Ici_of_volterra_solution (fun y hy ↦ hKle y (hx.trans_le hy))
      (fun y (hy : x ≤ y) ↦ h_eq y (hx.trans_le hy))
      (integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff (hΦ x hx) (hΨ x hx) hc hO hx)
      (ae_of_all _ fun _ ↦ le_rfl)).mono
        (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv))
  exact volterra_solution_unique_of_aestronglyMeasurable hKle hKm hJ hψ hΦ hΨ
    (h₁_cont.aestronglyMeasurable measurableSet_Ioi)
    (h₂_cont.aestronglyMeasurable measurableSet_Ioi) h₁_eq h₂_eq
    (hray h₁_cont h₁_isBigO h₁_eq) (hray h₂_cont h₂_isBigO h₂_eq)

/-- **Volterra integral equations, existence and uniqueness.** Under the hypotheses of
`exists_volterra_solution`, assume `Q * ‖ψ‖` is locally integrable on `(a, ∞)`. Then the
equation `h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has, on
`(a, ∞)`, exactly one solution that is continuous there and `O(P)` at infinity: the restrictions
to `(a, ∞)` of all such solutions `h : ℝ → E` coincide. Values outside `(a, ∞)` are not
constrained by the equation. For incomplete `E` the unique restriction is zero by Mathlib’s
convention for Bochner integrals. -/
theorem existsUnique_volterra_solution
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hKc : ∀ x ∈ Ioi a, ∀ᵐ v ∂volume.restrict (Ioi x), ContinuousAt (fun y ↦ K y v) x)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hP : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P z‖ ≤ M)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) :
    ∃! g : Ioi a → E, ∃ h : ℝ → E, (Ioi a).domRestrict h = g ∧ ContinuousOn h (Ioi a) ∧
      (∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)) ∧ h =O[atTop] P := by
  obtain ⟨h, hh_cont, hh_eq, hh_le⟩ :=
    exists_volterra_solution hKm hKc hJ hψ hP hQ hKle hΦ hΨ
  have hh_isBigO := isBigO_of_norm_le_volterra_bound
    ((eventually_gt_atTop a).mono hh_le)
  refine ⟨(Ioi a).domRestrict h, ⟨h, rfl, hh_cont, hh_eq, hh_isBigO⟩, ?_⟩
  rintro _ ⟨h', rfl, hh'_cont, hh'_eq, hh'_isBigO⟩
  funext x
  exact volterra_solution_unique hKm hJ hψ hQ hcoeff hKle hΦ hΨ hh'_cont hh_cont hh'_eq hh_eq
    hh'_isBigO hh_isBigO x.property

end Uniqueness

/-! ### The sharper bound when the forcing is dominated by the coefficient -/

section SharpBound

variable [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The kernel bound with `P > 0` forces `Q ≥ 0`, and a function `G` dominating the coefficient
weight `P * Q * ‖ψ‖` is then nonnegative, almost everywhere on `(x, ∞)`. -/
private lemma ae_nonneg_of_kernel_bound {x : ℝ} {G : ℝ → ℝ} (hP : ∀ y ∈ Ici x, 0 < P y)
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v)
    (hψG : ∀ᵐ v ∂volume.restrict (Ioi x), P v * Q v * ‖ψ v‖ ≤ G v) :
    ∀ᵐ v ∂volume.restrict (Ioi x), 0 ≤ Q v ∧ 0 ≤ G v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hKle x le_rfl, hψG] with v (hv : x < v) hKv hψv
  have hQv := (mul_nonneg_iff_of_pos_left (hP x le_rfl)).1 ((norm_nonneg _).trans hKv)
  exact ⟨hQv, (mul_nonneg (mul_nonneg (hP v hv.le).le hQv) (norm_nonneg _)).trans hψv⟩

omit [NormedSpace ℝ E] in
/-- The Volterra integrand weighted by `Q` splits as `Q * ‖J‖ + P * Q * ‖ψ‖ * (‖h‖ / P)`. -/
private lemma weight_add_le_div {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (j : E) (z : 𝕜) (g : E) :
    q * ‖j + z • g‖ ≤ q * ‖j‖ + p * q * ‖z‖ * (‖g‖ / p) := by
  calc q * ‖j + z • g‖ ≤ q * (‖j‖ + ‖z‖ * ‖g‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by grw [norm_smul_le])
    _ = q * ‖j‖ + p * q * ‖z‖ * (‖g‖ / p) := by field_simp

/-- **Volterra integral equations, sharper bound with a variable weight.** Let `P > 0` on
`[x, ∞)` and `‖K y v‖ ≤ P y * Q v` for each `y ≥ x` and almost every `v > y`. Suppose that for
almost every `v > x` the coefficient and forcing weights are dominated by a function `G`
integrable on `(x, ∞)`: `P v * Q v * ‖ψ v‖ ≤ G v` and `Q v * ‖J v‖ ≤ c * G v`. Then every
solution of `h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v)` on `[x, ∞)` that is `O(P)` almost
everywhere on `(x, ∞)` satisfies `‖h x‖ ≤ P x * c * (exp (∫ v in Ioi x, G v) - 1)`.

This is Olver's sharpened bound (Chapter 6, Theorem 10.2): for the equation with `J = φ • j` and
`ψ = φ`, where `Q * ‖j‖ ≤ κ` and `P * Q ≤ κ₀` with `κ₀ > 0`, take `G = κ₀ * ‖φ‖` and
`c = κ / κ₀`. With `P = 1`, `c = 1` and `G = Q * ‖ψ‖` it is
`norm_volterra_solution_le_exp_sub_one_of_isBigO_ae`. The proof applies Grönwall's inequality
for tails to `‖h‖ / P + c`. -/
theorem norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae {x c : ℝ} {G : ℝ → ℝ}
    (hP : ∀ y ∈ Ici x, 0 < P y)
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v)
    (hψG : ∀ᵐ v ∂volume.restrict (Ioi x), P v * Q v * ‖ψ v‖ ≤ G v)
    (hJG : ∀ᵐ v ∂volume.restrict (Ioi x), Q v * ‖J v‖ ≤ c * G v)
    (hG : IntegrableOn G (Ioi x)) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (h_isBigO : h =O[ae (volume.restrict (Ioi x))] P) :
    ‖h x‖ ≤ P x * c * (Real.exp (∫ v in Ioi x, G v) - 1) := by
  have h0 := ae_nonneg_of_kernel_bound hP hKle hψG
  -- `h = O(P)` on the closed ray `[x, ∞)`, through the majorant `(c + |C₀|) * G`
  obtain ⟨C₀, hC₀⟩ := h_isBigO.bound
  have hM : ∀ᵐ v ∂volume.restrict (Ioi x), ‖Q v‖ * ‖J v + ψ v • h v‖ ≤ (c + |C₀|) * G v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h0, hψG, hJG, hC₀]
      with v (hv : x < v) ⟨hQv, hGv⟩ hψv hJv hCv
    have hPv := hP v hv.le
    have hh : ‖h v‖ / P v ≤ |C₀| := by
      rw [div_le_iff₀ hPv]
      exact hCv.trans (by rw [Real.norm_of_nonneg hPv.le]; gcongr; exact le_abs_self _)
    rw [Real.norm_of_nonneg hQv]
    refine (weight_add_le_div hPv hQv _ _ _).trans ?_
    calc Q v * ‖J v‖ + P v * Q v * ‖ψ v‖ * (‖h v‖ / P v) ≤ c * G v + G v * |C₀| := by
          gcongr
      _ = (c + |C₀|) * G v := by ring
  obtain ⟨C, hC⟩ := isBigO_principal.1
    (isBigO_principal_Ici_of_volterra_solution hKle h_eq (hG.const_mul (c + |C₀|)) hM)
  -- Grönwall's inequality for tails applies to `‖h‖ / P + c`, with weight `G`
  have hle := le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi
    (u := fun y ↦ ‖h y‖ / P y + c) (P := fun _ ↦ 1) (g := G) (A := c) (C := C + c)
    (by simpa only [one_mul] using hG)
    (fun y hy ↦ by
      have hCy := hC y hy
      rw [Real.norm_of_nonneg (hP y hy).le, ← div_le_iff₀ (hP y hy)] at hCy
      linarith)
    fun y (hy : x ≤ y) b hb hbi ↦ by
      have hPy := hP y hy
      suffices ‖h y‖ ≤ P y * ∫ v in Ioi y, G v * b v by
        rw [one_mul, add_comm c]
        gcongr
        rwa [div_le_iff₀ hPy, mul_comm]
      rw [h_eq y hy, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hbi.const_mul (P y)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hKle y hy,
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hy) (h0.and (hψG.and hJG))]
        with v (hv : y < v) hKv ⟨⟨hQv, hGv⟩, hψv, hJv⟩
      have hPv := hP v (hy.trans hv.le)
      refine (norm_smul_le_of_norm_le_mul hKv _).trans ?_
      refine mul_le_mul_of_nonneg_left ((weight_add_le_div hPv hQv _ _ _).trans ?_) hPy.le
      calc Q v * ‖J v‖ + P v * Q v * ‖ψ v‖ * (‖h v‖ / P v) ≤ c * G v + G v * (‖h v‖ / P v) := by
            gcongr
        _ = G v * (‖h v‖ / P v + c) := by ring
        _ ≤ G v * b v := by gcongr; exact hb v hv
  have hPx := hP x le_rfl
  simp only [one_mul] at hle
  have hdiv : ‖h x‖ / P x ≤ c * (Real.exp (∫ v in Ioi x, G v) - 1) := by linarith
  rw [div_le_iff₀ hPx] at hdiv
  linarith

/-- **Volterra integral equations, sharper derivative bound with a variable weight.** Under the
hypotheses of `norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae`, suppose that `h` has the
derivative `∫ v in Ioi x, K₁ v • (J v + ψ v • h v)` at `x`, where `‖K₁ v‖ ≤ P₁ * Q v` for almost
every `v > x` and `P₁ ≥ 0`. Then `‖h' x‖ ≤ P₁ * c * (exp (∫ v in Ioi x, G v) - 1)`.
Here `K₁ v` is the derivative of `y ↦ K y v` at `y = x`, as computed by
`hasDerivAt_volterra_solution`; the bound is Olver's (Chapter 6, Theorem 10.2) for `h'`. -/
theorem norm_deriv_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae {x c P₁ : ℝ} {G : ℝ → ℝ}
    {K₁ : ℝ → 𝕜} (hP : ∀ y ∈ Ici x, 0 < P y)
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P y * Q v)
    (hψG : ∀ᵐ v ∂volume.restrict (Ioi x), P v * Q v * ‖ψ v‖ ≤ G v)
    (hJG : ∀ᵐ v ∂volume.restrict (Ioi x), Q v * ‖J v‖ ≤ c * G v)
    (hG : IntegrableOn G (Ioi x)) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (h_isBigO : h =O[ae (volume.restrict (Ioi x))] P) (hP₁ : 0 ≤ P₁)
    (hK₁le : ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ v‖ ≤ P₁ * Q v)
    (hd : HasDerivAt h (∫ v in Ioi x, K₁ v • (J v + ψ v • h v)) x) :
    ‖deriv h x‖ ≤ P₁ * c * (Real.exp (∫ v in Ioi x, G v) - 1) := by
  have hint : IntegrableOn (fun v ↦ G v * Real.exp (∫ u in Ioi v, G u)) (Ioi x) :=
    hG.mul_comp_integral_Ioi Real.continuous_exp.continuousOn
  rw [hd.deriv, ← hG.integral_Ioi_mul_exp_integral_Ioi, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_nonneg_of_kernel_bound hP hKle hψG,
    hK₁le, hψG, hJG] with v (hv : x < v) ⟨hQv, hGv⟩ hKv hψv hJv
  have hPv := hP v hv.le
  have hsub := Ioi_subset_Ioi hv.le
  -- the sharper bound at `v`
  have hbound : ‖h v‖ / P v ≤ c * (Real.exp (∫ u in Ioi v, G u) - 1) := by
    rw [div_le_iff₀ hPv]
    refine (norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae
      (fun y hy ↦ hP y (hv.le.trans hy)) (fun y hy ↦ hKle y (hv.le.trans hy))
      (ae_restrict_of_ae_restrict_of_subset hsub hψG)
      (ae_restrict_of_ae_restrict_of_subset hsub hJG) (hG.mono_set hsub)
      (fun y hy ↦ h_eq y (hv.le.trans hy))
      (h_isBigO.mono (ae_mono (Measure.restrict_mono hsub le_rfl)))).trans_eq ?_
    ring
  calc ‖K₁ v • (J v + ψ v • h v)‖ ≤ P₁ * (Q v * ‖J v + ψ v • h v‖) :=
        norm_smul_le_of_norm_le_mul hKv _
    _ ≤ P₁ * (c * G v + G v * (c * (Real.exp (∫ u in Ioi v, G u) - 1))) := by
        gcongr
        refine (weight_add_le_div hPv hQv _ _ _).trans ?_
        gcongr
    _ = P₁ * c * (G v * Real.exp (∫ u in Ioi v, G u)) := by ring

/-- **Volterra integral equations, sharper bound on a ray.** Let `‖K y v‖ ≤ Q v` for
each `y ≥ x` and almost every `v > y`. Assume `‖J v‖ ≤ ‖ψ v‖` for almost every `v > x` and
`Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖` converges. Then every solution of the Volterra equation
`h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v)` on `[x, ∞)` that is essentially bounded on
`(x, ∞)` satisfies `‖h x‖ ≤ exp (Φ x) - 1`.

This is Olver's sharper bound `|h(x)| ≤ e^{P₀ Φ(x)} - 1` for a constant `P = P₀` and `J = ψ`
(Chapter 6, Theorem 10.1), with the constant `P₀` absorbed into `Q`; the form with `P₀` for
solutions bounded on compact intervals is `norm_volterra_solution_le_exp_sub_one`. When
`‖J v‖ = ‖ψ v‖`, for example when `J = ψ`, it improves on the bound `Φ x * exp (Φ x)` that
`norm_volterra_solution_le_of_isBigO_ae` gives with `P = 1`, since `e^t - 1 ≤ t e^t`
for `t ≥ 0`. For a forcing `J` with `‖J v‖ < ‖ψ v‖` the comparison is with that bound after
replacing `‖J‖` by `‖ψ‖`, which only enlarges it; the general bound itself can then be smaller,
for example `0` when `J = 0`. It is the case `P = 1`, `c = 1`, `G = Q * ‖ψ‖` of
`norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae`. -/
theorem norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
    {x : ℝ} (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ Q v)
    (hJψ : ∀ᵐ v ∂volume.restrict (Ioi x), ‖J v‖ ≤ ‖ψ v‖) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x))
    (h_isBigO : h =O[ae (volume.restrict (Ioi x))] fun _ ↦ (1 : ℝ)) :
    ‖h x‖ ≤ Real.exp (∫ v in Ioi x, Q v * ‖ψ v‖) - 1 := by
  have hK : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ (fun _ : ℝ ↦ 1) y * Q v := by
    simpa only [one_mul] using hKle
  have hJG : ∀ᵐ v ∂volume.restrict (Ioi x), Q v * ‖J v‖ ≤ 1 * (Q v * ‖ψ v‖) := by
    filter_upwards [hKle x le_rfl, hJψ] with v hKv hJv
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left hJv ((norm_nonneg _).trans hKv)
  simpa only [one_mul] using norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae
    (G := fun v ↦ Q v * ‖ψ v‖) (fun _ _ ↦ one_pos) hK
    (ae_of_all _ fun v ↦ (by rw [one_mul])) hJG hΦ h_eq h_isBigO

/-- **Volterra integral equations, sharper bound.** Suppose `‖K y v‖ ≤ P₀ * Q v` for each
`y ≥ x` and almost every `v > y`. Assume `‖J v‖ ≤ ‖ψ v‖` for almost every `v > x` and
`Q * ‖ψ‖` is integrable on `(x, ∞)`. A solution on `[x, ∞)` bounded at infinity and on
each compact interval `[x, y]` satisfies `‖h x‖ ≤ exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1`.
Continuity on `[x, ∞)` suffices for the compact bounds. When `J = ψ` this sharpens
`norm_volterra_solution_le`. -/
theorem norm_volterra_solution_le_exp_sub_one {x P₀ : ℝ}
    (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ P₀ * Q v)
    (hJψ : ∀ᵐ v ∂volume.restrict (Ioi x), ‖J v‖ ≤ ‖ψ v‖)
    (hψint : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x)) {h : ℝ → E}
    (h_bdd : ∀ y, ∃ M, ∀ v ∈ Icc x y, ‖h v‖ ≤ M)
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] fun _ ↦ (1 : ℝ)) :
    ‖h x‖ ≤ Real.exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1 := by
  have hb := h_isBigO.isBigO_principal_Ici (fun _ ↦ ⟨1, one_pos, fun _ _ ↦ norm_one.ge⟩) h_bdd
  have hint : IntegrableOn (fun v ↦ P₀ * Q v * ‖ψ v‖) (Ioi x) := by
    simpa only [IntegrableOn, mul_assoc] using hψint.const_mul P₀
  have hle := norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
    (Q := fun v ↦ P₀ * Q v) hKle hJψ h_eq hint
    (hb.mono (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv)))
  simpa only [mul_assoc, integral_const_mul] using hle

end SharpBound

variable [DistribSMul 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- **Volterra integral equations, existence with the sharper bound.** For each `x > a` let
`K x` be almost everywhere strongly measurable on `(x, ∞)`. Assume `‖K x v‖ ≤ Q v` and
continuity of `y ↦ K y v` at `x` for almost every `v > x`. Suppose
`J`, `ψ` and `Q` are almost everywhere strongly measurable on `(a, ∞)`. Assume
`‖J v‖ ≤ ‖ψ v‖` for almost every `v > a` and
`Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖` convergent for every `x > a`. Then the Volterra equation
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has a solution, continuous on `(a, ∞)`, such that
`‖h x‖ ≤ exp (Φ x) - 1` for every `x > a`. For incomplete `E`, the integral and the solution
on `(a, ∞)` both vanish. -/
theorem exists_volterra_solution_exp_sub_one
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hKc : ∀ x ∈ Ioi a, ∀ᵐ v ∂volume.restrict (Ioi x), ContinuousAt (fun y ↦ K y v) x)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ Q v)
    (hJψ : ∀ᵐ v ∂volume.restrict (Ioi a), ‖J v‖ ≤ ‖ψ v‖)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x)) :
    ∃ h : ℝ → E, ContinuousOn h (Ioi a) ∧
      (∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ Ioi a, ‖h x‖ ≤ Real.exp (∫ v in Ioi x, Q v * ‖ψ v‖) - 1 := by
  -- the general theory applies with `P = 1`
  have hKle' : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x),
      ‖K x v‖ ≤ (fun _ : ℝ ↦ (1 : ℝ)) x * Q v := by simpa only [one_mul] using hKle
  have hΦJ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x) := fun x (hx : a < x) ↦ by
    refine Integrable.mono (hΦ x hx) ((hQ.mul hJ.norm).mono_set (Ioi_subset_Ioi hx.le)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx.le) hJψ] with v hJv
    simp only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hJv (norm_nonneg _)
  have hΨ : ∀ x ∈ Ioi a,
      IntegrableOn (fun v ↦ (fun _ : ℝ ↦ (1 : ℝ)) v * Q v * ‖ψ v‖) (Ioi x) := fun x hx ↦ by
    simpa only [one_mul] using hΦ x hx
  obtain ⟨h, h_cont, h_eq, h_le⟩ :=
    exists_volterra_solution hKm hKc hJ hψ
      (fun _ _ _ ↦ ⟨1, fun _ _ ↦ (norm_one : ‖(1 : ℝ)‖ = 1).le⟩)
      hQ hKle' hΦJ hΨ (E := E)
  exact ⟨h, h_cont, h_eq, fun x hx ↦
    norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
      (fun y hy ↦ hKle y (lt_of_lt_of_le hx hy))
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_of_lt hx)) hJψ)
      (fun y hy ↦ h_eq y (lt_of_lt_of_le hx hy)) (hΦ x hx)
      ((isBigO_principal_Ici_of_norm_le_volterra_bound (hΦJ x hx) (hΨ x hx)
        (fun y hy ↦ h_le y (lt_of_lt_of_le hx hy))).mono
        (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv)))⟩

end Solutions

/-! ### Differentiation under the integral sign -/

section Derivative

variable [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
variable {K₁ : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

variable [NormedSpace ℝ E] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]

/-- **Volterra integral equations, derivative.** Assume `J`, `ψ` and `Q` are almost everywhere
strongly measurable on `(a, ∞)`, with `Q * ‖ψ‖` locally integrable and `P₁` bounded on compact
intervals there. Suppose both tails `Φ x`, `Ψ x` converge for every `x > a`. Assume `K x` is
almost everywhere strongly measurable on `(x, ∞)` for each `x > a`.
For almost every `v > a`, suppose `x ↦ K x v` has continuous derivative `K₁ x v` on `(a, v)`
and tends to zero as `x` approaches `v` from below. For each `x > a` assume
`‖K x v‖ ≤ C * Q v` and `‖K₁ x v‖ ≤ P₁ x * Q v` for almost every `v > x`, with `C` allowed
to depend on `x` independently of `P`. Then every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity has derivative `∫ v in Ioi x, K₁ x v • (J v + ψ v • h v)` at every `x > a`.
For incomplete `E`, both the original integral and this derivative integral vanish. -/
theorem hasDerivAt_volterra_solution
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∃ C : ℝ, ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun y ↦ K₁ y v) (Ioo a v))
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    {h : ℝ → E} (h_cont : ContinuousOn h (Ioi a))
    (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] P) {x : ℝ} (hx : x ∈ Ioi a) :
    HasDerivAt h (∫ v in Ioi x, K₁ x v • (J v + ψ v • h v)) x := by
  have hF := hJ.add (hψ.smul (h_cont.aestronglyMeasurable measurableSet_Ioi))
  have hint := fun y (hy : a < y) ↦
    integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff (hΦ y hy) (hΨ y hy) h_cont h_isBigO hy
  refine (hasDerivAt_integral_kernel_smul (F := fun v ↦ J v + ψ v • h v) ?_
    hKdiag (hK₁.mono fun _ hc ↦ hc.fun_smul continuousOn_const) hKderiv
    (by simpa only [norm_norm] using hP₁)
    (norm_kernel_le_norm_mul_norm hK₁le) hint hx).congr_of_eventuallyEq ?_
  · intro y hy
    obtain ⟨C, hC⟩ := hKle y hy
    refine integrableOn_kernel_smul (C := ‖C‖)
      ((hKm y hy).smul (hF.mono_set (Ioi_subset_Ioi (le_of_lt hy)))) ?_ (hint y hy)
    filter_upwards [hC] with v hv using hv.trans_eq (kernel_weight_eq hv).symm
  filter_upwards [Ioi_mem_nhds hx] with y hy using h_eq y hy

/-- **Volterra integral equations, regularity.** Under the hypotheses of
`hasDerivAt_volterra_solution`, every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity is continuously differentiable on `(a, ∞)`. -/
theorem contDiffOn_volterra_solution
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∃ C : ℝ, ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun y ↦ K₁ y v) (Ioo a v))
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    {h : ℝ → E} (h_cont : ContinuousOn h (Ioi a))
    (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] P) : ContDiffOn ℝ 1 h (Ioi a) := by
  have hd {x : ℝ} (hx : x ∈ Ioi a) := hasDerivAt_volterra_solution hKm hJ hψ hQ hcoeff hKle hΦ hΨ
    hKdiag hK₁ hKderiv hP₁ hK₁le h_cont h_eq h_isBigO hx
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
    contDiffOn_zero]
  refine ⟨fun x hx ↦ (hd hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hF := hJ.add (hψ.smul (h_cont.aestronglyMeasurable measurableSet_Ioi))
  refine (continuousOn_integral_kernel_smul (F := fun v ↦ J v + ψ v • h v) ?_ ?_
    (norm_kernel_le_norm_mul_norm hK₁le) (by simpa only [norm_norm] using hP₁)
    fun y hy ↦ integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff (hΦ y hy) (hΨ y hy)
      h_cont h_isBigO hy).congr fun x hx ↦ (hd hx).deriv
  · intro x hx
    have hsub := Ioi_subset_Ioi (le_of_lt hx)
    refine (aestronglyMeasurable_of_hasDerivAt_Ioi (f := K)
      (((eventually_mem_set.mpr (Ioi_mem_nhds hx)).mono hKm).filter_mono
        nhdsWithin_le_nhds).frequently ?_).smul (hF.mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset hsub hKderiv] with v hv hKv
    exact hKv x ⟨hx, hv⟩
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_of_lt hx)) hK₁] with v hv hc
    exact (hc.continuousAt (Ioo_mem_nhds hx hv)).fun_smul continuousAt_const

/-- **Volterra integral equations, derivative bound.** Under the hypotheses of
`hasDerivAt_volterra_solution` with `C = P x` in the bound for `K x`, every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity satisfies `‖deriv h x‖ ≤ P₁ x * Φ x * exp (Ψ x)` for every `x > a`, where
`Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`. -/
theorem norm_deriv_volterra_solution_le
    (hKm : ∀ x ∈ Ioi a, AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun y ↦ K₁ y v) (Ioo a v))
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    {h : ℝ → E} (h_cont : ContinuousOn h (Ioi a))
    (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] P) {x : ℝ} (hx : x ∈ Ioi a) :
    ‖deriv h x‖ ≤
      P₁ x * (∫ v in Ioi x, Q v * ‖J v‖) * Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  have hx' : a < x := hx
  have hFint := integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff (hΦ x hx) (hΨ x hx)
    h_cont h_isBigO hx'
  have hloc := (hcoeff.norm_mul_norm_smul_of_locally_ae_bounded
    (hQ.norm.mul (hψ.smul (h_cont.aestronglyMeasurable measurableSet_Ioi)).norm)
    fun y hy ↦ (h_cont.norm y hy).tendsto.isBoundedUnder_le.mono inf_le_left).mono_set
    (Ici_subset_Ioi.2 hx')
  have hψh := (h_isBigO.integrableOn_mul_norm_smul_atTop hloc
    ⟨Ioi x, Ioi_mem_atTop x, hΨ x hx⟩).mono_set Ioi_subset_Ici_self
  rw [(hasDerivAt_volterra_solution hKm hJ hψ hQ hcoeff (fun y hy ↦ ⟨_, hKle y hy⟩)
    hΦ hΨ hKdiag hK₁ hKderiv hP₁ hK₁le h_cont h_eq h_isBigO hx).deriv,
    ← forcing_factor_eq (hK₁le x hx),
    ← coeff_tail_eq (fun u hu ↦ hKle u (lt_trans hx hu)), mul_assoc]
  have hΦ' := fun x hx ↦ integrableOn_forcing_norm (hΦ x hx)
  have hΨ' := fun x hx ↦ integrableOn_coeff_norm (hΨ x hx)
  have hQ0 := fun x (_ : x ∈ Ioi a) ↦ norm_nonneg (Q x)
  refine (norm_integral_kernel_smul_le (norm_kernel_le_norm_mul_norm hK₁le x hx') hFint).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  set Φx := ∫ v in Ioi x, ‖Q v‖ * ‖J v‖
  -- Split off the forcing term and use the solution bound with normalized weights.
  have hsplit : ∫ v in Ioi x, ‖Q v‖ * ‖J v + ψ v • h v‖ ≤
      Φx + ∫ v in Ioi x, ‖Q v‖ * ‖ψ v • h v‖ := by
    rw [← integral_add (hΦ' x hx) hψh]
    refine setIntegral_mono_on hFint ((hΦ' x hx).add hψh) measurableSet_Ioi fun _ _ ↦ ?_
    exact weight_add_le _ _ _
  have hexp : ∫ v in Ioi x, ‖Q v‖ * ‖ψ v • h v‖ ≤
      Φx * (Real.exp (∫ u in Ioi x, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) - 1) := by
    rw [← (hΨ' x hx).integral_Ioi_mul_exp_integral_Ioi]
    refine integral_weight_smul_le_comp (fun _ _ ↦ norm_nonneg _) (hΨ' x hx)
      Real.continuous_exp hψh fun v (hv : x < v) ↦ ?_
    have hva : a < v := hx'.trans hv
    have hΦle : ∫ u in Ioi v, ‖Q u‖ * ‖J u‖ ≤ Φx :=
      antitoneOn_integral_Ioi (forcing_weight_nonneg hQ0 le_rfl) hΦ' hx' hva hv.le
    have := norm_nonneg (P v)
    calc ‖h v‖
        ≤ ‖P v‖ * (∫ u in Ioi v, ‖Q u‖ * ‖J u‖) * Real.exp (∫ u in Ioi v, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) :=
          norm_volterra_solution_le
            (fun y hy ↦ norm_kernel_le_norm_mul_norm hKle y (hva.trans_le hy))
            (hΦ' v hva) (hΨ' v hva)
            (by simp only [norm_norm]; exact hloc.mono_set (Ici_subset_Ici.2 hv.le))
            (fun y hy ↦ h_eq y (hva.trans_le hy)) h_isBigO.norm_right
      _ ≤ ‖P v‖ * Φx * Real.exp (∫ u in Ioi v, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) := by grw [hΦle]
      _ = Φx * ‖P v‖ * Real.exp (∫ u in Ioi v, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) := by ring
  calc _ ≤ Φx + Φx * (Real.exp (∫ u in Ioi x, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) - 1) :=
        by linarith
    _ = Φx * Real.exp (∫ u in Ioi x, ‖P u‖ * ‖Q u‖ * ‖ψ u‖) := by ring

end Derivative

end TauCeti
