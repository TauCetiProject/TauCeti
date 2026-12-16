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
import TauCeti.Analysis.Calculus.ParametricIntegral.Improper
import TauCeti.Analysis.ODE.Gronwall.Tail
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Volterra integral equations with separable kernel bounds

Let `K` be continuous on `a < x < v`. For every `x > a` assume `‖K x v‖ ≤ P x * Q v` for
almost every `v > x`. The exceptional set may depend on `x`.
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
Assume `K₁` is continuous on `a < x < v`, with `‖K₁ x v‖ ≤ P₁ x * Q v` for each `x > a` and
almost every `v > x`, where `P₁` is bounded on compact intervals in `(a, ∞)`. Then the solution
is `C¹` with `‖h' x‖ ≤ P₁ x * Φ x * exp (Ψ x)`. Neither kernel is evaluated on the diagonal.

If `P` is a constant `P₀`, `‖J‖ ≤ ‖ψ‖` almost everywhere and `Q * ‖ψ‖` is integrable on every
tail, then every continuous solution bounded at infinity satisfies
`‖h x‖ ≤ exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1`, which sharpens the bound
`P x * Φ x * exp (Ψ x)` when `J = ψ`. The error bounds also hold, at a point `x > a`, for every
solution on `[x, ∞)` that is `O(P)` (respectively bounded) almost everywhere on `(x, ∞)`.
No continuity or measurability of that solution is needed.
The existence and error-bound theorems for
the Liouville–Green approximation and for the solutions of linear differential equations at an
irregular singularity of rank one (DLMF §§2.7, 2.8) reduce to equations of this form.

The kernel `K` and coefficient `ψ` take values in a normed ring `𝕜`, possibly noncommutative.
The forcing `J` and the unknown `h` take values in a real normed space `E` with a bounded
`𝕜`-module action. For `𝕜 = E = ℂ` the scalar multiplications are products of complex numbers.
The differentiability results ask in addition that `𝕜` be a normed `ℝ`-algebra compatible with
`E`, as `ℝ` and `ℂ` are.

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
  constant `P = P₀`, `‖J‖ ≤ ‖ψ‖` almost everywhere and integrable tails of `Q * ‖ψ‖`.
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

open Asymptotics Filter Set MeasureTheory Function
open scoped Nat Topology

namespace TauCeti

variable {𝕜 E : Type*} {a : ℝ} {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}

/-! ### Growth estimates from tail integrals -/

section Growth

variable [Norm 𝕜] [Norm E] {G : Type*} [Norm G] {h : ℝ → G}

/-- A function satisfying the bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` of
`exists_volterra_solution` on `(a, ∞)`, where `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and
`Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`, is `O(P)` on `[x, ∞)` for every `x > a`
provided both tail integrands are integrable on each `(x, ∞)` for `x > a`. The estimate at
infinity below needs only the pointwise bound. -/
theorem isBigO_principal_Ici_of_norm_le_volterra_bound
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hh : ∀ x ∈ Ioi a, ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖)) :
    ∀ x ∈ Ioi a, h =O[𝓟 (Ici x)] P := fun x (hx : a < x) ↦
  isBigO_principal.2 ⟨(∫ u in Ioi x, ‖Q u * ‖J u‖‖) *
    Real.exp (∫ u in Ioi x, ‖P u * Q u * ‖ψ u‖‖), fun v (hv : x ≤ v) ↦ by
      refine (hh v (hx.trans_le hv)).trans ((Real.le_norm_self _).trans ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm _ ‖P v‖,
        ← mul_assoc]
      gcongr
      · exact abs_le.2 ((hΦ x hx).integral_Ioi_mem_Icc hv)
      · exact ((hΨ x hx).integral_Ioi_mem_Icc hv).2⟩

/-- A function satisfying the bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` of `exists_volterra_solution`
on `(a, ∞)`, where `Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`,
is `O(P)` at infinity. Both tails tend to zero even without integrability hypotheses,
since a nonintegrable tail has integral zero. -/
theorem isBigO_of_norm_le_volterra_bound
    (hh : ∀ x ∈ Ioi a, ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖)) :
    h =O[atTop] P := by
  have hΦ : Tendsto (fun x ↦ ∫ v in Ioi x, Q v * ‖J v‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hΨ : Tendsto (fun x ↦ ∫ v in Ioi x, P v * Q v * ‖ψ v‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have ht := hΦ.mul hΨ.rexp
  rw [zero_mul, tendsto_zero_iff_norm_tendsto_zero] at ht
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop a, ht.eventually (gt_mem_nhds zero_lt_one)] with x hx hlt
  refine (hh x hx).trans ((Real.le_norm_self _).trans ?_)
  rw [mul_assoc, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg _)

/-- A function satisfying the bound `‖h x‖ ≤ exp (Φ x) - 1` of
`norm_volterra_solution_le_exp_sub_one` on `(a, ∞)`, where `Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖`,
is bounded on `[x, ∞)` for every `x > a` when the tail integrals converge. -/
theorem isBigO_principal_Ici_one_of_norm_le_exp_sub_one
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x))
    (hh : ∀ x ∈ Ioi a, ‖h x‖ ≤ Real.exp (∫ v in Ioi x, Q v * ‖ψ v‖) - 1) :
    ∀ x ∈ Ioi a, h =O[𝓟 (Ici x)] fun _ ↦ (1 : ℝ) := fun x (hx : a < x) ↦
  isBigO_principal.2 ⟨Real.exp (∫ v in Ioi x, ‖Q v * ‖ψ v‖‖) - 1, fun v (hv : x ≤ v) ↦ by
    rw [norm_one, mul_one]
    refine (hh v (hx.trans_le hv)).trans ?_
    gcongr Real.exp ?_ - 1
    exact ((hΦ x hx).integral_Ioi_mem_Icc hv).2⟩

end Growth

/-! ### Normalizing the kernel weights

The kernel bound makes `P x * Q v` nonnegative for each `x > a` and almost every `v > x`.
The diagonal product `P v * Q v` is then nonnegative almost everywhere as well. Taking norms
of both weights preserves the kernel bound and both factors in the final estimate. -/

variable [NormedRing 𝕜] [NormedAddCommGroup E]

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
  simpa only [IntegrableOn, norm_mul, norm_norm] using hf.norm

private lemma integrableOn_coeff_norm {x : ℝ}
    (hf : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) :
    IntegrableOn (fun v ↦ ‖P v‖ * ‖Q v‖ * ‖ψ v‖) (Ioi x) := by
  simpa only [IntegrableOn, norm_mul, norm_norm] using hf.norm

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

variable [Module 𝕜 E]

section Weights

variable [IsBoundedSMul 𝕜 E]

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
  rw [norm_mul, norm_norm] at hCv
  exact (weight_add_le _ _ _).trans (add_le_add hv hCv)

/-- Suppose `K x`, `J`, `ψ` and `h` are almost everywhere strongly measurable on `(x, ∞)` and
the tails `Φ x` and `Ψ x` converge. If `‖K x v‖ ≤ P x * Q v` and `‖h v‖ ≤ C * ‖P v‖` for some
constant `C` and almost every `v > x`, then `v ↦ K x v • (J v + ψ v • h v)` is integrable there. -/
theorem integrableOn_volterra_of_isBigO
    {x : ℝ} (hKle : ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hKm : AEStronglyMeasurable (K x) (volume.restrict (Ioi x)))
    (hJm : AEStronglyMeasurable J (volume.restrict (Ioi x)))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioi x)))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {h : ℝ → E}
    (hm : AEStronglyMeasurable h (volume.restrict (Ioi x)))
    (hh : h =O[ae (volume.restrict (Ioi x))] P) :
    IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (Ioi x) := by
  obtain ⟨M, hM, hle⟩ := exists_integrableOn_volterra_majorant (J := J)
    (integrableOn_forcing_norm hΦ) (ae_of_all _ fun _ ↦ le_rfl) hΨ hh
  refine Integrable.mono' (hM.const_mul ‖P x‖) (hKm.smul (hJm.add (hψm.smul hm))) ?_
  filter_upwards [hKle, hle] with v hv hMv
  exact (norm_smul_le_of_norm_le_mul (hv.trans_eq (kernel_weight_eq hv).symm) _).trans
    (mul_le_mul_of_nonneg_left hMv (norm_nonneg _))

/-- A continuous factor preserves local integrability of the coefficient weight, even for
discontinuous `Q` and `ψ`. -/
private lemma locallyIntegrableOn_weight_smul
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    {F : ℝ → E} (hF : ContinuousOn F (Ioi a)) :
    LocallyIntegrableOn (fun v ↦ ‖Q v‖ * ‖ψ v • F v‖) (Ioi a) := by
  have hB := hcoeff.norm.mul_continuousOn hF.norm isOpen_Ioi.isLocallyClosed
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed] at hB ⊢
  intro s hs hc
  refine Integrable.mono' (hB s hs hc)
    ((hQ.norm.mul (hψ.smul (hF.aestronglyMeasurable measurableSet_Ioi)).norm).mono_set hs) ?_
  refine ae_of_all _ fun v ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul, norm_norm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)

/-- If `F` is continuous on `(a, ∞)` and `O(P)` at infinity, then the weight
`‖Q‖ * ‖J + ψ • F‖` of the Volterra integrand is integrable on `(x, ∞)` for every `x > a`. -/
private lemma integrableOn_weight_add_of_isBigO
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) {F : ℝ → E}
    (hF : ContinuousOn F (Ioi a)) (hFP : F =O[atTop] P) {x : ℝ} (hx : a < x) :
    IntegrableOn (fun v ↦ ‖Q v‖ * ‖J v + ψ v • F v‖) (Ioi x) := by
  have hloc := (locallyIntegrableOn_weight_smul hψ hQ hcoeff hF).mono_set (Ici_subset_Ioi.2 hx)
  have hint := hFP.integrableOn_mul_norm_smul_atTop hloc
    ⟨Ioi x, Ioi_mem_atTop x, hΨ x hx⟩
  refine Integrable.mono'
    ((integrableOn_forcing_norm (hΦ x hx)).add (hint.mono_set Ioi_subset_Ici_self))
    ((hQ.norm.mul (hJ.add (hψ.smul (hF.aestronglyMeasurable measurableSet_Ioi))).norm).mono_set
      (Ioi_subset_Ioi hx.le)) ?_
  refine ae_of_all _ fun v ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact weight_add_le _ _ _

/-- If `‖F v‖ ≤ C * P v * f (Ψ v)` for `v > x`, where `f` is continuous and
`Ψ v = ∫ u in Ioi v, P u * Q u * ‖ψ u‖` is the coefficient tail integral, then the weighted
integral `∫ v in Ioi x, Q v * ‖ψ v • F v‖` is at most `C * ∫ v in Ioi x, g v * f (Ψ v)` for the
coefficient weight `g v = P v * Q v * ‖ψ v‖`. -/
private lemma integral_weight_smul_le_comp (hQ0 : ∀ x ∈ Ioi a, 0 ≤ Q x)
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    {F : ℝ → E} {f : ℝ → ℝ} (hf : Continuous f)
    {x C : ℝ} (hx : a < x) (hFint : IntegrableOn (fun v ↦ Q v * ‖ψ v • F v‖) (Ioi x))
    (hFle : ∀ v ∈ Ioi x, ‖F v‖ ≤ C * P v * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖)) :
    ∫ v in Ioi x, Q v * ‖ψ v • F v‖ ≤
      C * ∫ v in Ioi x, P v * Q v * ‖ψ v‖ * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hFint (((hΨ x hx).mul_comp_integral_Ioi hf.continuousOn).const_mul _)
    measurableSet_Ioi fun v (hv : x < v) ↦ ?_
  have hQv := hQ0 v (hx.trans hv)
  grw [norm_smul_le]
  rw [← mul_assoc]
  calc Q v * ‖ψ v‖ * ‖F v‖
      ≤ Q v * ‖ψ v‖ * (C * P v * f (∫ u in Ioi v, P u * Q u * ‖ψ u‖)) := by grw [hFle v hv]
    _ = _ := by ring

/-- If `‖F v‖ ≤ C * P v * Ψ v ^ k / k!` for `v > x`, where `Ψ v = ∫ u in Ioi v, P u * Q u * ‖ψ u‖`
is the coefficient tail integral, then the weighted integral
`∫ v in Ioi x, Q v * ‖ψ v • F v‖` is at most `C * Ψ x ^ (k + 1) / (k + 1)!`. -/
private lemma integral_weight_smul_le (hQ0 : ∀ x ∈ Ioi a, 0 ≤ Q x)
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    {F : ℝ → E} {x C : ℝ} (k : ℕ) (hx : a < x)
    (hFint : IntegrableOn (fun v ↦ Q v * ‖ψ v • F v‖) (Ioi x))
    (hFle : ∀ v ∈ Ioi x, ‖F v‖ ≤ C * P v * (∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k / k !) :
    ∫ v in Ioi x, Q v * ‖ψ v • F v‖ ≤
      C * (∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)! := by
  calc ∫ v in Ioi x, Q v * ‖ψ v • F v‖
      ≤ C / k ! * ∫ v in Ioi x, P v * Q v * ‖ψ v‖ * (∫ u in Ioi v, P u * Q u * ‖ψ u‖) ^ k :=
        integral_weight_smul_le_comp hQ0 hΨ (continuous_pow k) hx hFint
          fun v hv ↦ (hFle v hv).trans_eq (by ring)
    _ = C * (∫ u in Ioi x, P u * Q u * ‖ψ u‖) ^ (k + 1) / (k + 1)! := by
        rw [(hΨ x hx).integral_Ioi_mul_pow_integral_Ioi k, Nat.factorial_succ]
        push_cast
        field_simp

end Weights

section Solutions

variable [NormedSpace ℝ E]

/-! ### Existence by Picard iteration -/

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

/-- Data shared by the Picard estimates, after normalizing the weights. -/
private structure PicardData (a : ℝ) (K : ℝ → ℝ → 𝕜) (J : ℝ → E) (ψ : ℝ → 𝕜)
    (P Q : ℝ → ℝ) : Prop where
  hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2}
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

/-- The Picard increments are continuous on `(a, ∞)`, and the `k`-th is bounded by
`P x * Φ x * (Ψ x ^ k / k!)`. -/
private lemma picardTerm_spec (H : PicardData a K J ψ P Q) (k : ℕ) :
    ContinuousOn (picardTerm K J ψ k) (Ioi a) ∧ ∀ x ∈ Ioi a, ‖picardTerm K J ψ k x‖ ≤
      P x * (∫ v in Ioi x, Q v * ‖J v‖) *
        ((∫ v in Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !) := by
  induction k with
  | zero =>
    rw [picardTerm_zero]
    refine ⟨continuousOn_integral_kernel_smul H.hK H.hKle H.hP H.hJ H.hΦ, fun x hx ↦ ?_⟩
    simpa using norm_integral_kernel_smul_le (H.hKle x hx) (H.hΦ x hx)
  | succ k ih =>
    rw [picardTerm_succ]
    obtain ⟨hcont, hle⟩ := ih
    have hFint := fun x (hx : x ∈ Ioi a) ↦
      integrableOn_weight_smul_picardTerm H k hcont hle hx
    refine ⟨continuousOn_integral_kernel_smul H.hK H.hKle H.hP
      (H.hψ.smul (hcont.aestronglyMeasurable measurableSet_Ioi)) hFint, fun x hx ↦ ?_⟩
    set Φx := ∫ v in Ioi x, Q v * ‖J v‖
    -- bound the weighted integral through `∫ g * Ψ ^ k = Ψ x ^ (k + 1) / (k + 1)`
    have hint := integral_weight_smul_le H.hQ0 H.hΨ (C := Φx) k hx (hFint x hx)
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
    integrableOn_kernel_smul_of_continuousOn H.hK hx (H.hKle x hx)
      ((H.hψ.smul ((hspec k).1.aestronglyMeasurable measurableSet_Ioi)).mono_set
        (Ioi_subset_Ioi hx.le))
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
    integrableOn_kernel_smul_of_continuousOn H.hK hx (H.hKle x hx)
      (H.hJ.mono_set (Ioi_subset_Ioi hx.le)) (H.hΦ x hx)
  obtain ⟨hKψh, htail⟩ := integrableOn_and_hasSum_integral_picardTerm H hx
  simp only [smul_add]
  rw [integral_add hKJ hKψh, tsum_eq_zero_add' (f := fun k ↦ picardTerm K J ψ k x) htail.summable,
    picardTerm_zero, htail.tsum_eq]

end Iteration

/-- **Volterra integral equations, existence.** Let `K` be continuous on
`{(x, v) | a < x < v}` with `‖K x v‖ ≤ P x * Q v` for each `x > a` and almost every `v > x`.
Suppose `P` is bounded on compact intervals in `(a, ∞)`, and `J`, `ψ` and `Q` are almost
everywhere strongly measurable there. Assume
`Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge for
every `x > a`. Then the Volterra integral equation
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has a solution, continuous on `(a, ∞)`, such
that `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x > a` (the existence part of Olver, Chapter 6,
Theorem 10.1). For incomplete `E` the integral is zero by definition, and we take `h = 0`. -/
theorem exists_volterra_solution
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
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
    ⟨hK, hJ, hψ, by simpa only [norm_norm] using hP, hQ.norm,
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

/-! ### Solutions on a ray

On a ray `[x, ∞)`, an a.e. bound `‖h v‖ ≤ C * ‖P v‖` gives an integrable majorant for
the weighted integrand. The equation upgrades this to a bound on the whole closed ray without
assuming measurability of `h`. The error estimate then follows from Grönwall's inequality
`TauCeti.le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi`. -/

section Ray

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
    integrableOn_volterra_of_isBigO (hKle x hx) (hKm x hx) (hJm.mono_set hsub)
      (hψm.mono_set hsub) (hΦ x hx) (hΨ x hx) (hm.mono_set hsub) (hh x hx)
  exact volterra_solution_unique_of_integrableOn hKle hΨ (hint h₁_meas h₁_isBigO)
    (hint h₂_meas h₂_isBigO) h₁_eq h₂_eq h₁_isBigO h₂_isBigO

end Ray

section Uniqueness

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
      (integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff hΦ hΨ hc hO hx)
      (ae_of_all _ fun _ ↦ le_rfl)).mono
        (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv))
  exact volterra_solution_unique_of_aestronglyMeasurable hKle hKm hJ hψ hΦ hΨ
    (h₁_cont.aestronglyMeasurable measurableSet_Ioi)
    (h₂_cont.aestronglyMeasurable measurableSet_Ioi) h₁_eq h₂_eq
    (hray h₁_cont h₁_isBigO h₁_eq) (hray h₂_cont h₂_isBigO h₂_eq)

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

/-- **Volterra integral equations, existence and uniqueness.** Under the hypotheses of
`exists_volterra_solution`, assume `Q * ‖ψ‖` is locally integrable on `(a, ∞)`. Then the
equation `h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has, on
`(a, ∞)`, exactly one solution that is continuous there and `O(P)` at infinity: the restrictions
to `(a, ∞)` of all such solutions `h : ℝ → E` coincide. Values outside `(a, ∞)` are not
constrained by the equation. For incomplete `E` the unique restriction is zero by Mathlib’s
convention for Bochner integrals. -/
theorem existsUnique_volterra_solution
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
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
    exists_volterra_solution hK hJ hψ hP hQ hKle hΦ hΨ
  have hh_isBigO := isBigO_of_norm_le_volterra_bound hh_le
  refine ⟨(Ioi a).domRestrict h, ⟨h, rfl, hh_cont, hh_eq, hh_isBigO⟩, ?_⟩
  rintro _ ⟨h', rfl, hh'_cont, hh'_eq, hh'_isBigO⟩
  funext x
  refine volterra_solution_unique ?_ hJ hψ hQ hcoeff hKle hΦ hΨ hh'_cont hh_cont hh'_eq hh_eq
    hh'_isBigO hh_isBigO x.property
  exact fun y hy ↦ (hK.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hv ↦ ⟨hy, hv⟩).aestronglyMeasurable measurableSet_Ioi

end Uniqueness

/-! ### The sharper bound when the forcing is dominated by the coefficient -/

/-- **Volterra integral equations, sharper bound on a ray.** Let `‖K y v‖ ≤ Q v` for
each `y ≥ x` and almost every `v > y`. Assume `‖J v‖ ≤ ‖ψ v‖` for almost every `v > x` and
`Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖` converges. Then every solution of the Volterra equation
`h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v)` on `[x, ∞)` that is essentially bounded on
`(x, ∞)` satisfies `‖h x‖ ≤ exp (Φ x) - 1`.

This is Olver's sharper bound `|h(x)| ≤ e^{P₀ Φ(x)} - 1` for a constant `P = P₀` and `J = ψ`
(Chapter 6, Theorem 10.1), with the constant `P₀` absorbed into `Q`; the form with `P₀` for
continuous solutions on `(a, ∞)` is `norm_volterra_solution_le_exp_sub_one`. When
`‖J v‖ = ‖ψ v‖`, for example when `J = ψ`, it improves on the bound `Φ x * exp (Φ x)` that
`norm_volterra_solution_le_of_isBigO_ae` gives with `P = 1`, since `e^t - 1 ≤ t e^t`
for `t ≥ 0`. For a forcing `J` with `‖J v‖ < ‖ψ v‖` the comparison is with that bound after
replacing `‖J‖` by `‖ψ‖`, which only enlarges it; the general bound itself can then be smaller,
for example `0` when `J = 0`. -/
theorem norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
    {x : ℝ} (hKle : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ Q v)
    (hJψ : ∀ᵐ v ∂volume.restrict (Ioi x), ‖J v‖ ≤ ‖ψ v‖) {h : ℝ → E}
    (h_eq : ∀ y ∈ Ici x, h y = ∫ v in Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x))
    (h_isBigO : h =O[ae (volume.restrict (Ioi x))] fun _ ↦ (1 : ℝ)) :
    ‖h x‖ ≤ Real.exp (∫ v in Ioi x, Q v * ‖ψ v‖) - 1 := by
  have hΨ : IntegrableOn (fun v ↦ 1 * Q v * ‖ψ v‖) (Ioi x) := by simpa only [one_mul] using hΦ
  obtain ⟨M, hM, hle⟩ := exists_integrableOn_volterra_majorant (J := J)
    (integrableOn_forcing_norm hΦ)
    (hJψ.mono fun _ hv ↦ mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hΨ h_isBigO
  have hK : ∀ y, x ≤ y → ∀ᵐ v ∂volume.restrict (Ioi y), ‖K y v‖ ≤ (fun _ : ℝ ↦ 1) y * Q v := by
    simpa only [one_mul] using hKle
  obtain ⟨C, hC⟩ := isBigO_principal.1 (isBigO_principal_Ici_of_volterra_solution hK h_eq hM hle)
  -- Grönwall's inequality applies to `1 + ‖h‖`, with `P = 1`
  have hle := le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi (u := fun y ↦ 1 + ‖h y‖)
    (P := fun _ ↦ 1)
    (g := fun v ↦ Q v * ‖ψ v‖) (A := 1) (C := 1 + C) (by simpa only [mul_assoc] using hΨ)
    (fun y hy ↦ by have := hC y hy; rw [norm_one, mul_one] at this; linarith)
    fun y (hy : x ≤ y) b hb hgb ↦ by
    rw [one_mul, h_eq y hy]
    gcongr
    refine norm_integral_le_of_norm_le hgb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hKle y hy,
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hy) hJψ] with v (hv : y < v) hKv hJv
    have hQv : 0 ≤ Q v := (norm_nonneg _).trans hKv
    have hF : ‖J v + ψ v • h v‖ ≤ ‖ψ v‖ * (1 + ‖h v‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [mul_add, mul_one]
      exact add_le_add hJv (norm_smul_le _ _)
    refine (norm_smul_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hKv (hF.trans (by gcongr; exact hb v hv)) (norm_nonneg _) hQv
  simp only [one_mul] at hle
  linarith

/-- **Volterra integral equations, sharper bound.** Let `‖K x v‖ ≤ P₀ * Q v` for each
`x > a` and almost every `v > x`, with `P₀` constant. Suppose `‖J v‖ ≤ ‖ψ v‖` for almost every
`v > a` and `Q v * ‖ψ v‖` is integrable on every `(x, ∞)` for `x > a`. Then every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and bounded at
infinity satisfies `‖h x‖ ≤ exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1` for every `x > a`.
For `J = ψ` this sharpens the bound of `norm_volterra_solution_le`, which then reads
`‖h x‖ ≤ P₀ Φ x * exp (P₀ Φ x)` with `Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖`. -/
theorem norm_volterra_solution_le_exp_sub_one {P₀ : ℝ}
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P₀ * Q v)
    (hJψ : ∀ᵐ v ∂volume.restrict (Ioi a), ‖J v‖ ≤ ‖ψ v‖)
    (hψint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi x)) {h : ℝ → E}
    (h_cont : ContinuousOn h (Ioi a))
    (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] fun _ ↦ (1 : ℝ)) {x : ℝ} (hx : x ∈ Ioi a) :
    ‖h x‖ ≤ Real.exp (P₀ * ∫ v in Ioi x, Q v * ‖ψ v‖) - 1 := by
  -- `h` is bounded on `[x, ∞)`, and the bound on a ray applies with the weight `P₀ * Q`
  have hb : h =O[𝓟 (Ici x)] fun _ ↦ (1 : ℝ) :=
    h_isBigO.isBigO_principal_Ici_of_continuousOn (h_cont.mono (Ici_subset_Ioi.2 hx))
      continuousOn_const fun _ _ ↦ by simp
  have hint : IntegrableOn (fun v ↦ P₀ * Q v * ‖ψ v‖) (Ioi x) := by
    have := (hψint x hx).const_mul P₀
    simp only [← mul_assoc] at this
    exact this
  have hle := norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
    (Q := fun v ↦ P₀ * Q v) (fun y hy ↦ hKle y (lt_of_lt_of_le hx hy))
    (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_of_lt hx)) hJψ)
    (fun y hy ↦ h_eq y (lt_of_lt_of_le hx hy)) hint
    (hb.mono (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv)))
  simp_rw [mul_assoc] at hle
  rwa [integral_const_mul] at hle

/-- **Volterra integral equations, existence with the sharper bound.** Let `K` be continuous on
`{(x, v) | a < x < v}` with `‖K x v‖ ≤ Q v` for each `x > a` and almost every `v > x`. Suppose
`J`, `ψ` and `Q` are almost everywhere strongly measurable on `(a, ∞)`. Assume
`‖J v‖ ≤ ‖ψ v‖` for almost every `v > a` and
`Φ x = ∫ v in Ioi x, Q v * ‖ψ v‖` convergent for every `x > a`. Then the Volterra equation
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has a solution, continuous on `(a, ∞)`, such that
`‖h x‖ ≤ exp (Φ x) - 1` for every `x > a`. For incomplete `E`, the integral and the solution
on `(a, ∞)` both vanish. -/
theorem exists_volterra_solution_exp_sub_one
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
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
    rw [norm_mul, norm_norm, norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_left hJv (norm_nonneg _)
  have hΨ : ∀ x ∈ Ioi a,
      IntegrableOn (fun v ↦ (fun _ : ℝ ↦ (1 : ℝ)) v * Q v * ‖ψ v‖) (Ioi x) := fun x hx ↦ by
    simpa only [one_mul] using hΦ x hx
  obtain ⟨h, h_cont, h_eq, h_le⟩ :=
    exists_volterra_solution hK hJ hψ (fun _ _ _ ↦ ⟨1, fun _ _ ↦ (norm_one : ‖(1 : ℝ)‖ = 1).le⟩)
      hQ hKle' hΦJ hΨ (E := E)
  exact ⟨h, h_cont, h_eq, fun x hx ↦
    norm_volterra_solution_le_exp_sub_one_of_isBigO_ae
      (fun y hy ↦ hKle y (lt_of_lt_of_le hx hy))
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_of_lt hx)) hJψ)
      (fun y hy ↦ h_eq y (lt_of_lt_of_le hx hy)) (hΦ x hx)
      ((isBigO_principal_Ici_of_norm_le_volterra_bound hΦJ hΨ h_le x hx).mono
        (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv)))⟩

end Solutions

/-! ### Differentiation under the integral sign -/

section Derivative

variable [IsBoundedSMul 𝕜 E]
variable {K₁ : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

variable [NormedSpace ℝ E] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]

/-- **Volterra integral equations, derivative.** Assume `J`, `ψ` and `Q` are almost everywhere
strongly measurable on `(a, ∞)`, with `Q * ‖ψ‖` locally integrable and `P₁` bounded on compact
intervals there. Suppose both tails `Φ x`, `Ψ x` converge for every `x > a`. Let `K` and `K₁`
be continuous on `a < x < v`. For almost every `v > a`, suppose `x ↦ K x v` tends to zero as
`x` approaches `v` from below and has derivative `K₁ x v` on `(a, v)`. For each `x > a` assume
`‖K x v‖ ≤ C * Q v` and `‖K₁ x v‖ ≤ P₁ x * Q v` for almost every `v > x`, with `C` allowed
to depend on `x` independently of `P`. Then every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity has derivative `∫ v in Ioi x, K₁ x v • (J v + ψ v • h v)` at every `x > a`.
For incomplete `E`, both the original integral and this derivative integral vanish. -/
theorem hasDerivAt_volterra_solution
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∃ C : ℝ, ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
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
    integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff hΦ hΨ h_cont h_isBigO hy
  refine (hasDerivAt_integral_kernel_smul (F := fun v ↦ J v + ψ v • h v) ?_
    hKdiag hK₁ hKderiv (by simpa only [norm_norm] using hP₁)
    (norm_kernel_le_norm_mul_norm hK₁le) hF hint hx).congr_of_eventuallyEq ?_
  · intro y hy
    obtain ⟨C, hC⟩ := hKle y hy
    refine integrableOn_kernel_smul_of_continuousOn hK hy (C := ‖C‖) ?_
      (hF.mono_set (Ioi_subset_Ioi (le_of_lt hy))) (hint y hy)
    filter_upwards [hC] with v hv using hv.trans_eq (kernel_weight_eq hv).symm
  filter_upwards [Ioi_mem_nhds hx] with y hy using h_eq y hy

/-- **Volterra integral equations, regularity.** Under the hypotheses of
`hasDerivAt_volterra_solution`, every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity is continuously differentiable on `(a, ∞)`. -/
theorem contDiffOn_volterra_solution
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∃ C : ℝ, ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    {h : ℝ → E} (h_cont : ContinuousOn h (Ioi a))
    (h_eq : ∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v))
    (h_isBigO : h =O[atTop] P) : ContDiffOn ℝ 1 h (Ioi a) := by
  have hd {x : ℝ} (hx : x ∈ Ioi a) := hasDerivAt_volterra_solution hK hJ hψ hQ hcoeff hKle hΦ hΨ
    hKdiag hK₁ hKderiv hP₁ hK₁le h_cont h_eq h_isBigO hx
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
    contDiffOn_zero]
  refine ⟨fun x hx ↦ (hd hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (continuousOn_integral_kernel_smul (F := fun v ↦ J v + ψ v • h v)
    hK₁ (norm_kernel_le_norm_mul_norm hK₁le) (by simpa only [norm_norm] using hP₁)
    (hJ.add (hψ.smul (h_cont.aestronglyMeasurable measurableSet_Ioi)))
    fun y hy ↦ integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff hΦ hΨ h_cont h_isBigO
      hy).congr fun x hx ↦ (hd hx).deriv

/-- **Volterra integral equations, derivative bound.** Under the hypotheses of
`hasDerivAt_volterra_solution` with `C = P x` in the bound for `K x`, every solution of
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` that is continuous on `(a, ∞)` and `O(P)` at
infinity satisfies `‖deriv h x‖ ≤ P₁ x * Φ x * exp (Ψ x)` for every `x > a`, where
`Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖`. -/
theorem norm_deriv_volterra_solution_le
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Ioi a)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi a)))
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) (Ioi a))
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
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
  have hFint := integrableOn_weight_add_of_isBigO hJ hψ hQ hcoeff hΦ hΨ h_cont h_isBigO hx'
  have hloc := (locallyIntegrableOn_weight_smul hψ hQ hcoeff h_cont).mono_set
    (Ici_subset_Ioi.2 hx')
  have hψh := (h_isBigO.integrableOn_mul_norm_smul_atTop hloc
    ⟨Ioi x, Ioi_mem_atTop x, hΨ x hx⟩).mono_set Ioi_subset_Ici_self
  rw [(hasDerivAt_volterra_solution hK hJ hψ hQ hcoeff (fun y hy ↦ ⟨_, hKle y hy⟩)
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
    refine integral_weight_smul_le_comp hQ0 hΨ' Real.continuous_exp hx' hψh fun v (hv : x < v) ↦ ?_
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
