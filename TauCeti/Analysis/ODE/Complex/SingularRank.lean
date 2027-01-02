/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.InvPow

/-!
# The rank of a singular point of a second-order linear equation

Consider the equation `w'' + f(z) w' + g(z) w = 0` near a point `z₀`. If `(z - z₀)ˡ f(z)` and
`(z - z₀)²ˡ g(z)` are analytic at `z₀`, after removing the singularity there, for some `l ≥ 1`, but
not for `l = 0`, then `z₀` is a singular point of *rank* `l - 1` for the least such `l`. The regular
singular points are those of rank `0`; a singular point of positive rank is irregular.

The substitution `w(z) = u(1/z)` turns the equation into
`u'' + (2/t - f(1/t)/t²) u' + (g(1/t)/t⁴) u = 0`, and the rank of the singular point `z = ∞` is by
definition that of the singular point `t = 0` of this equation.

If `F` and `G` are the analytic extensions of `(z - z₀)^(r + 1) f(z)` and
`(z - z₀)^(2 (r + 1)) g(z)`, then the rank at `z₀` is `r` unless `F(z₀)`, `G(z₀)` and `G'(z₀)` all
vanish, in which case a smaller exponent `l` suffices.

## Main definitions

* `TauCeti.HasSingularRankAt f g z₀ r`: the equation `w'' + f w' + g w = 0` has a singular point of
  rank `r` at `z₀`.
* `TauCeti.HasSingularRankAtInfinity f g r`: it has a singular point of rank `r` at `∞`.

## Main results

* `TauCeti.HasSingularRankAt.unique`, `TauCeti.HasSingularRankAtInfinity.unique`: the rank is
  unique.
* `TauCeti.exists_analyticAt_eventuallyEq_iff_iteratedDeriv_eq_zero`: when a factor
  `(z - z₀) ^ n` can be divided out of an analytic extension.
* `TauCeti.hasSingularRankAt_iff_of_eventuallyEq`: the criterion in terms of `F` and `G`;
  `TauCeti.hasSingularRankAt_iff_of_eventuallyEq'`: the case where `(z - z₀)^(2 r + 1) g(z)` already
  extends.
* `TauCeti.hasSingularRankAtInfinity_iff_of_eventuallyEq`: the criterion at `∞`.
* `TauCeti.deriv_deriv_comp_inv_add`: the substitution `w(z) = u(1/z)`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 5, §4.1, p. 148.

The definition follows `HasSingularityRank` in B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/AsymptoticApproximations/ODE/Basic.lean`,
except that an ordinary point has no rank here and rank `0` there; no proofs were ported.
-/

public section

open Filter Topology

namespace TauCeti

variable {f g F G : ℂ → ℂ} {z₀ : ℂ} {r s : ℕ}

/-- The equation `w'' + f w' + g w = 0` has a singular point of rank `r` at `z₀`: the least `l` for
which `(z - z₀) ^ l * f z` and `(z - z₀) ^ (2 * l) * g z` agree near `z₀`, for `z ≠ z₀`, with
functions analytic at `z₀` is `l = r + 1`. Rank `0` means a regular singular point. -/
def HasSingularRankAt (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℕ) : Prop :=
  IsLeast {l : ℕ | (∃ F, AnalyticAt ℂ F z₀ ∧ (fun z ↦ (z - z₀) ^ l * f z) =ᶠ[𝓝[≠] z₀] F) ∧
    ∃ G, AnalyticAt ℂ G z₀ ∧ (fun z ↦ (z - z₀) ^ (2 * l) * g z) =ᶠ[𝓝[≠] z₀] G} (r + 1)

/-- Unfolding `HasSingularRankAt`. -/
theorem hasSingularRankAt_iff : HasSingularRankAt f g z₀ r ↔
    IsLeast {l : ℕ | (∃ F, AnalyticAt ℂ F z₀ ∧ (fun z ↦ (z - z₀) ^ l * f z) =ᶠ[𝓝[≠] z₀] F) ∧
      ∃ G, AnalyticAt ℂ G z₀ ∧ (fun z ↦ (z - z₀) ^ (2 * l) * g z) =ᶠ[𝓝[≠] z₀] G} (r + 1) :=
  Iff.rfl

/-- The equation `w'' + f w' + g w = 0` has a singular point of rank `r` at `∞`: the equation
`u'' + (2/t - f(1/t)/t²) u' + (g(1/t)/t⁴) u = 0` for `u(t) = w(1/t)` has one at `t = 0`. -/
def HasSingularRankAtInfinity (f g : ℂ → ℂ) (r : ℕ) : Prop :=
  HasSingularRankAt (fun t ↦ 2 / t - f t⁻¹ / t ^ 2) (fun t ↦ g t⁻¹ / t ^ 4) 0 r

/-- Unfolding `HasSingularRankAtInfinity`. -/
theorem hasSingularRankAtInfinity_iff : HasSingularRankAtInfinity f g r ↔
    HasSingularRankAt (fun t ↦ 2 / t - f t⁻¹ / t ^ 2) (fun t ↦ g t⁻¹ / t ^ 4) 0 r :=
  Iff.rfl

/-- The rank of a singular point is unique. -/
theorem HasSingularRankAt.unique (hr : HasSingularRankAt f g z₀ r)
    (hs : HasSingularRankAt f g z₀ s) : r = s :=
  Nat.succ_injective (IsLeast.unique hr hs)

/-- The rank of the singular point `∞` is unique. -/
theorem HasSingularRankAtInfinity.unique (hr : HasSingularRankAtInfinity f g r)
    (hs : HasSingularRankAtInfinity f g s) : r = s :=
  HasSingularRankAt.unique hr hs

/-- If `(z - z₀) ^ n * h z` extends to the function `H` analytic at `z₀`, then `h` itself extends
analytically to `z₀` if and only if the derivatives of `H` of order less than `n` vanish at
`z₀`. -/
theorem exists_analyticAt_eventuallyEq_iff_iteratedDeriv_eq_zero {h H : ℂ → ℂ} {n : ℕ}
    (hH : AnalyticAt ℂ H z₀) (hh : (fun z ↦ (z - z₀) ^ n * h z) =ᶠ[𝓝[≠] z₀] H) :
    (∃ K, AnalyticAt ℂ K z₀ ∧ h =ᶠ[𝓝[≠] z₀] K) ↔ ∀ i < n, iteratedDeriv i H z₀ = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hH, natCast_le_analyticOrderAt hH]
  refine exists_congr fun K ↦ and_congr_right fun hK ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hH.continuousAt
      (by fun_prop)).1 ?_
    filter_upwards [hh, h] with z h₁ h₂
    rw [← h₁, h₂, smul_eq_mul]
  · filter_upwards [hh, h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h₁ h₂ hz
    exact mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.2 hz)) (h₁.trans h₂)

/-- **Criterion for the rank.** Let `(z - z₀) ^ (r + 1) * f z` and `(z - z₀) ^ (2 * (r + 1)) * g z`
extend to the functions `F` and `G` analytic at `z₀`. Then the equation `w'' + f w' + g w = 0` has
a singular point of rank `r` at `z₀` if and only if `F z₀`, `G z₀` and `G' z₀` are not all zero. -/
theorem hasSingularRankAt_iff_of_eventuallyEq (hF : AnalyticAt ℂ F z₀) (hG : AnalyticAt ℂ G z₀)
    (hf : (fun z ↦ (z - z₀) ^ (r + 1) * f z) =ᶠ[𝓝[≠] z₀] F)
    (hg : (fun z ↦ (z - z₀) ^ (2 * (r + 1)) * g z) =ᶠ[𝓝[≠] z₀] G) :
    HasSingularRankAt f g z₀ r ↔ F z₀ ≠ 0 ∨ G z₀ ≠ 0 ∨ deriv G z₀ ≠ 0 := by
  -- The exponent `r` suffices if and only if the three values vanish.
  have hf' := exists_analyticAt_eventuallyEq_iff_iteratedDeriv_eq_zero (n := 1) hF
    (h := fun z ↦ (z - z₀) ^ r * f z) (hf.mono fun z hz ↦ by rw [← hz]; ring)
  have hg' := exists_analyticAt_eventuallyEq_iff_iteratedDeriv_eq_zero (n := 2) hG
    (h := fun z ↦ (z - z₀) ^ (2 * r) * g z) (hg.mono fun z hz ↦ by rw [← hz]; ring)
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and,
    iteratedDeriv_zero, iteratedDeriv_one] at hf' hg'
  rw [← not_and_or, ← not_and_or, ← hf', ← hg', hasSingularRankAt_iff]
  refine ⟨fun h hr ↦ (h.2 hr).not_gt r.lt_succ_self, fun h ↦ ⟨⟨⟨F, hF, hf⟩, G, hG, hg⟩, ?_⟩⟩
  -- If a smaller exponent suffices, then so does `r`.
  rintro l ⟨⟨F₁, hF₁, hf₁⟩, G₁, hG₁, hg₁⟩
  by_contra! hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hl)
  refine h ⟨⟨fun z ↦ (z - z₀) ^ k * F₁ z, by fun_prop, hf₁.mono fun z hz ↦ ?_⟩,
    fun z ↦ (z - z₀) ^ (2 * k) * G₁ z, by fun_prop, hg₁.mono fun z hz ↦ ?_⟩
  · simp only [← hz]
    ring
  · simp only [← hz]
    ring

/-- **Criterion for the rank**, when `g` has at `z₀` a pole of order at most `2 * r + 1`. Let
`(z - z₀) ^ (r + 1) * f z` and `(z - z₀) ^ (2 * r + 1) * g z` extend to the functions `F` and `G`
analytic at `z₀`. Then the equation `w'' + f w' + g w = 0` has a singular point of rank `r` at `z₀`
if and only if `F z₀` and `G z₀` are not both zero. -/
theorem hasSingularRankAt_iff_of_eventuallyEq' (hF : AnalyticAt ℂ F z₀) (hG : AnalyticAt ℂ G z₀)
    (hf : (fun z ↦ (z - z₀) ^ (r + 1) * f z) =ᶠ[𝓝[≠] z₀] F)
    (hg : (fun z ↦ (z - z₀) ^ (2 * r + 1) * g z) =ᶠ[𝓝[≠] z₀] G) :
    HasSingularRankAt f g z₀ r ↔ F z₀ ≠ 0 ∨ G z₀ ≠ 0 := by
  have hd : HasDerivAt (fun z ↦ (z - z₀) * G z) (G z₀) z₀ := by
    simpa using ((hasDerivAt_id' z₀).sub_const z₀).fun_mul hG.differentiableAt.hasDerivAt
  rw [hasSingularRankAt_iff_of_eventuallyEq hF (G := fun z ↦ (z - z₀) * G z) (by fun_prop) hf
    (hg.mono fun z hz ↦ by simp only [← hz]; ring), hd.deriv]
  simp

/-- **Criterion for the rank at `∞`.** Let `t ^ (r + 1) * (2 / t - f(1/t) / t ^ 2)` and
`t ^ (2 * (r + 1)) * (g(1/t) / t ^ 4)` extend to the functions `F` and `G` analytic at `0`. Then the
equation `w'' + f w' + g w = 0` has a singular point of rank `r` at `∞` if and only if `F 0`, `G 0`
and `G' 0` are not all zero. -/
theorem hasSingularRankAtInfinity_iff_of_eventuallyEq (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0)
    (hf : (fun t ↦ t ^ (r + 1) * (2 / t - f t⁻¹ / t ^ 2)) =ᶠ[𝓝[≠] 0] F)
    (hg : (fun t ↦ t ^ (2 * (r + 1)) * (g t⁻¹ / t ^ 4)) =ᶠ[𝓝[≠] 0] G) :
    HasSingularRankAtInfinity f g r ↔ F 0 ≠ 0 ∨ G 0 ≠ 0 ∨ deriv G 0 ≠ 0 :=
  hasSingularRankAt_iff_of_eventuallyEq hF hG (by simpa only [sub_zero] using hf)
    (by simpa only [sub_zero] using hg)

/-- **The substitution `z = 1/t`.** For `u(t) = w(1/t)` and `t ≠ 0`, the left-hand side of
`u'' + (2/t - f(1/t)/t²) u' + (g(1/t)/t⁴) u = 0` at `t` is `t⁻⁴` times that of
`w'' + f w' + g w = 0` at `1/t`. -/
theorem deriv_deriv_comp_inv_add (f g : ℂ → ℂ) {w : ℂ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hw : DifferentiableAt ℂ (deriv w) t⁻¹) :
    deriv (deriv fun x ↦ w x⁻¹) t + (2 / t - f t⁻¹ / t ^ 2) * deriv (fun x ↦ w x⁻¹) t +
        g t⁻¹ / t ^ 4 * w t⁻¹ =
      (deriv (deriv w) t⁻¹ + f t⁻¹ * deriv w t⁻¹ + g t⁻¹ * w t⁻¹) / t ^ 4 := by
  have h₁ : deriv (fun x ↦ w x⁻¹) =ᶠ[𝓝 t] fun x ↦ -(x ^ 2)⁻¹ * deriv w x⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with x hx
    rw [deriv_comp_inv w hx, smul_eq_mul]
  have h₂ : HasDerivAt (fun x : ℂ ↦ -(x ^ 2)⁻¹) (2 / t ^ 3) t := by
    refine ((hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht)).fun_neg.congr_deriv ?_
    push_cast
    field_simp
  have h₃ : HasDerivAt (fun x ↦ -(x ^ 2)⁻¹ * deriv w x⁻¹) _ t :=
    h₂.mul (hw.hasDerivAt.comp t (hasDerivAt_inv ht))
  rw [h₁.deriv_eq, h₁.self_of_nhds, h₃.deriv]
  field_simp
  ring

end TauCeti
