/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Argument.Cycle
public import TauCeti.Analysis.Contour.Argument.PowerSum
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.Number.Periodic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The argument principle in winding-number form

The argument principle is normally *stated* as an equality of contour integrals — the integral of
`f'/f` along a cycle equals `2πi` times the winding-weighted count of zeros minus poles — and that
is the form the sibling contour-integration development supplies
(`TauCeti.Contour.argumentPrinciple_nullHomologous`). The name, though, comes from a *geometric*
reading of the same identity: `∮_γ f'/f` measures the total change of `arg (f z)` as `z` traverses
`γ`, so what the identity computes is **how often the image curve `f ∘ γ` winds around the
origin**. This file supplies that reading, and it is what turns the argument principle into a
statement about the geometry of the image rather than about an integral.

The bridge is `AbsolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv`, supplied by
the contour layer alongside the rest of the logarithmic-derivative machinery: along an absolutely
continuous curve `γ` on which `f` is analytic and zero-free, the composite `f ∘ γ` is itself a
curve missing the origin, and its index integral `(2πi)⁻¹ ∮_{f ∘ γ} dw / w` is, after the
substitution `w = f z`, exactly `(2πi)⁻¹ ∮_γ f'/f`.

Feeding the bridge into the homological argument principle gives the geometric statements. For `f`
meromorphic on an open `U` with its zeros and poles confined to a finite `S`, and `γ` a closed
absolutely continuous curve in `U` that is null-homologous there and avoids `S`,

`n_0(f ∘ γ) = ∑_{z ∈ S} n_z(γ) · ord_z f`,

the winding number of the image about the origin being the winding-weighted number of zeros minus
poles. The holomorphic case is recorded separately, with the orders read off by
`analyticOrderNatAt` instead of supplied by the caller.

Nothing here re-proves the argument principle: the analytic content is
`TauCeti.Contour.argumentPrinciple_nullHomologous` and the logarithmic-derivative change of
variables of `TauCeti.Analysis.Contour.LogDerivFTC`, and what is added on top is the
conformal-geometric reading. `TauCeti/Analysis/Complex/Conformal/Rouche.lean` uses the same bridge
to state Rouché's theorem as an equality of image winding numbers — the "dog on a leash" form.

The generalized winding number of `TauCeti.Contour.windingNumber` is a *complex* number, defined by
a principal value, so no integrality is asserted anywhere below; the identity is an identity of
complex numbers, exactly as the underlying argument principle is.

## Main results

* `TauCeti.argumentPrinciple_windingNumber` — **the argument principle, geometric form**: for `f`
  meromorphic with orders `ord` on a finite `S` and `γ` a closed absolutely continuous curve that
  is null-homologous and avoids `S`, the image curve winds `∑_{z ∈ S} n_z(γ) · ord z` times about
  the origin.
* `TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd` — the holomorphic case, with the orders
  read off by `analyticOrderNatAt`.
* `TauCeti.Contour.windingNumber_comp_circleMap_eq_card_zeroMultiset` — the circle case: along a
  circle, a function analytic on the closed disc and zero-free on the circle winds around the
  origin as often as it has zeros in the open disc, read off from
  `TauCeti.Contour.sum_map_zeroMultiset_eq_circleIntegral`.
* `TauCeti.Contour.windingNumber_comp_circleMap_eq_card_zeroMultiset_of_norm_sub_lt` — Rouché's
  theorem along a circle for a curve that need not be holomorphic: if `F ∘ circleMap c ρ` is
  absolutely continuous and `‖F - k‖ < ‖F‖` on the circle for `k` analytic on the closed disc, then
  `F` winds around the origin as often as `k` has zeros in the open disc.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 4 §5.
* S. Lang, *Complex Analysis* (GTM 103), Ch. VI §1.
-/

public section

open Complex

open scoped Interval

namespace TauCeti

variable {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- **The argument principle, geometric form.** Let `U` be open, `S` a finite set collecting every
zero and pole of `f` in `U`: `f` is analytic and non-vanishing at each point of `U ∖ S`, and
meromorphic of order `ord s` at each `s ∈ S` lying in `U`. Let `γ` be a closed absolutely
continuous curve in `U`, **null-homologous** in `U`, that **avoids** `S`. Then the image curve
`f ∘ γ` misses the origin and winds around it exactly

`n_0(f ∘ γ) = ∑_{z ∈ S} n_z(γ) · ord z`

times: the number of zeros minus poles enclosed by `γ`, each counted with its multiplicity and with
the winding number of `γ` about it.

This is the reading that names the theorem — the total change of `arg (f z)` along `γ`, divided by
`2π` — and it is `TauCeti.Contour.argumentPrinciple_nullHomologous` read through
`AbsolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv`. As there, points of `S`
outside `U` are harmless: null-homology makes their winding number, hence their contribution,
vanish. -/
theorem argumentPrinciple_windingNumber {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ [[a, b]], γ t ∉ (↑S : Set ℂ))
    (hnull : Contour.IsNullHomologous γ a b U) :
    Contour.windingNumber (f ∘ γ) a b 0
      = ∑ z ∈ S, Contour.windingNumber γ a b z * (ord z : ℂ) := by
  rw [hγ.windingNumber_comp_eq_integral_logDeriv
      (fun t ht => (hoff _ (hγU t ht) (hγoff t ht)).1)
      (fun t ht => (hoff _ (hγU t ht) (hγoff t ht)).2),
    Contour.argumentPrinciple_nullHomologous hU hoff hmero hord hγ hγU hclosed hγoff hnull,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- **The argument principle, geometric form, for a holomorphic function.** Let `f` be analytic on
an open `U` with all its zeros in a finite set `S`, and let `γ` be a closed absolutely continuous
curve in `U`, null-homologous in `U`, along which `f` does not vanish. Then

`n_0(f ∘ γ) = ∑_{z ∈ S} n_z(γ) · analyticOrderNatAt f z`:

the image curve winds around the origin as often as `γ` encloses zeros of `f`, counted with
multiplicity.

Only the *zeros* need be avoided, not all of `S`: `S` may list points where `f` does not vanish,
and `γ` is free to run through them, their order — and so their term in the sum — being `0`. This
is the pole-free specialisation of `TauCeti.argumentPrinciple_windingNumber`, with the orders read
off by `analyticOrderNatAt` instead of supplied by the caller. -/
theorem argumentPrinciple_windingNumber_of_analyticOnNhd (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hzeros : ∀ z ∈ U, f z = 0 → z ∈ S)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ [[a, b]], f (γ t) ≠ 0)
    (hnull : Contour.IsNullHomologous γ a b U) :
    Contour.windingNumber (f ∘ γ) a b 0
      = ∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ) := by
  rw [hγ.windingNumber_comp_eq_integral_logDeriv (fun t ht => hf _ (hγU t ht)) hγoff,
    Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd hU hf hzeros hγ hγU hclosed hγoff
      hnull,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

namespace Contour

open Metric Function
open scoped Real

/-- **The winding number of a holomorphic function along a circle counts its zeros.** If `k` is
analytic on the closed disc `|z - c| ≤ ρ` and does not vanish on its boundary circle, then the
image of the circle, traversed once from the angle `-π`, winds around the origin as often as `k`
has zeros in the open disc, counted with multiplicity. -/
theorem windingNumber_comp_circleMap_eq_card_zeroMultiset {k : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hk : AnalyticOnNhd ℂ k (closedBall c ρ))
    (hsphere : ∀ z ∈ sphere c ρ, k z ≠ 0) :
    windingNumber (k ∘ circleMap c ρ) (-π) π 0 =
      Multiset.card (AnalyticOnNhd.zeroMultiset k (ball c ρ)) := by
  have hmem (θ : ℝ) : circleMap c ρ θ ∈ closedBall c ρ := circleMap_mem_closedBall c hρ θ
  have hne (θ : ℝ) : (k ∘ circleMap c ρ) θ ≠ 0 := hsphere _ (circleMap_mem_sphere c hρ θ)
  have hγ : ContDiff ℝ 1 (k ∘ circleMap c ρ) :=
    (hk.mono (by rw [abs_of_nonneg hρ]; exact sphere_subset_closedBall)).contDiff_comp_circleMap
  have hper : Periodic (k ∘ circleMap c ρ) (2 * π) := fun θ ↦ by
    simp only [comp_apply, periodic_circleMap c ρ θ]
  -- Shift the parameter interval to `[0, 2π]`, where the integral is a circle integral.
  have hshift := windingNumber_add_mul_eq_of_periodic hγ hper hne 1 (-π) 0
  simp only [Int.cast_one, one_mul, zero_add] at hshift
  rw [show -π + 2 * π = π by ring] at hshift
  have hcirc : AbsolutelyContinuousOnInterval (circleMap c ρ) 0 (2 * π) :=
    (IsPiecewiseC1On.of_contDiffOn
      (contDiff_circleMap c ρ).contDiffOn).absolutelyContinuousOnInterval
  rw [hshift, hcirc.windingNumber_comp_eq_integral_logDeriv (fun t _ ↦ hk _ (hmem t))
    (fun t _ ↦ hne t)]
  have h := sum_map_zeroMultiset_eq_circleIntegral hρ hk hsphere
    (φ := fun _ ↦ (1 : ℂ)) analyticOnNhd_const
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, one_mul] at h
  rw [h, circleIntegral]

/-- **Rouché's theorem along a circle, for a curve that need not be holomorphic.** Let `k` be
analytic on the closed disc `|z - c| ≤ ρ`, and let `F` be any function whose restriction to the
circle, `F ∘ circleMap c ρ`, is absolutely continuous on `[-π, π]`. If `‖F - k‖ < ‖F‖` on the
circle, then the image of the circle under `F`, traversed once from the angle `-π`, winds around the
origin as often as `k` has zeros in the open disc, counted with multiplicity. -/
theorem windingNumber_comp_circleMap_eq_card_zeroMultiset_of_norm_sub_lt {F k : ℂ → ℂ} {c : ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : AbsolutelyContinuousOnInterval (F ∘ circleMap c ρ) (-π) π)
    (hk : AnalyticOnNhd ℂ k (closedBall c ρ)) (hlt : ∀ z ∈ sphere c ρ, ‖F z - k z‖ < ‖F z‖) :
    windingNumber (F ∘ circleMap c ρ) (-π) π 0 =
      Multiset.card (AnalyticOnNhd.zeroMultiset k (ball c ρ)) := by
  have hsph : ∀ θ, circleMap c ρ θ ∈ sphere c ρ := circleMap_mem_sphere c hρ
  have hk₀ : ∀ z ∈ sphere c ρ, k z ≠ 0 := fun z hz h ↦ by simpa [h] using hlt z hz
  rw [← windingNumber_comp_circleMap_eq_card_zeroMultiset hρ hk hk₀]
  have hkγ : ContDiff ℝ 1 (k ∘ circleMap c ρ) :=
    (hk.mono (by rw [abs_of_nonneg hρ]; exact sphere_subset_closedBall)).contDiff_comp_circleMap
  refine (hF.windingNumber_eq_of_dist_lt_dist (IsPiecewiseC1On.of_contDiffOn
      hkγ.contDiffOn).absolutelyContinuousOnInterval
    (congrArg F (circleMap_neg_pi c ρ)) (congrArg k (circleMap_neg_pi c ρ)) fun t _ ↦ ?_).symm
  simpa [dist_eq_norm, norm_sub_rev] using hlt _ (hsph t)

end Contour

end TauCeti

end
