/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Little.Cusp
public import TauCeti.Analysis.Holder.Zygmund.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Smooth functions are not dense in the Hölder–Zygmund space `𝒞^α`

Let `0 < α < 1` and let `u ∈ 𝒞^α = B^α_{∞,∞}` be represented by a bounded continuous function `f`
with `‖f x‖ = ‖x‖ ^ α` near `0`, such as the cusp truncated at height `1`. This file shows that
there is `c > 0` with `‖u - v‖_{𝒞^α} ≥ c` for every `v ∈ 𝒞^α` represented by a bounded continuous
function `g` whose `α`-Hölder difference quotients at `0` tend to `0`
(`TauCeti.BesovSpace.exists_pos_forall_le_norm_sub_of_eqOn_norm_rpow`), and in particular for
every `v` represented by a function differentiable at `0`
(`TauCeti.BesovSpace.exists_pos_forall_le_norm_sub_of_differentiableAt`). Hence the elements of
`𝒞^α` represented by functions differentiable at `0`, in particular by smooth functions, are not
dense in `𝒞^α` (`TauCeti.BesovSpace.not_dense_setOf_differentiableAt`).

The bound for elements whose weighted blocks `2^{jα} ‖Δⱼ v‖_∞` tend to `0`
(`TauCeti.BesovSpace.exists_pos_forall_le_norm_heatSemigroup_sub_of_eqOn_norm_rpow`) asks for
regularity of `v` at small scales everywhere. Here only the behaviour of `g` at `0` matters, and no
bound on its derivatives is assumed: the cusp has `α`-Hölder difference quotient `1` at `0`, which a
function regular at `0` cannot cancel.

## The argument

The inclusion `𝒞^α ⊆ C^{0,α}` (`TauCeti.BesovSpace.toHolderSpace`) is a bounded linear map, and it
sends `u` and `v` to their bounded continuous representatives `f` and `g`. In the Hölder norm,
`f - g` is at distance at least `1` from `0`, because the `α`-Hölder constant of `f - g` near `0`
is at least `1` (`TauCeti.one_le_of_holderOnWith_sub`). So `1 ≤ ‖toHolderSpace‖ ‖u - v‖_{𝒞^α}`.

## Main declarations

* `TauCeti.BesovSpace.exists_pos_forall_le_norm_sub_of_eqOn_norm_rpow`: the cusp is at distance at
  least `c > 0` from every element represented by a function with vanishing `α`-Hölder quotients
  at `0`.
* `TauCeti.BesovSpace.exists_pos_forall_le_norm_sub_of_differentiableAt`: the same for every
  element represented by a function differentiable at `0`.
* `TauCeti.BesovSpace.not_dense_setOf_differentiableAt`: the elements represented by functions
  differentiable at `0`, among them the smooth ones, are not dense in `𝒞^α`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Chapter 0.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter BoundedContinuousFunction
open scoped ENNReal NNReal SchwartzMap Topology

namespace TauCeti

namespace BesovSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {α : ℝ≥0}

/-- **The cusp is a fixed distance from every function regular at the origin.** Let `0 < α < 1`
and let `u ∈ 𝒞^α` be represented by a bounded continuous function `f` with `‖f x‖ = ‖x‖ ^ α` near
`0`. There is `c > 0` such that `‖u - v‖_{𝒞^α} ≥ c` for every `v ∈ 𝒞^α` represented by a bounded
continuous function `g` whose `α`-Hölder difference quotients `dist (g x) (g 0) / ‖x‖ ^ α` tend
to `0` at `0`. -/
theorem exists_pos_forall_le_norm_sub_of_eqOn_norm_rpow [Nontrivial E] (hα0 : 0 < α)
    (hα1 : α < 1) {u : BesovSpace F φ α ∞ ∞} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) {r : ℝ} (hr : 0 < r)
    (hfr : EqOn (fun x ↦ ‖f x‖) (fun x ↦ ‖x‖ ^ (α : ℝ)) (ball 0 r)) :
    ∃ c > 0, ∀ (v : BesovSpace F φ α ∞ ∞) (g : E →ᵇ F),
      (toLpTop volume ℂ g : 𝓢'(E, F)) = v.toDistr →
      Tendsto (fun x ↦ dist (g x) (g 0) / dist x 0 ^ (α : ℝ)) (𝓝[≠] 0) (𝓝 0) →
        c ≤ ‖u - v‖ := by
  set T := toHolderSpace F φ hα0 hα1
  refine ⟨(‖T‖ + 1)⁻¹, by positivity, fun v g hg hlim ↦ ?_⟩
  -- The Hölder representatives of `u` and `v` are `f` and `g`.
  have hrepr : ∀ {w : BesovSpace F φ α ∞ ∞} {h : E →ᵇ F},
      (toLpTop volume ℂ h : 𝓢'(E, F)) = w.toDistr → ⇑(T w) = h := fun {w h} hh ↦ by
    rw [← HolderSpace.coe_toBoundedContinuousFunction]
    exact congrArg (⇑) (toTemperedDistribution_toLpTop_injective (μ := volume)
      ((toLpTop_toHolderSpace φ hα0 hα1 w).trans hh.symm))
  -- The cusp has `α`-Hölder difference quotient `1` at `0`.
  have hf0 : f 0 = 0 := norm_eq_zero.1 <| by
    simpa [Real.zero_rpow (NNReal.coe_pos.2 hα0).ne'] using hfr (mem_ball_self hr)
  have hquot : ∀ᶠ x in 𝓝[≠] (0 : E), dist x 0 ^ (α : ℝ) ≤ dist (f x) (f 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E) hr)] with x hx
    rw [hf0, dist_zero_right, dist_zero_right]
    exact (hfr hx).ge
  -- So the Hölder norm of `T (u - v)`, which represents `f - g`, is at least `1`.
  have hT : ⇑(T (u - v)) = fun x ↦ f x - g x := by
    ext x
    rw [map_sub, HolderSpace.sub_apply, hrepr hf, hrepr hg]
  have hone : 1 ≤ ‖T (u - v)‖ := by
    have h := (T (u - v)).holderWith_nnnorm.holderOnWith univ
    rw [hT] at h
    exact_mod_cast one_le_of_holderOnWith_sub univ_mem hquot hlim h
  have hle := hone.trans (T.le_opNorm (u - v))
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [norm_nonneg (u - v)]

/-- **Functions differentiable at the origin do not approximate the cusp.** Let `0 < α < 1` and let
`u ∈ 𝒞^α` be represented by a bounded continuous function `f` with `‖f x‖ = ‖x‖ ^ α` near `0`.
There is `c > 0` such that `‖u - v‖_{𝒞^α} ≥ c` for every `v ∈ 𝒞^α` represented by a bounded
continuous function differentiable at `0`, in particular by every smooth one. -/
theorem exists_pos_forall_le_norm_sub_of_differentiableAt [Nontrivial E] (hα0 : 0 < α)
    (hα1 : α < 1) {u : BesovSpace F φ α ∞ ∞} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) {r : ℝ} (hr : 0 < r)
    (hfr : EqOn (fun x ↦ ‖f x‖) (fun x ↦ ‖x‖ ^ (α : ℝ)) (ball 0 r)) :
    ∃ c > 0, ∀ (v : BesovSpace F φ α ∞ ∞) (g : E →ᵇ F),
      (toLpTop volume ℂ g : 𝓢'(E, F)) = v.toDistr → DifferentiableAt ℝ g 0 → c ≤ ‖u - v‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_le_norm_sub_of_eqOn_norm_rpow hα0 hα1 hf hr hfr
  exact ⟨c, hc, fun v g hg hd ↦ h v g hg (hd.tendsto_dist_div_rpow_nhdsNE hα1)⟩

variable (F φ) in
/-- **Functions differentiable at the origin are not dense in `𝒞^α`.** For `0 < α < 1`, on a
nontrivial space and with nontrivial values, the elements of the Hölder–Zygmund space
`𝒞^α = B^α_{∞,∞}` represented by bounded continuous functions differentiable at `0`, in particular
by smooth bounded functions, are not dense: the truncated cusp is at positive distance from all of
them. -/
theorem not_dense_setOf_differentiableAt [Nontrivial E] [Nontrivial F] (hα0 : 0 < α)
    (hα1 : α < 1) :
    ¬ Dense {v : BesovSpace F φ α ∞ ∞ |
      ∃ g : E →ᵇ F, DifferentiableAt ℝ g 0 ∧ (toLpTop volume ℂ g : 𝓢'(E, F)) = v.toDistr} := by
  intro hdense
  obtain ⟨w, hw⟩ := exists_norm_eq F (zero_le_one' ℝ)
  set f := HolderSpace.truncatedCusp (E := E) hα0 hα1.le hw
  obtain ⟨c, hc, h⟩ := exists_pos_forall_le_norm_sub_of_differentiableAt
    (u := ofHolderSpace F φ α f) hα0 hα1 (toDistr_ofHolderSpace φ f).symm one_pos fun x hx ↦ by
      simp only [HolderSpace.toBoundedContinuousFunction_apply]
      exact HolderSpace.eqOn_norm_truncatedCusp hα0 hα1.le hw hx
  obtain ⟨v, hv, g, hg, hgv⟩ := Metric.dense_iff.1 hdense (ofHolderSpace F φ α f) c hc
  rw [mem_ball, dist_comm, dist_eq_norm] at hv
  exact (h v g hgv hg).not_gt hv

end BesovSpace

end TauCeti
