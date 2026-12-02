/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.InnerLimit
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Weakly continuous representatives of bounded Hilbert-space-valued functions

Let `H` be a separable real Hilbert space and `u : ℝ → H` a function that is essentially bounded by
`C` on an interval `(a, b)`. Suppose that, for every `d` in a dense subset `D` of `H`, the scalar
function `t ↦ ⟪u t, d⟫` agrees almost everywhere on `(a, b)` with a function continuous on
`[a, b]`. Then `u` agrees almost everywhere on `(a, b)` with a function `w` that is weakly
continuous on `[a, b]`, in the sense that `t ↦ ⟪w t, g⟫` is continuous on `[a, b]` for every
`g ∈ H`, and that is bounded by `C` everywhere on `[a, b]`
(`TauCeti.exists_ae_eq_forall_continuousOn_inner`).

This is how weak solutions of evolution equations, such as the weak solutions of the
Navier–Stokes equations, acquire a representative that is weakly continuous in time: the equation
controls the time derivative of `⟪u t, d⟫` only for smooth test vectors `d`, while the energy
bounds `u` in `H`.

## The argument

Choose a countable dense subset `D'` of `D`, continuous representatives `G d` for `d ∈ D'`, and the
set `S ⊆ (a, b)` of full measure on which `‖u t‖ ≤ C` and `⟪u t, d⟫ = G d t` for all `d ∈ D'`.
Since `S` is dense in `[a, b]`, for `t ∈ [a, b]` and `g ∈ H` the values `⟪u s, g⟫` converge as
`s → t` within `S`: they are uniformly close to the continuous functions `G d` with `d ∈ D'` close
to `g`. So `u s` has a weak limit `w t` (`TauCeti.exists_norm_le_forall_tendsto_inner`).

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, Lemma 1.4 (a related statement on weak continuity).
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H]

/-- **Weakly continuous representatives.** Let `H` be a separable real Hilbert space and let
`u : ℝ → H` be bounded by `C` almost everywhere on `(a, b)`. If, for every `d` in a dense subset
`D` of `H`, the function `t ↦ ⟪u t, d⟫` agrees almost everywhere on `(a, b)` with a function
continuous on `[a, b]`, then `u` agrees almost everywhere on `(a, b)` with a function `w`, bounded
by `C` on `[a, b]`, for which `t ↦ ⟪w t, g⟫` is continuous on `[a, b]` for every `g ∈ H`. -/
theorem exists_ae_eq_forall_continuousOn_inner {u : ℝ → H} {a b C : ℝ}
    (hab : a < b) {D : Set H} (hD : Dense D) (hC : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C)
    (hG : ∀ d ∈ D, ∃ G : ℝ → ℝ, ContinuousOn G (Icc a b) ∧
      (fun t ↦ ⟪u t, d⟫) =ᵐ[volume.restrict (Ioo a b)] G) :
    ∃ w : ℝ → H, (∀ g, ContinuousOn (fun t ↦ ⟪w t, g⟫) (Icc a b)) ∧
      u =ᵐ[volume.restrict (Ioo a b)] w ∧ ∀ t ∈ Icc a b, ‖w t‖ ≤ C := by
  obtain ⟨D', hD'D, hD'c, hD'd⟩ := hD.exists_countable_dense_subset
  choose! G hGc hGae using hG
  -- The good set `S`, of full measure and hence dense in `[a, b]`.
  set S := {t | t ∈ Ioo a b ∧ ‖u t‖ ≤ C ∧ ∀ d ∈ D', ⟪u t, d⟫ = G d t}
  have hS : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ S := by
    have h1 := (ae_ball_iff hD'c).2 fun d hd ↦ hGae d (hD'D hd)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hC, h1] with t h1 h2 h3 using
      ⟨h1, h2, h3⟩
  have hSI : S ⊆ Icc a b := fun t ht ↦ Ioo_subset_Icc_self ht.1
  have hSc : Icc a b ⊆ closure S := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (isOpen_Ioo.subset_closure_of_ae_le
      ((ae_restrict_iff' measurableSet_Ioo).1 hS)) isClosed_closure
  -- Every `G d` with `d ∈ D'` is the limit of `⟪u s, d⟫` within `S`.
  have hGlim (d : H) (hd : d ∈ D') (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun s ↦ ⟪u s, d⟫) (𝓝[S] t) (𝓝 (G d t)) :=
    Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hs.2.2 d hd).symm)
      ((hGc d (hD'D hd) t ht).mono hSI)
  -- At each `t ∈ [a, b]`, `w t` is the weak limit of `u s` as `s → t` within `S`.
  have hw (t : ℝ) (ht : t ∈ Icc a b) : ∃ w : H, ‖w‖ ≤ C ∧
      ∀ g, Tendsto (fun s ↦ ⟪u s, g⟫) (𝓝[S] t) (𝓝 ⟪w, g⟫) :=
    have := mem_closure_iff_nhdsWithin_neBot.1 (hSc ht)
    exists_norm_le_forall_tendsto_inner (eventually_nhdsWithin_of_forall fun s hs ↦ hs.2.1)
      hD'd fun d hd ↦ ⟨_, hGlim d hd t ht⟩
  choose! w hwC hwlim using hw
  have hwG (d : H) (hd : d ∈ D') (t : ℝ) (ht : t ∈ Icc a b) : ⟪w t, d⟫ = G d t :=
    have := mem_closure_iff_nhdsWithin_neBot.1 (hSc ht)
    tendsto_nhds_unique (hwlim t ht d) (hGlim d hd t ht)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hwC a (left_mem_Icc.2 hab.le))
  refine ⟨w, fun g ↦ ?_, ?_, hwC⟩
  · -- `t ↦ ⟪w t, g⟫` is a uniform limit on `[a, b]` of the continuous functions `G d`.
    refine continuousOn_of_uniform_approx_of_continuousOn fun V hV ↦ ?_
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨d, hd, hgd⟩ := hD'd.exists_dist_lt g (by positivity : 0 < ε / (C + 1))
    refine ⟨G d, hGc d (hD'D hd), fun t ht ↦ hεV ?_⟩
    rw [Real.dist_eq, ← hwG d hd t ht, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    rw [← dist_eq_norm]
    calc ‖w t‖ * dist g d ≤ C * (ε / (C + 1)) :=
          mul_le_mul (hwC t ht) hgd.le dist_nonneg hC0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  · -- On the good set, `w t` and `u t` have the same pairings with the dense set `D'`.
    filter_upwards [hS] with t ht
    refine (hD'd.eq_of_inner_left ℝ fun d hd ↦ ?_).symm
    rw [hwG d hd t (hSI ht), ht.2.2 d hd]

end TauCeti
