/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Function
import TauCeti.Analysis.Complex.CircleExtension
import TauCeti.Analysis.SpecialFunctions.Heun.LinearEquation
import TauCeti.Analysis.SpecialFunctions.Heun.SingularPointSolutions

/-!
# The eigenvalues of the Heun-function problem as zeros of an entire function

Let `1 < ‖a‖`. The number `q` is an eigenvalue relative to `{0, 1}`
(`TauCeti.IsHeunEigenvalue01`) when the local solution `Hl(a, q; α, β, γ, δ; ·)` at `0` continues
analytically from the unit disc to the disc `‖z‖ < ‖a‖`. The only singular point of Heun's
equation on the circles of radius `s`, `1 ≤ s < ‖a‖`, is the point `1`, so this holds as soon as
the local solution extends analytically past `1`. For `δ ∉ {0, -1, -2, …}` the solutions analytic
at `1` are the multiples of `Hl(1 - a, αβ - q; α, β, δ, γ; 1 - z)`, so `q` is an eigenvalue exactly
when the Wronskian of the two local solutions vanishes at a point where both series converge. That
Wronskian is an entire function of `q`.

## Main results

* `TauCeti.isHeunEigenvalue01_iff_exists_analyticAt_one`: `q` is an eigenvalue exactly when the
  local solution at `0` extends analytically past the point `1`.
* `TauCeti.isHeunEigenvalue01_iff_wronskian_eq_zero`: `q` is an eigenvalue exactly when the
  Wronskian of the local solutions at `0` and at `1` vanishes.
* `TauCeti.exists_entire_heunEigenvalue01_iff`: the eigenvalues are the zeros of an entire
  function; `TauCeti.isClosed_setOf_isHeunEigenvalue01`: they form a closed set.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A.
* *NIST Digital Library of Mathematical Functions*, 31.4.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-- Let `1 < ‖a‖` and `γ ∉ {0, -1, -2, …}`. Then `q` is an eigenvalue relative to `{0, 1}` exactly
when the local solution `Hl(a, q; α, β, γ, δ; ·)` extends analytically past the singular point
`1` of the unit circle. -/
theorem isHeunEigenvalue01_iff_exists_analyticAt_one (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -n) :
    IsHeunEigenvalue01 a α β γ δ q ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g =ᶠ[𝓝[ball 0 1] 1] heunLocal a q α β γ δ := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, hke⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hfe⟩ := isHeunEigenvalue01_iff.1 h
    exact ⟨f, hf 1 (by simpa using ha), eventually_mem_nhdsWithin.mono fun z hz ↦ hfe z hz⟩
  have hsol := isHeunSolutionOn_heunLocal (a := a) (q := q) (α := α) (β := β) (δ := δ) hγ
  have han := analyticOnNhd_heunLocal (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
  rw [min_eq_left ha.le] at hsol han
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine isHeunEigenvalue01_iff.2 (exists_analyticOnNhd_ball_of_forall_sphere han ?_)
  intro s hs hsa g hg hge ζ hζ
  rcases eq_or_ne ζ 1 with rfl | hζ1
  · obtain rfl : 1 = s := by simpa using hζ
    exact ⟨k, hk, hke.trans (eventually_mem_nhdsWithin.mono fun z hz ↦ (hge hz).symm)⟩
  -- every other point of the circle is an ordinary point of the equation
  have hζs : ‖ζ‖ = s := by simpa using hζ
  have hfin : IsClosed ({0, 1, a} : Set ℂ) := (toFinite _).isClosed
  have hζ0 : ζ ∈ ({0, 1, a} : Set ℂ)ᶜ := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, hζ1, ?_⟩
    · rintro rfl
      simp at hζs
      linarith
    · rintro rfl
      linarith
  obtain ⟨r, hr, hrζ⟩ := Metric.isOpen_iff.1 hfin.isOpen_compl ζ hζ0
  have hgsol : IsHeunSolutionOn a q α β γ δ g (ball 0 s \ {0, 1, a}) :=
    (hsol.congr hopen fun z hz ↦ (hge hz.1).symm).of_analyticOnNhd
      (convex_ball 0 s).isPreconnected hg hopen
      (sdiff_subset.trans (ball_subset_ball hs)) ⟨1 / 2, by simp; norm_num⟩
  have hinter : (ball 0 s \ {0, 1, a}) ∩ ball ζ r = ball 0 s ∩ ball ζ r := by
    ext z
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hrζ h.2⟩, h.2⟩⟩
  obtain ⟨w, hw, hwg⟩ := hgsol.exists_isHeunSolutionOn_ball (isOpen_ball.sdiff hfin) hrζ
    (by rw [hinter]; exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected)
  rw [hinter] at hwg
  refine ⟨w, hw.differentiableOn.analyticAt (ball_mem_nhds ζ hr), ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hr)]
    with z hz hz' using hwg ⟨hz, hz'⟩

/-- The point `1` belongs to the closure of the unit disc. -/
private theorem one_mem_closure_ball : (1 : ℂ) ∈ closure (ball 0 1) := by
  rw [closure_ball _ one_ne_zero]
  simp

/-- `Hl(a, q; α, β, γ, δ; 1 - z)` is analytic on the disc `‖z - 1‖ < min 1 ‖a‖`. -/
private theorem analyticOnNhd_heunLocal_one_sub :
    AnalyticOnNhd ℂ (fun z ↦ heunLocal a q α β γ δ (1 - z)) (ball 1 (min 1 ‖a‖)) := fun z hz ↦
  AnalyticAt.comp (g := heunLocal a q α β γ δ) (f := fun z ↦ 1 - z)
    (analyticOnNhd_heunLocal (1 - z) (by simpa [dist_eq_norm, norm_sub_rev] using hz))
    (analyticAt_const.sub analyticAt_id)

/-- If `q` is an eigenvalue relative to `{0, 1}` and `δ ∉ {0, -1, -2, …}`, then the local solution
at `0` is a multiple of the local solution at `1` where the unit disc meets the disc about `1` on
which the latter is given by its series. -/
private theorem IsHeunEigenvalue01.exists_eq_const_mul (h : IsHeunEigenvalue01 a α β γ δ q)
    (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -n) (hδ : ∀ n : ℕ, δ ≠ -n) :
    ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 (min 1 ‖1 - a‖), heunLocal a q α β γ δ z =
      c * heunLocal (1 - a) (α * β - q) α β δ γ (1 - z) := by
  obtain ⟨f, hf, hfe, hfs⟩ := h.exists_isHeunSolutionOn hγ
  have ha1 : 1 - a ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at ha
  -- `f(1 - u)` is a solution of the transformed equation analytic at `u = 0`
  have hU : (fun u : ℂ ↦ 1 - u) ⁻¹' (ball 0 ‖a‖ \ {0}) ∈ 𝓝 (0 : ℂ) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (by simpa using ha))
  have hw := heun_moebius_one_sub (a := 1 - a) (q := α * β - q) (α := α) (β := β) (γ := δ) (δ := γ)
    (U := (fun u : ℂ ↦ 1 - u) ⁻¹' (ball 0 ‖a‖ \ {0}) \ {0}) (w := f) (by
      rw [sub_sub_cancel, sub_sub_cancel]
      refine hfs.mono ?_
      rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
      exact ⟨hu.1, fun h ↦ h.elim hu.2 fun h1 ↦ hu0 (by simpa using h1)⟩)
  have hfa : AnalyticAt ℂ (fun u ↦ f (1 - u)) 0 :=
    AnalyticAt.comp (g := f) (f := fun u ↦ 1 - u) (hf (1 - 0) (by simpa using ha))
      (analyticAt_const.sub analyticAt_id)
  have hev := eventuallyEq_mul_heunLocal ha1 hδ hU hw hfa
  have hev1 : f =ᶠ[𝓝 1] fun z ↦ f 1 * heunLocal (1 - a) (α * β - q) α β δ γ (1 - z) := by
    have ht : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝 1) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self 1)
    filter_upwards [ht.eventually hev] with z hz
    simpa using hz
  refine ⟨f 1, fun z hz ↦ (hfe hz.1).symm.trans ?_⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (U := ball 0 ‖a‖ ∩ ball 1 (min 1 ‖1 - a‖)) (hf.mono inter_subset_left)
    (analyticOnNhd_const.mul (analyticOnNhd_heunLocal_one_sub.mono inter_subset_right))
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨by simpa using ha, mem_ball_self (lt_min one_pos (norm_pos_iff.2 ha1))⟩ hev1
    ⟨ball_subset_ball ha.le hz.1, hz.2⟩

/-- Let `1 < ‖a‖` and `γ, δ ∉ {0, -1, -2, …}`, and let `z₀` be a point of the unit disc with
`‖z₀ - 1‖ < min 1 ‖1 - a‖`. Then `q` is an eigenvalue relative to `{0, 1}` exactly when the
Wronskian of the local solutions `Hl(a, q; α, β, γ, δ; z)` at `0` and
`Hl(1 - a, αβ - q; α, β, δ, γ; 1 - z)` at `1` vanishes at `z₀`. -/
theorem isHeunEigenvalue01_iff_wronskian_eq_zero (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -n)
    (hδ : ∀ n : ℕ, δ ≠ -n) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hz₀' : z₀ ∈ ball (1 : ℂ) (min 1 ‖1 - a‖)) :
    IsHeunEigenvalue01 a α β γ δ q ↔
      heunLocal a q α β γ δ z₀ *
          deriv (fun z ↦ heunLocal (1 - a) (α * β - q) α β δ γ (1 - z)) z₀ -
        deriv (heunLocal a q α β γ δ) z₀ * heunLocal (1 - a) (α * β - q) α β δ γ (1 - z₀) = 0 := by
  set V : Set ℂ := ball (0 : ℂ) 1 ∩ ball 1 (min 1 ‖1 - a‖)
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  set y : ℂ → ℂ := fun z ↦ heunLocal (1 - a) (α * β - q) α β δ γ (1 - z)
  refine ⟨fun h ↦ ?_, fun hW ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h.exists_eq_const_mul ha hγ hδ
    have hc' : heunLocal a q α β γ δ =ᶠ[𝓝 z₀] fun z ↦ c * y z :=
      eventually_of_mem (hV.mem_nhds ⟨hz₀, hz₀'⟩) hc
    rw [hc'.deriv_eq, hc z₀ ⟨hz₀, hz₀'⟩, deriv_const_mul_field]
    ring
  have hρ : 0 < min 1 ‖1 - a‖ := pos_of_mem_ball hz₀'
  have hyan : AnalyticAt ℂ y 1 :=
    analyticOnNhd_heunLocal_one_sub 1 (mem_ball_self hρ)
  have hy1 : y 1 ≠ 0 := by simp [y]
  have hVs : V ⊆ {0, 1, a}ᶜ := by
    rintro z ⟨hz, hz'⟩ (rfl | rfl | rfl)
    · simp at hz'
    · simp at hz
    · exact ha.not_gt (by simpa using hz)
  have hsol₀ : IsHeunSolutionOn a q α β γ δ (heunLocal a q α β γ δ) V :=
    (isHeunSolutionOn_heunLocal hγ).mono fun z hz ↦
      ⟨by rw [min_eq_left ha.le]; exact hz.1, fun h ↦ hVs hz (.inl h)⟩
  have hsol₁ : IsHeunSolutionOn a q α β γ δ y V :=
    (heunLocal_at_one hδ).mono fun z hz ↦
      ⟨by simpa [dist_eq_norm, norm_sub_rev] using hz.2,
        fun h ↦ hVs hz (.inr (.inl (sub_eq_zero.1 h).symm))⟩
  -- the local solution at `1` does not vanish at points of `V` near `1`
  have hne : ∃ x ∈ V, y x ≠ 0 := by
    obtain ⟨x, hxy, hx⟩ := mem_closure_iff_nhds.1 one_mem_closure_ball _
      (inter_mem (ball_mem_nhds 1 hρ) (hyan.continuousAt.eventually_ne hy1))
    exact ⟨x, ⟨hx, hxy.1⟩, hxy.2⟩
  obtain ⟨c, hc⟩ := hsol₀.exists_eq_const_mul_of_wronskian_eq_zero hV
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hVs hsol₁ ⟨hz₀, hz₀'⟩ hW hne
  refine (isHeunEigenvalue01_iff_exists_analyticAt_one ha hγ).2
    ⟨fun z ↦ c * y z, analyticAt_const.mul hyan, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 1 hρ)]
    with z hz hz' using (hc z ⟨hz, hz'⟩).symm

/-- **The eigenvalues of the Heun-function problem are the zeros of an entire function**
(DLMF 31.4): for `γ, δ ∉ {0, -1, -2, …}` there is an entire function `F` such that `q` is an
eigenvalue relative to `{0, 1}` exactly when `F q = 0`. The case of interest is `1 < ‖a‖`; for
`‖a‖ ≤ 1` every `q` is an eigenvalue and `F = 0`. -/
theorem exists_entire_heunEigenvalue01_iff (hγ : ∀ n : ℕ, γ ≠ -n)
    (hδ : ∀ n : ℕ, δ ≠ -n) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ q, IsHeunEigenvalue01 a α β γ δ q ↔ F q = 0 := by
  rcases le_or_gt ‖a‖ 1 with ha | ha
  · exact ⟨0, differentiable_const 0, fun q ↦ by simp [isHeunEigenvalue01_of_norm_le_one ha]⟩
  have hρ : 0 < min 1 ‖1 - a‖ :=
    lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by simp [← h] at ha))
  -- a point at which both series converge
  obtain ⟨z₀, hz₀', hz₀⟩ : ∃ z ∈ ball (1 : ℂ) (min 1 ‖1 - a‖), z ∈ ball (0 : ℂ) 1 :=
    mem_closure_iff.1 one_mem_closure_ball _ isOpen_ball (mem_ball_self hρ)
  refine ⟨_, ?_, fun q ↦ isHeunEigenvalue01_iff_wronskian_eq_zero ha hγ hδ hz₀ hz₀'⟩
  have h₀ : z₀ ∈ ball (0 : ℂ) (min 1 ‖a‖) := by rwa [min_eq_left ha.le]
  have h₁ : 1 - z₀ ∈ ball (0 : ℂ) (min 1 ‖1 - a‖) := by
    simpa [dist_eq_norm, norm_sub_rev] using hz₀'
  have hq : Differentiable ℂ fun q : ℂ ↦ α * β - q := by fun_prop
  simp only [deriv_comp_const_sub]
  exact ((differentiable_heunLocal α β γ δ h₀).mul
      ((differentiable_deriv_heunLocal α β δ γ h₁).comp hq).neg).sub
    ((differentiable_deriv_heunLocal α β γ δ h₀).mul
      ((differentiable_heunLocal α β δ γ h₁).comp hq))

/-- For `γ, δ ∉ {0, -1, -2, …}` the eigenvalues relative to `{0, 1}` form a closed set. -/
theorem isClosed_setOf_isHeunEigenvalue01 (hγ : ∀ n : ℕ, γ ≠ -n) (hδ : ∀ n : ℕ, δ ≠ -n) :
    IsClosed {q | IsHeunEigenvalue01 a α β γ δ q} := by
  obtain ⟨F, hF, hiff⟩ := exists_entire_heunEigenvalue01_iff (a := a) (α := α) (β := β) hγ hδ
  simp only [hiff]
  exact isClosed_eq hF.continuous continuous_const

end TauCeti
