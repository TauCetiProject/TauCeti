/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Removable singularities along a coordinate hyperplane

Let `V` be a finite-dimensional complex normed space, `U ⊆ V` and `s ⊆ ℂ` open sets, and `c` a
point of `ℂ`. This file proves the Riemann extension theorem across the coordinate hyperplane
`V × {c}`: a function `f` analytic on `U × (s \ {c})` whose slices `z ↦ f (w, z)` are bounded near
`c` extends to a function analytic on all of `U × s`, and the extension is unique.

Only the slices of `f` are assumed bounded, not `f` itself near `U × {c}`. Each slice extends
across `c` by the one-variable removable singularity theorem
(`Complex.differentiableOn_update_limUnder_of_bddAbove`), and the slice extensions together form
the extension of `f`. They do not give its joint analyticity: near a point `(w₀, c)` the extension
is written as the Cauchy integral
`(w, z) ↦ (2πi)⁻¹ ∮ ζ in C(c, ρ), (ζ - z)⁻¹ • f (w, ζ)`
over a circle on which `f` is jointly analytic, and this integral depends analytically on the
parameter `(w, z)` by `TauCeti.analyticAt_circleIntegral`.

This extension theorem is the step of Puiseux-type arguments with parameters in which the roots of
a polynomial with analytic coefficients, known to be analytic off a hyperplane and bounded near
it, are shown to be analytic across it.

The file also records the one-variable removable singularity at infinity used to extend
functions to the Riemann sphere: if a `C^n` map `u : ℂ → E` is holomorphic near infinity and
tends to `0` there, then `s ↦ u (1 / s)`, extended by `0` at `s = 0`, is `C^n`
(`TauCeti.contDiff_update_comp_inv`). For compactly supported `u` this holds without
holomorphy, since then `s ↦ u (1 / s)` vanishes near `0`
(`HasCompactSupport.contDiff_update_comp_inv`).

Finally, it provides one-variable removable-singularity patching across a relatively closed
discrete subset `E` (`Eᶜ ∈ codiscreteWithin Ω`): a function `f : ℂ → F` complex-differentiable on
`Ω \ E` that agrees on `𝓝[≠] a` with a function analytic at `a` for every `a ∈ Ω ∩ E` agrees on
`Ω \ E` with a function complex-differentiable on all of `Ω`
(`TauCeti.exists_differentiableOn_eqOn_of_analyticAt_nhdsNE`). Together with the one-point
removable singularity theorem this gives the removable singularity theorem across such a set, for
functions bounded near it (`TauCeti.exists_differentiableOn_eqOn_sdiff_of_bddAbove`).

## Main results

* `TauCeti.exists_analyticOnNhd_prod_eqOn`: **the Riemann extension theorem across a coordinate
  hyperplane.**
* `TauCeti.eqOn_prod_of_eqOn_prod_diff_singleton`: uniqueness of the extension, for continuous
  functions.
* `TauCeti.eqOn_conj_extension`: compatibility of continuous extensions with complex conjugation
  of the punctured coordinate, carried through the exceptional hyperplane by continuity.
* `TauCeti.bddAbove_slice_of_local`, `TauCeti.extension_ne_zero_of_local`: the transverse slices
  of a function locally equal off the hyperplane to a function continuous on it are bounded, and
  an extension across the hyperplane keeps a local nonvanishing witness nonvanishing there.
* `TauCeti.exists_differentiableOn_eqOn_of_analyticAt_nhdsNE`: removable-singularity patching across
  a relatively closed discrete subset.
* `TauCeti.exists_differentiableOn_eqOn_sdiff_of_bddAbove`: in one variable, a function
  holomorphic off a discrete set and locally bounded near it extends holomorphically.
* `TauCeti.eqOn_const_of_differentiableOn_compl_finite_tendsto`: a function complex-differentiable
  off a finite set `S` that agrees with analytic functions near each point of `S` and tends to `l`
  at infinity is identically `l` off `S`.

## References

* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Chapter I (the
  Riemann extension theorem).
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, J. Symbolic Comput. 92 (2019), §4, for its use in Puiseux-type arguments with
  parameters.
-/

public section

open Complex ComplexConjugate Filter Function Metric Real Set Topology

namespace TauCeti

/-- **Uniqueness of extensions across a coordinate hyperplane.** Two functions continuous on
`U × s`, for `s ⊆ ℂ` open, which agree off the hyperplane `z = c` agree on all of `U × s`. -/
theorem eqOn_prod_of_eqOn_prod_diff_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {g₁ g₂ : X × ℂ → Y} {U : Set X} {s : Set ℂ} {c : ℂ}
    (hs : IsOpen s) (h₁ : ContinuousOn g₁ (U ×ˢ s)) (h₂ : ContinuousOn g₂ (U ×ˢ s))
    (h : EqOn g₁ g₂ (U ×ˢ (s \ {c}))) : EqOn g₁ g₂ (U ×ˢ s) := by
  refine h.of_subset_closure h₁ h₂ (prod_mono subset_rfl sdiff_subset) ?_
  rw [closure_prod_eq, sdiff_eq]
  exact prod_mono subset_closure ((dense_compl_singleton c).open_subset_closure_inter hs)

/-- Conjugation compatibility of the pole-removed extensions: if continuous functions `g i` on
`U × ball 0 R'` agree off the hyperplane `z = 0` with the monomial `z ^ (n * a)` times branches
`r i` that satisfy it, then the `g i` satisfy it on the full product, by continuity through the
exceptional hyperplane. The removed pole is a real monomial, so scaling commutes with
conjugation. -/
lemma eqOn_conj_extension {E ι : Type*} [TopologicalSpace E] {U : Set E} {n a : ℕ} {R' : ℝ}
    {τ : E → E} {g r : ι → E × ℂ → ℂ} {σ : ι → ι}
    (hgc : ∀ i, ContinuousOn (g i) (U ×ˢ ball 0 R'))
    (hge : ∀ i, EqOn (g i) (fun b ↦ b.2 ^ (n * a) * r i b) (U ×ˢ (ball 0 R' \ {0})))
    (hσ : ∀ i b, b ∈ U ×ˢ (ball 0 R' \ {0}) → r (σ i) b = conj (r i (τ b.1, conj b.2)))
    (hκ : ContinuousOn (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ ball 0 R'))
    (hκT : MapsTo (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ ball 0 R') (U ×ˢ ball 0 R'))
    (i : ι) :
    EqOn (g (σ i)) (fun b ↦ conj (g i (τ b.1, conj b.2))) (U ×ˢ ball 0 R') := by
  have hκS : MapsTo (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ (ball 0 R' \ {0}))
      (U ×ˢ (ball 0 R' \ {0})) := fun b hb ↦
    ⟨(hκT ⟨hb.1, hb.2.1⟩).1, (hκT ⟨hb.1, hb.2.1⟩).2, by simpa using hb.2.2⟩
  refine eqOn_prod_of_eqOn_prod_diff_singleton (c := (0 : ℂ)) isOpen_ball (hgc (σ i))
    (Complex.continuous_conj.comp_continuousOn ((hgc i).comp hκ hκT)) ?_
  intro b hb
  simp only [hge (σ i) hb, hge i (hκS hb), hσ i b hb, map_mul, map_pow, Complex.conj_conj]

/-- If a function agrees off the hyperplane `z = c` with a function continuous at `(x, c)`, for
each `x ∈ U`, then its transverse slices are bounded near `c` away from `c`. -/
theorem bddAbove_slice_of_local {X : Type*} [TopologicalSpace X] {Y : Type*}
    [SeminormedAddGroup Y] {q : X × ℂ → Y} {U : Set X} {c : ℂ}
    (hlocalq : ∀ x ∈ U, ∃ v : X × ℂ → Y,
      ContinuousAt v (x, c) ∧ ∀ᶠ p in 𝓝 (x, c), p.2 ≠ c → q p = v p) :
    ∀ x ∈ U, ∃ t ∈ 𝓝 c, BddAbove (norm ∘ (fun z ↦ q (x, z)) '' (t \ {c})) := by
  intro x hx
  obtain ⟨v, hv, heq⟩ := hlocalq x hx
  have hline : Tendsto (fun z : ℂ ↦ (x, z)) (𝓝 c) (𝓝 (x, c)) :=
    continuous_const.prodMk continuous_id |>.tendsto c
  obtain ⟨C, hC⟩ := (hv.tendsto.comp hline).norm.isBoundedUnder_le
  refine ⟨{z | (z ≠ c → q (x, z) = v (x, z)) ∧ ‖v (x, z)‖ ≤ C},
    (hline.eventually heq).and hC, C, ?_⟩
  rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
  simpa only [comp_apply, hz.1 hz0] using hz.2

/-- An extension `w` of `q` across the hyperplane `z = c`, continuous along it, agrees with a
nonvanishing local witness also on the hyperplane, by uniqueness of the limit along a punctured
slice. Thus no zero is introduced by extension. -/
theorem extension_ne_zero_of_local {X : Type*} [TopologicalSpace X] {Y : Type*} [Zero Y]
    [TopologicalSpace Y] [T2Space Y] {q w : X × ℂ → Y} {U : Set X} {s : Set ℂ} {c : ℂ}
    (hs : IsOpen s) (hc : c ∈ s) (hw : ∀ x ∈ U, ContinuousAt w (x, c))
    (hwq : EqOn w q (U ×ˢ (s \ {c})))
    (hlocalq : ∀ x ∈ U, ∃ v : X × ℂ → Y,
      ContinuousAt v (x, c) ∧ v (x, c) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (x, c), p.2 ≠ c → q p = v p) :
    ∀ x ∈ U, w (x, c) ≠ 0 := by
  intro x hx
  obtain ⟨v, hv, hv0, heq⟩ := hlocalq x hx
  have hline : Tendsto (fun z : ℂ ↦ (x, z)) (𝓝 c) (𝓝 (x, c)) :=
    continuous_const.prodMk continuous_id |>.tendsto c
  have hs0 : ∀ᶠ z in 𝓝[≠] c, z ∈ s := nhdsWithin_le_nhds (hs.mem_nhds hc)
  have heq' : (fun z : ℂ ↦ w (x, z)) =ᶠ[𝓝[≠] c] fun z ↦ v (x, z) := by
    filter_upwards [(hline.eventually heq).filter_mono nhdsWithin_le_nhds,
      hs0, self_mem_nhdsWithin] with z hz hzs hz0
    exact (hwq ⟨hx, hzs, hz0⟩).trans (hz hz0)
  have hlim : Tendsto (fun z : ℂ ↦ w (x, z)) (𝓝[≠] c) (𝓝 (w (x, c))) :=
    ((hw x hx).tendsto.comp hline).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun z : ℂ ↦ v (x, z)) (𝓝[≠] c) (𝓝 (v (x, c))) :=
    (hv.tendsto.comp hline).mono_left nhdsWithin_le_nhds
  exact (tendsto_nhds_unique (hlim.congr' heq') hlim') ▸ hv0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V × ℂ → E} {U : Set V} {s : Set ℂ}
  {c : ℂ}

/-- The slice of `f` at `w`, extended across `c` by its limit there, is complex differentiable on
`s`. -/
private theorem differentiableOn_update_limUnder_slice (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ (s \ {c}))) {w : V} (hw : w ∈ U)
    (hb : ∃ t ∈ 𝓝 c, BddAbove (norm ∘ (fun z => f (w, z)) '' (t \ {c}))) :
    DifferentiableOn ℂ (update (fun z => f (w, z)) c (limUnder (𝓝[≠] c) fun z => f (w, z))) s := by
  have hd : ∀ z ∈ s \ {c}, DifferentiableAt ℂ (fun z => f (w, z)) z := fun z hz =>
    ((hf (w, z) ⟨hw, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  intro z hz
  by_cases hzc : z = c
  · subst hzc
    obtain ⟨t, ht, htb⟩ := hb
    have hts : t ∩ s ∈ 𝓝 z := inter_mem ht (hs.mem_nhds hz)
    exact ((differentiableOn_update_limUnder_of_bddAbove hts
      (fun y hy => (hd y ⟨hy.1.2, hy.2⟩).differentiableWithinAt)
      (htb.mono (image_mono (sdiff_subset_sdiff_left inter_subset_left)))).differentiableAt
        hts).differentiableWithinAt
  · refine ((hd z ⟨hz, hzc⟩).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hzc] with y hy
    exact update_of_ne hy _ _

variable [FiniteDimensional ℂ V]

/-- **The Riemann extension theorem across a coordinate hyperplane.** Let `U ⊆ V` and `s ⊆ ℂ` be
open. If `f` is analytic on `U × (s \ {c})` and, when `c ∈ s`, each slice `z ↦ f (w, z)`, for
`w ∈ U`, is bounded on a punctured neighbourhood of `c`, then some `g` analytic on `U × s` agrees
with `f` on `U × (s \ {c})`. Such a `g` is unique on `U × s` by
`eqOn_prod_of_eqOn_prod_diff_singleton`. -/
theorem exists_analyticOnNhd_prod_eqOn (hU : IsOpen U) (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ (s \ {c})))
    (hb : c ∈ s → ∀ w ∈ U, ∃ t ∈ 𝓝 c, BddAbove (norm ∘ (fun z => f (w, z)) '' (t \ {c}))) :
    ∃ g : V × ℂ → E, AnalyticOnNhd ℂ g (U ×ˢ s) ∧ EqOn g f (U ×ˢ (s \ {c})) := by
  -- Extend each slice across `c` by its limit there.
  set g : V × ℂ → E := fun x =>
    update (fun z => f (x.1, z)) c (limUnder (𝓝[≠] c) fun z => f (x.1, z)) x.2 with hg_def
  have hgf : EqOn g f (U ×ˢ (s \ {c})) := fun x hx => update_of_ne hx.2.2 _ _
  refine ⟨g, ?_, hgf⟩
  rintro ⟨w₀, z₀⟩ ⟨hw₀, hz₀⟩
  obtain hz₀c | rfl := ne_or_eq z₀ c
  · -- Off the hyperplane, `g` is `f` near `(w₀, z₀)`.
    have hopen : IsOpen (U ×ˢ (s \ {c})) := hU.prod (hs.sdiff isClosed_singleton)
    refine (hf _ ⟨hw₀, hz₀, hz₀c⟩).congr ?_
    filter_upwards [hopen.mem_nhds ⟨hw₀, hz₀, hz₀c⟩] with x hx
    exact (hgf hx).symm
  -- Near `(w₀, c)`, `g` is a Cauchy integral over a circle on which `f` is jointly analytic.
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hz₀)
  have hne : ∀ ζ ∈ sphere z₀ ρ, ζ ≠ z₀ := fun ζ hζ => ne_of_mem_sphere hζ hρ.ne'
  have hH : AnalyticAt ℂ
      (fun x : V × ℂ => (2 * π * I)⁻¹ • ∮ ζ in C(z₀, ρ), (ζ - x.2)⁻¹ • f (x.1, ζ)) (w₀, z₀) := by
    refine (analyticAt_circleIntegral (f := fun y : (V × ℂ) × ℂ => (y.2 - y.1.2)⁻¹ • f (y.1.1, y.2))
      fun ζ hζ => ?_).const_smul
    rw [abs_of_pos hρ] at hζ
    refine ((analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)).inv
      (sub_ne_zero.2 (hne ζ hζ))).smul ?_
    exact (hf (w₀, ζ) ⟨hw₀, hρs (sphere_subset_closedBall hζ), hne ζ hζ⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  refine hH.congr ?_
  filter_upwards [prod_mem_nhds (hU.mem_nhds hw₀) (ball_mem_nhds z₀ hρ)] with ⟨w, z⟩ ⟨hw, hz⟩
  have hd := (differentiableOn_update_limUnder_slice hs hf hw (hb hz₀ w hw)).mono hρs
  dsimp only
  rw [circleIntegral.integral_congr hρ.le fun ζ hζ => by
      rw [← update_of_ne (hne ζ hζ) (limUnder (𝓝[≠] z₀) fun z => f (w, z)) fun z => f (w, z)],
    hd.circleIntegral_sub_inv_smul hz, inv_smul_smul₀ two_pi_I_ne_zero, hg_def]

/-! ### A removable singularity at infinity -/

section Infinity

open Bornology
open scoped ContDiff

private theorem update_comp_inv_eventuallyEq {G : Type*} [Zero G] {u : ℂ → G} {s : ℂ}
    (hs : s ≠ 0) :
    update (fun y ↦ u y⁻¹) 0 0 =ᶠ[𝓝 s] fun y ↦ u y⁻¹ := by
  filter_upwards [eventually_ne_nhds hs] with y hy using update_of_ne hy _ _

/-- **A removable singularity at infinity.** If a `C^n` map `u` is holomorphic near infinity and
tends to `0` there, then `s ↦ u (1 / s)`, extended by `0` at `s = 0`, is `C^n`. -/
theorem contDiff_update_comp_inv {n : WithTop ℕ∞} {u : ℂ → E} (hu : ContDiff ℝ n u)
    {R : ℝ} (hhol : ∀ w, R < ‖w‖ → DifferentiableAt ℂ u w) (hlim : Tendsto u (cobounded ℂ) (𝓝 0)) :
    ContDiff ℝ n (update (fun s ↦ u s⁻¹) 0 0) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · set r := (max R 1)⁻¹
    have hr : 0 < r := inv_pos.2 (lt_max_of_lt_right one_pos)
    have hd : DifferentiableOn ℂ (update (fun s ↦ u s⁻¹) 0 0) (ball 0 r) := by
      rw [← differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hr)]
      refine ⟨fun s hs ↦ ?_, continuousAt_update_same.2 (hlim.comp tendsto_inv₀_nhdsNE_zero)⟩
      have hs0 : s ≠ 0 := hs.2
      have hsr : ‖s‖ < r := by simpa using hs.1
      have hR : R < ‖s⁻¹‖ := by
        rw [norm_inv]
        exact (le_max_left R 1).trans_lt
          ((lt_inv_comm₀ (norm_pos_iff.2 hs0) (lt_max_of_lt_right one_pos)).1 hsr)
      exact (((hhol _ hR).comp s (differentiableAt_inv hs0)).congr_of_eventuallyEq
        (update_comp_inv_eventuallyEq hs0)).differentiableWithinAt
    exact ((hd.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 hr)).restrict_scalars ℝ
  · exact (hu.contDiffAt.comp s ((contDiffAt_inv ℂ hs).restrict_scalars ℝ)).congr_of_eventuallyEq
      (update_comp_inv_eventuallyEq hs)

/-- If a `C^n` map `u` on `ℂ` is compactly supported, then `s ↦ u (1 / s)`, extended by `0` at
`s = 0`, is `C^n`: it vanishes near `s = 0`. -/
theorem _root_.HasCompactSupport.contDiff_update_comp_inv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : WithTop ℕ∞} {u : ℂ → G} (hc : HasCompactSupport u)
    (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (update (fun s ↦ u s⁻¹) 0 0) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    have hR1 : 0 < max R 1 := lt_max_of_lt_right one_pos
    refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR1)] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [update_of_ne hy0]
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have hyR := hR h
    rw [mem_closedBall, dist_zero_right, norm_inv] at hyR
    rw [mem_ball, dist_zero_right] at hy
    linarith [le_max_left R 1, (lt_inv_comm₀ (norm_pos_iff.2 hy0) hR1).1 hy]
  · exact (hu.contDiffAt.comp s ((contDiffAt_inv ℂ hs).restrict_scalars ℝ)).congr_of_eventuallyEq
      (update_comp_inv_eventuallyEq hs)

end Infinity

/-! ### Patching removable singularities across a relatively closed discrete subset -/

/-- **Removable-singularity patching across a relatively closed discrete subset.** If `f : ℂ → F` is
complex-differentiable on `Ω \ E` with `Eᶜ ∈ codiscreteWithin Ω` and agrees on `𝓝[≠] a` with a
function analytic at `a` for each `a ∈ Ω ∩ E`, then `f` agrees on `Ω \ E` with a function
complex-differentiable on all of `Ω`. Neither openness of `Ω`, completeness of `F`, nor `E ⊆ Ω` is
required. -/
theorem exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω E : Set ℂ} (hE : Eᶜ ∈ codiscreteWithin Ω) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (Ω \ E))
    (hg : ∀ a ∈ Ω ∩ E, ∃ g : ℂ → F, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g) :
    ∃ h : ℂ → F, DifferentiableOn ℂ h Ω ∧ EqOn f h (Ω \ E) := by
  classical
  let h : ℂ → F := fun z ↦ if hz : z ∈ Ω ∩ E then (hg z hz).choose z else f z
  have hfh : EqOn f h (Ω \ E) := fun z hz ↦ by simp [h, hz.2]
  refine ⟨h, fun z₀ hz₀ ↦ ?_, hfh⟩
  have hcod : ∀ᶠ z in 𝓝[Ω \ {z₀}] z₀, z ∉ E :=
    mem_codiscreteWithin_iff_forall_mem_nhdsWithin.mp hE z₀ hz₀
  by_cases hz₀E : z₀ ∈ E
  · have hz₀' : z₀ ∈ Ω ∩ E := ⟨hz₀, hz₀E⟩
    obtain ⟨hgan, hfg⟩ := (hg z₀ hz₀').choose_spec
    have hev : h =ᶠ[𝓝[Ω] z₀] (hg z₀ hz₀').choose := by
      have hcod' := eventually_nhdsWithin_iff.mp hcod
      have hfg' := eventuallyEq_nhdsWithin_iff.mp hfg
      refine eventuallyEq_nhdsWithin_iff.mpr ?_
      filter_upwards [hcod', hfg'] with z hzE hzf hzΩ
      rcases eq_or_ne z z₀ with rfl | hne
      · simp [h, hz₀, hz₀E]
      · have hzE' : z ∉ E := hzE ⟨hzΩ, hne⟩
        simp [h, hzE', hzf hne]
    exact hgan.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq hev
      (by simp [h, hz₀, hz₀E])
  · have hE_nhds : Eᶜ ∈ 𝓝[Ω] z₀ := by
      obtain ⟨V, hVopen, hz₀V, hVsub⟩ := mem_nhdsWithin.mp hcod
      refine mem_nhdsWithin.mpr ⟨V, hVopen, hz₀V, fun z hz ↦ ?_⟩
      rcases eq_or_ne z z₀ with rfl | hne
      · exact hz₀E
      · exact hVsub ⟨hz.1, hz.2, hne⟩
    have hev : h =ᶠ[𝓝[Ω] z₀] f := by
      filter_upwards [self_mem_nhdsWithin, hE_nhds] with z hzΩ hzE using (hfh ⟨hzΩ, hzE⟩).symm
    have hdiff : DifferentiableWithinAt ℂ f Ω z₀ :=
      (hf z₀ ⟨hz₀, hz₀E⟩).mono_of_mem_nhdsWithin
        (by rw [Set.sdiff_eq]; exact inter_mem self_mem_nhdsWithin hE_nhds)
    exact hdiff.congr_of_eventuallyEq hev (hfh ⟨hz₀, hz₀E⟩).symm

/-- **Removable singularities across a discrete set.** Let `s ⊆ ℂ` be open and let `S` have no
accumulation point in `s`. A function complex differentiable on `s \ S` and bounded off `S` near
every point of `s ∩ S` agrees on `s \ S` with a function complex differentiable on `s`. -/
theorem exists_differentiableOn_eqOn_sdiff_of_bddAbove
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {s S : Set ℂ} (hs : IsOpen s)
    (hS : Sᶜ ∈ codiscreteWithin s) (hf : DifferentiableOn ℂ f (s \ S))
    (hb : ∀ z ∈ s ∩ S, ∃ t ∈ 𝓝 z, BddAbove (norm ∘ f '' (t \ S))) :
    ∃ g : ℂ → F, DifferentiableOn ℂ g s ∧ EqOn g f (s \ S) := by
  suffices hg : ∀ z ∈ s ∩ S, ∃ g : ℂ → F, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g by
    obtain ⟨g, hg, hfg⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE hS hf hg
    exact ⟨g, hg, hfg.symm⟩
  intro z hz
  -- Near `z`, all other points lie in `s \ S`, so `f` extends across `z` by its limit there.
  obtain ⟨t, ht, htb⟩ := hb z hz
  have hcod := mem_codiscreteWithin_iff_forall_mem_nhdsWithin.mp hS z hz.1
  rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz.1))] at hcod
  set N := insert z (t ∩ (s \ S))
  have hmem : N ∈ 𝓝 z := insert_mem_nhds_iff.2 (inter_mem (mem_nhdsWithin_of_mem_nhds ht)
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz.1)) hcod))
  have hsub : N \ {z} ⊆ t ∩ (s \ S) := fun y hy ↦ (mem_insert_iff.1 hy.1).resolve_left hy.2
  have hsubt : t ∩ (s \ S) ⊆ t \ S := fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hd := differentiableOn_update_limUnder_of_bddAbove hmem
    (hf.mono (hsub.trans inter_subset_right)) (htb.mono (image_mono (hsub.trans hsubt)))
  exact ⟨_, hd.analyticAt hmem,
    eventually_mem_nhdsWithin.mono fun y hy ↦ (update_of_ne hy _ _).symm⟩

/-- **Liouville rigidity across a finite set of removable singularities.** If `r : ℂ → F` is
complex-differentiable off a finite set `S`, agrees on `𝓝[≠] c` with a function analytic at `c`
for every `c ∈ S`, and tends to `l` along `cocompact ℂ`, then `r z = l` for all `z ∉ S`. -/
theorem eqOn_const_of_differentiableOn_compl_finite_tendsto
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S : Set ℂ} (hS : S.Finite) {r : ℂ → F} {l : F}
    (hr : DifferentiableOn ℂ r Sᶜ)
    (hext : ∀ c ∈ S, ∃ h : ℂ → F, AnalyticAt ℂ h c ∧ r =ᶠ[𝓝[≠] c] h)
    (htend : Tendsto r (cocompact ℂ) (𝓝 l)) : EqOn r (fun _ ↦ l) Sᶜ := by
  obtain ⟨r_ent, hr_ent, hr_eq⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    (Ω := univ) (compl_finite_mem_codiscreteWithin hS)
    (by rwa [← Set.compl_eq_univ_sdiff]) (by simpa only [Set.univ_inter] using hext)
  have hr_eq' : EqOn r r_ent Sᶜ := by rwa [Set.compl_eq_univ_sdiff]
  have hlim : Tendsto r_ent (cocompact ℂ) (𝓝 l) :=
    htend.congr' (Eventually.mono hS.isCompact.compl_mem_cocompact fun z hz ↦ hr_eq' hz)
  intro z hz
  rw [hr_eq' hz]
  exact (differentiableOn_univ.mp hr_ent).apply_eq_of_tendsto_cocompact z hlim

end TauCeti
