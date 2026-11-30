/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Analysis.Contour.Residue.LogDeriv
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Change of variables for residues

If `φ` is analytic at `p` with `φ'(p) ≠ 0` (a local biholomorphism at `p`), then for every `f`
the residue of the pulled-back function `(f ∘ φ) · φ'` at `p` equals the residue of `f` at `φ p`:
`Res_p ((f ∘ φ) · φ') = Res_{φ p} f`. In the language of differentials, the residue of the
`1`-form `f(w) dw` at an isolated singularity does not depend on the holomorphic coordinate `w` used
to compute it, which is what makes the residue of a `1`-form on a Riemann surface well defined.

More generally, if `φ` is merely analytic at `p`, with `φ − φ p` vanishing to some order `m`, then
`Res_p ((f ∘ φ) · φ') = m · Res_{φ p} f` for every `f`. This is the local form of the statement that
pullback along a holomorphic map multiplies residues by the local multiplicity. When `f` has an
isolated singularity at `φ p` (removable, a pole or essential) and `φ` is not constant near `p`,
`φ` maps a small circle about `p` to a closed curve winding `m` times about `φ p`, its winding
number being the residue `m` of the logarithmic derivative `φ' / (φ − φ p)`, and the residue
theorem along that curve gives `m · Res_{φ p} f`.

## Main results

* `TauCeti.Contour.residue_deriv_eq_zero`: `Res_p g' = 0` for every `g`: exact differentials have
  no residue.
* `TauCeti.Contour.residue_deriv_div_sub_pow_of_analyticOrderAt_eq`: if `φ − φ p` vanishes to
  order `m` at `p`, then `Res_p (φ' / (φ − φ p) ^ (k + 1))` is `m` for `k = 0` and `0` otherwise.
* `TauCeti.Contour.residue_deriv_div_sub_pow`: `Res_p (φ' / (φ − φ p) ^ (k + 1))` is `1` for
  `k = 0` and `0` otherwise, the pull-back of `TauCeti.Contour.residue_const_div_sub_pow`.
* `TauCeti.Contour.residue_comp_mul_deriv_eq_analyticOrderNatAt_mul`: the branched
  change-of-variables formula `Res_p ((f ∘ φ) · φ') = m · Res_{φ p} f`.
* `TauCeti.Contour.residue_comp_mul_deriv`: the change-of-variables formula
  `Res_p ((f ∘ φ) · φ') = Res_{φ p} f`, the case `m = 1`.
* `TauCeti.Contour.residue_comp_add_const`, `TauCeti.Contour.residue_comp_const_mul`: the
  translation and dilation special cases.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §9, where the residue of a
  meromorphic differential is defined chart by chart and shown to be independent of the chart.
-/

public section

open Filter Topology Metric Set

open scoped Real Interval

namespace TauCeti.Contour

/-- **Exact differentials have no residue.** For every `g : ℂ → E`, the residue of its derivative
`g'` at `z₀` vanishes. No hypothesis on `g` is needed: if `g'` is not differentiable on any
punctured neighbourhood of `z₀`, the residue is the junk value `0`; otherwise either `g'` vanishes
near `z₀`, or `g`, which is differentiable wherever `g' ≠ 0`, is differentiable on small circles
about `z₀` avoiding the isolated zeros of `g'`, and `∮ g' = 0` around them. -/
@[simp]
theorem residue_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ → E)
    (z₀ : ℂ) : residue (deriv g) z₀ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact residue_of_not_completeSpace hE _ _
  by_cases hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ (deriv g) z
  swap
  · exact residue_of_not_eventually_differentiableAt hd
  -- `g'` is analytic on a punctured disc about `z₀`, which is connected.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hd)
  have hV : IsOpen (ball z₀ ε \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hgV : DifferentiableOn ℂ (deriv g) (ball z₀ ε \ {z₀}) :=
    fun z hz ↦ (hball hz.1 hz.2).differentiableWithinAt
  rcases (hgV.analyticOnNhd hV).eqOn_zero_or_eventually_ne_zero_of_preconnected
    (isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) z₀ hε).isPreconnected
    with h0 | hne
  · -- Either `g'` vanishes on the punctured disc,
    rw [residue_congr_nhdsNE (show deriv g =ᶠ[𝓝[≠] z₀] fun _ ↦ (0 : E) from
      eventually_of_mem (sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ hε) _) fun z hz ↦ h0 hz)]
    exact residue_eq_zero_of_analyticAt analyticAt_const
  -- or its zeros there are isolated, and only finitely many lie in the closed annulus
  -- `ε / 4 ≤ |z - z₀| ≤ ε / 2`: some circle `|z - z₀| = r` in it avoids them all.
  have hKV : closedBall z₀ (ε / 2) \ ball z₀ (ε / 4) ⊆ ball z₀ ε \ {z₀} := fun z hz ↦
    ⟨(mem_closedBall.1 hz.1).trans_lt (half_lt_self hε), fun h ↦ hz.2 (by
      rw [mem_singleton_iff.1 h]
      exact mem_ball_self (by positivity))⟩
  have hK : IsCompact (closedBall z₀ (ε / 2) \ ball z₀ (ε / 4)) :=
    (isCompact_closedBall z₀ (ε / 2)).diff isOpen_ball
  have hfin := hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hKV hne)
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ :=
    ((Ioo_infinite (by linarith : ε / 4 < ε / 2)).sdiff (hfin.image (dist · z₀))).nonempty
  have hr₀ : 0 < r := (by positivity : (0 : ℝ) < ε / 4).trans hr₁
  -- On that circle `g'` has no zero, so `g` is differentiable there.
  have hsph : ∀ z ∈ sphere z₀ r, HasDerivWithinAt g (deriv g z) (sphere z₀ r) z := by
    intro z hz
    have hzr : dist z z₀ = r := mem_sphere.1 hz
    have hz₀ : deriv g z ≠ 0 := fun h0 ↦ hr ⟨z, ⟨⟨mem_closedBall.2 (hzr.trans_le hr₂.le),
      fun h ↦ by linarith [mem_ball.1 h]⟩, fun h ↦ h h0⟩, hzr⟩
    exact (differentiableAt_of_deriv_ne_zero hz₀).hasDerivAt.hasDerivWithinAt
  rw [residue_eq_circleIntegral hr₀ (hgV.mono fun z hz ↦
      ⟨(mem_closedBall.1 hz.1).trans_lt (hr₂.trans (half_lt_self hε)), hz.2⟩),
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr₀.le hsph, smul_zero]

/-- **Residue of a pulled-back Laurent monomial along a branched map.** If `φ` is analytic at `p`
and `φ − φ p` vanishes to finite order `m` at `p`, then `φ' / (φ − φ p) ^ (k + 1)`, the pull-back
along `φ` of the form `dw / (w − φ p) ^ (k + 1)`, has residue `m` at `p` for `k = 0` and `0` for
`k ≥ 1`. In the local normal form `φ = φ p + z ^ m` the `k = 0` form is `m · dz / z`. -/
theorem residue_deriv_div_sub_pow_of_analyticOrderAt_eq {φ : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hφ : AnalyticAt ℂ φ p) (hm : analyticOrderAt (fun z ↦ φ z - φ p) p = m) (k : ℕ) :
    residue (fun z ↦ deriv φ z / (φ z - φ p) ^ (k + 1)) p = if k = 0 then (m : ℂ) else 0 := by
  have hsub : AnalyticAt ℂ (fun z ↦ φ z - φ p) p := hφ.sub analyticAt_const
  rcases k with _ | k
  · -- `φ' / (φ − φ p)` is the logarithmic derivative of `φ − φ p`, which vanishes to order `m`.
    have hlog : (fun z ↦ deriv φ z / (φ z - φ p) ^ (0 + 1)) = logDeriv (fun z ↦ φ z - φ p) := by
      ext z
      simp [logDeriv_apply]
    have hord : meromorphicOrderAt (fun z ↦ φ z - φ p) p = ((m : ℤ) : WithTop ℤ) := by
      rw [hsub.meromorphicOrderAt_eq, hm]
      simp
    rw [hlog, residue_logDeriv_eq_meromorphicOrderAt hsub.meromorphicAt hord]
    simp
  · -- `φ − φ p` has isolated zeros, and off them `φ' / (φ − φ p) ^ (k + 2)` is the derivative of
    -- `−(k + 1)⁻¹ · ((φ − φ p) ^ (k + 1))⁻¹`.
    have hnc : ¬ EventuallyConst φ (𝓝 p) := by
      rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hm]
      exact ENat.natCast_ne_top m
    have hne : ∀ᶠ z in 𝓝[≠] p, φ z - φ p ≠ 0 :=
      (Tendsto.eventually (hφ.map_nhdsNE hnc) self_mem_nhdsWithin).mono fun _ hz ↦ sub_ne_zero.2 hz
    set G : ℂ → ℂ := fun z ↦ -((k : ℂ) + 1)⁻¹ * ((φ z - φ p) ^ (k + 1))⁻¹
    have heq : (fun z ↦ deriv φ z / (φ z - φ p) ^ (k + 1 + 1)) =ᶠ[𝓝[≠] p] deriv G := by
      filter_upwards [hne, nhdsWithin_le_nhds hφ.eventually_analyticAt] with z hsub hφz
      rw [(((hφz.differentiableAt.hasDerivAt.sub_const (φ p)).fun_pow (k + 1)).fun_inv
        (pow_ne_zero _ hsub)).const_mul _ |>.deriv]
      simp only [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    rw [residue_congr_nhdsNE heq, residue_deriv_eq_zero]
    simp

/-- **Residue of a pulled-back Laurent monomial.** If `φ` is analytic at `p` with `φ'(p) ≠ 0`,
then `φ' / (φ − φ p) ^ (k + 1)`, the pull-back along `φ` of the form `dw / (w − φ p) ^ (k + 1)`,
has residue `1` at `p` for `k = 0` and `0` for `k ≥ 1`. For `φ = id` this is
`TauCeti.Contour.residue_const_div_sub_pow` with coefficient `1`. -/
@[simp]
theorem residue_deriv_div_sub_pow {φ : ℂ → ℂ} {p : ℂ} (hφ : AnalyticAt ℂ φ p)
    (hφ' : deriv φ p ≠ 0) (k : ℕ) :
    residue (fun z ↦ deriv φ z / (φ z - φ p) ^ (k + 1)) p = if k = 0 then 1 else 0 := by
  simpa using residue_deriv_div_sub_pow_of_analyticOrderAt_eq hφ (m := 1)
    (by simpa using hφ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hφ') k

/-- The branched change of variables on a disc. Let `f` be differentiable on the punctured disc of
radius `R` about `φ p`, and let `φ`, with `φ − φ p` vanishing to order `m` at `p`, be analytic at
every point of a punctured closed disc of radius `r` about `p`, map it into the disc of radius `R`
and miss `φ p` there. Then `Res_p ((f ∘ φ) · φ') = m · Res_{φ p} f`: the image `Γ = φ ∘ C(p, r)` of
the circle of radius `r` winds `m` times about `φ p`, and the residue theorem along `Γ` gives the
formula. -/
private theorem residue_comp_mul_deriv_eq_mul_of_closedBall {f φ : ℂ → ℂ} {p : ℂ} {m : ℕ} {R r : ℝ}
    (hφ : AnalyticAt ℂ φ p) (hm : analyticOrderAt (fun z ↦ φ z - φ p) p = m)
    (hfR : ∀ ⦃w⦄, dist w (φ p) < R → w ∈ ({φ p}ᶜ : Set ℂ) → DifferentiableAt ℂ f w) (hr : 0 < r)
    (hP : ∀ z ∈ closedBall p r \ {p},
      (AnalyticAt ℂ φ z ∧ φ z ∈ ball (φ p) R) ∧ φ z ∈ ({φ p}ᶜ : Set ℂ)) :
    residue (fun z ↦ f (φ z) * deriv φ z) p = m * residue f (φ p) := by
  have hsph : ∀ z ∈ sphere p r, z ∈ closedBall p r \ {p} :=
    fun z hz ↦ ⟨sphere_subset_closedBall hz, ne_of_mem_sphere hz hr.ne'⟩
  have hcirc : ∀ θ, circleMap p r θ ∈ closedBall p r \ {p} :=
    fun θ ↦ hsph _ (circleMap_mem_sphere p hr.le θ)
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp (hP _ (hcirc 0)).1.2)
  have hφd : ∀ z ∈ sphere p r, DifferentiableAt ℂ φ z :=
    fun z hz ↦ (hP z (hsph z hz)).1.1.differentiableAt
  -- Pulling a circle integral back along `φ` gives the contour integral along `φ ∘ C(p, r)`.
  have hpull (F : ℂ → ℂ) : ∮ z in C(p, r), F (φ z) * deriv φ z =
      ∫ θ in 0..2 * π, deriv (φ ∘ circleMap p r) θ • F ((φ ∘ circleMap p r) θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h : HasDerivAt (φ ∘ circleMap p r)
        (deriv φ (circleMap p r θ) * (circleMap 0 r θ * Complex.I)) θ :=
      (hφd _ (circleMap_mem_sphere p hr.le θ)).hasDerivAt.comp θ (hasDerivAt_circleMap p r θ)
    simp only [h.deriv, deriv_circleMap, Function.comp_apply, smul_eq_mul]
    ring
  -- The image `Γ = φ ∘ C(p, r)` is a closed absolutely continuous curve in the punctured disc.
  have hΓ : AbsolutelyContinuousOnInterval (φ ∘ circleMap p r) 0 (2 * π) :=
    (absolutelyContinuousOnInterval_circleMap p r 0 (2 * π)).comp_of_contDiffAt <| by
      rintro _ ⟨θ, -, rfl⟩
      exact ((hP _ (hcirc θ)).1.1.contDiffAt (n := 1)).restrict_scalars ℝ
  have hΓU : ∀ θ ∈ uIcc 0 (2 * π), (φ ∘ circleMap p r) θ ∈ ball (φ p) R :=
    fun θ _ ↦ (hP _ (hcirc θ)).1.2
  have hclosed : (φ ∘ circleMap p r) 0 = (φ ∘ circleMap p r) (2 * π) :=
    congrArg φ (periodic_circleMap p r).eq.symm
  -- The residue theorem along `Γ`, about its only singularity `φ p`.
  have hres := classicalResidueTheorem_nullHomologous (S := {φ p}) (f := f) isOpen_ball
    (fun w hw ↦ (hfR hw.1 (by simpa using hw.2)).differentiableWithinAt) hΓ hΓU hclosed
    (fun θ _ h ↦ (hP _ (hcirc θ)).2 (by simpa using h))
    (hΓ.isNullHomologous_of_starConvex ((convex_ball _ _).starConvex (mem_ball_self hR))
      hclosed hΓU)
  -- `Γ` winds `m` times about `φ p`: its winding number is `Res_p (φ' / (φ − φ p)) = m`.
  have hwind : windingNumber (φ ∘ circleMap p r) 0 (2 * π) (φ p) = m := by
    have hk := residue_eq_circleIntegral (f := fun z ↦ deriv φ z / (φ z - φ p) ^ (0 + 1)) hr
      fun z hz ↦
      ((hP z hz).1.1.deriv.differentiableAt.div (((hP z hz).1.1.differentiableAt.sub_const
        (φ p)).pow (0 + 1)) (pow_ne_zero _ (sub_ne_zero.2 (hP z hz).2))).differentiableWithinAt
    rw [residue_deriv_div_sub_pow_of_analyticOrderAt_eq hφ hm 0, ite_eq_left rfl] at hk
    simp only [zero_add, pow_one, div_eq_inv_mul] at hk
    rw [hΓ.windingNumber_eq_integral fun ⟨θ, _, h⟩ ↦ (hP _ (hcirc θ)).2 h, hk,
      hpull fun w ↦ (w - φ p)⁻¹, smul_eq_mul]
    simp only [smul_eq_mul, mul_comm]
  rw [residue_eq_circleIntegral (f := fun z ↦ f (φ z) * deriv φ z) hr fun z hz ↦
      (((hfR (hP z hz).1.2 (hP z hz).2).comp z (hP z hz).1.1.differentiableAt).mul
        (hP z hz).1.1.deriv.differentiableAt).differentiableWithinAt,
    hpull f, hres, Finset.sum_singleton, hwind,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero, smul_eq_mul]

/-- If `φ` is analytic at `z` with `φ' z ≠ 0` and the pull-back `(f ∘ φ) · φ'` is differentiable
at `z`, then `f` is differentiable at `φ z`: near `φ z`, `f` is the pull-back composed with the
local inverse `ψ` of `φ`, divided by `φ' ∘ ψ`. -/
private theorem differentiableAt_of_differentiableAt_comp_mul_deriv {f φ : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) (hφ' : deriv φ z ≠ 0)
    (hf : DifferentiableAt ℂ (fun z ↦ f (φ z) * deriv φ z) z) : DifferentiableAt ℂ f (φ z) := by
  set ψ := hφ.hasStrictDerivAt.localInverse _ _ _ hφ'
  have hψ : AnalyticAt ℂ ψ (φ z) := hφ.analyticAt_localInverse hφ'
  have hψz : ψ (φ z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ w in 𝓝 (φ z), φ (ψ w) = w := HasStrictDerivAt.eventually_right_inverse ..
  have hfψ : DifferentiableAt ℂ (fun z ↦ f (φ z) * deriv φ z) (ψ (φ z)) := by rwa [hψz]
  have hdψ : DifferentiableAt ℂ (deriv φ) (ψ (φ z)) := by
    rw [hψz]
    exact hφ.deriv.differentiableAt
  have hψ' : deriv φ (ψ (φ z)) ≠ 0 := by rwa [hψz]
  have hne : ∀ᶠ w in 𝓝 (φ z), deriv φ (ψ w) ≠ 0 :=
    (hdψ.continuousAt.comp hψ.continuousAt).eventually_ne hψ'
  -- Near `φ z`, `f` is the pull-back along `ψ` divided by `φ' ∘ ψ`.
  have heq : f =ᶠ[𝓝 (φ z)] fun w ↦ f (φ (ψ w)) * deriv φ (ψ w) / deriv φ (ψ w) := by
    filter_upwards [hright, hne] with w hw hw'
    rw [mul_div_cancel_right₀ _ hw', hw]
  exact ((hfψ.comp (φ z) hψ.differentiableAt).div (hdψ.comp (φ z) hψ.differentiableAt)
    hψ').congr_of_eventuallyEq heq

/-- If `φ` is analytic and not constant near `p`, and `f` is not differentiable on any punctured
neighbourhood of `φ p`, then the residue of `(f ∘ φ) · φ'` at `p` is `0`: either `φ' = 0` near `p`,
or `(f ∘ φ) · φ'` is not differentiable on any punctured neighbourhood of `p`, since `φ` maps every
neighbourhood of `p` onto one of `φ p` and is a local biholomorphism at the points `z ≠ p` near `p`.
-/
private theorem residue_comp_mul_deriv_eq_zero {f φ : ℂ → ℂ} {p : ℂ} (hφ : AnalyticAt ℂ φ p)
    (hnc : ¬ EventuallyConst φ (𝓝 p)) (hf : ¬ ∀ᶠ w in 𝓝[≠] φ p, DifferentiableAt ℂ f w) :
    residue (fun z ↦ f (φ z) * deriv φ z) p = 0 := by
  rcases hφ.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hφ'
  · have hzero : (fun z ↦ f (φ z) * deriv φ z) =ᶠ[𝓝[≠] p] fun _ ↦ (0 : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds h0] with z hz
      simp [hz]
    rw [residue_congr_nhdsNE hzero]
    exact residue_eq_zero_of_analyticAt analyticAt_const
  refine residue_of_not_eventually_differentiableAt fun hg ↦ hf ?_
  have hopen : 𝓝 (φ p) ≤ map φ (𝓝 p) :=
    hφ.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h ↦
      hnc (eventuallyConst_iff_exists_eventuallyEq.2 ⟨_, h⟩)
  have hgood : ∀ᶠ z in 𝓝 p, z ≠ p → (AnalyticAt ℂ φ z ∧ deriv φ z ≠ 0) ∧
      DifferentiableAt ℂ (fun z ↦ f (φ z) * deriv φ z) z := by
    filter_upwards [hφ.eventually_analyticAt, eventually_nhdsWithin_iff.1 hφ',
      eventually_nhdsWithin_iff.1 hg] with z h₁ h₂ h₃ hz
    exact ⟨⟨h₁, h₂ hz⟩, h₃ hz⟩
  -- Each `w ≠ φ p` near `φ p` is `φ z` for some such `z ≠ p`.
  filter_upwards [nhdsWithin_le_nhds (hopen (image_mem_map hgood)), self_mem_nhdsWithin]
    with w ⟨z, hz, hzw⟩ hw
  subst hzw
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz fun h ↦ hw (congrArg φ h)
  exact differentiableAt_of_differentiableAt_comp_mul_deriv h₁ h₂ h₃

/-- **Change of variables for residues along a branched map.** If `φ` is analytic at `p`, then for
every `f : ℂ → ℂ` the residue of `(f ∘ φ) · φ'` at `p` is the residue of `f` at `φ p` multiplied by
the order `m` of vanishing of `φ − φ p` at `p`:
`Res_p ((f ∘ φ) · φ') = m · Res_{φ p} f`.
If `φ` is constant near `p`, then `analyticOrderNatAt` takes the value `0`, and so does the residue,
since `φ' = 0` near `p`. If `f` is not differentiable on any punctured neighbourhood of `φ p`, then
neither is `(f ∘ φ) · φ'` on one of `p`, unless `φ' = 0` near `p`, and both sides are `0`. -/
theorem residue_comp_mul_deriv_eq_analyticOrderNatAt_mul {f φ : ℂ → ℂ} {p : ℂ}
    (hφ : AnalyticAt ℂ φ p) :
    residue (fun z ↦ f (φ z) * deriv φ z) p =
      analyticOrderNatAt (fun z ↦ φ z - φ p) p * residue f (φ p) := by
  generalize hm' : analyticOrderAt (fun z ↦ φ z - φ p) p = r
  cases r with
  | top =>
    -- `φ` is constant near `p`, so `φ'` and the pulled-back function vanish near `p`.
    have hc : φ =ᶠ[𝓝 p] fun _ ↦ φ p := by
      filter_upwards [analyticOrderAt_eq_top.1 hm'] with z hz
      exact sub_eq_zero.1 hz
    have hzero : (fun z ↦ f (φ z) * deriv φ z) =ᶠ[𝓝[≠] p] fun _ ↦ (0 : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds hc.deriv] with z hz
      simp [hz]
    rw [residue_congr_nhdsNE hzero, residue_eq_zero_of_analyticAt analyticAt_const,
      analyticOrderNatAt, hm']
    simp
  | coe m =>
  have hnc : ¬ EventuallyConst φ (𝓝 p) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hm']
    exact ENat.natCast_ne_top m
  rw [analyticOrderNatAt, hm', ENat.toNat_natCast]
  by_cases hf : ∀ᶠ w in 𝓝[≠] φ p, DifferentiableAt ℂ f w
  · -- `f` is differentiable on a punctured disc of radius `R` about `φ p`; on a punctured closed
    -- disc of radius `ρ / 2` about `p`, `φ` is analytic, maps into that disc and misses `φ p`.
    obtain ⟨R, hR, hfR⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
    obtain ⟨ρ, hρ, hρP⟩ := Metric.mem_nhdsWithin_iff.1 (((hφ.eventually_analyticAt.and
      (hφ.continuousAt.eventually_mem (ball_mem_nhds _ hR))).filter_mono nhdsWithin_le_nhds).and
      (Tendsto.eventually (hφ.map_nhdsNE hnc) self_mem_nhdsWithin))
    exact residue_comp_mul_deriv_eq_mul_of_closedBall hφ hm' hfR (half_pos hρ) fun z hz ↦
      hρP ⟨(mem_closedBall.1 hz.1).trans_lt (half_lt_self hρ), hz.2⟩
  -- Otherwise both residues are `0`.
  rw [residue_of_not_eventually_differentiableAt hf, mul_zero]
  exact residue_comp_mul_deriv_eq_zero hφ hnc hf

/-- **Change of variables for residues.** If `φ` is analytic at `p` with `φ'(p) ≠ 0`, then for
every `f : ℂ → ℂ` the residue of `(f ∘ φ) · φ'` at `p` is the residue of `f` at `φ p`. Equivalently,
the residue of the `1`-form `f(w) dw` at an isolated singularity is independent of the local
coordinate. This is the case `m = 1` of `residue_comp_mul_deriv_eq_analyticOrderNatAt_mul`. -/
theorem residue_comp_mul_deriv {f φ : ℂ → ℂ} {p : ℂ} (hφ : AnalyticAt ℂ φ p)
    (hφ' : deriv φ p ≠ 0) :
    residue (fun z ↦ f (φ z) * deriv φ z) p = residue f (φ p) := by
  rw [residue_comp_mul_deriv_eq_analyticOrderNatAt_mul hφ, analyticOrderNatAt,
    hφ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hφ']
  simp

/-- **Translation invariance of the residue.** The residue of `z ↦ f (z + c)` at `p` is the residue
of `f` at `p + c`. -/
@[simp]
theorem residue_comp_add_const (f : ℂ → ℂ) (c p : ℂ) :
    residue (fun z ↦ f (z + c)) p = residue f (p + c) := by
  simpa using residue_comp_mul_deriv (f := f) (φ := fun z ↦ z + c) (p := p) (by fun_prop)
    (by simp)

/-- **Scaling of the residue under dilation.** The residue of `z ↦ f (c * z)` at `p` is `c⁻¹` times
the residue of `f` at `c * p`. For `c = 0` both sides vanish: the left side is the residue of a
constant function, and `0⁻¹ = 0`. -/
@[simp]
theorem residue_comp_const_mul (f : ℂ → ℂ) (c p : ℂ) :
    residue (fun z ↦ f (c * z)) p = c⁻¹ * residue f (c * p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using residue_eq_zero_of_analyticAt (f := fun _ : ℂ ↦ f 0) (z₀ := p) analyticAt_const
  have h : residue (fun z ↦ c * f (c * z)) p = residue f (c * p) := by
    simpa [mul_comm _ c] using residue_comp_mul_deriv (f := f) (φ := fun z ↦ c * z) (p := p)
      (by fun_prop) (by simpa using hc)
  rw [residue_const_mul] at h
  rw [← h, inv_mul_cancel_left₀ hc]

end TauCeti.Contour

end
