/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.OperatorNorm

/-!
# The integrated maximum principle on the cylinder

Write `w = s + i t` for the coordinate of `ℂ`, and `∂ₛ F = dF(1)`, `∂ₜ F = dF(i)` for the partial
derivatives of a function `F : ℂ → ℝ`. Let `G : ℂ → ℝ` be a `C¹` function, periodic under
`w ↦ w + i`, and `θ = θₛ ds + θₜ dt` a `C¹` one-form on the plane, with `θₛ` also periodic. Suppose
that

* the curl `dθ = (∂ₛ θₜ - ∂ₜ θₛ) ds ∧ dt` is nonnegative wherever `G > a`;
* on the band `a < G < b`, the form is `θ = -∂ₜ G ds + (∂ₛ G + Ψ(G)) dt` for a continuous function
  `Ψ`;
* `G ≤ a` on the two ends `|ℜ w| ≥ S` of the cylinder.

Then `G ≤ a` everywhere (`TauCeti.le_of_curl_nonneg_of_le_cylinder_ends`).

This is the analytic core of the integrated maximum principle of Abouzaid and Seidel (their Lemma
7.2). For a solution `u` of Floer's equation `∂ₜ u = J ∂ₛ u + X_K(u)` in an exact symplectic
manifold `(M, dα)`, the form is `θ = u^*α + K(u) dt`, whose curl is the energy density
`dα(∂ₛ u, J ∂ₛ u) ≥ 0`, and `G = ρ ∘ u` for a function `ρ` near whose levels `a < ρ < b` the
almost complex structure is of contact type and the Hamiltonian is a function `h(ρ)` of `ρ`; there
`Ψ(x) = h(x) - x h'(x)`. Nothing is assumed about `θ` beyond the curl where `G ≥ b`: the band
`a < G < b` is a wall that the solution cannot cross, whatever the Hamiltonian does behind it. The
pointwise maximum principle
(`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`) needs the
Hamiltonian to be radial on all of `{ρ > a}`.

The proof integrates `ψ(G) dθ` over a fundamental domain `[-S, S] × [c, c + 1]` of the cylinder,
for a `C¹` function `ψ ≥ 0` vanishing on `(-∞, a']` whose derivative `φ = ψ'` is a bump supported
in `[a', b'] ⊆ (a, b)`. By Stokes' theorem (Mathlib's divergence theorem on a rectangle) and the
periodicity, the integral of `d(ψ(G) θ - Φ(G) dt)` vanishes, where `Φ' = φ Ψ`. On the band,
`dG ∧ θ = |∇G|² ds ∧ dt + Ψ(G) dG ∧ dt`, so

`∫ ψ(G) dθ + ∫ φ(G) |∇G|² = 0`.

Both integrands are nonnegative, so `∇G` vanishes wherever `a' < G < b'`. Since `a' < b'` are
arbitrary, `G` is locally constant on `{a < G < b}`, and a connectedness argument shows that `G`
never enters the band, hence never exceeds `a`.

## Main results

* `TauCeti.le_of_curl_nonneg_of_le_cylinder_ends`: the integrated maximum principle.

## References

* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2.
-/

public section

noncomputable section

open Complex Set MeasureTheory Function

namespace TauCeti

/-! ### The cutoff functions -/

/-- The tent function on `[a', b']`: `x ↦ max 0 (min (x - a') (b' - x))`. -/
private def tent (a' b' x : ℝ) : ℝ :=
  max 0 (min (x - a') (b' - x))

private theorem continuous_tent (a' b' : ℝ) : Continuous (tent a' b') := by
  unfold tent
  fun_prop

private theorem tent_nonneg (a' b' x : ℝ) : 0 ≤ tent a' b' x :=
  le_max_left _ _

private theorem tent_eq_zero_of_le {a' b' x : ℝ} (h : x ≤ a') : tent a' b' x = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

private theorem mem_Ioo_of_tent_ne_zero {a' b' x : ℝ} (h : tent a' b' x ≠ 0) :
    a' < x ∧ x < b' := by
  by_contra hx
  apply h
  rcases not_and_or.mp hx with hx | hx
  · exact tent_eq_zero_of_le (not_lt.mp hx)
  · exact max_eq_left ((min_le_right _ _).trans (by linarith [not_lt.mp hx]))

private theorem tent_pos {a' b' x : ℝ} (h₁ : a' < x) (h₂ : x < b') : 0 < tent a' b' x :=
  lt_max_of_lt_right (lt_min (by linarith) (by linarith))

/-- The primitive `x ↦ ∫_{a'}^x f` of a function vanishing on `(-∞, a']` vanishes there too. -/
private theorem primitive_eq_zero {f : ℝ → ℝ} {a' x : ℝ} (hf : ∀ τ ≤ a', f τ = 0)
    (hx : x ≤ a') : ∫ τ in a'..x, f τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_]
  · simp
  · rw [uIcc_of_ge hx] at hτ
    exact hf τ hτ.2

/-- The primitive of a continuous function is `C¹`. -/
private theorem contDiff_primitive {f : ℝ → ℝ} (hf : Continuous f) (a' : ℝ) :
    ContDiff ℝ 1 (fun y ↦ ∫ τ in a'..y, f τ) := by
  simpa using intervalIntegral.contDiff_primitive_of_contDiff (n := 0) (contDiff_zero.2 hf) a'

/-! ### The coordinates `(s, t)` of the plane -/

/-- The real coordinates `(s, t) ↦ s + t i` of the plane, as a continuous linear map. -/
private abbrev planeCoord : ℝ × ℝ →L[ℝ] ℂ :=
  (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

private theorem planeCoord_apply (p : ℝ × ℝ) : planeCoord p = p.1 + p.2 * I :=
  equivRealProdCLM_symm_apply p

private theorem planeCoord_one_zero : planeCoord (1, 0) = 1 := by
  simp [planeCoord_apply]

private theorem planeCoord_zero_one : planeCoord (0, 1) = I := by
  simp [planeCoord_apply]

/-- The derivative of a function on `ℂ` read in the coordinates `(s, t)`. -/
private theorem hasFDerivAt_comp_planeCoord {F : ℂ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (planeCoord p)) :
    HasFDerivAt (F ∘ planeCoord) ((fderiv ℝ F (planeCoord p)).comp planeCoord) p :=
  hF.hasFDerivAt.comp p planeCoord.hasFDerivAt

/-! ### The integral identity -/

variable {G θs θt : ℂ → ℝ} {Ψ : ℝ → ℝ} {a b : ℝ}

/-- The integrand `φ(G) |∇G|² + ψ(G) (∂ₛ θₜ - ∂ₜ θₛ)` of the integral identity, for the tent `φ` on
`[a', b']` and its primitive `ψ`. -/
private def imIntegrand (G θs θt : ℂ → ℝ) (a' b' : ℝ) (w : ℂ) : ℝ :=
  tent a' b' (G w) * (fderiv ℝ G w 1 ^ 2 + fderiv ℝ G w I ^ 2) +
    (∫ τ in a'..G w, tent a' b' τ) * (fderiv ℝ θt w 1 - fderiv ℝ θs w I)

private theorem continuous_imIntegrand (hG : ContDiff ℝ 1 G) (hθs : ContDiff ℝ 1 θs)
    (hθt : ContDiff ℝ 1 θt) (a' b' : ℝ) : Continuous (imIntegrand G θs θt a' b') := by
  have hdG := hG.continuous_fderiv one_ne_zero
  have hdθs := hθs.continuous_fderiv one_ne_zero
  have hdθt := hθt.continuous_fderiv one_ne_zero
  have hψ := (contDiff_primitive (continuous_tent a' b') a').continuous
  unfold imIntegrand
  exact (((continuous_tent a' b').comp hG.continuous).mul
    (((hdG.clm_apply continuous_const).pow 2).add ((hdG.clm_apply continuous_const).pow 2))).add
    ((hψ.comp hG.continuous).mul
      ((hdθt.clm_apply continuous_const).sub (hdθs.clm_apply continuous_const)))

/-- The integrand is nonnegative when the curl is nonnegative where `G > a ≤ a'`. -/
private theorem imIntegrand_nonneg {a' b' : ℝ} (ha' : a ≤ a')
    (hcurl : ∀ w, a < G w → 0 ≤ fderiv ℝ θt w 1 - fderiv ℝ θs w I) (w : ℂ) :
    0 ≤ imIntegrand G θs θt a' b' w := by
  unfold imIntegrand
  refine add_nonneg (mul_nonneg (tent_nonneg _ _ _) (by positivity)) ?_
  rcases le_or_gt (G w) a' with h | h
  · rw [primitive_eq_zero (fun τ hτ ↦ tent_eq_zero_of_le hτ) h, zero_mul]
  · exact mul_nonneg (intervalIntegral.integral_nonneg h.le fun τ _ ↦ tent_nonneg _ _ _)
      (hcurl w (by linarith))

/-- The flux `ψ(G) θₜ - Φ(G)` in the direction `s`, for the primitive `ψ` of the tent on `[a', b']`
and the primitive `Φ` of the tent times `Ψ`. -/
private def imFluxS (G θt : ℂ → ℝ) (Ψ : ℝ → ℝ) (a' b' : ℝ) (w : ℂ) : ℝ :=
  (∫ τ in a'..G w, tent a' b' τ) * θt w - ∫ τ in a'..G w, tent a' b' τ * Ψ τ

/-- The flux `-ψ(G) θₛ` in the direction `t`. -/
private def imFluxT (G θs : ℂ → ℝ) (a' b' : ℝ) (w : ℂ) : ℝ :=
  -((∫ τ in a'..G w, tent a' b' τ) * θs w)

private theorem contDiff_imFluxS (hG : ContDiff ℝ 1 G) (hθt : ContDiff ℝ 1 θt)
    (hΨ : Continuous Ψ) (a' b' : ℝ) : ContDiff ℝ 1 (imFluxS G θt Ψ a' b') := by
  unfold imFluxS
  exact (((contDiff_primitive (continuous_tent a' b') a').comp hG).mul hθt).sub
    ((contDiff_primitive ((continuous_tent a' b').mul hΨ) a').comp hG)

private theorem contDiff_imFluxT (hG : ContDiff ℝ 1 G) (hθs : ContDiff ℝ 1 θs) (a' b' : ℝ) :
    ContDiff ℝ 1 (imFluxT G θs a' b') := by
  unfold imFluxT
  exact (((contDiff_primitive (continuous_tent a' b') a').comp hG).mul hθs).neg

/-- The fluxes vanish where `G ≤ a'`. -/
private theorem imFluxS_eq_zero {a' b' : ℝ} {w : ℂ} (hw : G w ≤ a') :
    imFluxS G θt Ψ a' b' w = 0 := by
  have hφ0 : ∀ τ ≤ a', tent a' b' τ = 0 := fun τ hτ ↦ tent_eq_zero_of_le hτ
  rw [imFluxS, primitive_eq_zero hφ0 hw,
    primitive_eq_zero (fun τ hτ ↦ by rw [hφ0 τ hτ, zero_mul]) hw, zero_mul, sub_zero]

/-- **The divergence of the fluxes** is `φ(G) |∇G|² + ψ(G) dθ`. On the band, where the tent `φ`
may be nonzero, `dG ∧ θ = |∇G|² ds ∧ dt + Ψ(G) dG ∧ dt`, and the derivative of `Φ(G)` removes the
last term. -/
private theorem fderiv_imFluxS_add_fderiv_imFluxT (hG : ContDiff ℝ 1 G) (hθs : ContDiff ℝ 1 θs)
    (hθt : ContDiff ℝ 1 θt) (hΨ : Continuous Ψ)
    (hcollar : ∀ w, a < G w → G w < b →
      θs w = -fderiv ℝ G w I ∧ θt w = fderiv ℝ G w 1 + Ψ (G w))
    {a' b' : ℝ} (ha' : a ≤ a') (hb' : b' ≤ b) (w : ℂ) :
    fderiv ℝ (imFluxS G θt Ψ a' b') w 1 + fderiv ℝ (imFluxT G θs a' b') w I =
      imIntegrand G θs θt a' b' w := by
  set φ := tent a' b'
  have hφc : Continuous φ := continuous_tent a' b'
  have hGd : HasFDerivAt G (fderiv ℝ G w) w := (hG.differentiable one_ne_zero w).hasFDerivAt
  have hψd := (hφc.integral_hasStrictDerivAt a' (G w)).hasDerivAt.comp_hasFDerivAt w hGd
  have hΦd := ((hφc.mul hΨ).integral_hasStrictDerivAt a' (G w)).hasDerivAt.comp_hasFDerivAt w hGd
  have hPd := (hψd.mul (hθt.differentiable one_ne_zero w).hasFDerivAt).sub hΦd
  have hQd := (hψd.mul (hθs.differentiable one_ne_zero w).hasFDerivAt).neg
  rw [(show HasFDerivAt (imFluxS G θt Ψ a' b') _ w from hPd).fderiv,
    (show HasFDerivAt (imFluxT G θs a' b') _ w from hQd).fderiv]
  simp only [imIntegrand, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, Pi.mul_apply]
  by_cases hφw : φ (G w) = 0
  · simp only [φ] at hφw ⊢
    rw [hφw]
    ring
  · obtain ⟨h₁, h₂⟩ := mem_Ioo_of_tent_ne_zero hφw
    obtain ⟨hs, ht⟩ := hcollar w (by linarith) (by linarith)
    rw [hs, ht]
    simp only [φ]
    ring

/-- **The integral identity**: the integral of `φ(G) |∇G|² + ψ(G) dθ` over a fundamental domain
`[-S, S] × [c, c + 1]` of the cylinder, beyond whose ends `G ≤ a'`, vanishes. By Mathlib's
divergence theorem on a rectangle it is the flux through the boundary, and the fluxes vanish on the
two ends and are periodic in `t`. -/
private theorem integral_imIntegrand_eq_zero (hG : ContDiff ℝ 1 G) (hθs : ContDiff ℝ 1 θs)
    (hθt : ContDiff ℝ 1 θt) (hΨ : Continuous Ψ) (hGper : Periodic G I)
    (hθsper : Periodic θs I)
    (hcollar : ∀ w, a < G w → G w < b →
      θs w = -fderiv ℝ G w I ∧ θt w = fderiv ℝ G w 1 + Ψ (G w))
    {a' b' S : ℝ} (ha' : a ≤ a') (hb' : b' ≤ b) (hS : 0 ≤ S)
    (hends : ∀ w : ℂ, S ≤ |w.re| → G w ≤ a') (c : ℝ) :
    ∫ p in Icc (-S, c) (S, c + 1), imIntegrand G θs θt a' b' (planeCoord p) = 0 := by
  set P := imFluxS G θt Ψ a' b'
  set Q := imFluxT G θs a' b'
  have hPC : ContDiff ℝ 1 P := contDiff_imFluxS hG hθt hΨ a' b'
  have hQC : ContDiff ℝ 1 Q := contDiff_imFluxT hG hθs a' b'
  have hdiv (w : ℂ) : fderiv ℝ P w 1 + fderiv ℝ Q w I = imIntegrand G θs θt a' b' w :=
    fderiv_imFluxS_add_fderiv_imFluxT hG hθs hθt hΨ hcollar ha' hb' w
  have hgreen := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (P ∘ planeCoord)
    (Q ∘ planeCoord) (fun p ↦ (fderiv ℝ P (planeCoord p)).comp planeCoord)
    (fun p ↦ (fderiv ℝ Q (planeCoord p)).comp planeCoord) (-S, c) (S, c + 1)
    ⟨by linarith, by linarith⟩ (hPC.continuous.comp planeCoord.continuous).continuousOn
    (hQC.continuous.comp planeCoord.continuous).continuousOn
    (fun p _ ↦ hasFDerivAt_comp_planeCoord (hPC.differentiable one_ne_zero _))
    (fun p _ ↦ hasFDerivAt_comp_planeCoord (hQC.differentiable one_ne_zero _))
    (by
      simp only [ContinuousLinearMap.comp_apply, planeCoord_one_zero, planeCoord_zero_one, hdiv]
      exact ((continuous_imIntegrand hG hθs hθt a' b').comp
        planeCoord.continuous).continuousOn.integrableOn_compact isCompact_Icc)
  simp only [ContinuousLinearMap.comp_apply, planeCoord_one_zero, planeCoord_zero_one, hdiv]
    at hgreen
  rw [hgreen]
  -- The flux `Q` is periodic in `t`, and the flux `P` vanishes on the two ends.
  have hQper (x : ℝ) : (Q ∘ planeCoord) (x, c + 1) = (Q ∘ planeCoord) (x, c) := by
    have h : planeCoord (x, c + 1) = planeCoord (x, c) + I := by
      simp only [planeCoord_apply]
      push_cast
      ring
    simp only [comp_apply, h, Q, imFluxT, hGper _, hθsper _]
  have hP (y : ℝ) {x : ℝ} (hx : |x| = S) : (P ∘ planeCoord) (x, y) = 0 :=
    imFluxS_eq_zero (hends _ (by simp [planeCoord_apply, hx]))
  simp only [hQper, sub_self, zero_add]
  rw [intervalIntegral.integral_congr fun y _ ↦ hP y (abs_of_nonneg hS),
    intervalIntegral.integral_congr fun y _ ↦ hP y (by rw [abs_neg, abs_of_nonneg hS])]
  simp

/-! ### The integrated maximum principle -/

/-- If `G` exceeds `a` somewhere and is at most `a` at a point, some point of the band
`a < G < b` has `dG ≠ 0`. Otherwise `G` is locally constant on the band and takes a value `c`
strictly inside it, so the level set of `c` is open and closed. -/
private theorem exists_fderiv_ne_zero (hG : ContDiff ℝ 1 G) (hab : a < b) {w₀ w₁ : ℂ}
    (hw₀ : a < G w₀) (hw₁ : G w₁ ≤ a) : ∃ w, a < G w ∧ G w < b ∧ fderiv ℝ G w ≠ 0 := by
  by_contra! h
  set c := (a + min (G w₀) b) / 2
  have hac : a < c := by
    simp only [c]
    linarith [lt_min hw₀ hab]
  have hcb : c < b := by
    simp only [c]
    linarith [min_le_right (G w₀) b]
  have hcw₀ : c < G w₀ := by
    simp only [c]
    linarith [min_le_left (G w₀) b]
  obtain ⟨z, hz⟩ : c ∈ range G :=
    intermediate_value_univ w₁ w₀ hG.continuous ⟨by linarith, hcw₀.le⟩
  have hclopen : IsClopen (G ⁻¹' {c}) := by
    refine ⟨isClosed_singleton.preimage hG.continuous, Metric.isOpen_iff.mpr fun x hx ↦ ?_⟩
    have hx : G x = c := hx
    have hU : IsOpen (G ⁻¹' Ioo a b) := isOpen_Ioo.preimage hG.continuous
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x (by simp [hx, hac, hcb])
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hconst := (convex_ball x r).is_const_of_fderivWithin_eq_zero
      (hG.differentiable one_ne_zero).differentiableOn (fun y hy ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
        exact h y (hball hy).1 (hball hy).2) hy (Metric.mem_ball_self hr)
    simp [hconst, hx]
  rcases isClopen_iff.mp hclopen with h' | h'
  · exact (Set.eq_empty_iff_forall_notMem.mp h' z) hz
  · have : G w₁ = c := Set.eq_univ_iff_forall.mp h' w₁
    linarith

/-- The integrand is positive at a point of the band `a' < G < b'` at which `dG ≠ 0`. -/
private theorem imIntegrand_pos {a' b' : ℝ} (ha' : a ≤ a')
    (hcurl : ∀ w, a < G w → 0 ≤ fderiv ℝ θt w 1 - fderiv ℝ θs w I) {w : ℂ} (h₁ : a' < G w)
    (h₂ : G w < b') (hd : fderiv ℝ G w ≠ 0) : 0 < imIntegrand G θs θt a' b' w := by
  have hgrad : 0 < fderiv ℝ G w 1 ^ 2 + fderiv ℝ G w I ^ 2 := by
    by_contra! hle
    apply hd
    have h1 : fderiv ℝ G w 1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ G w I)]
    have hI : fderiv ℝ G w I = 0 := by nlinarith [sq_nonneg (fderiv ℝ G w 1)]
    ext z
    rw [ContinuousLinearMap.apply_eq_re_smul_one_add_im_smul_I, h1, hI]
    simp
  unfold imIntegrand
  have hψ : 0 ≤ (∫ τ in a'..G w, tent a' b' τ) * (fderiv ℝ θt w 1 - fderiv ℝ θs w I) :=
    mul_nonneg (intervalIntegral.integral_nonneg h₁.le fun τ _ ↦ tent_nonneg _ _ _)
      (hcurl w (by linarith))
  nlinarith [mul_pos (tent_pos h₁ h₂) hgrad]

/-- **The integrated maximum principle on the cylinder.** Let `G : ℂ → ℝ` be a `C¹` function and
`θ = θₛ ds + θₜ dt` a `C¹` one-form on the plane, with `G` and `θₛ` periodic under `w ↦ w + i`.
Suppose that the curl `∂ₛ θₜ - ∂ₜ θₛ` is nonnegative where `G > a`, that on the band `a < G < b`
the form is `θ = -∂ₜ G ds + (∂ₛ G + Ψ(G)) dt` for a continuous `Ψ`, and that `G ≤ a` on the ends
`|ℜ w| ≥ S`. Then `G ≤ a` everywhere. -/
theorem le_of_curl_nonneg_of_le_cylinder_ends (hG : ContDiff ℝ 1 G) (hθs : ContDiff ℝ 1 θs)
    (hθt : ContDiff ℝ 1 θt) (hΨ : Continuous Ψ) (hGper : Periodic G I) (hθsper : Periodic θs I)
    (hab : a < b) (hcurl : ∀ w, a < G w → 0 ≤ fderiv ℝ θt w 1 - fderiv ℝ θs w I)
    (hcollar : ∀ w, a < G w → G w < b →
      θs w = -fderiv ℝ G w I ∧ θt w = fderiv ℝ G w 1 + Ψ (G w))
    (hends : ∃ S, ∀ w : ℂ, S ≤ |w.re| → G w ≤ a) (w : ℂ) : G w ≤ a := by
  obtain ⟨S₀, hS₀⟩ := hends
  by_contra! hw
  -- A point `w₁` of the band at which `dG ≠ 0`, and a bump around `G w₁` inside the band.
  obtain ⟨w₁, h₁a, h₁b, h₁d⟩ :=
    exists_fderiv_ne_zero hG hab hw (hS₀ ((|S₀| : ℝ) : ℂ) (by simp [le_abs_self]))
  set a' := (a + G w₁) / 2
  set b' := (G w₁ + b) / 2
  have ha' : a < a' := by simp only [a']; linarith
  have hb' : b' < b := by simp only [b']; linarith
  set S := max |S₀| (|w₁.re| + 1)
  have hends' : ∀ w : ℂ, S ≤ |w.re| → G w ≤ a' := fun w hw ↦
    (hS₀ w ((le_abs_self S₀).trans ((le_max_left _ _).trans hw))).trans ha'.le
  -- The integral over the rectangle around `w₁` vanishes, but its integrand is positive at `w₁`.
  have hzero := integral_imIntegrand_eq_zero hG hθs hθt hΨ hGper hθsper hcollar ha'.le hb'.le
    ((abs_nonneg _).trans (le_max_left _ _)) hends' (w₁.im - 1 / 2)
  set D := imIntegrand G θs θt a' b' ∘ planeCoord
  set c := w₁.im - 1 / 2
  have hbox : Ioo (-S) S ×ˢ Ioo c (c + 1) ⊆ Icc ((-S, c) : ℝ × ℝ) (S, c + 1) := by
    rw [← Icc_prod_Icc]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hDc : Continuous D := (continuous_imIntegrand hG hθs hθt a' b').comp planeCoord.continuous
  have hDw₁ : D (w₁.re, w₁.im) ≠ 0 := by
    have hw₁ : planeCoord (w₁.re, w₁.im) = w₁ := by simp [planeCoord_apply, re_add_im]
    simp only [D, comp_apply, hw₁]
    exact (imIntegrand_pos ha'.le hcurl (by simp only [a']; linarith)
      (by simp only [b']; linarith) h₁d).ne'
  have hpos : 0 < ∫ p in Icc ((-S, c) : ℝ × ℝ) (S, c + 1), D p := by
    have hD0 : ∀ p, 0 ≤ D p := fun p ↦ imIntegrand_nonneg ha'.le hcurl _
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hD0)
      (hDc.continuousOn.integrableOn_compact isCompact_Icc)]
    refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter_right _ hbox))
    exact ((isOpen_ne_fun hDc continuous_const).inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos
      volume ⟨_, hDw₁, abs_lt.mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)),
        by simp only [c]; linarith, by simp only [c]; linarith⟩
  exact hpos.ne' hzero

end TauCeti
