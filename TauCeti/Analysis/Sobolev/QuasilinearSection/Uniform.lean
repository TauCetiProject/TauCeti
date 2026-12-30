/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import TauCeti.Analysis.Sobolev.QuasilinearSection.Smooth
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Linfty.Superposition

/-!
# Higher regularity of quasilinear sections with coefficients on a punctured domain

Let `S = TauCeti.quasilinearSection e A G w b` be the section
`x = (ξ, ξ_s, ξ_t) ↦ ξ_s + A(z, w + ξ) (b + ξ_t) - A(z, w) b + G(z, w + ξ) - G(z, w)` of a
quasilinear first-order operator on a space `X` of `Lᵖ(μ)` jets with bounded continuous
representatives `e`. This file shows that `S` is `C^(n+1)` when `A` and `G` are uniformly `C^(n+1)`
in the value for `z` in a set `U` of full measure (`TauCeti.IsUniformlyContDiffOn`), with `A`
bounded on `U × V` and `w`, `b` bounded on `U`.

`TauCeti.contDiff_quasilinearSection` has the same conclusion for coefficients that are continuous
and bounded in `z` on the whole plane along a continuous reference map. On a punctured surface
neither the coefficients nor the reference map extend continuously to the punctures, and here
nothing is asked of them outside `U`.

**The proof.** The derivative of `S` at `x` is the linearization
`TauCeti.quasilinearLinearization`, whose coefficients are `A`, `∂_y A` and `∂_y G` along
`u = w + e x`. They are superposition operators on `L^∞(μ, V)` evaluated at the class of `u`, which
is an affine function of `x`, so they are `C^n` functions of `x`
(`MeasureTheory.Lp.contDiffOn_superpositionTop`), and so is the linearization
(`TauCeti.contDiffAt_quasilinearLinearization`).

## Main results

* `TauCeti.contDiff_quasilinearSection_of_isUniformlyContDiffOn`: the quasilinear section is
  `C^(n+1)` for coefficients that are uniformly `C^(n+1)` in the value over `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Proposition
  3.5.3 and Appendix A.3, on the regularity of the nonlinear Cauchy–Riemann section that the
  Sard–Smale theorem requires.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set Topology
open BoundedContinuousFunction (coeFn_toLpTop toLpTop)
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w b : ℝ × ℝ → V} {m n : ℕ}

/-- A bounded family `H` that is uniformly `C^m` in the value over `U`, read along `w + e x` for a
bounded map `w`, is a `C^m` function of `x` with values in `L^∞`. -/
private theorem exists_contDiff_superposition_add {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (hU : ∀ᵐ z ∂μ, z ∈ U) (hw : MemLp w ∞ μ)
    {H : ℝ × ℝ → V → W} {C : ℝ} (hc : ContinuousOn (uncurry H) (U ×ˢ univ))
    (hC : ∀ z ∈ U, ∀ y, ‖H z y‖ ≤ C) (hu : UniformEquicontinuousOn (fun z : U ↦ H z) univ)
    (hH : IsUniformlyContDiffOn m U univ H) :
    ∃ Ψ : X → Lp W ∞ μ, ContDiff ℝ m Ψ ∧ ∀ x, Ψ x =ᵐ[μ] fun z ↦ H z (w z + e x z) := by
  -- The class of `w + e x` is an affine function of `x`.
  let E : X → Lp V ∞ μ := fun x ↦ hw.toLp w + (toLpTop μ ℝ ∘L e) x
  have hE : ContDiff ℝ m E := contDiff_const.add (ContinuousLinearMap.contDiff _)
  have hs (r : ℝ) : U ×ˢ ball (0 : V) r ⊆ U ×ˢ univ := prod_mono_right (subset_univ _)
  refine ⟨fun x ↦ Lp.superpositionTop H (E x), contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx : E x ∈ ball 0 (‖E x‖ + 1) := by simp
    exact ((Lp.contDiffOn_superpositionTop hU (hc.mono (hs _)) (hu.mono (subset_univ _))
      (hH.mono (subset_univ _))).contDiffAt (isOpen_ball.mem_nhds hx)).comp x hE.contDiffAt
  · have hx : E x ∈ ball 0 (‖E x‖ + 1) := by simp
    filter_upwards [Lp.coeFn_superpositionTop (Lp.memLp_top_superposition hU (hc.mono (hs _))
      (fun z hz y _ ↦ hC z hz y) hx), Lp.coeFn_add (hw.toLp w) (toLpTop μ ℝ (e x)),
      hw.coeFn_toLp, coeFn_toLpTop (𝕜 := ℝ) μ (e x)] with z h₁ h₂ h₃ h₄
    rw [h₁, show E x z = w z + e x z from h₂.trans (by rw [Pi.add_apply, h₃, h₄])]

/-- `contDiff_quasilinearSection_of_isUniformlyContDiffOn` for coefficients that are zero outside
`U`, and bounds that hold at every point. -/
private theorem contDiff_quasilinearSection_of_eq_zero
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    {R B C : ℝ} (hwR : ∀ z ∈ U, ‖w z‖ ≤ R) (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA0 : ∀ z ∉ U, A z = 0) (hG0 : ∀ z ∉ U, G z = 0) (hA : IsUniformlyContDiffOn (n + 1) U univ A)
    (hG : IsUniformlyContDiffOn (n + 1) U univ G) :
    ContDiff ℝ (n + 1) (quasilinearSection e A G w b) := by
  obtain ⟨hA₁, hA'⟩ := isUniformlyContDiffOn_succ_iff.1 hA
  obtain ⟨hG₁, hG'⟩ := isUniformlyContDiffOn_succ_iff.1 hG
  obtain ⟨hAd, ⟨K, hK⟩, hA'u⟩ :=
    hA₁.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous hA0
  obtain ⟨hGd, ⟨L, hL⟩, hG'u⟩ :=
    hG₁.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous hG0
  have hS (x : X) := hasStrictFDerivAt_quasilinearSection he hU hA₁.continuousOn hG₁.continuousOn
    hA₁.continuousOn_fderiv hG₁.continuousOn_fderiv hw hb hbB hAC hAd hK hA'u hGd hL hG'u x
  have hwt : MemLp w ∞ μ := memLp_top_of_bound hw R (hU.mono hwR)
  have hbt : MemLp b ∞ μ := memLp_top_of_bound hb _ (.of_forall hbB)
  -- The coefficients along `w + e x`, as `C^n` functions of `x` with values in `L^∞`.
  obtain ⟨ΨA, hΨA, hΨAe⟩ := exists_contDiff_superposition_add e hU hwt hA₁.continuousOn
    (fun z _ ↦ hAC z) (hA₁.uniformEquicontinuousOn convex_univ) (hA.of_le n.le_succ)
  obtain ⟨ΨA', hΨA', hΨA'e⟩ := exists_contDiff_superposition_add e hU hwt hA₁.continuousOn_fderiv
    (fun z _ ↦ hK z) hA₁.uniformEquicontinuousOn_fderiv hA'
  obtain ⟨ΨG', hΨG', hΨG'e⟩ := exists_contDiff_superposition_add e hU hwt hG₁.continuousOn_fderiv
    (fun z _ ↦ hL z) hG₁.uniformEquicontinuousOn_fderiv hG'
  -- Pairing `∂_y A` with `b` and with the value of a jet are continuous linear operations.
  let P := (ContinuousLinearMap.flipₗᵢ ℝ V V V).toContinuousLinearEquiv.toContinuousLinearMap
    |>.holderL μ ∞ ∞ ∞
  have hP : ContDiff ℝ n (P.flip (hbt.toLp _)) := ContinuousLinearMap.contDiff _
  have hM : ContDiff ℝ n (Lp.operatorMultiplication (𝕜 := ℝ) (E := V) (F := V →L[ℝ] V) (μ := μ)
      ∞) := ContinuousLinearMap.contDiff _
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, contDiff_iff_contDiffAt.2 fun x₀ ↦
    contDiffAt_quasilinearLinearization (ΨB := fun x ↦ P.flip (hbt.toLp _) (ΨA' x))
      (ΨA' := fun x ↦ Lp.operatorMultiplication ∞ (ΨA' x) ∘L toLpTop μ ℝ ∘L e)
      hU hA₁.continuousOn hA₁.continuousOn_fderiv hG₁.continuousOn_fderiv hw hb hbB hAC hK hL
      (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      (.of_forall fun x h ↦ ?_) hΨA.contDiffAt (hP.comp hΨA').contDiffAt hΨG'.contDiffAt
      ((hM.comp hΨA').clm_comp contDiff_const).contDiffAt,
    fun x ↦ (hS x).hasFDerivAt⟩
  · filter_upwards [hΨAe x] with z h
    simp [h]
  · filter_upwards [hΨA'e x, ContinuousLinearMap.coeFn_holder (r := ∞)
      (ContinuousLinearMap.flipₗᵢ ℝ V V V).toContinuousLinearEquiv.toContinuousLinearMap (ΨA' x)
      (hbt.toLp _), hbt.coeFn_toLp] with z h h₁ h₂
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.holderL_apply_apply, h₁, h, h₂]
    simp
  · filter_upwards [hΨG'e x] with z h
    simp [h]
  · filter_upwards [hΨA'e x, Lp.operatorMultiplication_ae (ΨA' x) (toLpTop μ ℝ (e h)),
      coeFn_toLpTop (𝕜 := ℝ) μ (e h)] with z h h₁ h₂
    simp [h₁, h₂, h]

/-- **The quasilinear section is `C^(n+1)` for coefficients on a punctured domain.** Let `e` give
continuous representatives of the values of the elements of `X`, and let `U` be a measurable set
that carries almost all of `μ`. Let the coefficients `A` and `G` be uniformly `C^(n+1)` in the value
over `U`, with `A` bounded on `U × V`, and let the measurable maps `w` and `b` be bounded on `U`.
Then the quasilinear section around `(w, b)` is `C^(n+1)`. Nothing is asked of the coefficients and
of `w`, `b` outside `U`, and `G` need not be bounded. -/
theorem contDiff_quasilinearSection_of_isUniformlyContDiffOn
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hUm : MeasurableSet U)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    {R B C : ℝ} (hwR : ∀ z ∈ U, ‖w z‖ ≤ R) (hbB : ∀ z ∈ U, ‖b z‖ ≤ B)
    (hAC : ∀ z ∈ U, ∀ y, ‖A z y‖ ≤ C) (hA : IsUniformlyContDiffOn (n + 1) U univ A)
    (hG : IsUniformlyContDiffOn (n + 1) U univ G) :
    ContDiff ℝ (n + 1) (quasilinearSection e A G w b) := by
  -- Extend the data by zero outside `U`; the section does not change.
  have hind {W : Type _} [Zero W] (f : ℝ × ℝ → W) : f =ᵐ[μ] U.indicator f := by
    filter_upwards [hU] with z hz using (indicator_of_mem hz f).symm
  rw [quasilinearSection_congr_coeff_ae (hind A) (hind G),
    quasilinearSection_congr_ae (Filter.EventuallyEq.refl _ w) (hind b)]
  refine contDiff_quasilinearSection_of_eq_zero he hU hw (hb.indicator hUm) hwR (B := max B 0)
    (C := max C 0) (fun z ↦ ?_) (fun z y ↦ ?_) (fun z hz ↦ indicator_of_notMem hz A)
    (fun z hz ↦ indicator_of_notMem hz G)
    (hA.congr isOpen_univ fun z hz y _ ↦ congrFun (indicator_of_mem hz A) y)
    (hG.congr isOpen_univ fun z hz y _ ↦ congrFun (indicator_of_mem hz G) y)
  · by_cases hz : z ∈ U
    · simpa [hz] using Or.inl (hbB z hz)
    · simp [hz]
  · by_cases hz : z ∈ U
    · simpa [hz] using Or.inl (hAC z hz y)
    · simp [hz]

end TauCeti
