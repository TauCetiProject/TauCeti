/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Polynomial.PrescribedPowerSums

/-!
# Stability of the Newton variance of slices

For a density `f` integrable on the closed disc `B_R` of radius `R`, the normalized slice
`f dλ / 2π` on `B_R` is the difference `μ_f⁺ - μ_f⁻` of the positive and negative slice measures
(`TauCeti.SeibergWitten.posSliceMeasure`, `TauCeti.SeibergWitten.negSliceMeasure`). Its moments
`M_f(k) = ∫ wᵏ dμ_f⁺ - ∫ wᵏ dμ_f⁻` define the Newton polynomial `P_f` of degree `m`, and its
*Newton variance* is `∫ |P_f(w)|² dμ_f⁺(w)`. Once the mass is `m` and the negative mass and the
Newton variance are small, the compact moment lemma places the slice close to the counting
measure of the roots of `P_f`
(`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`).

In Taubes's analysis of the Seiberg–Witten equations near a pseudoholomorphic curve, the slices
of the cutoff current over the base points are compared with model slices, the dilated densities
of plane vortices, whose Newton variance is `O(ε²)` at core scale `ε`. This file shows that the
Newton variance passes from a model slice to every slice close to it in `L¹`, with a loss linear
in the distance: the Newton variance is stable under `L¹` perturbation of the density.

**Moments.** Integrals against slices are linear in the density
(`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sub`) and bounded by
the total variation: a weight bounded by `C` on `B_R` integrates against the slice of `h` to at
most `C (2π)⁻¹ ∫_{B_R} |h|`
(`TauCeti.SeibergWitten.norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le`). So if
`(2π)⁻¹ ∫_{B_R} |f - g| ≤ δ`, the moments of `f` and `g` differ by at most `δ Rᵏ`.

**The comparison.** On `B_R` the Newton polynomials of nearby moment sequences are uniformly
close (`TauCeti.norm_eval_newtonPolynomial_sub_eval_newtonPolynomial_le`), so
`∫ |P_f|² dμ_f⁺ ≤ 2 ∫ |P_g|² dμ_f⁺ + O(δ²)`
(`TauCeti.integral_norm_eval_newtonPolynomial_sq_le`). The positive slice measure of `f` is
dominated by that of `g` plus that of `|f - g|`
(`TauCeti.SeibergWitten.posSliceMeasure_le_add_posSliceMeasure_abs_sub`), on which `|P_g|²` is
bounded by `((m + 1) ((V + 1) R)ᵐ)²` (`TauCeti.norm_eval_newtonPolynomial_le`). Altogether, for
`(2π)⁻¹ ∫_{B_R} |g| ≤ V` and `(2π)⁻¹ ∫_{B_R} |f - g| ≤ δ ≤ 1`,

`∫ |P_f|² dμ_f⁺ ≤ 2 ∫ |P_g|² dμ_g⁺ + K δ`,

with `K` depending only on `m`, `R` and `V`
(`TauCeti.SeibergWitten.exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le`).
Along a family, the Newton variance tends to zero whenever the `L¹` distance to model slices of
bounded variation and vanishing Newton variance does
(`TauCeti.SeibergWitten.tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure`), and the
compact moment lemma applies to every slice of mass `m` and small negative mass that is `L¹`-close
to such a model
(`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_le`).

## Main results

* `TauCeti.SeibergWitten.exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le`: the
  Newton variance of a slice is at most twice that of an `L¹`-close slice, plus a multiple of the
  `L¹` distance.
* `TauCeti.SeibergWitten.tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure`: the
  same along a family, as a limit statement.
* `TauCeti.SeibergWitten.integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le_mul`: the
  Newton variance of a slice of bounded total variation is bounded by its mass.
* `TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_le`:
  the compact moment lemma for slices `L¹`-close to model slices of small Newton variance.
* `TauCeti.SeibergWitten.integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_prodMk`
  states that, on a tube, the Newton variance of the normal slice is that of the slice of
  `Θ / 2π`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Real

namespace TauCeti.SeibergWitten

variable {f g : ℂ → ℝ} {R : ℝ}

/-! ### Stability of the Newton variance -/

/-- **Stability of the Newton variance of slices.** Given `m`, `R ≥ 0` and `V`, there is a
constant `K ≥ 0` with the following property. Let `f` and `g` be densities integrable on the
closed disc of radius `R`, with `(2π)⁻¹ ∫_{B_R} |g| ≤ V` and `(2π)⁻¹ ∫_{B_R} |f - g| ≤ δ ≤ 1`.
Then the Newton variance `∫ |P_f|² dμ_f⁺` of the normalized slice of `f`, for the Newton
polynomial `P_f` of degree `m` of its moments, is at most twice that of `g` plus `K δ`. -/
theorem exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le (m : ℕ) (hR : 0 ≤ R)
    (V : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (f g : ℂ → ℝ) (δ : ℝ), IntegrableOn f (closedBall 0 R) →
      IntegrableOn g (closedBall 0 R) → (2 * π)⁻¹ * ∫ w in closedBall 0 R, |g w| ≤ V →
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w - g w| ≤ δ → δ ≤ 1 →
      ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
        ∫ w, w ^ k ∂negSliceMeasure f R) m).eval w‖ ^ 2 ∂posSliceMeasure f R ≤
        2 * ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure g R -
          ∫ w, w ^ k ∂negSliceMeasure g R) m).eval w‖ ^ 2 ∂posSliceMeasure g R + K * δ := by
  set B := (m + 1) * ((max V 0 + 1) * R) ^ m
  set E := (m + 1) * ((2 * max V 0 + 3) * R) ^ m
  refine ⟨2 * B ^ 2 + 2 * (max V 0 + 1) * E ^ 2, by positivity,
    fun f g δ hf hg hV hδ hδ₁ ↦ ?_⟩
  set M' := fun k ↦ ∫ w, w ^ k ∂posSliceMeasure g R - ∫ w, w ^ k ∂negSliceMeasure g R
  have := isFiniteMeasure_posSliceMeasure hf
  have := isFiniteMeasure_negSliceMeasure hg
  have hV₀ : 0 ≤ max V 0 := le_max_right _ _
  have hδ₀ : 0 ≤ δ := le_trans (by positivity) hδ
  -- The moments of `g` are bounded and those of `f` are `δ`-close to them.
  have hM' (k : ℕ) (_ : k ≠ 0) (_ : k ≤ m) : ‖M' k‖ ≤ max V 0 * R ^ k :=
    (norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le hg
      fun _ hw ↦ norm_pow_le_of_mem_closedBall hw k).trans
        (by rw [mul_comm]; gcongr; exact hV.trans (le_max_left _ _))
  have hM (k : ℕ) (_ : k ≠ 0) (_ : k ≤ m) :
      ‖(∫ w, w ^ k ∂posSliceMeasure f R - ∫ w, w ^ k ∂negSliceMeasure f R) - M' k‖ ≤
        δ * R ^ k := by
    rw [← integral_posSliceMeasure_sub_integral_negSliceMeasure_sub hf hg
      (continuous_pow k).continuousOn]
    exact (norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le (hf.sub hg)
      fun _ hw ↦ norm_pow_le_of_mem_closedBall hw k).trans
        (by rw [mul_comm]; gcongr; simpa using hδ)
  -- The mass of `μ_f⁺` is at most `V + δ ≤ V + 1`.
  have hfmass : (posSliceMeasure f R).real univ ≤ max V 0 + 1 := by
    have h := integral_posSliceMeasure_le_integral_posSliceMeasure_add hf hg
      (F := fun _ ↦ (1 : ℝ)) continuousOn_const (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_rfl
    have hg' := measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h
    linarith [measureReal_nonneg (μ := negSliceMeasure g R) (s := univ), le_max_left V 0]
  -- `|P_g|²` against `μ_f⁺` is at most the Newton variance of `g` plus `B² δ`.
  have hcross := integral_posSliceMeasure_le_integral_posSliceMeasure_add hf hg
    (F := fun w ↦ ‖(newtonPolynomial M' m).eval w‖ ^ 2)
    ((newtonPolynomial M' m).continuous.norm.pow 2).continuousOn (fun _ _ ↦ by positivity)
    fun w hw ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_eval_newtonPolynomial_le hV₀ hM' (mem_closedBall_zero_iff.1 hw)) 2
  have hmain := integral_norm_eval_newtonPolynomial_sq_le (μ := posSliceMeasure f R) hV₀ hδ₀
    hδ₁ posSliceMeasure_compl_closedBall hM' hM
  -- Collect the terms, using `δ² ≤ δ`.
  have hE : ((m + 1) * δ * ((2 * max V 0 + 3) * R) ^ m) ^ 2 ≤ E ^ 2 * δ := by
    rw [show (m + 1) * δ * ((2 * max V 0 + 3) * R) ^ m = E * δ by ring, mul_pow]
    gcongr
    nlinarith
  calc _ ≤ 2 * ∫ w, ‖(newtonPolynomial M' m).eval w‖ ^ 2 ∂posSliceMeasure f R +
        2 * (posSliceMeasure f R).real univ *
          ((m + 1) * δ * ((2 * max V 0 + 3) * R) ^ m) ^ 2 := hmain
    _ ≤ 2 * (∫ w, ‖(newtonPolynomial M' m).eval w‖ ^ 2 ∂posSliceMeasure g R + B ^ 2 * δ) +
        2 * (max V 0 + 1) * (E ^ 2 * δ) := by gcongr; exact hcross.trans (by gcongr)
    _ = _ := by ring

/-- **A uniform bound on the Newton variance.** If the normalized slice of `f` on the closed disc
of radius `R ≥ 0` has total variation `(2π)⁻¹ ∫_{B_R} |f| ≤ V`, then its Newton variance
`∫ |P_f|² dμ_f⁺` is at most `μ_f⁺(ℂ) ((m + 1) ((V + 1) R)ᵐ)²`: the moments of order `k` are at
most `V Rᵏ`, which bounds `P_f` on the disc. -/
theorem integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le_mul (m : ℕ) (hR : 0 ≤ R)
    {V : ℝ} (hf : IntegrableOn f (closedBall 0 R))
    (hV : (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w| ≤ V) :
    ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
        ∫ w, w ^ k ∂negSliceMeasure f R) m).eval w‖ ^ 2 ∂posSliceMeasure f R ≤
      (posSliceMeasure f R).real univ * ((m + 1) * ((V + 1) * R) ^ m) ^ 2 := by
  have := isFiniteMeasure_posSliceMeasure hf
  have hV₀ : 0 ≤ V := le_trans (by positivity) hV
  have hM (k : ℕ) (_ : k ≠ 0) (_ : k ≤ m) :
      ‖∫ w, w ^ k ∂posSliceMeasure f R - ∫ w, w ^ k ∂negSliceMeasure f R‖ ≤ V * R ^ k :=
    (norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le hf
      fun _ hw ↦ norm_pow_le_of_mem_closedBall hw k).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hV (by positivity))
  have hμR := posSliceMeasure_compl_closedBall (f := f) (R := R)
  have hae : ∀ᵐ w ∂posSliceMeasure f R, w ∈ closedBall (0 : ℂ) R :=
    mem_ae_iff.2 (by rwa [compl_def] at hμR)
  refine (integral_mono_ae (integrable_posSliceMeasure hf
    ((Polynomial.continuous _).norm.pow 2).continuousOn) (integrable_const _)
    (hae.mono fun w hw ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_eval_newtonPolynomial_le
      hV₀ hM (mem_closedBall_zero_iff.1 hw)) 2)).trans_eq ?_
  rw [integral_const, smul_eq_mul]

/-- **The Newton variance along a family of slices.** Let `f i` and `g i` be densities integrable
on the closed disc of radius `R ≥ 0`, along a filter `l`, with `(2π)⁻¹ ∫_{B_R} |g i| ≤ V`
eventually. If the `L¹` distances `∫_{B_R} |f i - g i|` and the Newton variances of the slices
of `g i` tend to zero, then so do the Newton variances of the slices of `f i`. -/
theorem tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure {ι : Type*}
    {l : Filter ι} {f g : ι → ℂ → ℝ} (m : ℕ) (hR : 0 ≤ R) {V : ℝ}
    (hf : ∀ i, IntegrableOn (f i) (closedBall 0 R)) (hg : ∀ i, IntegrableOn (g i) (closedBall 0 R))
    (hV : ∀ᶠ i in l, (2 * π)⁻¹ * ∫ w in closedBall 0 R, |g i w| ≤ V)
    (hfg : Tendsto (fun i ↦ ∫ w in closedBall 0 R, |f i w - g i w|) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (g i) R -
        ∫ w, w ^ k ∂negSliceMeasure (g i) R) m).eval w‖ ^ 2 ∂posSliceMeasure (g i) R) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (f i) R -
        ∫ w, w ^ k ∂negSliceMeasure (f i) R) m).eval w‖ ^ 2 ∂posSliceMeasure (f i) R) l (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le m hR V
  have hδ : Tendsto (fun i ↦ (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f i w - g i w|) l (𝓝 0) := by
    simpa using hfg.const_mul (2 * π)⁻¹
  have hbound := (hvar.const_mul 2).add (hδ.const_mul K)
  simp only [mul_zero, add_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    ?_ hbound
  filter_upwards [hV, hδ.eventually (eventually_le_nhds one_pos)] with i hVi hδi
  exact hK (f i) (g i) _ (hf i) (hg i) hVi le_rfl hδi

/-- **The compact moment lemma for slices close to a model.** Given `m`, `R ≥ 0`, `V` and an
accuracy `ε > 0`, there is a tolerance `δ > 0` with the following property. Let `f` be a density
integrable on the closed disc of radius `R` whose normalized slice has total mass `m` and negative
mass at most `δ`, and suppose that `f` is within `δ` in `L¹` (normalized by `2π`) of a model
density `g` whose slice has total variation at most `V` and Newton variance at most `δ`. Then for
every `1`-Lipschitz `φ : ℂ → ℝ` bounded by `1`, the integral of `φ` against the normalized slice
of `f` is within `ε` of the sum of `φ` over the roots of the Newton polynomial of its moments. -/
theorem exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_le
    (m : ℕ) (hR : 0 ≤ R) (V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : ℂ → ℝ, IntegrableOn f (closedBall 0 R) → IntegrableOn g (closedBall 0 R) →
      (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ = m →
      (negSliceMeasure f R).real univ ≤ δ →
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |g w| ≤ V →
      ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure g R -
        ∫ w, w ^ k ∂negSliceMeasure g R) m).eval w‖ ^ 2 ∂posSliceMeasure g R ≤ δ →
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w - g w| ≤ δ →
      ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → (∀ w, |φ w| ≤ 1) →
        |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * φ w) -
          ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
            ∫ w, w ^ k ∂negSliceMeasure f R) m).roots.map φ).sum| ≤ ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le m R hε
  obtain ⟨K, hK₀, hK⟩ := exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le m hR V
  refine ⟨min 1 (δ₀ / (2 + K)), by positivity, fun f g hf hg hmass hneg hV hvar hδ ↦ h f hf hmass
    ?_ ?_⟩
  · -- The tolerance is at most `δ₀ / (2 + K) ≤ δ₀`.
    refine hneg.trans ((min_le_right _ _).trans (div_le_self hδ₀.le (by linarith)))
  · have hle : (2 + K) * min 1 (δ₀ / (2 + K)) ≤ δ₀ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq
        (mul_div_cancel₀ _ (by linarith))
    refine (hK f g _ hf hg hV hδ (min_le_left _ _)).trans ?_
    nlinarith

/-! ### The Newton variance of the normal slices of a tube -/

section Tube

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {χ : ℝ → ℝ}
  {b : X × ℂ → (X × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : X × ℂ → ℂ}

/-- **The Newton variance of a normalized slice.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`,
the Newton variance of the normalized slice over `z`, the integral of `‖P(w)‖²` against the
positive slice measure for the Newton polynomial `P` of degree `m` of its moments, is the
integral of `‖P(w)‖²` against the positive part of the slice of `Θ / 2π`, with `P` the Newton
polynomial of the slice moments of `Θ / 2π`. -/
theorem integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_prodMk
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) (m : ℕ) :
    ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      ∫ w, max (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, Complex.I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ b α) (· ^ k) z)
          m).eval w‖ ^ 2 := by
  simp_rw [integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk hα hb hχ hχ₀
    hΘ z (continuous_pow _), integral_posSliceMeasure_sliceDensity_prodMk hα hb hχ hχ₀ (hΘ z),
    smul_eq_mul]

end Tube

end TauCeti.SeibergWitten
