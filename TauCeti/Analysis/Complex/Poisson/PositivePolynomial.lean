/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import TauCeti.Analysis.Fourier.AddCircle.PositiveApproximation

/-!
# Poisson dilation bounds from strictly positive trigonometric polynomials

For `0 ≤ ρ ≤ 1`, exponents `1 ≤ p ≤ ∞` and `q`, and a constant `K`, an estimate

`‖P_ρ u‖_q ≤ K ‖u‖_p`

for Poisson dilation on the period-one circle holds for all almost everywhere strongly measurable
data with values in a real normed space as soon as it holds for the real parts `u` of trigonometric
polynomials that are strictly positive at every point
(`TauCeti.eLpNorm_poissonDilation_le_of_pos_re_sum_fourier`). For a nonzero Banach space the two
conditions are equivalent
(`TauCeti.eLpNorm_poissonDilation_le_iff_pos_re_sum_fourier`).

Weissler's proof of hypercontractivity of Poisson dilation derives the estimate from a
logarithmic Sobolev inequality by differentiating `t ↦ ‖P_{e^{-t}} u‖_{q(t)}`, which needs strictly
positive smooth data; this file passes the estimate to all almost everywhere strongly measurable
data.

The proof first reduces to almost everywhere nonnegative real data, since `‖P_ρ f‖ ≤ P_ρ ‖f‖`
pointwise (`TauCeti.norm_poissonDilation_le`). For `p < ∞`, such data in `Lᵖ` are `Lᵖ` limits of
strictly positive trigonometric polynomials
(`MeasureTheory.MemLp.exists_pos_re_sum_fourier_eLpNorm_sub_lt`). Since Poisson dilation
contracts `L¹`, the dilated polynomials converge to the dilated data in `L¹`, hence in measure.
Mathlib's `MeasureTheory.eLpNorm_le_of_tendstoInMeasure` gives the estimate in the limit.
The endpoint `p = ∞` follows directly from contraction and monotonicity in the exponent.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.6.3, p. 50.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The estimate for almost everywhere nonnegative real data in `Lᵖ` with nonzero norm. -/
private theorem eLpNorm_poissonDilation_le_of_pos_re_sum_fourier_of_memLp {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {p q K : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (h : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      eLpNorm (poissonDilation ρ fun x : UnitAddCircle ↦
          (∑ n ∈ s, a n * AddCircle.fourier n x).re) q AddCircle.haarAddCircle ≤
        K * eLpNorm (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
          AddCircle.haarAddCircle)
    {g : UnitAddCircle → ℝ} (hg : MemLp g p AddCircle.haarAddCircle)
    (hg0 : 0 ≤ᵐ[AddCircle.haarAddCircle] g) (hgn : eLpNorm g p AddCircle.haarAddCircle ≠ 0) :
    eLpNorm (poissonDilation ρ g) q AddCircle.haarAddCircle ≤
      K * eLpNorm g p AddCircle.haarAddCircle := by
  -- Strictly positive polynomials `u k` with `‖g - u k‖_p < 1 / k`.
  choose s a hpos hclose using fun k : ℕ ↦
    hg.exists_pos_re_sum_fourier_eLpNorm_sub_lt hp' hg0 (ε := (k : ℝ≥0∞)⁻¹) (by simp)
  set u : ℕ → UnitAddCircle → ℝ :=
    fun k x ↦ (∑ n ∈ s k, a k n * AddCircle.fourier n x).re
  have hu_cont (k : ℕ) : Continuous (u k) := by fun_prop
  have hu_int (k : ℕ) : Integrable (u k) AddCircle.haarAddCircle :=
    (hu_cont k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_int : Integrable g AddCircle.haarAddCircle := hg.integrable hp
  -- The dilated polynomials converge to the dilated data in `L¹`.
  have hL1 : Tendsto (fun k ↦ eLpNorm (poissonDilation ρ (u k) - poissonDilation ρ g) 1
      AddCircle.haarAddCircle) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun k ↦ ?_
    have hsub : poissonDilation ρ (u k) - poissonDilation ρ g = poissonDilation ρ (u k - g) := by
      rw [sub_eq_iff_eq_add, ← poissonDilation_add hρ0 hρ1 ((hu_int k).sub hg_int) hg_int,
        sub_add_cancel]
    rw [hsub]
    refine (eLpNorm_poissonDilation_le hρ0 hρ1 ((hu_int k).sub hg_int).aestronglyMeasurable
      le_rfl).trans <| (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
    rw [eLpNorm_sub_comm]
    exact (hclose k).le
  have hmeas (k : ℕ) : AEStronglyMeasurable (poissonDilation ρ (u k)) AddCircle.haarAddCircle :=
    aestronglyMeasurable_poissonDilation hρ0 hρ1 (hu_cont k).aestronglyMeasurable
  have hlim : Tendsto (fun k : ℕ ↦ K * (eLpNorm g p AddCircle.haarAddCircle + (k : ℝ≥0∞)⁻¹))
      atTop (𝓝 (K * eLpNorm g p AddCircle.haarAddCircle)) := by
    have := ENNReal.Tendsto.const_mul (a := K)
      (tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
      (Or.inl (by simpa using hgn))
    simpa using this
  refine le_of_forall_gt_imp_ge_of_dense fun C hC ↦
    eLpNorm_le_of_tendstoInMeasure ?_
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1) hmeas
  filter_upwards [hlim.eventually_le_const hC] with k hk
  refine (h _ _ (hpos k)).trans (le_trans ?_ hk)
  gcongr
  calc eLpNorm (u k) p AddCircle.haarAddCircle
      = eLpNorm (g - (g - u k)) p AddCircle.haarAddCircle := by rw [sub_sub_cancel]
    _ ≤ _ := eLpNorm_sub_le hp
    _ ≤ _ := by gcongr; exact (hclose k).le

/-- An estimate `‖P_ρ u‖_q ≤ K ‖u‖_p` for Poisson dilation, `0 ≤ ρ ≤ 1` and `1 ≤ p ≤ ∞`, which
holds for the real parts `u` of all trigonometric polynomials that are strictly positive at every
point, holds for all almost everywhere strongly measurable functions with values in a real normed
space. The exponent `q` and the constant `K` are arbitrary. -/
theorem eLpNorm_poissonDilation_le_of_pos_re_sum_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {p q K : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      eLpNorm (poissonDilation ρ fun x : UnitAddCircle ↦
          (∑ n ∈ s, a n * AddCircle.fourier n x).re) q AddCircle.haarAddCircle ≤
        K * eLpNorm (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
          AddCircle.haarAddCircle)
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
      K * eLpNorm f p AddCircle.haarAddCircle := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [eLpNorm_exponent_zero (aestronglyMeasurable_poissonDilation hρ0 hρ1 hf)]
  -- The constant polynomial `1` shows `1 ≤ K`.
  have hK1 : 1 ≤ K := by
    have h1 := h {0} (fun _ ↦ 1) (fun x ↦ by simp)
    have e : (fun x : UnitAddCircle ↦
        (∑ n ∈ ({0} : Finset ℤ), (fun _ ↦ (1 : ℂ)) n * AddCircle.fourier n x).re) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      simp
    rw [e, poissonDilation_const hρ0 hρ1] at h1
    simpa [eLpNorm_const _ hq (NeZero.ne _),
      eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne _)] using h1
  have hK : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  rcases eq_or_ne p ∞ with rfl | hp'
  · calc eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle
        ≤ eLpNorm (poissonDilation ρ f) ∞ AddCircle.haarAddCircle :=
          eLpNorm_le_eLpNorm_of_exponent_le le_top
      _ ≤ eLpNorm f ∞ AddCircle.haarAddCircle := eLpNorm_poissonDilation_le hρ0 hρ1 hf le_top
      _ ≤ K * eLpNorm f ∞ AddCircle.haarAddCircle := le_mul_of_one_le_left' hK1
  -- Reduce to the norm of `f`, which is nonnegative.
  calc eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle
      ≤ eLpNorm (poissonDilation ρ fun x ↦ ‖f x‖) q AddCircle.haarAddCircle :=
        eLpNorm_mono_real (aestronglyMeasurable_poissonDilation hρ0 hρ1 hf)
          (norm_poissonDilation_le hρ0 hρ1 f)
    _ ≤ K * eLpNorm (fun x ↦ ‖f x‖) p AddCircle.haarAddCircle := ?_
    _ = K * eLpNorm f p AddCircle.haarAddCircle := by rw [eLpNorm_norm _ hf]
  rcases eq_or_ne (eLpNorm f p AddCircle.haarAddCircle) 0 with h0 | h0
  · -- Data vanishing almost everywhere have vanishing dilation.
    have hf0 : (fun x ↦ ‖f x‖) =ᵐ[AddCircle.haarAddCircle] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').mp h0] with x hx
      simp [hx]
    rw [eLpNorm_congr_ae (poissonDilation_congr_ae ρ hf0), poissonDilation_const hρ0 hρ1]
    simp
  rcases eq_or_ne (eLpNorm f p AddCircle.haarAddCircle) ∞ with htop | htop
  · simp [eLpNorm_norm _ hf, htop, hK]
  exact eLpNorm_poissonDilation_le_of_pos_re_sum_fourier_of_memLp hρ0 hρ1 hp hp' h
    ((memLp_norm_iff hf).mpr ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
      htop.lt_top)) (.of_forall fun _ ↦ norm_nonneg _)
    (by rwa [eLpNorm_norm _ hf])

/-- On a nonzero Banach space, an estimate `‖P_ρ f‖_q ≤ K ‖f‖_p` for Poisson dilation,
`0 ≤ ρ ≤ 1` and `1 ≤ p ≤ ∞`, holds for all almost everywhere strongly measurable data exactly
when it holds for the real parts of all trigonometric polynomials that are strictly positive at
every point. -/
theorem eLpNorm_poissonDilation_le_iff_pos_re_sum_fourier [CompleteSpace E]
    [Nontrivial E] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {p q K : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ f : UnitAddCircle → E, AEStronglyMeasurable f AddCircle.haarAddCircle →
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
        K * eLpNorm f p AddCircle.haarAddCircle) ↔
    ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      eLpNorm (poissonDilation ρ fun x : UnitAddCircle ↦
          (∑ n ∈ s, a n * AddCircle.fourier n x).re) q AddCircle.haarAddCircle ≤
        K * eLpNorm (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
          AddCircle.haarAddCircle :=
  ⟨fun h s a _ ↦ (eLpNorm_poissonDilation_le_iff_scalar hρ0 hρ1 p q K).mp h _
      (by fun_prop : Continuous fun x : UnitAddCircle ↦
        (∑ n ∈ s, a n * AddCircle.fourier n x).re).aestronglyMeasurable,
    fun h _ hf ↦ eLpNorm_poissonDilation_le_of_pos_re_sum_fourier hρ0 hρ1 hp h hf⟩

end TauCeti
