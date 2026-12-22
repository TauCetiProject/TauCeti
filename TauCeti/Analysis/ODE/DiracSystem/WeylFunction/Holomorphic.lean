/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Holomorphy of the Weyl function of the Dirac system

Let `q` be locally integrable on `[0, ∞)`, let `E` and `E~` be the Hermite–Biehler functions of
the Neumann and Dirichlet solutions (`TauCeti.diracHermiteBiehler`,
`TauCeti.diracHermiteBiehlerDirichlet`), and let `m` be the Weyl function
(`TauCeti.diracWeylFunction`). For `t > 0` and `Im z > 0`, `-E~(t, z) / E(t, z)` lies within the
diameter `1 / (Im z ∫₀ᵗ |Θ(s, z)|² ds)` of the Weyl disc `D_t(z)` from `m(z)`
(`TauCeti.norm_neg_div_sub_diracWeylFunction_le`).

The Neumann energy `∫₀ᵗ |Θ(s, z)|² ds` is continuous in `z`
(`TauCeti.continuous_integral_norm_sq_diracFundamentalMatrix`), increasing in `t` and tends to
infinity at every point of the upper half-plane (the limit point property). On a compact subset
`K` of the upper half-plane the open sets where it exceeds a given bound increase with `t` and
cover `K`, so one of them contains `K`, and the divergence is uniform on `K`. Hence
`-E~(t, ·) / E(t, ·) → m` uniformly on compact subsets of the upper half-plane
(`TauCeti.tendstoUniformlyOn_neg_div_diracWeylFunction`,
`TauCeti.tendstoLocallyUniformlyOn_neg_div_diracWeylFunction`). Each `-E~(t, ·) / E(t, ·)` is
holomorphic there, since `E(t, ·)` has no zeros in the closed upper half-plane, so `m` is
holomorphic on the upper half-plane (`TauCeti.differentiableOn_diracWeylFunction`).

The **Dirichlet Weyl function** is `-1 / m`: it is the limit of `E(t, z) / E~(t, z)`
(`TauCeti.tendsto_div_neg_inv_diracWeylFunction`), holomorphic with positive imaginary part on
the upper half-plane (`TauCeti.differentiableOn_neg_inv_diracWeylFunction`,
`TauCeti.im_neg_inv_diracWeylFunction_pos`). Changing the sign of the potential exchanges `E` and
`E~` up to factors `±i`, so the Weyl function of `-q` is the Dirichlet Weyl function `-1 / m_q`
(`TauCeti.diracWeylFunction_neg_potential`).

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 15 and
  Lemma 23.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
-/

public section

open MeasureTheory Set Matrix Complex Filter Topology Metric

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

/-- The Neumann energy `∫₀ᵗ |Θ(s, z)|² ds` is continuous in `z` when `q` is integrable on
`[0, t]`. -/
theorem continuous_integral_norm_sq_diracFundamentalMatrix (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) :
    Continuous fun z ↦ ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2) := by
  -- Clamping the time to `[0, t]` gives a jointly continuous integrand with the same integral.
  set f : ℂ → ℝ → ℝ := fun z s ↦ ‖diracFundamentalMatrix q (projIcc 0 t ht s) z 0 0‖ ^ 2 +
    ‖diracFundamentalMatrix q (projIcc 0 t ht s) z 1 0‖ ^ 2
  have hg : Continuous fun p : ℂ × ℝ ↦ ((projIcc 0 t ht p.2 : ℝ), p.1) :=
    (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)).prodMk continuous_fst
  have hc (i : Fin 2) : Continuous fun p : ℂ × ℝ ↦
      diracFundamentalMatrix q (projIcc 0 t ht p.2 : ℝ) p.1 i 0 :=
    (continuousOn_diracFundamentalMatrix_apply_prod hq i 0).comp_continuous hg
      fun p ↦ ⟨(projIcc 0 t ht p.2).property, mem_univ _⟩
  have hf : Continuous (Function.uncurry f) := ((hc 0).norm.pow 2).add ((hc 1).norm.pow 2)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 t).congr
    fun z ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp only [f, projIcc_of_mem ht hs]

/-- On a compact subset of the upper half-plane, `-E~(t, ·) / E(t, ·)` converges uniformly to the
Weyl function as `t → ∞`. -/
theorem tendstoUniformlyOn_neg_div_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z | 0 < z.im}) :
    TendstoUniformlyOn
      (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      (diracWeylFunction q) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  -- `Im z ≥ δ > 0` on `K`.
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne continuous_im.continuousOn
  have hδ : 0 < z₀.im := hKU hz₀
  set J : ℝ → ℂ → ℝ := fun t z ↦ ∫ s in (0 : ℝ)..t,
    (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2)
  have hmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : ℂ) : J s z ≤ J t z :=
    integral_norm_sq_diracFundamentalMatrix_mono (hq.integrableOn_Icc_of_Ici t) hs hst z
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hεδ : 0 < ε * z₀.im := mul_pos hε hδ
  -- The open sets `{z | 1 / (ε δ) < J n z}` increase with `n` and cover `K`, so one contains `K`.
  obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun n : ℕ ↦ {z | (ε * z₀.im)⁻¹ < J n z})
    (fun n ↦ isOpen_lt continuous_const
      (continuous_integral_norm_sq_diracFundamentalMatrix (hq.integrableOn_Icc_of_Ici n)
        n.cast_nonneg))
    (fun z hz ↦ mem_iUnion.2 (((tendsto_integral_norm_sq_diracFundamentalMatrix_atTop hq
      (hKU hz)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _).exists)
    (Monotone.directed_le fun m n hmn z hz ↦
      lt_of_lt_of_le hz (hmono m.cast_nonneg (Nat.cast_le.2 hmn) z))
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_gt_atTop 0] with t hNt ht z hz
  have hJ : (ε * z₀.im)⁻¹ < J t z := (hN hz).trans_le (hmono N.cast_nonneg hNt z)
  have hzδ : z₀.im ≤ z.im := hmin hz
  have hJpos : 0 < J t z := (inv_pos.2 hεδ).trans hJ
  rw [dist_comm, dist_eq_norm]
  refine (norm_neg_div_sub_diracWeylFunction_le hq ht (hKU hz)).trans_lt ?_
  rw [inv_lt_comm₀ (mul_pos (hKU hz) hJpos) hε]
  calc ε⁻¹ = z₀.im * (ε * z₀.im)⁻¹ := by field_simp
    _ < z₀.im * J t z := by gcongr
    _ ≤ z.im * J t z := by gcongr

/-- `-E~(t, ·) / E(t, ·)` converges to the Weyl function locally uniformly on the upper
half-plane as `t → ∞`. -/
theorem tendstoLocallyUniformlyOn_neg_div_diracWeylFunction
    (hq : LocallyIntegrableOn q (Ici 0)) :
    TendstoLocallyUniformlyOn
      (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      (diracWeylFunction q) atTop {z | 0 < z.im} :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_lt continuous_const continuous_im)).2
    fun _ hKU hK ↦ tendstoUniformlyOn_neg_div_diracWeylFunction hq hK hKU

/-- **The Weyl function is holomorphic** on the upper half-plane. -/
theorem differentiableOn_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    DifferentiableOn ℂ (diracWeylFunction q) {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_neg_div_diracWeylFunction hq).differentiableOn ?_
    (isOpen_lt continuous_const continuous_im)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hqt := hq.integrableOn_Icc_of_Ici t
  have hqt' : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hqt
  exact fun z hz ↦ (((differentiable_diracHermiteBiehlerDirichlet hqt' z).neg.div
    (differentiable_diracHermiteBiehler hqt' z)
    (diracHermiteBiehler_ne_zero hqt ht (le_of_lt hz)))).differentiableWithinAt

/-- The Weyl function is analytic at every point of the upper half-plane. -/
theorem analyticOnNhd_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    AnalyticOnNhd ℂ (diracWeylFunction q) {z | 0 < z.im} :=
  (differentiableOn_diracWeylFunction hq).analyticOnNhd (isOpen_lt continuous_const continuous_im)

/-- The Weyl function does not vanish on the upper half-plane. -/
theorem diracWeylFunction_ne_zero (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    diracWeylFunction q z ≠ 0 := fun h ↦ by
  simpa [h] using im_diracWeylFunction_pos hq hz

/-- **The Dirichlet Weyl function.** In the upper half-plane, `E(t, z) / E~(t, z) → -1 / m(z)` as
`t → ∞`. -/
theorem tendsto_div_neg_inv_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0))
    (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z) atTop
      (𝓝 (-(diracWeylFunction q z)⁻¹)) := by
  refine (((tendsto_neg_div_diracWeylFunction hq hz).inv₀
    (diracWeylFunction_ne_zero hq hz)).neg).congr fun t ↦ ?_
  rw [neg_div, inv_neg, inv_div, neg_neg]

/-- The Dirichlet Weyl function `-1 / m` has positive imaginary part on the upper half-plane. -/
theorem im_neg_inv_diracWeylFunction_pos (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    0 < (-(diracWeylFunction q z)⁻¹).im := by
  simpa [inv_neg] using
    UpperHalfPlane.im_inv_neg_coe_pos ⟨diracWeylFunction q z, im_diracWeylFunction_pos hq hz⟩

/-- The Dirichlet Weyl function `-1 / m` is holomorphic on the upper half-plane. -/
theorem differentiableOn_neg_inv_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    DifferentiableOn ℂ (fun z ↦ -(diracWeylFunction q z)⁻¹) {z | 0 < z.im} :=
  ((differentiableOn_diracWeylFunction hq).inv fun _ hz ↦ diracWeylFunction_ne_zero hq hz).neg

/-- **The Weyl function of `-q`.** On the upper half-plane, `m_{-q} = -1 / m_q`, because the
Weyl approximants of `-q` are `-E~_{-q} / E_{-q} = E_q / E~_q`. -/
theorem diracWeylFunction_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    diracWeylFunction (-q) z = -(diracWeylFunction q z)⁻¹ := by
  have hq' : LocallyIntegrableOn (-q) (Ici 0) := hq.neg
  refine tendsto_nhds_unique (tendsto_neg_div_diracWeylFunction hq' hz) ?_
  refine (tendsto_div_neg_inv_diracWeylFunction hq hz).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [diracHermiteBiehler_neg_potential hq ht, diracHermiteBiehlerDirichlet_neg_potential hq ht,
    neg_mul, neg_neg, mul_div_mul_left _ _ I_ne_zero]

end TauCeti
