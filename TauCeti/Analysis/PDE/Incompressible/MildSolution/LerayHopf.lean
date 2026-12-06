/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.Analysis.PDE.Incompressible.MildSolution.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Fujita–Kato solutions are Leray–Hopf solutions

Let `E` be a real inner product space of dimension three with Lebesgue measure, let `ν > 0` and
`T > 0`, and let `u₀ ∈ L²_σ(E)`. A *Fujita–Kato solution* is a path `u` in `L⁴(0, T; H¹)` whose
image under the Sobolev embedding `H¹ ⊂ L⁶` is a mild solution of the Navier–Stokes equations at
almost every time,

`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds`,

as constructed in `TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato`. This file proves
that such a solution is a Leray–Hopf solution (`TauCeti.IsLerayHopfSolution`) with no force: it
takes values in `H¹_σ` at almost every time, it agrees almost everywhere with a path continuous in
time with values in `L²_σ(E)` that starts at `u₀`, and it satisfies the energy equality
`‖u(t)‖² + 2ν ∫₀ᵗ ‖∇u‖² = ‖u₀‖²` at every time of `[0, T]`. Every Leray–Hopf solution with the
same initial datum agrees with it at almost every time. The datum `u₀` lies in `L²`, so the energy
class needs no extra hypothesis.

## Main results

* `TauCeti.eq_six_of_finrank_eq_three` and `TauCeti.two_div_four_add_finrank_div_eq_one`: in
  dimension three the Sobolev conjugate of `2` is `6`, and the class `L⁴(0, T; L⁶)` of Fujita–Kato
  solutions is the Prodi–Serrin class `2/4 + 3/6 = 1`.
* `TauCeti.IsNavierStokesMildSolutionAE.memLp_four_sobolevEmbeddingTopL`: a Fujita–Kato solution
  lies in `L⁴(0, T; L⁶)`.
* `TauCeti.IsNavierStokesMildSolutionAE.exists_isNavierStokesWeakSolution`: it is a weak solution.
* `TauCeti.IsNavierStokesMildSolutionAE.exists_isLerayHopfSolution`: it is a Leray–Hopf solution,
  continuous in time with values in `L²_σ(E)`, with the energy equality.
* `TauCeti.IsNavierStokesMildSolutionAE.ae_eq_of_isLerayHopfSolution`: every Leray–Hopf solution
  with the same initial datum agrees with it at almost every time.

## The argument

Ladyzhenskaya's inequality puts `u` in `L⁴(0, T; L⁴)`, so the matrix force `F = -(u ⊗ u)` lies in
`L²(0, T; L²)`, and the linear Stokes system `∂ₜv - νΔv + ∇p = div F`, `v(0) = u₀`, has a weak
solution `v` continuous in time with values in `L²_σ(E)`
(`TauCeti.exists_isLinearStokesSolution`). Duhamel's formula for `v`
(`TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`) is the
integral equation of `u`, with its Duhamel integral taken in `L²` instead of `L⁶`. The two
integrals converge at almost every time and have the same integrand up to null sets, so `v = u` at
almost every time. Since `B(u, u) = div (u ⊗ u)`, `v` is then a weak solution of the Navier–Stokes
equations (`TauCeti.IsLinearStokesSolution.isNavierStokesWeakSolution`). It lies in the
Prodi–Serrin class `L⁴(0, T; L⁶)`, so it is a Leray–Hopf solution with the energy equality
(`TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp`), and weak–strong uniqueness
(`TauCeti.IsLerayHopfSolution.ae_eq_of_memLp`) identifies every Leray–Hopf solution with it.

## References

* H. Fujita, T. Kato, *On the Navier–Stokes initial value problem I*, Arch. Rational Mech. Anal. 16
  (1964), 269–315.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Corollary 3.3 and Theorem 3.4 (the energy equality for strong solutions).
* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018, Proposition 20
  (agreement of mild solutions with weak solutions obeying the energy inequality).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace
open WeakDerivStep (sobolevEmbeddingTopL coeFn_sobolevEmbeddingTopL)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T : ℝ}

/-! ### The exponents -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] in
/-- **The Sobolev conjugate of `2` in dimension three** is `6`: `1/6 + 1/3 = 1/2`. -/
theorem eq_six_of_finrank_eq_three (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) : r = 6 := by
  have h := toReal_inv_add_inv_eq_inv two_ne_zero hexp
  rw [hE, ENNReal.toReal_ofNat] at h
  have h6 : r.toReal = 6 := by
    have h' : r.toReal⁻¹ = 6⁻¹ := by norm_num at h ⊢; linarith
    exact inv_injective h'
  rw [← ENNReal.ofReal_toReal hr, h6, ENNReal.ofReal_ofNat]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] in
/-- **The Fujita–Kato class is a Prodi–Serrin class.** In dimension three the Sobolev conjugate
`r = 6` of `2` and the time exponent `4` satisfy `2/4 + d/r = 1`, that is `2/4 + 3/6 = 1`. -/
theorem two_div_four_add_finrank_div_eq_one (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    2 / ((4 : ℝ≥0) : ℝ) + finrank ℝ E / r.toReal = 1 := by
  rw [eq_six_of_finrank_eq_three hE hr hexp, hE]
  norm_num

/-! ### The Duhamel integrals -/

/-- The operator `e^{ντΔ} ℙ div` on `L²`, applied to tensor products of `L⁴` fields, is bounded by
a multiple of `τ^{-3/4}` for `0 < τ < T`: its norm is of order `τ^{-1/2}` in every dimension, and
`τ^{1/4} ≤ T^{1/4}`. -/
private theorem exists_norm_oseenConvolutionL_tensorLpL_le (hν : 0 < ν) :
    ∃ K : ℝ≥0, ∀ τ ∈ Ioo 0 T, ∀ x y : Lp E 4 (volume : Measure E),
      ‖oseenConvolutionL (le_refl (2 : ℝ≥0∞)) (ν * τ) (tensorLpL 2 x y)‖ ≤
        K * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖x‖ * ‖y‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  refine ⟨(C * ν ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ)).toNNReal, fun τ hτ x y ↦ ?_⟩
  have hτ₀ := hτ.1
  have h := hb (mul_pos hν hτ₀) (le_refl (2 : ℝ≥0∞))
  -- On `L²` the exponent `-1/2 - (d/2)(1/2 - 1/2)` is `-1/2` in every dimension.
  rw [sub_self, mul_zero, sub_zero, Real.mul_rpow hν.le hτ₀.le] at h
  have hτe : τ ^ (-(1 / 2 : ℝ)) ≤ T ^ (1 / 4 : ℝ) * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) := by
    have hsplit : -(1 / 2 : ℝ) = 1 / 4 + -(1 - ((4 : ℝ≥0) : ℝ)⁻¹) := by norm_num
    rw [hsplit, Real.rpow_add hτ₀]
    gcongr
    exact hτ.2.le
  rw [Real.coe_toNNReal _ (by have := hτ₀.trans hτ.2; positivity)]
  calc ‖oseenConvolutionL (le_refl (2 : ℝ≥0∞)) (ν * τ) (tensorLpL 2 x y)‖
      ≤ C * (ν ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) * (‖x‖ * ‖y‖) :=
        (le_of_opNorm_le _ h _).trans (mul_le_mul_of_nonneg_left (norm_tensorLpL_le x y)
          (by positivity))
    _ ≤ C * (ν ^ (-(1 / 2 : ℝ)) * (T ^ (1 / 4 : ℝ) * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)))) *
        (‖x‖ * ‖y‖) := by
        gcongr
    _ = _ := by ring

/-- For `V ∈ L⁴(0, T; L⁴)` the Duhamel integral
`∫₀ᵗ e^{ν(t-s)Δ} ℙ div (V ⊗ V)(s) ds` converges in `L²` at almost every time `t ∈ (0, T)`. -/
private theorem ae_intervalIntegrable_oseenConvolutionL_two (hν : 0 < ν)
    {V : ℝ → Lp E 4 (volume : Measure E)} (hV : MemLp V 4 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntervalIntegrable
      (fun s ↦ oseenConvolutionL (le_refl (2 : ℝ≥0∞)) (ν * (t - s)) (tensorLpL 2 (V s) (V s)))
      volume 0 t := by
  obtain ⟨K, hK⟩ := exists_norm_oseenConvolutionL_tensorLpL_le (E := E) (T := T) hν
  have hV' : MemLp V ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by
    rwa [ENNReal.coe_ofNat]
  exact ae_intervalIntegrable_clm_apply_bilin (X := Lp E 4 (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) 2 (volume : Measure E)) (W := Lp E 2 (volume : Measure E)) (q := 4)
    (B := tensorLpL 2) (S := fun τ ↦ oseenConvolutionL (le_refl (2 : ℝ≥0∞)) (ν * τ))
    (P₁ := .id ℝ _) (P₂ := .id ℝ _) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply le_rfl ENNReal.ofNat_ne_top hν) hK hV' hV'

variable {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **The linear Stokes solution with the force `-(u ⊗ u)` is the mild solution.** Let `u` be a
path in `H¹`, represented in `L⁴` by `V ∈ L⁴(0, T; L⁴)` and in `Lʳ` by `W ∈ L⁴(0, T; Lʳ)`, in a
Prodi–Serrin class `2/4 + d/r = 1`. If `W` is a mild solution with datum `u₀`, then a weak solution
`v` of the linear Stokes system with the force `-(V ⊗ V)` and initial value `u₀` agrees with `u` at
almost every time: Duhamel's formula for `v` in `L²` is the integral equation of `W`. -/
private theorem ae_subtypeₗᵢ_eq {ν : ℝ≥0} (hν : ν ≠ 0) {V : ℝ → Lp E 4 (volume : Measure E)}
    {W : ℝ → Lp E r (volume : Measure E)} (hV : MemLp V 4 (volume.restrict (Ioo 0 T)))
    (hW : MemLp W ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)))
    (hqr : 2 / ((4 : ℝ≥0) : ℝ) + finrank ℝ E / r.toReal = 1)
    (hVu : ∀ t, ⇑(V t) =ᵐ[volume] ⇑(WeakDerivStep.prev _ (u t)))
    (hWu : ∀ t, ⇑(W t) =ᵐ[volume] ⇑(WeakDerivStep.prev _ (u t)))
    (hW' : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) W)
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hL : IsLinearStokesSolution ν 0 (fun t ↦ -tensorLpL 2 (V t) (V t)) 0 T v)
    (hw : ContinuousOn w (Icc 0 T))
    (hvw : (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w) (hw₀ : w 0 = u₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t := by
  have hν' : 0 < (ν : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hν)
  have hF : MemLp (fun t ↦ -tensorLpL 2 (V t) (V t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hV hV
  filter_upwards [(isNavierStokesMildSolutionAE_iff _).1 hW', hvw,
    ae_restrict_mem measurableSet_Ioo,
    ae_intervalIntegrable_oseenConvolutionL_two hν' hV,
    ae_intervalIntegrable_oseenConvolutionL (p := p) (by norm_num) hqr hν' hW hW]
    with t hWt hwt ht h₂ hr
  -- Duhamel's formula for the linear Stokes solution, with its Oseen integral in `L²`.
  have key := hL.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν integrableOn_zero hF
    hw hvw (Ioo_subset_Icc_self ht) (by simpa only [map_neg, Pi.neg_def] using h₂.1.neg)
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero, sub_zero, hw₀, map_neg,
    integral_neg, ← sub_eq_add_neg, coe_realOperator_stokesSemigroup_apply] at key
  -- The Oseen integrals in `L²` and in `Lʳ` agree, since their integrands do.
  have hD : ⇑(∫ s in Ioc 0 t, oseenConvolutionL le_rfl ((ν : ℝ) * (t - s))
      (tensorLpL 2 (V s) (V s))) =ᵐ[volume]
        ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν W W t) := by
    rw [oseenDuhamel_def, intervalIntegral.integral_of_le ht.1.le]
    refine h₂.1.coeFn_integral_Lp_ae_eq hr.1 (.of_forall fun s ↦ ?_)
    rcases lt_or_ge 0 ((ν : ℝ) * (t - s)) with hs | hs
    · refine (coeFn_oseenConvolutionL _ hs _).trans (EventuallyEq.trans (.of_eq ?_)
        (coeFn_oseenConvolutionL _ hs _).symm)
      refine convolution_congr _ .rfl ?_
      filter_upwards [coeFn_tensorLpL (p := 2) (V s) (V s), coeFn_tensorLpL (p := p) (W s) (W s),
        hVu s, hWu s] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, h₄]
    · rw [oseenConvolutionL_of_nonpos _ hs, oseenConvolutionL_of_nonpos _ hs]
      exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  refine WeakDerivStep.ext (Lp.ext (ae_restrict_of_ae ?_))
  have hv : ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume (v t))) =
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  rw [hv, hwt, key]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hD, hWt, hWu t] with x h₂ h₃ h₄
  rw [Pi.sub_apply, h₂, ← h₄, h₃, Pi.sub_apply]

namespace IsNavierStokesMildSolutionAE

variable {hr : r ≠ ∞} {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹}

/-- **Fujita–Kato solutions lie in the Prodi–Serrin class `(q, r) = (4, 6)`.** The image in
`Lʳ` of a path `u ∈ L⁴(0, T; H¹)` under the Sobolev embedding lies in `L⁴(0, T; Lʳ)`. In dimension
three `r = 6` (`TauCeti.eq_six_of_finrank_eq_three`), and `2/4 + 3/6 = 1`
(`TauCeti.two_div_four_add_finrank_div_eq_one`). -/
theorem memLp_four_sobolevEmbeddingTopL (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) 4 (volume.restrict (Ioo 0 T)) :=
  (sobolevEmbeddingTopL (F := E) hr hexp).comp_memLp' hu'

/-- A path in `H¹_σ` that agrees with `u` at almost every time has, at almost every time, the same
field as the image of `u` under the Sobolev embedding. -/
theorem ae_coeFn_toLpL_ae_eq {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hvu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume]
        sobolevEmbeddingTopL hr hexp (u t) := by
  filter_upwards [hvu] with t ht
  rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply, ht]
  exact (coeFn_sobolevEmbeddingTopL hr hexp (u t)).symm

/-- **Fujita–Kato solutions are weak solutions.** Let `E` have dimension three, so that `r = 6`
and `p = 3`, and let `ν > 0` and `T > 0`. A path `u ∈ L⁴(0, T; H¹)` whose image in `Lʳ` is a mild
solution on `(0, T)` with initial datum `u₀ ∈ L²_σ(E)` agrees at almost every time with a weak
solution `v` of the Navier–Stokes equations on `(0, T)` with no force and initial value `u₀`. -/
theorem exists_isNavierStokesWeakSolution (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsNavierStokesWeakSolution ν 0 u₀ 0 T v := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  have hV : MemLp (fun t ↦ WeakDerivStep.toLpFourL hd (u t)) 4 (volume.restrict (Ioo 0 T)) :=
    (WeakDerivStep.toLpFourL (F := E) hd).comp_memLp' hu'
  have hF : MemLp (fun t ↦ -tensorLpL 2 (WeakDerivStep.toLpFourL hd (u t))
      (WeakDerivStep.toLpFourL hd (u t))) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hV hV
  obtain ⟨v, w, hL, hw, hvw, hw₀⟩ :=
    exists_isLinearStokesSolution (f := 0) hν hT.le integrableOn_zero hF u₀
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := by
    simpa using memLp_four_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hu'
  lift ν to ℝ≥0 using hν.le
  have hvu := ae_subtypeₗᵢ_eq (by exact_mod_cast hν.ne') hV hW
    (two_div_four_add_finrank_div_eq_one hE hr hexp)
    (fun t ↦ WeakDerivStep.coeFn_toLpFourL hd (u t))
    (fun t ↦ coeFn_sobolevEmbeddingTopL hr hexp (u t)) hu hL hw hvw hw₀
  refine ⟨v, hvu, hL.isNavierStokesWeakSolution hd hT ?_ hw hvw hw₀⟩
  filter_upwards [hvu] with t ht
  rw [← ht]
  exact coeFn_toLpL_ae_eq_toLpFourL hd (v t)

/-- **Fujita–Kato solutions are Leray–Hopf solutions with the energy equality.** Let `E` have
dimension three, so that `r = 6` and `p = 3`, and let `ν > 0` and `T > 0`. A path
`u ∈ L⁴(0, T; H¹)` whose image in `Lʳ` is a mild solution on `(0, T)` with initial datum
`u₀ ∈ L²_σ(E)` agrees at almost every time with a Leray–Hopf solution `v` with no force and initial
value `u₀`. Moreover `v` agrees almost everywhere on `(0, T)` with a path `w` continuous on `[0, T]`
with values in `L²_σ(E)`, `w 0 = u₀`, and the energy equality
`‖w t‖² + 2ν ∫₀ᵗ ‖∇v‖² = ‖u₀‖²` holds for every `t ∈ [0, T]`. -/
theorem exists_isLerayHopfSolution (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsLerayHopfSolution ν 0 u₀ 0 T v ∧
      ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧ w 0 = u₀ ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ^ 2 + 2 * ν * ∫ s in 0..t, gradientForm volume (v s) (v s) =
          ‖u₀‖ ^ 2 := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  have hr' : (finrank ℝ E : ℝ≥0∞) < r := by
    rw [eq_six_of_finrank_eq_three hE hr hexp, hE]
    norm_num
  have hqr := two_div_four_add_finrank_div_eq_one hE hr hexp
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := by
    simpa using memLp_four_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hu'
  obtain ⟨v, hvu, hv⟩ := hu.exists_isNavierStokesWeakSolution hE hν hT hu'
  have hvW := ae_coeFn_toLpL_ae_eq (hr := hr) (hexp := hexp) hvu
  obtain ⟨w, hw, hvw, hw₀⟩ :=
    hv.exists_continuousOn_ae_eq_of_memLp hd integrableOn_zero hr' hqr hW hvW
  refine ⟨v, hvu, hv.isLerayHopfSolution_of_memLp hd integrableOn_zero hr' hqr hW hvW, w, hw, hvw,
    hw₀, fun t ht ↦ ?_⟩
  have h := hv.norm_sq_add_two_mul_integral_eq_of_memLp hd integrableOn_zero hr' hqr hW hvW hw hvw
    (left_mem_Icc.2 hT.le) ht
  simpa [hw₀] using h

/-- **Leray–Hopf solutions agree with the Fujita–Kato solution.** Let `E` have dimension three, so
that `r = 6` and `p = 3`, and let `ν > 0`. Let `u ∈ L⁴(0, T; H¹)` be a path whose image in `Lʳ` is
a mild solution on `(0, T)` with initial datum `u₀ ∈ L²_σ(E)`. Every Leray–Hopf solution `v` on
`(0, T)` with no force and initial value `u₀` agrees with `u` at almost every time. -/
theorem ae_eq_of_isLerayHopfSolution (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hv : IsLerayHopfSolution ν 0 u₀ 0 T v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty_of_le hT]
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  have hr' : (finrank ℝ E : ℝ≥0∞) < r := by
    rw [eq_six_of_finrank_eq_three hE hr hexp, hE]
    norm_num
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := by
    simpa using memLp_four_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hu'
  obtain ⟨z, hzu, hz⟩ := hu.exists_isNavierStokesWeakSolution hE hν hT hu'
  filter_upwards [hv.ae_eq_of_memLp hd hν hz integrableOn_zero hr'
    (two_div_four_add_finrank_div_eq_one hE hr hexp) hW
    (ae_coeFn_toLpL_ae_eq (hr := hr) (hexp := hexp) hzu), hzu] with t h₁ h₂
  rw [h₁, h₂]

end IsNavierStokesMildSolutionAE

end TauCeti
