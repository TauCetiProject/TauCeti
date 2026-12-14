/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes.HalfEnergy
public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
public import TauCeti.Analysis.PDE.Incompressible.MildSolution.LerayHopf
public import TauCeti.Analysis.Sobolev.BesselPotential.HomogeneousEmbedding
import TauCeti.MeasureTheory.Function.Holder

/-!
# Fujita–Kato solutions with data in `H^{1/2}` stay in `H^{1/2}`

Let `E` have dimension three and `ν > 0`. Let `u ∈ L⁴(0, T; H¹)` be a Fujita–Kato solution of the
Navier–Stokes equations on `(0, T)` with no force and initial datum `u₀ ∈ L²_σ(E) ∩ H^{1/2}`, such
as the one of `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE`. It agrees almost everywhere
with a Leray–Hopf solution `v` that has a continuous representative `w` in `L²_σ(E)`
(`TauCeti.IsNavierStokesMildSolutionAE.exists_isLerayHopfSolution`). This file shows that

`sup_{t ∈ [0, T]} |w(t)|_{\dot H^{1/2}} < ∞`  and  `∫₀ᵀ |v(r)|²_{\dot H^{3/2}} dr < ∞`,

with a bound uniform in `t ∈ [0, T]`
(`TauCeti.IsNavierStokesMildSolutionAE.exists_eHomogeneousSobolevNorm_le`).
This is the regularity `L^∞(0, T; H^{1/2}) ∩ L²(0, T; H^{3/2})` of Fujita and Kato. Continuity in
time with values in `H^{1/2}` and the smoothing of the solution for positive times are not proved
here.

## The argument

The solution `v` solves the linear Stokes system `∂ₜv - νΔv + ∇p = div F` with the force
`F = -u ⊗ u` (`TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`), and the `\dot H^{1/2}`
energy estimate for that system
(`TauCeti.IsLinearStokesSolution.eHomogeneousSobolevNorm_sq_add_le`) applies once the force is
bounded on fields `y` with finite `|y|_{\dot H^{1/2}}`:

`|⟨div F, y⟩| = |∫ ⟪(v · ∇) v, y⟫| ≤ ‖∇v‖₂ ‖v‖₆ ‖y‖₃ ≤ C ‖u‖²_{H¹} (‖y‖₂ + |y|_{\dot H^{1/2}})`,

by Hölder's inequality, the Sobolev embedding `H¹ ⊆ L⁶` and the embedding `H^{1/2} ⊆ L³`
(`MeasureTheory.Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm`), which gives
`TauCeti.exists_abs_convectiveFormL_le`. Since `u ∈ L⁴(0, T; H¹)`, the factor `G = C ‖u‖²_{H¹}`
lies in `L²(0, T)` (`TauCeti.exists_memLp_abs_divergenceL_tensorLpL_le`).

## References

* H. Fujita, T. Kato, *On the Navier–Stokes initial value problem I*, Arch. Rational Mech. Anal. 16
  (1964), 269–315, Theorem 3.1.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, Chapter 7.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p Real
open scoped ENNReal NNReal InnerProductSpace
open WeakDerivStep (sobolevEmbeddingTopL)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T : ℝ}

/-- **The convective force on fields in `H^{1/2}`.** Let `E` have dimension three, so that `r = 6`.
There is `C` such that for all `v, y ∈ H¹_σ(E)` with `|y|_{\dot H^{1/2}}` finite,
`|∫ ⟪(v · ∇) v, y⟫| ≤ C ‖v‖²_{H¹} (‖y‖₂ + |y|_{\dot H^{1/2}})`. -/
theorem exists_abs_convectiveFormL_le (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |convectiveFormL (finrank_mem_Icc_of_finrank_eq_three hE) v v y| ≤
        C * ‖v‖ ^ 2 * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
          (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
            (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal) := by
  have : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have : ENNReal.HolderTriple 3 r 2 := ⟨by rw [add_comm]; simpa [hE] using hexp⟩
  obtain ⟨K, hK⟩ := Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm
    (E := E) (F := WithLp 2 (Complexification E)) (s := 1 / 2) (q := 3) (by norm_num)
    (by rw [hE]; norm_num)
  set S := sobolevEmbeddingTopL (F := E) hr hexp
  refine ⟨K * ‖S‖, by positivity, fun v y hy ↦ ?_⟩
  set Y := (toLpL E 2 volume y : Lp E 2 (volume : Measure E))
  set β := Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E Y) (1 / 2)
  -- `‖y‖₃ ≤ K (‖y‖₂ + |y|_{\dot H^{1/2}})`, through the complexification.
  have hY : eLpNorm Y 3 volume ≤ K * (ENNReal.ofReal ‖Y‖ + β) := by
    have h := hK (complexificationOfRealLpₗᵢ E E Y)
    have e₁ : eLpNorm (complexificationOfRealLpₗᵢ E E Y) (3 : ℝ≥0) volume = eLpNorm Y 3 volume := by
      rw [ENNReal.coe_ofNat]
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [LinearIsometry.coeFn_compLpₗᵢ (WithLp.complexificationOfRealₗᵢ E) Y]
        with x hx
      rw [hx, LinearIsometry.norm_map]
    rwa [e₁, ← ofReal_norm, LinearIsometry.norm_map] at h
  have hYf : eLpNorm Y 3 volume ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hy⟩)) hY
  have hYm : MemLp Y 3 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 hYf)
  have hY' : (eLpNorm Y 3 volume).toReal ≤ K * (‖Y‖ + β.toReal) := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hy⟩)) hY).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top hy, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  -- `‖v‖₆ ≤ ‖S‖ ‖v‖_{H¹}`, through the Sobolev embedding.
  have hS : ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume]
      S (subtypeₗᵢ E 2 volume v) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
    exact (WeakDerivStep.coeFn_sobolevEmbeddingTopL hr hexp _).symm
  have hVm : MemLp (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) r volume :=
    (Lp.memLp _).ae_eq hS.symm
  have hV : (eLpNorm (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) r volume).toReal ≤
      ‖S‖ * ‖v‖ := by
    rw [eLpNorm_congr_ae hS, ← Lp.norm_def, ← (subtypeₗᵢ E 2 volume).norm_map v]
    exact S.le_opNorm _
  have hD : (eLpNorm (weakFDerivL E 2 volume v) 2 volume).toReal ≤ ‖v‖ := by
    rw [← Lp.norm_def]
    exact norm_weakFDerivL_apply_le v
  rw [← Real.norm_eq_abs, convectiveFormL_apply_apply_apply]
  refine (norm_integral_inner_apply_le_of_holderTriple hVm (Lp.memLp _) hYm).trans ?_
  calc (eLpNorm Y 3 volume).toReal * ((eLpNorm (weakFDerivL E 2 volume v) 2 volume).toReal *
        (eLpNorm (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) r volume).toReal) ≤
        (K * (‖Y‖ + β.toReal)) * (‖v‖ * (‖S‖ * ‖v‖)) := by gcongr
    _ = _ := by ring

/-- **The convective force of a path in `L⁴(0, T; H¹)`.** Let `E` have dimension three, so that
`r = 6`, let `u ∈ L⁴(0, T; H¹)` and let `v` be a path in `H¹_σ(E)` that agrees with `u` at almost
every time. There is `G ∈ L²(0, T)` such that for almost every `s ∈ (0, T)` and every
`y ∈ H¹_σ(E)` with `|y|_{\dot H^{1/2}}` finite,
`|⟨div (u(s) ⊗ u(s)), y⟩| ≤ G(s) (‖y‖₂ + |y|_{\dot H^{1/2}})`. One can take
`G = C ‖u‖²_{H¹}`. -/
theorem exists_memLp_abs_divergenceL_tensorLpL_le (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    {u : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hvu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) :
    ∃ G : ℝ → ℝ, MemLp G 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
        Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
        |divergenceL volume (-tensorLpL 2
          (WeakDerivStep.toLpFourL (finrank_mem_Icc_of_finrank_eq_three hE) (u s))
          (WeakDerivStep.toLpFourL (finrank_mem_Icc_of_finrank_eq_three hE) (u s))) y| ≤
          G s * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
            (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
              (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal) := by
  obtain ⟨K, -, hK⟩ := exists_abs_convectiveFormL_le hE hr hexp
  refine ⟨fun t ↦ K * ‖u t‖ ^ 2, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq ((hu'.aestronglyMeasurable.norm.pow 2).const_mul K)).2 ?_
    have h4 : Integrable (fun t ↦ ‖u t‖ ^ 4) (volume.restrict (Ioo 0 T)) := by
      refine (hu'.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (ae_of_all _ fun t ↦ ?_)
      rw [ENNReal.toReal_ofNat]
      exact_mod_cast Real.rpow_natCast ‖u t‖ 4
    exact (h4.const_mul (K ^ 2)).congr (ae_of_all _ fun t ↦ by
      simp only [Pi.pow_apply]
      ring)
  filter_upwards [hvu] with s hs y hy
  have hB := convectiveFormL_apply_apply_eq_divergenceL
    (finrank_mem_Icc_of_finrank_eq_three hE) (v s) (v s)
  rw [hs] at hB
  rw [map_neg, neg_apply, abs_neg, ← hB]
  refine (hK (v s) y hy).trans_eq ?_
  rw [← (subtypeₗᵢ E 2 volume).norm_map (v s), hs]

/-- **Fujita–Kato solutions with data in `H^{1/2}` are bounded in `H^{1/2}`.** Let `E` have
dimension three, so that `r = 6` and `p = 3`, and let `ν > 0` and `T > 0`. Let `u ∈ L⁴(0, T; H¹)`
be a path whose image in `Lʳ` is a mild solution on `(0, T)` with initial datum `u₀ ∈ L²_σ(E)`,
and suppose that `u₀ ∈ H^{1/2}`. Then `u` agrees at almost every time with a Leray–Hopf solution
`v` with no force and initial value `u₀`, which agrees almost everywhere on `(0, T)` with a path
`w` continuous on `[0, T]` with values in `L²_σ(E)`, `w 0 = u₀`, and there is `C` with

`|w(t)|²_{\dot H^{1/2}} + ν ∫₀ᵗ |v(r)|²_{\dot H^{3/2}} dr ≤ C`

for every `t ∈ [0, T]`. Seminorms of real fields are those of their complexifications. -/
theorem IsNavierStokesMildSolutionAE.exists_eHomogeneousSobolevNorm_le {hr : r ≠ ∞}
    {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {u : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T)))
    (hu₀ : TemperedDistribution.MemSobolev (1 / 2) 2 (Lp.toTemperedDistribution
      (complexificationOfRealLpₗᵢ E E (u₀ : Lp E 2 (volume : Measure E))))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsLerayHopfSolution ν 0 u₀ 0 T v ∧
      ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧ w 0 = u₀ ∧
        ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T,
          Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
            (w t : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 +
            ENNReal.ofReal ν * ∫⁻ s in Ioo 0 t, Lp.eHomogeneousSobolevNorm
              (complexificationOfRealLpₗᵢ E E
                (toLpL E 2 volume (v s) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 ≤ C := by
  have hd := finrank_mem_Icc_of_finrank_eq_three hE
  obtain ⟨v, hvu, hv, w, hw, hvw, hw₀, -⟩ := hu.exists_isLerayHopfSolution hE hν hT hu'
  refine ⟨v, hvu, hv, w, hw, hvw, hw₀, ?_⟩
  -- The linear Stokes system with the force `F = -(u ⊗ u)`.
  set U := fun t ↦ WeakDerivStep.toLpFourL hd (u t)
  have hV : MemLp U 4 (volume.restrict (Ioo 0 T)) :=
    (WeakDerivStep.toLpFourL (F := E) hd).comp_memLp' hu'
  have hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hV hV
  have hL : IsLinearStokesSolution ν 0 (fun t ↦ -tensorLpL 2 (U t) (U t)) 0 T v := by
    refine hv.toIsNavierStokesWeakSolution.isLinearStokesSolution hd integrableOn_zero ?_
    filter_upwards [hvu] with t ht
    simp only [U]
    rw [← ht]
    exact coeFn_toLpL_ae_eq_toLpFourL hd (v t)
  -- The bound `G = C ‖u‖²_{H¹}` on the force, in `L²(0, T)`.
  obtain ⟨G, hG, hFG⟩ := exists_memLp_abs_divergenceL_tensorLpL_le hE hr hexp hu' hvu
  -- The `\dot H^{1/2}` energy estimate, with the integrals up to `T`.
  have hDi : IntervalIntegrable (fun s ↦ gradientForm volume (v s) (v s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (memLp_one_iff_integrable.1
      ((gradientForm volume).memLp_of_bilin 1 hL.memLp hL.memLp))
  have hGi : IntervalIntegrable (fun s ↦ G s ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hG.integrable_sq
  set X := (ν * ∫ s in (0 : ℝ)..T, gradientForm volume (v s) (v s)) +
    2 / ν * ∫ s in (0 : ℝ)..T, G s ^ 2
  set C₀ := ENNReal.ofReal (8 / (1 - exp (-1))) * (Lp.eHomogeneousSobolevNorm
    (complexificationOfRealLpₗᵢ E E (u₀ : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 +
      ENNReal.ofReal X) with hC₀d
  have hC₀ : C₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ?_, ENNReal.ofReal_ne_top⟩)
    exact (Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev (by norm_num) _).2 hu₀
  refine ⟨C₀.toNNReal, fun t ht ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC₀]
  refine (hL.eHomogeneousSobolevNorm_sq_add_le hν hF hw hvw hG hFG ht).trans ?_
  rw [hw₀, hC₀d]
  gcongr
  -- The integrals up to `t` are at most those up to `T`.
  have hD : ∫ s in (0 : ℝ)..t, gradientForm volume (v s) (v s) ≤
      ∫ s in (0 : ℝ)..T, gradientForm volume (v s) (v s) :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun s ↦ gradientForm_self_nonneg (v s)) hDi
  have hGG : ∫ s in (0 : ℝ)..t, G s ^ 2 ≤ ∫ s in (0 : ℝ)..T, G s ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun s ↦ sq_nonneg (G s)) hGi
  have h2ν : 0 ≤ 2 / ν := by positivity
  linarith [mul_le_mul_of_nonneg_left hD hν.le, mul_le_mul_of_nonneg_left hGG h2ν]

end TauCeti
