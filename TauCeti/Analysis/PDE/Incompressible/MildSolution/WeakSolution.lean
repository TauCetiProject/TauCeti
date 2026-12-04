/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
public import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.Analysis.PDE.Incompressible.MildSolution.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin

/-!
# Weak solutions of the Navier–Stokes equations in the plane are mild solutions

Let `E` be a real inner product space of dimension two with Lebesgue measure and let `ν > 0`. This
file proves that a weak solution `u` of the Navier–Stokes equations on `(0, T) × E` with no force
and initial value `u₀ ∈ L²_σ(E)` (`TauCeti.IsNavierStokesWeakSolution`) is a mild solution:

`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds`

for almost every `t ∈ (0, T)`, with the Duhamel integral taken in `L⁴(E; E)`
(`TauCeti.IsNavierStokesMildSolutionAE`). By Ladyzhenskaya's inequality the solution lies in
`L⁴(0, T; L⁴)`, which in the plane is the Prodi–Serrin class `2/4 + 2/4 = 1`, so it is the only
mild solution there with the datum `u₀`. Together with the continuity of planar weak solutions in
`L²` (`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`), this
identifies the weak solution with the mild solution in `C([0, T]; L²) ∩ L⁴((0, T) × E)`.

The `L⁴`-valued path of the theorems is any `U` with `U(t) = u(t)` almost everywhere for almost
every `t`. The embedding `TauCeti.WeakDerivStep.toLpFourL` of `H¹(E; E)` into `L⁴` provides one.

## Main results

* `TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_eq_divergenceL`: in dimension
  `d ∈ {2, 3, 4}`, the convective term is a divergence, `B(u, v) = ℙ div (v ⊗ u)` as functionals
  on `H¹_σ(E)`.
* `TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`: in dimension `d ∈ {2, 3, 4}`, a
  weak solution of the Navier–Stokes equations solves the linear Stokes system with the matrix
  force `-(u ⊗ u)`.
* `TauCeti.IsNavierStokesWeakSolution.memLp_eight_div_finrank`,
  `TauCeti.IsNavierStokesWeakSolution.memLp_four_of_finrank_eq_two`: in dimension
  `d ∈ {2, 3, 4}` a weak solution lies in `L^{8/d}(0, T; L⁴)`, so in `L⁴(0, T; L⁴)` in the plane.
* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesMildSolutionAE_of_finrank_eq_two`: in the
  plane a weak solution with no force is a mild solution at almost every time.
* `TauCeti.IsNavierStokesWeakSolution.ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two`:
  it is the only mild solution in `L⁴(0, T; L⁴)` with its initial datum.

## The argument

Since `div u = 0`, the convective term `B(u, u) = ℙ (u · ∇) u` is the functional
`v ↦ ∫ ⟪u ⊗ u, ∇v⟫` on `H¹_σ(E)`, which is `-div (u ⊗ u)`. So the Gelfand-triple equation
`∂ₜu = νΔu - B(u, u)` of a weak solution says that `u` solves the linear Stokes system with the
matrix force `F = -(u ⊗ u)`. In the plane `F ∈ L²(0, T; L²)` by Ladyzhenskaya's inequality, so
Duhamel's formula for the linear Stokes system with a divergence force
(`TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`) gives
the integral equation in `L²` at every time at which its Duhamel integral converges in `L²`. The
operator `e^{τΔ} ℙ div` has norm of order `τ^{-1/2}` from `L²` to `L²` and `τ^{-3/4}` from `L²` to
`L⁴`. Both are bounded by a multiple of `τ^{-3/4}` for `τ < T`, so both Duhamel integrals
converge at almost every time (`TauCeti.ae_intervalIntegrable_clm_apply_bilin`) and agree there
(`TauCeti.oseenDuhamel_ae_eq`).

## References

* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70, Theorem 4.1
  (uniqueness and regularity of planar weak solutions).
* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Chapter 12 (weak solutions and the integral equation).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787, §2.1
  (the Oseen kernel and Duhamel's formula).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SolenoidalW1p

/-- **The convective term is a divergence.** In dimension `d ∈ {2, 3, 4}`, the convective term
`B(u, v) = ℙ (u · ∇) v` on `H¹_σ(E)` is the functional `div (v ⊗ u)`, that is
`w ↦ -∫ ⟪v ⊗ u, ∇w⟫`, where `(v ⊗ u)(x) h = ⟪u(x), h⟫ v(x)` is formed in `L⁴`. -/
theorem convectiveFormL_apply_apply_eq_divergenceL (hd : finrank ℝ E ∈ Icc 2 4)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    convectiveFormL hd u v = divergenceL volume
      (tensorLpL 2 (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v))
        (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u))) := by
  ext w
  rw [convectiveFormL_apply_apply_eq_neg, convectiveFormL_apply_apply_apply,
    divergenceL_apply_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorLpL (p := 2) (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v))
      (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u)),
    WeakDerivStep.coeFn_toLpFourL hd (subtypeₗᵢ E 2 volume v),
    WeakDerivStep.coeFn_toLpFourL hd (subtypeₗᵢ E 2 volume u)] with x h₁ h₂ h₃
  rw [h₁, hilbertSchmidtInner_rankOne_left, h₂, h₃, real_inner_comm]
  simp [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL]

end SolenoidalW1p

namespace IsNavierStokesWeakSolution

variable {ν a b T : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {U : ℝ → Lp E 4 (volume : Measure E)}

/-- An `L⁴` path that agrees with `u` almost everywhere in space is its image under the embedding
of `H¹` into `L⁴`. -/
private theorem ae_eq_toLpFourL (hd : finrank ℝ E ∈ Icc 2 4) {μ : Measure ℝ}
    (huU : ∀ᵐ t ∂μ, ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    ∀ᵐ t ∂μ, U t = WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)) := by
  filter_upwards [huU] with t ht
  refine Lp.ext (ht.symm.trans (EventuallyEq.trans (.of_forall fun x ↦ ?_)
    (WeakDerivStep.coeFn_toLpFourL hd _).symm))
  simp [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL]

/-- **Weak solutions solve the linear Stokes system.** In dimension `d ∈ {2, 3, 4}`, let
`f ∈ L¹(a, b; L²)`. A weak solution `u` of the Navier–Stokes equations on `(a, b)` is a weak
solution of the linear Stokes system `∂ₜu - νΔu + ∇p = f + div F` with the matrix force
`F = -(U ⊗ U)`, for any `L⁴` path `U` that agrees with `u` almost everywhere in space at almost
every time, such as its image under `TauCeti.WeakDerivStep.toLpFourL`. -/
theorem isLinearStokesSolution (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    IsLinearStokesSolution ν f (fun t ↦ -tensorLpL 2 (U t) (U t)) a b u where
  memLp := h.memLp
  hasWeakLineDerivOn v := by
    refine (((h.hasWeakLineDerivOn_gelfandDual hd hf).clm_comp (apply ℝ ℝ v)).congr_ae
      (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
    · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
    filter_upwards [ae_eq_toLpFourL hd huU] with t ht
    simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, map_neg, ht,
      convectiveFormL_apply_apply_eq_divergenceL hd]
    ring

/-- **Weak solutions lie in `L^{8/d}(a, b; L⁴)`.** In dimension `d ∈ {2, 3, 4}`, Ladyzhenskaya's
inequality puts a weak solution in `L^{8/d}(a, b; L⁴)`, that is in `L⁴(a, b; L⁴)` for `d = 2` and
in `L^{8/3}(a, b; L⁴)` for `d = 3`: so does every `L⁴` path `U` that agrees with `u` almost
everywhere in space at almost every time. -/
theorem memLp_eight_div_finrank (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    MemLp U (8 / finrank ℝ E) (volume.restrict (Ioo a b)) := by
  have hu : AEStronglyMeasurable (fun t ↦ subtypeₗᵢ E 2 volume (u t))
      (volume.restrict (Ioo a b)) :=
    (subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable
  refine (WeakDerivStep.memLp_toLpFourL_comp hd hu ?_ ?_).ae_eq
    ((ae_eq_toLpFourL hd huU).mono fun _ h ↦ h.symm)
  · refine h.memLp_top.of_le (by simpa only [WeakDerivStep.prevL_apply] using
      (WeakDerivStep.prevL _).continuous.comp_aestronglyMeasurable hu) (.of_forall fun t ↦ ?_)
    rw [coe_toLpL_apply, WeakDerivStep.norm_topBaseL, ContinuousLinearMap.id_apply]
  · refine h.memLp.of_le (by simpa only [WeakDerivStep.weakFDerivL_apply] using
      (WeakDerivStep.weakFDerivL _).continuous.comp_aestronglyMeasurable hu)
      (.of_forall fun t ↦ ?_)
    rw [← (subtypeₗᵢ E 2 volume).norm_map (u t)]
    exact WeakDerivStep.norm_weakFDeriv_le _ _

/-- **Weak solutions in the plane lie in `L⁴(a, b; L⁴)`**, by Ladyzhenskaya's inequality: so does
every `L⁴` path `U` that agrees with `u` almost everywhere in space at almost every time. -/
theorem memLp_four_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    MemLp U 4 (volume.restrict (Ioo a b)) := by
  have h₈ := h.memLp_eight_div_finrank (by rw [hd]; norm_num) huU
  rwa [hd, Nat.cast_ofNat, show (8 : ℝ≥0∞) / 2 = 4 from
    ((ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 (by norm_num)).symm] at h₈

/-- In the plane, the operator `e^{ντΔ} ℙ div` from `L²` to `L^q`, `2 ≤ q ≤ 4`, applied to tensor
products of `L⁴` fields, is bounded by a multiple of `τ^{-3/4}` for `0 < τ < T`. Its norm is of
order `τ^{-1 + 1/q}`, and the extra power `τ^{1/q - 1/4}` is at most `T^{1/q - 1/4}`. -/
private theorem exists_norm_oseenConvolutionL_tensorLpL_le (hd : finrank ℝ E = 2) (hν : 0 < ν)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hq₄ : q ≤ 4) :
    ∃ K : ℝ≥0, ∀ τ ∈ Ioo 0 T, ∀ x y : Lp E 4 (volume : Measure E),
      ‖oseenConvolutionL hq (ν * τ) (tensorLpL 2 x y)‖ ≤
        K * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖x‖ * ‖y‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  have hq' : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono (hq₄.trans_lt ENNReal.ofNat_lt_top).ne hq
  have hq₄' : q.toReal ≤ 4 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq₄
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = 1 / q.toReal - 1 / 4 := ⟨_, rfl⟩
  have he : 0 ≤ e := he_def ▸ sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hq₄')
  refine ⟨(C * ν ^ (e - 3 / 4) * T ^ e).toNNReal, fun τ hτ x y ↦ ?_⟩
  have hτ₀ := hτ.1
  have h := hb (mul_pos hν hτ₀) hq
  rw [hd, ENNReal.toReal_ofNat, Real.mul_rpow hν.le hτ₀.le,
    show -(1 / 2 : ℝ) - ((2 : ℕ) : ℝ) / 2 * (1 / 2 - 1 / q.toReal) = e - 3 / 4 by
      rw [he_def]; push_cast; ring] at h
  have hτe : τ ^ (e - 3 / 4) ≤ T ^ e * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) := by
    rw [show e - 3 / 4 = e + -(1 - ((4 : ℝ≥0) : ℝ)⁻¹) by norm_num; ring,
      Real.rpow_add hτ₀]
    gcongr
    exact hτ.2.le
  rw [Real.coe_toNNReal _ (by have := hτ₀.trans hτ.2; positivity)]
  calc ‖oseenConvolutionL hq (ν * τ) (tensorLpL 2 x y)‖
      ≤ C * (ν ^ (e - 3 / 4) * τ ^ (e - 3 / 4)) * (‖x‖ * ‖y‖) :=
        (le_of_opNorm_le _ h _).trans (mul_le_mul_of_nonneg_left (norm_tensorLpL_le x y)
          (by positivity))
    _ ≤ C * (ν ^ (e - 3 / 4) * (T ^ e * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)))) * (‖x‖ * ‖y‖) := by
        gcongr
    _ = _ := by ring

/-- In the plane, for `U ∈ L⁴(0, T; L⁴)` and `2 ≤ q ≤ 4`, the Duhamel integral
`∫₀ᵗ e^{ν(t-s)Δ} ℙ div (U ⊗ U)(s) ds` converges in `L^q` at almost every time `t ∈ (0, T)`. -/
private theorem ae_intervalIntegrable_oseenConvolutionL (hd : finrank ℝ E = 2) (hν : 0 < ν)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hq₄ : q ≤ 4)
    (hU : MemLp U 4 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntervalIntegrable
      (fun s ↦ oseenConvolutionL hq (ν * (t - s)) (tensorLpL 2 (U s) (U s))) volume 0 t := by
  obtain ⟨K, hK⟩ := exists_norm_oseenConvolutionL_tensorLpL_le (T := T) hd hν hq hq₄
  have hU' : MemLp U ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by
    rwa [ENNReal.coe_ofNat]
  exact ae_intervalIntegrable_clm_apply_bilin (X := Lp E 4 (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) 2 (volume : Measure E)) (W := Lp E q (volume : Measure E)) (q := 4)
    (B := tensorLpL 2)
    (S := fun τ ↦ oseenConvolutionL hq (ν * τ)) (P₁ := .id ℝ _) (P₂ := .id ℝ _) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply hq (hq₄.trans_lt ENNReal.ofNat_lt_top).ne hν) hK
    hU' hU'

/-- **Weak solutions in the plane are mild solutions.** In dimension two, let `ν > 0` and let `u` be
a weak solution of the Navier–Stokes equations on `(0, T)` with no force and initial value
`u₀ ∈ L²_σ(E)`. Every `L⁴` path `U` that agrees with `u` almost everywhere in space at almost every
time, such as its image under `TauCeti.WeakDerivStep.toLpFourL`, solves the integral equation
`U(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (U ⊗ U)(s) ds` at almost every `t ∈ (0, T)`, with the
integral in `L⁴`. -/
theorem isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T (u₀ : Lp E 2 (volume : Measure E))
      U := by
  have hd' : finrank ℝ E ∈ Icc 2 4 := by rw [hd]; norm_num
  have hU₄ := h.memLp_four_of_finrank_eq_two hd huU
  lift ν to ℝ≥0 using hν.le
  have hν₀ : ν ≠ 0 := by exact_mod_cast hν.ne'
  have hL := h.isLinearStokesSolution hd' integrableOn_zero huU
  have hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hU₄ hU₄
  obtain ⟨w, hw, hwu, hw₀⟩ := h.exists_continuousOn_ae_eq_of_finrank_eq_two hd integrableOn_zero
  rw [isNavierStokesMildSolutionAE_iff]
  filter_upwards [huU, hwu, ae_restrict_mem measurableSet_Ioo,
    ae_intervalIntegrable_oseenConvolutionL hd hν le_rfl (by norm_num) hU₄,
    ae_intervalIntegrable_oseenConvolutionL hd hν (ENNReal.HolderTriple.le 4 4 2) le_rfl hU₄]
    with t hUt hwt ht h₂ h₄
  -- Duhamel's formula for the linear Stokes system, with its Oseen integral in `L²`.
  have hO : IntegrableOn (fun s ↦ oseenConvolutionL le_rfl ((ν : ℝ) * (t - s))
      (-tensorLpL 2 (U s) (U s))) (Ioc 0 t) := by
    simpa only [map_neg, Pi.neg_def] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 h₂).neg
  have key := hL.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν₀ integrableOn_zero hF
    hw hwu (Ioo_subset_Icc_self ht) hO
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero, sub_zero, hw₀, map_neg,
    integral_neg, ← sub_eq_add_neg,
    coe_realOperator_stokesSemigroup_apply] at key
  rw [← intervalIntegral.integral_of_le ht.1.le, ← oseenDuhamel_def] at key
  rw [← hwt] at key
  rw [key] at hUt
  -- The Oseen integrals in `L²` and in `L⁴` agree.
  refine hUt.symm.trans ((Lp.coeFn_sub _ _).trans ?_)
  filter_upwards [oseenDuhamel_ae_eq (le_rfl : (2 : ℝ≥0∞) ≤ 2) (ENNReal.HolderTriple.le 4 4 2)
    ht.1.le h₂ h₄] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- **Uniqueness of mild solutions in the plane.** In dimension two, let `ν > 0` and let `u` be a
weak solution of the Navier–Stokes equations on `(0, T)` with no force and initial value
`u₀ ∈ L²_σ(E)`, and `U` an `L⁴` path that agrees with `u` almost everywhere in space at almost every
time. Every mild solution `V ∈ L⁴(0, T; L⁴)` at almost every time with the datum `u₀` agrees with
`U` at almost every time. -/
theorem ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t)
    {V : ℝ → Lp E 4 (volume : Measure E)}
    (hV : IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) V)
    (hV₄ : MemLp V 4 (volume.restrict (Ioo 0 T))) :
    V =ᵐ[volume.restrict (Ioo 0 T)] U :=
  hV.ae_eq (h.isNavierStokesMildSolutionAE_of_finrank_eq_two hd hν huU) (q := 4) (by norm_num)
    (by rw [hd]; norm_num) hν (by simpa using hV₄)
    (by simpa using h.memLp_four_of_finrank_eq_two hd huU)

end IsNavierStokesWeakSolution

end TauCeti
