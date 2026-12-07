/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.DyadicEnergy
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes.Heat
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt

/-!
# An energy estimate in `\dot H^{1/2}` for the linear Stokes system

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `ν > 0`, and let
`u` be a weak solution on `(a, b)` of the linear Stokes system `∂ₜu - νΔu + ∇p = div F`, with
continuous representative `w` in `L²_σ(E)`. Suppose that the force `F` acts on the solenoidal
fields `y` with `|y|_{\dot H^{1/2}}` finite through a bound
`|⟨div F(r), y⟩| ≤ G(r) (‖y‖₂ + |y|_{\dot H^{1/2}})` with `G ∈ L²(a, b)`. Then for every
`t ∈ [a, b]`,

`|w(t)|²_{\dot H^{1/2}} + ν ∫ₐᵗ |u|²_{\dot H^{3/2}}`
`≤ C (|w(a)|²_{\dot H^{1/2}} + ν ∫ₐᵗ ‖∇u‖₂² + (2 / ν) ∫ₐᵗ G²)`

with `C = 8 / (1 - e⁻¹)` (`TauCeti.IsLinearStokesSolution.eHomogeneousSobolevNorm_sq_add_le`).
In the application to the Navier–Stokes equations `F = -u ⊗ u`, and the bound holds with
`G ≈ ‖u‖₆ ‖∇u‖₂` by the embedding of `H^{1/2}` into `L³`
(`TauCeti.Analysis.PDE.Incompressible.MildSolution.HalfRegularity`).

## The argument

The weak formulation only gives energy equalities in `L²`. The heat flow `e^{τΔ} u` is again a weak
solution (`TauCeti.IsLinearStokesSolution.heat`), so subtracting its energy equality from that of
`u` gives an identity for `‖w‖² - ‖e^{τΔ} w‖²`, the part of the energy at frequencies
`‖ξ‖ ≳ τ^{-1/2}`
(`TauCeti.IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq`).
Summing these identities over the dyadic times `τ_k` with the weights `2^k`, `|k| ≤ N`, gives the
identity

`Q_N(w(t)) + 2ν ∫ₐᵗ ⟪∇u, ∇A_N u⟫ = Q_N(w(a)) + 2 ∫ₐᵗ ⟨div F, A_N u⟩`

for the dyadic heat energy `Q_N` and the dyadic heat difference `A_N` of
`TauCeti.Analysis.PDE.HeatKernel.DyadicEnergy`
(`TauCeti.IsLinearStokesSolution.dyadicHeatEnergy_add_integral_eq`). On the Fourier side `Q_N` and
`⟪∇v, ∇A_N v⟫` are integrals against a weight `w_N(‖ξ‖)` comparable to `‖ξ‖` for large `N`, and
`A_N` is the multiplier `w_N(‖ξ‖)`. So the force term is controlled by `G`, `‖∇u‖₂` and the
dissipation term, which absorbs it. Every quantity in the identity for fixed `N` is finite; the
supremum over `N` is taken at the end, by monotone convergence.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Finset ContinuousLinearMap Real
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SolenoidalW1p

variable (E) in
/-- The **dyadic heat difference** `A_N v = ∑_{|k| ≤ N} 2^k (v - e^{2τ_k Δ} v)` on `H¹_σ(E)`, the
counterpart of `TauCeti.dyadicHeatDiff` (`TauCeti.SolenoidalW1p.coe_toLpL_dyadicHeatDiff`). -/
def dyadicHeatDiff (N : ℕ) :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) :=
  ∑ k ∈ Icc (-(N : ℤ)) N,
    (2 : ℝ) ^ k • (ContinuousLinearMap.id ℝ _ - heat E (2 * dyadicHeatTime k))

theorem dyadicHeatDiff_apply (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    dyadicHeatDiff E N v =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k • (v - heat E (2 * dyadicHeatTime k) v) := by
  simp [dyadicHeatDiff]

/-- The class in `L²` of the dyadic heat difference on `H¹_σ(E)` is the dyadic heat difference of
the class. -/
theorem coe_toLpL_dyadicHeatDiff (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (dyadicHeatDiff E N v) : Lp E 2 (volume : Measure E)) =
      TauCeti.dyadicHeatDiff N (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) := by
  rw [dyadicHeatDiff_apply, TauCeti.dyadicHeatDiff_apply, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub, coe_toLpL_heat]

/-- The gradient form on the diagonal is the sum of the squared `L²` norms of the partial
derivatives `∂ᵢ v = (∇v) bᵢ`, for an orthonormal basis `(bᵢ)` of `E`. -/
theorem gradientForm_self_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume v v =
      ∑ i, ‖(apply ℝ E (b i)).compLp (weakFDerivL E 2 volume v)‖ ^ 2 := by
  rw [gradientForm_apply_self, Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq _ b]
  rfl

theorem gradientForm_heat_two_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : ℝ≥0) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume v (heat E (2 * τ) v) = ∑ i, ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ
      ((apply ℝ E (b i)).compLp (weakFDerivL E 2 volume v))‖ ^ 2 := by
  rw [two_mul, heat_add, ← gradientForm_heat, gradientForm_self_eq_sum b, weakFDerivL_heat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact compLpL_heatSemigroup _ τ _ _

/-- **The gradient form against a dyadic heat difference** is the sum of the dyadic heat energies
of the partial derivatives: `⟪∇v, ∇A_N v⟫ = ∑ᵢ Q_N(∂ᵢ v)`. -/
theorem gradientForm_dyadicHeatDiff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume v (dyadicHeatDiff E N v) =
      ∑ i, dyadicHeatEnergy N ((apply ℝ E (b i)).compLp (weakFDerivL E 2 volume v)) := by
  rw [dyadicHeatDiff_apply, map_sum]
  simp only [map_smul, map_sub, smul_eq_mul, gradientForm_heat_two_mul b,
    gradientForm_self_eq_sum b, dyadicHeatEnergy_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_sub_distrib, mul_sum]

theorem gradientForm_dyadicHeatDiff_nonneg (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    0 ≤ gradientForm volume v (dyadicHeatDiff E N v) := by
  rw [gradientForm_dyadicHeatDiff (stdOrthonormalBasis ℝ E)]
  exact sum_nonneg fun i _ ↦ dyadicHeatEnergy_nonneg _ _

theorem gradientForm_dyadicHeatDiff_mono (v : SolenoidalW1p E 2 (volume : Measure E)) :
    Monotone fun N ↦ gradientForm volume v (dyadicHeatDiff E N v) := by
  intro M N hMN
  simp only [gradientForm_dyadicHeatDiff (stdOrthonormalBasis ℝ E)]
  exact sum_le_sum fun i _ ↦ dyadicHeatEnergy_mono _ hMN

end SolenoidalW1p

open SolenoidalW1p

variable {ν a b : ℝ} {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

private theorem intervalIntegrable_of_bilin {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ)
    {f : ℝ → X} {g : ℝ → Y} (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : IntervalIntegrable (fun r ↦ B (f r) (g r)) volume s t := by
  have h : IntegrableOn (fun r ↦ B (f r) (g r)) (Ioo a b) :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf hg)
  rw [← integrableOn_Icc_iff_integrableOn_Ioo] at h
  exact (h.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- **The energy at high frequencies.** Let `u` be a weak solution of the linear Stokes system on
`(a, b)` with no force `f` and the matrix force `F ∈ L²`, and let `w` be its continuous
representative. For every `τ ≥ 0` and `s, t ∈ [a, b]`,
`D_τ(w(t)) + 2ν ∫ₛᵗ ⟪∇u, ∇(u - e^{2τΔ} u)⟫ = D_τ(w(s)) + 2 ∫ₛᵗ ⟨div F, u - e^{2τΔ} u⟩`,
where `D_τ(x) = ‖x‖² - ‖e^{τΔ} x‖²`. -/
theorem IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq
    (h : IsLinearStokesSolution ν 0 F a b u) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (τ : ℝ≥0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (‖(w t : Lp E 2 (volume : Measure E))‖ ^ 2 -
        ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ (w t : Lp E 2 (volume : Measure E))‖ ^ 2) +
      2 * ν * ∫ r in s..t, gradientForm volume (u r) (u r - SolenoidalW1p.heat E (2 * τ) (u r)) =
    (‖(w s : Lp E 2 (volume : Measure E))‖ ^ 2 -
        ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ (w s : Lp E 2 (volume : Measure E))‖ ^ 2) +
      2 * ∫ r in s..t, divergenceL volume (F r) (u r - SolenoidalW1p.heat E (2 * τ) (u r)) := by
  obtain ⟨W, hW, hWx⟩ : ∃ W : (solenoidalLp E 2 (volume : Measure E)).toSubmodule →
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule, Continuous W ∧
        ∀ x, (W x : Lp E 2 (volume : Measure E)) =
          heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ x :=
    ⟨fun x ↦ ⟨heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ x,
      heatSemigroup_mem_solenoidalLp ENNReal.ofNat_ne_top τ x.property⟩,
      ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ).continuous.comp
        continuous_subtypeVal).subtype_mk _, fun x ↦ rfl⟩
  have hw' : ContinuousOn (W ∘ w) (Icc a b) := hW.comp_continuousOn hw
  have hae' : (fun r ↦ toLpL E 2 volume (SolenoidalW1p.heat E τ (u r))) =ᵐ[volume.restrict
      (Ioo a b)] W ∘ w := by
    filter_upwards [hae] with r hr
    exact Subtype.ext (by rw [coe_toLpL_heat, hr, Function.comp_apply, hWx])
  have e₁ := h.norm_sq_add_two_mul_integral_eq integrableOn_zero hF hw hae hs ht
  have e₂ := (h.heat τ).norm_sq_add_two_mul_integral_eq (by simp)
    ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ).comp_memLp' hF) hw' hae' hs ht
  have hg (r : ℝ) : gradientForm volume (SolenoidalW1p.heat E τ (u r))
      (SolenoidalW1p.heat E τ (u r)) =
        gradientForm volume (u r) (SolenoidalW1p.heat E (2 * τ) (u r)) := by
    rw [gradientForm_heat, two_mul, heat_add]
  have hd (r : ℝ) : divergenceL volume (heatSemigroup ENNReal.ofNat_ne_top τ (F r))
      (SolenoidalW1p.heat E τ (u r)) =
        divergenceL volume (F r) (SolenoidalW1p.heat E (2 * τ) (u r)) := by
    rw [← divergenceL_heat, two_mul, heat_add]
  have hn (r : ℝ) : ‖(W ∘ w) r‖ = ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ
      (w r : Lp E 2 (volume : Measure E))‖ := by
    rw [← Submodule.norm_coe, Function.comp_apply, hWx]
  simp only [hg, hd, hn, Pi.zero_apply, map_zero, inner_zero_left, intervalIntegral.integral_zero,
    mul_zero, add_zero] at e₁ e₂
  have hu := h.memLp
  have hhu : MemLp (fun r ↦ SolenoidalW1p.heat E (2 * τ) (u r)) 2 (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.heat E (2 * τ)).comp_memLp' hu
  simp only [map_sub, Submodule.norm_coe]
  rw [intervalIntegral.integral_sub (intervalIntegrable_of_bilin _ hu hu hs ht)
      (intervalIntegrable_of_bilin _ hu hhu hs ht),
    intervalIntegral.integral_sub (intervalIntegrable_of_bilin _ hF hu hs ht)
      (intervalIntegrable_of_bilin _ hF hhu hs ht)]
  linarith

/-- **The dyadic energy identity.** Under the assumptions of
`TauCeti.IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq`, for every
`N ∈ ℕ` and `s, t ∈ [a, b]`,
`Q_N(w(t)) + 2ν ∫ₛᵗ ⟪∇u, ∇A_N u⟫ = Q_N(w(s)) + 2 ∫ₛᵗ ⟨div F, A_N u⟩`. -/
theorem IsLinearStokesSolution.dyadicHeatEnergy_add_integral_eq
    (h : IsLinearStokesSolution ν 0 F a b u) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (N : ℕ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
        2 * ν * ∫ r in s..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      dyadicHeatEnergy N (w s : Lp E 2 (volume : Measure E)) +
        2 * ∫ r in s..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) := by
  have hu := h.memLp
  have hI (k : ℤ) : MemLp (fun r ↦ u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) 2
      (volume.restrict (Ioo a b)) :=
    hu.sub ((SolenoidalW1p.heat E (2 * dyadicHeatTime k)).comp_memLp' hu)
  have hA : ∫ r in s..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
        ∫ r in s..t, gradientForm volume (u r)
          (u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) := by
    simp only [SolenoidalW1p.dyadicHeatDiff_apply, map_sum, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_of_bilin _ hu (hI k) hs ht).const_mul ((2 : ℝ) ^ k)]
    simp only [intervalIntegral.integral_const_mul]
  have hB : ∫ r in s..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
        ∫ r in s..t, divergenceL volume (F r)
          (u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) := by
    simp only [SolenoidalW1p.dyadicHeatDiff_apply, map_sum, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_of_bilin _ hF (hI k) hs ht).const_mul ((2 : ℝ) ^ k)]
    simp only [intervalIntegral.integral_const_mul]
  rw [hA, hB, dyadicHeatEnergy_def, dyadicHeatEnergy_def, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e := h.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq hF hw hae (dyadicHeatTime k) hs ht
  linear_combination (2 : ℝ) ^ k * e

private theorem two_mul_mul_le_div_add {g x l : ℝ} (hl : 0 < l) :
    2 * g * x ≤ g ^ 2 / l + l * x ^ 2 := by
  rw [div_add' _ _ _ hl.ne', le_div_iff₀ hl]
  nlinarith [sq_nonneg (g - l * x)]

/-- The dyadic heat difference `A_N v` of `v ∈ H¹_σ(E)` has finite `\dot H^{1/2}` seminorm. -/
theorem SolenoidalW1p.eHomogeneousSobolevNorm_dyadicHeatDiff_ne_top (N : ℕ)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (complexifyLp E E (toLpL E 2 volume
      (SolenoidalW1p.dyadicHeatDiff E N v) : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ := by
  have h := eHomogeneousSobolevNorm_dyadicHeatDiff_sq_le (stdOrthonormalBasis ℝ E) N
    (hasWeakFDerivOn v)
  rw [← coe_toLpL_dyadicHeatDiff] at h
  intro htop
  rw [htop] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.top_pow, top_le_iff] at h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h

/-- The pointwise bound on the force term in the dyadic energy identity: if
`|⟨div F, y⟩| ≤ G (‖y‖₂ + |y|_{\dot H^{1/2}})` for all `y` with `|y|_{\dot H^{1/2}}` finite, then
`2 ⟨div F, A_N v⟩ ≤ ν ⟪∇v, ∇A_N v⟫ + (2 / π) (ν ‖∇v‖₂² + (2 / ν) G²)`. -/
private theorem two_mul_divergenceL_dyadicHeatDiff_le (hν : 0 < ν)
    {F₀ : Lp (E →L[ℝ] E) 2 (volume : Measure E)} {G : ℝ} (N : ℕ)
    (hFG : ∀ y : SolenoidalW1p E 2 (volume : Measure E), Lp.eHomogeneousSobolevNorm
      (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume F₀ y| ≤ G * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm
          (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    2 * divergenceL volume F₀ (SolenoidalW1p.dyadicHeatDiff E N v) ≤
      ν * gradientForm volume v (SolenoidalW1p.dyadicHeatDiff E N v) +
        2 / π * (ν * gradientForm volume v v + 2 / ν * G ^ 2) := by
  set bE := stdOrthonormalBasis ℝ E
  set y := SolenoidalW1p.dyadicHeatDiff E N v
  have hD0 := gradientForm_self_nonneg v
  have hR0 := gradientForm_dyadicHeatDiff_nonneg N v
  have hα : ‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ ^ 2 ≤
      4 / π ^ 2 * gradientForm volume v v := by
    have h := enorm_dyadicHeatDiff_sq_le bE N (hasWeakFDerivOn v)
    rw [← gradientForm_self_eq_sum bE, ← coe_toLpL_dyadicHeatDiff, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  have hβ : (Lp.eHomogeneousSobolevNorm (complexifyLp E E
      (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal ^ 2 ≤
        2 / π * gradientForm volume v y := by
    have h := eHomogeneousSobolevNorm_dyadicHeatDiff_sq_le bE N (hasWeakFDerivOn v)
    rw [← gradientForm_dyadicHeatDiff bE, ← coe_toLpL_dyadicHeatDiff,
      ← ENNReal.ofReal_mul (by positivity)] at h
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hR0) h
  set α := ‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖
  set β := (Lp.eHomogeneousSobolevNorm (complexifyLp E E
    (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal
  have hl : 0 < π * ν / 2 := by positivity
  have hπ : π ≠ 0 := pi_ne_zero
  have hν' : ν ≠ 0 := hν.ne'
  have h₁ : 2 * |G| * α ≤ 2 / π * (G ^ 2 / ν + ν * gradientForm volume v v) :=
    calc 2 * |G| * α ≤ |G| ^ 2 / (π * ν / 2) + π * ν / 2 * α ^ 2 := two_mul_mul_le_div_add hl
      _ ≤ |G| ^ 2 / (π * ν / 2) + π * ν / 2 * (4 / π ^ 2 * gradientForm volume v v) := by
          gcongr
      _ = _ := by
          rw [sq_abs]
          field_simp
          ring
  have h₂ : 2 * |G| * β ≤ ν * gradientForm volume v y + 2 / π * (G ^ 2 / ν) :=
    calc 2 * |G| * β ≤ |G| ^ 2 / (π * ν / 2) + π * ν / 2 * β ^ 2 := two_mul_mul_le_div_add hl
      _ ≤ |G| ^ 2 / (π * ν / 2) + π * ν / 2 * (2 / π * gradientForm volume v y) := by gcongr
      _ = _ := by
          rw [sq_abs]
          field_simp
          ring
  have h₃ : |divergenceL volume F₀ y| ≤ |G| * (α + β) :=
    (hFG y (SolenoidalW1p.eHomogeneousSobolevNorm_dyadicHeatDiff_ne_top N v)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self G)
        (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg))
  have h₄ := le_abs_self (divergenceL volume F₀ y)
  have h₆ : 2 / π * (G ^ 2 / ν + ν * gradientForm volume v v) + 2 / π * (G ^ 2 / ν) =
      2 / π * (ν * gradientForm volume v v + 2 / ν * G ^ 2) := by ring
  linarith

/-- **The dyadic energy inequality.** Let `ν > 0` and let `u` be a weak solution of the linear
Stokes system on `(a, b)` with no force `f`, the matrix force `F ∈ L²`, and continuous
representative `w`. Suppose that `|⟨div F(r), y⟩| ≤ G(r) (‖y‖₂ + |y|_{\dot H^{1/2}})` for almost
every `r` and every `y ∈ H¹_σ(E)` with `|y|_{\dot H^{1/2}}` finite, with `G ∈ L²(a, b)`. Then for
every `N ∈ ℕ` and `t ∈ [a, b]`,
`Q_N(w(t)) + ν ∫ₐᵗ ⟪∇u, ∇A_N u⟫ ≤ Q_N(w(a)) + (2 / π) (ν ∫ₐᵗ ‖∇u‖₂² + (2 / ν) ∫ₐᵗ G²)`. -/
theorem IsLinearStokesSolution.dyadicHeatEnergy_add_integral_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm
        (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm
          (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    (N : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
        ν * ∫ r in a..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) ≤
      dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E)) +
        2 / π * ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
          2 / ν * ∫ r in a..t, G r ^ 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have e := h.dyadicHeatEnergy_add_integral_eq hF hw hae N ha ht
  have hu := h.memLp
  have hAu : MemLp (fun r ↦ SolenoidalW1p.dyadicHeatDiff E N (u r)) 2 (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.dyadicHeatDiff E N).comp_memLp' hu
  have hC := intervalIntegrable_of_bilin (divergenceL volume) hF hAu ha ht
  have hR := intervalIntegrable_of_bilin (gradientForm volume) hu hAu ha ht
  have hD := intervalIntegrable_of_bilin (gradientForm volume) hu hu ha ht
  have hG2 : IntervalIntegrable (fun r ↦ G r ^ 2) volume a t := by
    have h2 : IntegrableOn (fun r ↦ G r ^ 2) (Ioo a b) := hG.integrable_sq
    rw [← integrableOn_Icc_iff_integrableOn_Ioo] at h2
    exact (h2.mono_set (uIcc_subset_Icc ha ht)).intervalIntegrable
  have hpt : (fun r ↦ 2 * divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)))
      ≤ᵐ[volume.restrict (Icc a t)] fun r ↦
        ν * gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) +
        2 / π * (ν * gradientForm volume (u r) (u r) + 2 / ν * G r ^ 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hFG
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hFG]
      with r hr
    exact two_mul_divergenceL_dyadicHeatDiff_le hν N hr (u r)
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 (hC.const_mul 2)
    ((hR.const_mul ν).add (((hD.const_mul ν).add (hG2.const_mul (2 / ν))).const_mul (2 / π))) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hR.const_mul ν)
      (((hD.const_mul ν).add (hG2.const_mul (2 / ν))).const_mul (2 / π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hD.const_mul ν) (hG2.const_mul (2 / ν)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  set R := ∫ r in a..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set C := ∫ r in a..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set D := ∫ r in a..t, gradientForm volume (u r) (u r)
  set GG := ∫ r in a..t, G r ^ 2
  set Y := ν * D + 2 / ν * GG
  linarith

/-- The dyadic energy inequality in extended reals, after the supremum over `N`: under the
hypotheses of `TauCeti.IsLinearStokesSolution.dyadicHeatEnergy_add_integral_le`, the suprema over
`N` of `Q_N(w(t))` and of `ν ∫ₐᵗ ⟪∇u, ∇A_N u⟫` add up to at most
`(2 / π) (|w(a)|²_{\dot H^{1/2}} + ν ∫ₐᵗ ‖∇u‖₂² + (2 / ν) ∫ₐᵗ G²)`. -/
private theorem IsLinearStokesSolution.iSup_add_iSup_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm
        (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm
          (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (⨆ N : ℕ, ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)))) +
        (⨆ N : ℕ, ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal
          (gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)))) ≤
      ENNReal.ofReal (2 / π) *
        (Lp.eHomogeneousSobolevNorm (complexifyLp E E (w a : Lp E 2 (volume : Measure E)))
          (1 / 2) ^ 2 + ENNReal.ofReal ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
            2 / ν * ∫ r in a..t, G r ^ 2)) := by
  set X := (ν * ∫ r in a..t, gradientForm volume (u r) (u r)) + 2 / ν * ∫ r in a..t, G r ^ 2
  set R : ℕ → ℝ → ℝ := fun N r ↦
    gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set A : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)))
  set B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal (R N r)
  have hu := h.memLp
  have hRi (N : ℕ) : IntegrableOn (R N) (Ioo a t) :=
    IntegrableOn.mono_set (t := Set.Ioo a b) (memLp_one_iff_integrable.1
      ((gradientForm volume).memLp_of_bilin 1 hu
        ((SolenoidalW1p.dyadicHeatDiff E N).comp_memLp' hu))) (Set.Ioo_subset_Ioo_right ht.2)
  -- For each `N`, the dyadic energy inequality in extended reals.
  have hN (N : ℕ) : A N + B N ≤ ENNReal.ofReal (2 / π) *
      (Lp.eHomogeneousSobolevNorm (complexifyLp E E (w a : Lp E 2 (volume : Measure E)))
        (1 / 2) ^ 2 + ENNReal.ofReal X) := by
    have hle := h.dyadicHeatEnergy_add_integral_le hν hF hw hae hG hFG N ht
    have hR0 : 0 ≤ ∫ r in a..t, R N r :=
      intervalIntegral.integral_nonneg ht.1 fun r _ ↦ gradientForm_dyadicHeatDiff_nonneg N (u r)
    have hlint : ENNReal.ofReal (∫ r in a..t, R N r) = ∫⁻ r in Ioo a t, ENNReal.ofReal (R N r) := by
      rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal
        ((hRi N).congr_set_ae Ioo_ae_eq_Ioc.symm)
        (ae_of_all _ fun r ↦ gradientForm_dyadicHeatDiff_nonneg N (u r)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    calc A N + B N = ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
          ν * ∫ r in a..t, R N r) := by
          rw [ENNReal.ofReal_add (dyadicHeatEnergy_nonneg _ _) (mul_nonneg hν.le hR0),
            ENNReal.ofReal_mul hν.le, hlint]
      _ ≤ ENNReal.ofReal (dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E)) + 2 / π * X) :=
          ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E))) +
          ENNReal.ofReal (2 / π) * ENNReal.ofReal X := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_add_le
      _ ≤ _ := by
          rw [mul_add]
          gcongr
          rw [← dyadicHeatEnergy_compLpₗᵢ (WithLp.complexificationOfRealₗᵢ E)]
          exact ofReal_dyadicHeatEnergy_le N _
  have hA : Monotone A := fun M N hMN ↦
    ENNReal.ofReal_le_ofReal (dyadicHeatEnergy_mono _ hMN)
  have hB : Monotone B := fun M N hMN ↦ by
    dsimp only [B]
    gcongr with r
    exact gradientForm_dyadicHeatDiff_mono (u r) hMN
  rw [ENNReal.iSup_add_iSup_of_monotone hA hB]
  exact iSup_le hN

/-- The supremum over `N` of `ν ∫ₐᵗ ⟪∇u, ∇A_N u⟫` controls `ν ∫ₐᵗ |u|²_{\dot H^{3/2}}`:
`((1 - e⁻¹) / (4π)) ν ∫ₐᵗ |u|²_{\dot H^{3/2}} ≤ sup_N ν ∫ₐᵗ ⟪∇u, ∇A_N u⟫`. -/
private theorem ofReal_mul_lintegral_eHomogeneousSobolevNorm_le_iSup
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * (ENNReal.ofReal ν *
      ∫⁻ r in Ioo a t, Lp.eHomogeneousSobolevNorm
        (complexifyLp E E (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2) ≤
      ⨆ N : ℕ, ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal
        (gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))) := by
  set bE := stdOrthonormalBasis ℝ E
  set R : ℕ → ℝ → ℝ := fun N r ↦
    gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  have hRi (N : ℕ) : IntegrableOn (R N) (Ioo a t) :=
    IntegrableOn.mono_set (t := Set.Ioo a b) (memLp_one_iff_integrable.1
      ((gradientForm volume).memLp_of_bilin 1 hu
        ((SolenoidalW1p.dyadicHeatDiff E N).comp_memLp' hu))) (Set.Ioo_subset_Ioo_right ht.2)
  have hpt (r : ℝ) : ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * Lp.eHomogeneousSobolevNorm
      (complexifyLp E E (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 ≤
        ⨆ N, ENNReal.ofReal (R N r) := by
    simp only [R, gradientForm_dyadicHeatDiff bE]
    exact le_iSup_ofReal_sum_dyadicHeatEnergy bE (hasWeakFDerivOn (u r))
  calc _ = ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) *
        Lp.eHomogeneousSobolevNorm (complexifyLp E E (toLpL E 2 volume (u r) :
          Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    _ ≤ ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ⨆ N, ENNReal.ofReal (R N r) := by
        gcongr with r
        exact hpt r
    _ = _ := by
        rw [lintegral_iSup' (fun N ↦ (hRi N).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
          (ae_of_all _ fun r M N hMN ↦
            ENNReal.ofReal_le_ofReal (gradientForm_dyadicHeatDiff_mono (u r) hMN)),
          ENNReal.mul_iSup]

/-- **The `\dot H^{1/2}` energy estimate for the linear Stokes system.** Let `ν > 0` and let `u` be
a weak solution of the linear Stokes system on `(a, b)` with no force `f`, the matrix force
`F ∈ L²`, and continuous representative `w`. Suppose that
`|⟨div F(r), y⟩| ≤ G(r) (‖y‖₂ + |y|_{\dot H^{1/2}})`
for almost every `r` and every `y ∈ H¹_σ(E)` with `|y|_{\dot H^{1/2}}` finite, with
`G ∈ L²(a, b)`. Then for every `t ∈ [a, b]`,
`|w(t)|²_{\dot H^{1/2}} + ν ∫ₐᵗ |u|²_{\dot H^{3/2}}` is at most `8 / (1 - e⁻¹)` times
`|w(a)|²_{\dot H^{1/2}} + ν ∫ₐᵗ ‖∇u‖₂² + (2 / ν) ∫ₐᵗ G²`. Seminorms of real fields are those of
their complexifications. -/
theorem IsLinearStokesSolution.eHomogeneousSobolevNorm_sq_add_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm
        (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm
          (complexifyLp E E (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Lp.eHomogeneousSobolevNorm (complexifyLp E E (w t : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 +
        ENNReal.ofReal ν * ∫⁻ r in Ioo a t, Lp.eHomogeneousSobolevNorm
          (complexifyLp E E (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 ≤
      ENNReal.ofReal (8 / (1 - exp (-1))) *
        (Lp.eHomogeneousSobolevNorm (complexifyLp E E (w a : Lp E 2 (volume : Measure E)))
          (1 / 2) ^ 2 + ENNReal.ofReal ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
            2 / ν * ∫ r in a..t, G r ^ 2)) := by
  have he : 0 < 1 - exp (-1) := by
    have : exp (-1) < 1 := by simp
    linarith
  -- The suprema over `N` control the homogeneous seminorms.
  have hA : ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * Lp.eHomogeneousSobolevNorm
      (complexifyLp E E (w t : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 ≤
        ⨆ N : ℕ, ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E))) := by
    refine (le_iSup_ofReal_dyadicHeatEnergy _).trans_eq ?_
    simp only [dyadicHeatEnergy_compLpₗᵢ]
  have hB := ofReal_mul_lintegral_eHomogeneousSobolevNorm_le_iSup (ν := ν) h.memLp ht
  -- Divide by the constant `(1 - e⁻¹) / (4π)`.
  have hc : 0 < (1 - exp (-1)) / (4 * π) := div_pos he (by positivity)
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 ?_
  have hk : (1 - exp (-1)) / (4 * π) * (8 / (1 - exp (-1))) = 2 / π := by
    have hπ : π ≠ 0 := pi_ne_zero
    have he' : 1 - exp (-1) ≠ 0 := he.ne'
    field_simp
    ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, hk, mul_add]
  exact (add_le_add hA hB).trans (h.iSup_add_iSup_le hν hF hw hae hG hFG ht)

end TauCeti
