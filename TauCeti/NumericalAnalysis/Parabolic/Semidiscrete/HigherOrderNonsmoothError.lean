/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DirichletShift.Basic
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete

import TauCeti.Analysis.PDE.Parabolic.SobolevSmoothing
import TauCeti.NumericalAnalysis.Parabolic.HeatEquation
import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.Doubling
import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.NonsmoothError

/-!
# Higher-order semidiscrete heat error for square-integrable initial data

Let `Ω` be a bounded open set of positive dimension whose Dirichlet problem for `-Δ` has
regularity of order `r ≥ 2`, and let the trial spaces `S h`, `0 < h < 1`, be finite-dimensional
with approximation order `r`. Let `u` be the exact homogeneous heat solution on positive times
with right limit `v` in `L²(Ω)`, and `uₕ` the Galerkin solution on `S h` starting at the `L²`
projection of `v`. Then

`‖uₕ(t) - u(t)‖ ≤ C h^r t^{-r/2} ‖v‖` for `t > 0`:

although `v` is only square integrable, the method has its full order `h^r` at positive times.

The proof bounds the error in powers of `h / √t`. Restarted at a time `τ > 0` from the projection
of the smooth value `u(τ)`, the method has error `C (h / √τ)^r ‖v‖` after a further time `τ`, by
the error estimate for smooth solutions and the smoothing bounds
`TauCeti.PDE.HasDirichletRegularity.exists_norm_iteratedDeriv_le`. With the doubling estimate
`TauCeti.norm_semidiscrete_sub_le_two_mul_add_sq`, a bound of order `k < r` for all data improves
to order `k + 1 ≤ 2 k`, starting from the order two of `TauCeti.exists_nonsmooth_error_le`.

## Main results

* `TauCeti.exists_higher_order_nonsmooth_error_le`

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, p. 43, and Theorem 3.3, p. 44.
-/

public section

open Bornology Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- `(h / √t)^k = h^k t^{-k/2}`. -/
private theorem div_sqrt_pow (h : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (h / √t) ^ k = h ^ k * t ^ (-(k / 2) : ℝ) := by
  rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, div_eq_mul_inv,
    ← Real.rpow_neg ht.le]
  congr 2
  ring

/-- The semidiscrete error of order `k` in `h / √t` for square-integrable data. -/
private def NonsmoothBound (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S : ℝ → Submodule ℝ (W1p0 volume Ω 2)) (k : ℕ) (C : ℝ) : Prop :=
  ∀ h ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
    ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (u uh : ℝ → W1p0 volume Ω 2),
    IsStrongSolution (dirichletLaplacianFormPair hΩ).inclusion (dirichletLaplacianFormPair hΩ).form
      0 (Ioi 0) u →
    Tendsto ((dirichletLaplacianFormPair hΩ).inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
    IsSemidiscreteSolution (dirichletLaplacianFormPair hΩ).inclusion
      (dirichletLaplacianFormPair hΩ).form (S h) 0 uh →
    PDE.IsPivotProjection ((dirichletLaplacianFormPair hΩ).inclusion : _ →ₗ[ℝ] _) (S h) v (uh 0) →
    ‖(dirichletLaplacianFormPair hΩ).inclusion (uh t - u t)‖ ≤ C * (h / √t) ^ k * ‖v‖

/-- The error at time `2τ` of the method restarted at time `τ` from the projection of `u(τ)`. -/
private def RestartBound (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S : ℝ → Submodule ℝ (W1p0 volume Ω 2)) (r : ℕ) (C : ℝ) : Prop :=
  ∀ h ∈ Ioo (0 : ℝ) 1, ∀ τ > 0,
    ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (u yh : ℝ → W1p0 volume Ω 2),
    IsStrongSolution (dirichletLaplacianFormPair hΩ).inclusion (dirichletLaplacianFormPair hΩ).form
      0 (Ioi 0) u →
    Tendsto ((dirichletLaplacianFormPair hΩ).inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
    IsSemidiscreteSolution (dirichletLaplacianFormPair hΩ).inclusion
      (dirichletLaplacianFormPair hΩ).form (S h) 0 yh →
    PDE.IsPivotProjection ((dirichletLaplacianFormPair hΩ).inclusion : _ →ₗ[ℝ] _) (S h)
      ((dirichletLaplacianFormPair hΩ).inclusion (u τ)) (yh 0) →
    ‖(dirichletLaplacianFormPair hΩ).inclusion (yh τ - u (τ + τ))‖ ≤ C * (h / √τ) ^ r * ‖v‖

variable [NeZero d] {hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)}

/-- The time integral and the endpoint terms of the error bound for smooth solutions, for lifts
bounded by `A` and time derivatives with lifts bounded by `B` on an interval of length `τ`. -/
private theorem ofReal_mul_add_lintegral_le {c A B τ : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) {a b : ℝ} {f : ℝ → ℝ} (ha : a ≤ A) (hb : b ≤ A)
    (hf : ∀ s ∈ Icc 0 τ, f s ≤ B) :
    ENNReal.ofReal c * (ENNReal.ofReal a + ENNReal.ofReal b +
      ∫⁻ s in Icc 0 τ, ENNReal.ofReal (f s)) ≤ ENNReal.ofReal (c * (2 * A + B * τ)) := by
  have hint : ∫⁻ s in Icc 0 τ, ENNReal.ofReal (f s) ≤ ENNReal.ofReal (B * τ) := by
    refine (setLIntegral_mono' measurableSet_Icc fun s hs ↦
      ENNReal.ofReal_le_ofReal (hf s hs)).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hB]
  rw [ENNReal.ofReal_mul hc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hA hA]
  gcongr

/-- From time `τ > 0` on, the exact solution and its time derivative have `H^r` lifts with seminorms
at most `K τ^{-r/2} ‖v‖` and `K τ^{-r/2-1} ‖v‖`. -/
private theorem exists_lift_seminorm_le {r : ℕ} {Creg : ℝ}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hreg : HasDirichletRegularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) r Creg) :
    ∃ K, 0 ≤ K ∧ ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 v) → ∀ τ > 0, ∃ ur urt : ℝ → Wkp volume Ω 2 r,
        ∀ s ∈ Ici (0 : ℝ), (Wkp.value r (ur s) = W1p.value (u (τ + s) : W1p volume Ω 2) ∧
            Wkp.seminorm r r le_rfl (ur s) ≤ K * τ ^ (-(r / 2) : ℝ) * ‖v‖) ∧
          Wkp.value r (urt s) =
            W1p.value ((deriv u (τ + s) : W1p0 volume Ω 2) : W1p volume Ω 2) ∧
            Wkp.seminorm r r le_rfl (urt s) ≤ K * τ ^ (-(r / 2 + 1) : ℝ) * ‖v‖ := by
  obtain ⟨K₀, hK₀, hs₀⟩ := hreg.exists_norm_iteratedDeriv_le hΩ le_rfl 0
  obtain ⟨K₁, hK₁, hs₁⟩ := hreg.exists_norm_iteratedDeriv_le hΩ le_rfl 1
  refine ⟨max K₀ K₁, le_max_of_le_left hK₀, fun v u hu hv τ hτ ↦ ?_⟩
  -- The smoothing bounds at the times `τ + s` are at most those at time `τ`.
  have hmono {K s a : ℝ} (hK : 0 ≤ K) (hle : K ≤ max K₀ K₁) (hs : 0 ≤ s) (ha : 0 ≤ a) :
      K * (τ + s) ^ (-a) * ‖v‖ ≤ max K₀ K₁ * τ ^ (-a) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hle (Real.rpow_le_rpow_of_nonpos hτ
      (le_add_of_nonneg_right hs) (neg_nonpos.2 ha)) (by positivity) (hK.trans hle))
      (norm_nonneg v)
  choose! ur hur hurn using fun s (hs : 0 ≤ s) ↦ hs₀ v u hu hv (τ + s) (by positivity)
  choose! urt hurt hurtn using fun s (hs : 0 ≤ s) ↦ hs₁ v u hu hv (τ + s) (by positivity)
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, Nat.cast_one, add_zero]
    at hur hurn hurt hurtn
  exact ⟨ur, urt, fun s hs ↦ ⟨⟨hur s hs, (Wkp.seminorm_le_norm le_rfl _).trans
    ((hurn s hs).trans (hmono hK₀ (le_max_left _ _) hs (by positivity)))⟩, hurt s hs,
      (Wkp.seminorm_le_norm le_rfl _).trans
        ((hurtn s hs).trans (hmono hK₁ (le_max_right _ _) hs (by positivity)))⟩⟩

/-- **The restarted method has full order.** The exact solution is smooth from time `τ` on, with
Sobolev norms bounded by the smoothing estimates, and the initial error is that of the `L²`
projection of `u(τ)`. -/
private theorem exists_restartBound {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasDirichletRegularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) r Creg)
    (hS : HasApproximationOrder Ω r C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C', 0 ≤ C' ∧ RestartBound hΩ S r C' := by
  have hreg2 : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg :=
    HasDirichletRegularity.hasAdjointH2Regularity (by simpa using hreg) hr
  obtain ⟨C₁, hC₁, herr⟩ := exists_semidiscrete_error_le hr hreg2 hS hfin
  obtain ⟨K, hK, hlift⟩ := exists_lift_seminorm_le hΩ hreg
  refine ⟨(max C 0 + 3 * C₁) * K, by positivity, fun h hh τ hτ v u yh hu hv hyh hπ ↦ ?_⟩
  simp only [dirichletLaplacianFormPair_inclusion, dirichletLaplacianFormPair_form] at *
  have hh0 := hh.1.le
  obtain ⟨ur, urt, hl⟩ := hlift v u hu hv τ hτ
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      derivWithin (fun s ↦ u (τ + s)) (Ici 0) s = deriv u (τ + s) :=
    (((hu.differentiableOn _ (add_pos_of_pos_of_nonneg hτ hs)).differentiableAt
      (Ioi_mem_nhds (add_pos_of_pos_of_nonneg hτ hs))).hasDerivAt.comp_const_add τ s
        ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hbound := herr h hh 0 (fun s ↦ u (τ + s)) yh ur urt
    (hu.comp_const_add τ (uniqueDiffOn_Ici 0) fun s hs ↦ add_pos_of_pos_of_nonneg hτ hs) hyh
    (fun s hs ↦ (hl s hs).1.1) (fun s hs ↦ by simpa only [hd s hs] using (hl s hs).2.1) τ hτ.le
  set A := K * τ ^ (-(r / 2) : ℝ) * ‖v‖ with hA_def
  set B := K * τ ^ (-(r / 2 + 1) : ℝ) * ‖v‖ with hB_def
  have hinit : ‖W1p0.valueL (yh 0 - u (τ + 0))‖ ≤ max C 0 * h ^ r * A :=
    ((hS.mono_const (le_max_left C 0)).norm_valueL_sub_le_of_isPivotProjection hh (by omega) le_rfl
      (hl 0 self_mem_Ici).1.1 (by simpa only [add_zero] using hπ)).trans
        (mul_le_mul_of_nonneg_left (hl 0 self_mem_Ici).1.2 (by positivity))
  have hreal : ‖W1p0.valueL (yh τ - u (τ + τ))‖ ≤
      max C 0 * h ^ r * A + C₁ * h ^ r * (2 * A + B * τ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine hbound.trans (add_le_add ?_ (ofReal_mul_add_lintegral_le (by positivity)
      (by positivity) (by positivity) hτ.le (hl 0 self_mem_Ici).1.2 (hl τ hτ.le).1.2
        fun s hs ↦ (hl s hs.1).2.2))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hinit
  have hBτ : B * τ = A := by
    rw [hA_def, hB_def, neg_add, Real.rpow_add hτ, Real.rpow_neg_one]
    field_simp
  refine hreal.trans_eq ?_
  rw [hBτ, hA_def, div_sqrt_pow h hτ r]
  ring

/-- **Improving the order.** A bound of order `k ≥ 1` and the restarted bound of order `r > k` give
a bound of order `k + 1`. -/
private theorem NonsmoothBound.succ {k r : ℕ} (hk : 1 ≤ k) (hkr : k < r) {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h))
    (h₀ : NonsmoothBound hΩ S 0 C₀) (h₁ : NonsmoothBound hΩ S k C₁)
    (h₂ : RestartBound hΩ S r C₂) :
    NonsmoothBound hΩ S (k + 1) ((C₀ + 2 * C₂ + C₁ ^ 2) * 2 ^ (k + 1)) := by
  intro h hh t ht v u uh hu hv huh hπ
  have := hfin h hh
  set τ := t / 2 with hτ_def
  have hτ : 0 < τ := half_pos ht
  set ε := h / √τ
  have hε : 0 < ε := div_pos hh.1 (Real.sqrt_pos.2 hτ)
  -- In terms of `ε = h / √τ`, the error is at most a constant times `ε^(k+1)`.
  have hmain : ‖(dirichletLaplacianFormPair hΩ).inclusion (uh t - u t)‖ ≤
      (C₀ + 2 * C₂ + C₁ ^ 2) * ε ^ (k + 1) * ‖v‖ := by
    rcases le_total ε 1 with hε1 | hε1
    · have hdouble := norm_semidiscrete_sub_le_two_mul_add_sq
        ((dirichletLaplacianFormPair hΩ).isSolutionMap_top_formSolutionMap
          (isCoercive_dirichletLaplacianFormPair_form hΩ))
        (energy_dirichletLaplacianFormPair_nonneg hΩ) hτ (h₁ h hh τ hτ) (h₂ h hh τ hτ)
        hu hv huh hπ
      rw [hτ_def, add_halves] at hdouble
      refine hdouble.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      have h1 : ε ^ r ≤ ε ^ (k + 1) := pow_le_pow_of_le_one hε.le hε1 hkr
      have h2 : ε ^ (k * 2) ≤ ε ^ (k + 1) := pow_le_pow_of_le_one hε.le hε1 (by omega)
      calc
        2 * (C₂ * ε ^ r) + (C₁ * ε ^ k) ^ 2 = 2 * C₂ * ε ^ r + C₁ ^ 2 * ε ^ (k * 2) := by ring
        _ ≤ 0 * ε ^ (k + 1) + 2 * C₂ * ε ^ (k + 1) + C₁ ^ 2 * ε ^ (k + 1) := by
          rw [zero_mul, zero_add]
          gcongr
        _ ≤ C₀ * ε ^ (k + 1) + 2 * C₂ * ε ^ (k + 1) + C₁ ^ 2 * ε ^ (k + 1) := by gcongr
        _ = _ := by ring
    · refine (h₀ h hh t ht v u uh hu hv huh hπ).trans ?_
      gcongr
      · linarith only [mul_nonneg two_pos.le hC₂, sq_nonneg C₁]
      · rw [pow_zero]
        exact one_le_pow₀ hε1
  refine hmain.trans ?_
  have hετ : ε ≤ 2 * (h / √t) := by
    have hs : √t ≤ 2 * √τ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hτ.le]
      linarith only [hτ_def, ht]
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.2 hτ) (Real.sqrt_pos.2 ht)]
    nlinarith only [mul_le_mul_of_nonneg_left hs hh.1.le]
  calc
    _ ≤ (C₀ + 2 * C₂ + C₁ ^ 2) * (2 * (h / √t)) ^ (k + 1) * ‖v‖ := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Higher-order nonsmooth-data error estimate.** On a bounded open set of positive dimension
whose Dirichlet problem for `-Δ` has regularity of order `r ≥ 2`, let `S h` be a trial family of
approximation order `r` that is finite-dimensional for `0 < h < 1`. There is `C'` such that the
exact homogeneous heat solution `u` with right limit `v` in `L²(Ω)` and the Galerkin solution `uh`
that starts at the `L²` projection of `v` satisfy `‖uh(t) - u(t)‖ ≤ C' h^r t^{-r/2} ‖v‖` for
`0 < h < 1` and `t > 0`. Thomée, Theorems 3.2 and 3.3. -/
theorem exists_higher_order_nonsmooth_error_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasDirichletRegularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) r Creg)
    (hS : HasApproximationOrder Ω r C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      PDE.IsPivotProjection (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) : _ →ₗ[ℝ] _) (S h) v
        (uh 0) →
      ∀ t > 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ r * t ^ (-(r / 2) : ℝ) * ‖v‖ := by
  obtain ⟨C₂, hC₂, hrestart⟩ := exists_restartBound (hΩ := hΩ) hr hreg hS hfin
  have hreg2 : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg :=
    HasDirichletRegularity.hasAdjointH2Regularity (by simpa using hreg) hr
  obtain ⟨K, hK, hbase⟩ := exists_nonsmooth_error_le hΩ hreg2 (hS.mono_order hr) hfin
  have hbase' (j : ℕ) (hj : ∀ h : ℝ, ∀ t > 0, h ^ 2 / (t + h ^ 2) ≤ (h / √t) ^ j) :
      NonsmoothBound hΩ S j K := fun h hh t ht v u uh hu hv huh hπ ↦ by
    simp only [dirichletLaplacianFormPair_inclusion, dirichletLaplacianFormPair_form] at *
    refine (hbase h hh v u uh hu hv huh hπ t ht).trans ?_
    rw [mul_div_assoc]
    gcongr
    exact hj h t ht
  have h₀ : NonsmoothBound hΩ S 0 K := hbase' 0 fun h t ht ↦ by
    rw [pow_zero, div_le_one (by positivity)]
    exact le_add_of_nonneg_left ht.le
  have h₂ : NonsmoothBound hΩ S 2 K := hbase' 2 fun h t ht ↦ by
    rw [div_pow, Real.sq_sqrt ht.le]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg h)
  suffices h : ∃ C', 0 ≤ C' ∧ NonsmoothBound hΩ S r C' by
    obtain ⟨C', hC', h⟩ := h
    refine ⟨C', hC', fun h' hh v u uh hu hv huh hπ t ht ↦ ?_⟩
    have := h h' hh t ht v u uh
    simp only [dirichletLaplacianFormPair_inclusion, dirichletLaplacianFormPair_form] at this
    rw [mul_assoc C', ← div_sqrt_pow h' ht r]
    exact this hu hv huh hπ
  -- Raise the order one step at a time from two to `r`.
  suffices h : ∀ k, 2 ≤ k → k ≤ r → ∃ C', 0 ≤ C' ∧ NonsmoothBound hΩ S k C' from h r hr le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ ↦ ⟨K, hK, h₂⟩
  | succ k hk ih =>
    intro hkr
    obtain ⟨C₁, -, h₁⟩ := ih (by omega)
    exact ⟨_, by positivity, NonsmoothBound.succ (by omega) hkr hK hC₂ hfin h₀ h₁ hrestart⟩

end TauCeti
