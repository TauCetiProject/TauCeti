/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.FloorForm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion

/-!
# Top-floor partial correlation product at `ℂ`

For any place datum `F` at `ℂ` whose measure `F.measureH` is a probability measure, any function
`W : G₁ → ℂ^I` transforming by a unitary representation of `U(κ)` under `splitInclusion ϱ 1`, and
any `σ ∈ H_ϱ`, the partial correlation product at floor `ϱ + 1` simplifies to
`⟪W y, W (y * x)⟫ * ⟪W (σ⁻¹ * w_q⁻¹ * (y * x)), W (σ⁻¹ * w_p⁻¹ * y)⟫`
(`TauCeti.PlaceData.partialCorrelationProduct_succ_top_eq`).

## Main results

* `TauCeti.PlaceData.partialCorrelationProduct_succ_top_eq`: formula for the partial correlation
  product at floor `ϱ + 1`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealBandLimits.lean`, declaration
`New.Floors.IsCutBessel.partialCorrelationProduct_top_eq`. There the result is stated for a cut
Bessel function carrying full numerical hypotheses and an explicit pushforward measure; here it
needs only `[IsProbabilityMeasure F.measureH]`, `U(κ)`-equivariance of `W`, and `σ ∈ H_ϱ`.
-/

public section

open Matrix MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PlaceData

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*} [Fintype I]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The split form with middle block `diag(1_κ, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-- **Partial correlation product above the top floor.** Let `F` be a place datum at `ℂ` whose
measure `F.measureH` is a probability measure, and let `W` transform by a unitary representation
`π` of `U(κ)` under `splitInclusion ϱ 1`. Then for any `σ ∈ H_ϱ`, the partial correlation product
at floor `ϱ + 1` with `w_p`, `w_q` and `σ` is
`⟪W y, W (y * x)⟫ * ⟪W (σ⁻¹ * w_q⁻¹ * (y * x)), W (σ⁻¹ * w_p⁻¹ * y)⟫`. -/
theorem partialCorrelationProduct_succ_top_eq
    {hT : (middleGram (κ := κ) (1 : ℂ)).IsHermitian}
    (F : PlaceData HermitianPlace.complex ϱ hT ι m)
    [IsProbabilityMeasure F.measureH]
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hW : ∀ h y, W (splitInclusion ϱ 1 h * y) = π h (W y))
    (p q : ℕ → ℂˣ) {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    (x y : unitaryGroupOf J) :
    let wp := splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram (κ := κ) (1 : ℂ))
    let wq := splitWeylElement ϱ (fun a : Fin ϱ ↦ q a) (middleGram (κ := κ) (1 : ℂ))
    F.partialCorrelationProduct (ϱ + 1) W x (wq⁻¹ * wp) (wp * σ) y =
      ⟪W y, W (y * x)⟫_ℂ * ⟪W (σ⁻¹ * wq⁻¹ * (y * x)), W (σ⁻¹ * wp⁻¹ * y)⟫_ℂ := by
  intro wp wq
  have hq_meas : F.quotientMeasureFrom (ϱ + 1) = F.measureH := by
    rw [quotientMeasureFrom_def, show ϱ + 2 - (ϱ + 1) = 1 by omega, descConv_one,
      F.floorMeasure_succ_top]
  have h_avg (d : unitaryGroupOf J)
      (hd : ∀ h : unitaryGroup κ ℂ, d * splitInclusion ϱ 1 h = splitInclusion ϱ 1 h * d)
      (u v : unitaryGroupOf J) :
      F.partialCorrelation (ϱ + 1) (frameCorrelation W d) u v = ⟪W u, W (d * v)⟫_ℂ := by
    rw [partialCorrelation_def, hq_meas]
    have h_ae : (fun g ↦ frameCorrelation W d (g * u) (g * v)) =ᵐ[F.measureH]
        fun _ ↦ ⟪W u, W (d * v)⟫_ℂ := by
      filter_upwards [F.ae_measureH_mem_besselH] with g hg
      obtain ⟨h, rfl⟩ := (range_splitInclusion isRegular_one.left).ge hg
      simp only [frameCorrelation_def, ← mul_assoc d, hd h, mul_assoc (splitInclusion ϱ 1 h),
        hW h, (π h).inner_map_map]
    exact integral_eq_const h_ae
  have hcomm_d (h : unitaryGroup κ ℂ) :
      wq⁻¹ * wp * splitInclusion ϱ 1 h = splitInclusion ϱ 1 h * (wq⁻¹ * wp) := by
    have hh := floorFixingSubgroup_antitone ϱ.le_succ (splitInclusion_mem_floorFixingSubgroup 1 h)
    exact (((commute_splitWeylElement (fun a : Fin ϱ ↦ q a) hh).inv_left).mul_left
      (commute_splitWeylElement (fun a : Fin ϱ ↦ p a) hh)).eq
  rw [partialCorrelationProduct_def, h_avg 1 (fun _ ↦ by simp), h_avg (wq⁻¹ * wp) hcomm_d, one_mul,
    inner_conj_symm]
  have hσ_comm_p : wp * σ = σ * wp := (commute_splitWeylElement (fun a : Fin ϱ ↦ p a) hσ).eq
  have hσ_comm_q : wq⁻¹ * σ⁻¹ = σ⁻¹ * wq⁻¹ :=
    (commute_splitWeylElement (fun a : Fin ϱ ↦ q a) hσ).inv_inv.eq
  have h1 : wq⁻¹ * wp * ((wp * σ)⁻¹ * y * x) = σ⁻¹ * wq⁻¹ * (y * x) := by
    calc wq⁻¹ * wp * ((wp * σ)⁻¹ * y * x)
        = wq⁻¹ * wp * ((σ * wp)⁻¹ * y * x) := by rw [hσ_comm_p]
      _ = wq⁻¹ * σ⁻¹ * (y * x) := by group
      _ = σ⁻¹ * wq⁻¹ * (y * x) := by rw [hσ_comm_q]
  rw [h1, _root_.mul_inv_rev]

end TauCeti.PlaceData
