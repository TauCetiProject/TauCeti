/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Near
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Pairing kernels and partial correlations for a place datum

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form
`TauCeti.splitGram ϱ T`, with floor measures `θ_l = F.floorMeasure l` and upper-floor convolutions
`θ_{≥l} = F.quotientMeasureFrom l`.

For a kernel `k : G → G → ℂ`, the **partial correlation from floor `j` on**
(`TauCeti.PlaceData.partialCorrelation`) is
`k_j(g, y) = ∫ x, k (x * g) (x * y) ∂(F.quotientMeasureFrom j)`,
and the **pivot `L¹` norm** at floor `j` (`TauCeti.PlaceData.pivotL1Norm`) is
`∫⁻ σ, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂(F.floorMeasure j)`.

A kernel `k` is a **pairing kernel at floor `j` for `w ∈ G`**
(`TauCeti.PlaceData.IsPairingKernel`) when it is jointly measurable, `w` commutes with
`floorFixingSubgroup ϱ T j`, the partial correlations transform under left translation by
`unipotentBelow ϱ T l` by the character `ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M)`, the `L¹` norm of
`x ↦ k (x * g) (x * y)` over `θ_{≥l}` is uniformly bounded in `(g, y)`, and nonvanishing of
`k_l(g, y)` implies that `g` is near `F.box` at floor `l` (`TauCeti.IsFloorNear`).

## Main definitions

* `TauCeti.PlaceData.partialCorrelation`: the partial correlation `k_j(g, y)` from floor `j` on.
* `TauCeti.PlaceData.pivotL1Norm`: the floor-`j` `L¹` norm of `k_{j+1}(σ g, σ y)`.
* `TauCeti.PlaceData.IsPairingKernel`: pairing-kernel predicate at floor `j` for an element `w`.

## Main results

* `TauCeti.PlaceData.partialCorrelation_of_gt`, `TauCeti.PlaceData.pivotL1Norm_of_gt`: above the
  top floors (`ϱ + 1 < j`), `partialCorrelation` and `pivotL1Norm` reduce to `k g y` and
  `‖k g y‖ₑ`.
* `TauCeti.PlaceData.isPairingKernel_zero`: the zero kernel is a pairing kernel whenever `w`
  commutes with `floorFixingSubgroup ϱ T j`.
* `TauCeti.PlaceData.IsPairingKernel.mono`: a pairing kernel at floor `j` is one at every `l ≥ j`.
* `TauCeti.PlaceData.IsPairingKernel.stronglyMeasurable_partialCorrelation`: joint strong
  measurability of `partialCorrelation l k`.
* `TauCeti.PlaceData.IsPairingKernel.integrable_quotientMeasureFrom`: integrability of
  `x ↦ k (x * g) (x * y)` for `quotientMeasureFrom l`.
* `TauCeti.PlaceData.IsPairingKernel.integrable_partialCorrelation_succ`: integrability of
  `σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)` for `floorMeasure l`.
* `TauCeti.PlaceData.IsPairingKernel.partialCorrelation_eq_integral_floorMeasure`: Fubini
  factorization `k_l(g, y) = ∫ σ, k_{l+1}(σ g, σ y) ∂(F.floorMeasure l)`.
* `TauCeti.PlaceData.IsPairingKernel.eNorm_partialCorrelation_le`: `‖k_l(g, y)‖ₑ ≤ pivotL1Norm`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Correlations.lean`, declarations
`New.Floors.PlaceData.partialCorrelation`, `New.Floors.PlaceData.IsPairingKernel`,
`New.Floors.PlaceData.pivotL1Norm`, `New.Floors.PlaceData.IsPairingKernel.mono`,
`New.Floors.PlaceData.IsPairingKernel.stronglyMeasurable_partialCorrelation`,
`New.Floors.PlaceData.IsPairingKernel.integrable_quotientMeasureFrom`,
`New.Floors.PlaceData.IsPairingKernel.integrable_partialCorrelation_succ`,
`New.Floors.PlaceData.IsPairingKernel.partialCorrelation_eq_integral_floorMeasure`, and
`New.Floors.PlaceData.IsPairingKernel.enorm_partialCorrelation_le`.
-/

public section

open MeasureTheory Measure Matrix
open scoped ENNReal MeasureTheory

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)

/-! ### Partial correlations and pairing kernels -/

/-- The partial correlation of `k` from floor `j` on: the integral of `x ↦ k (x * g) (x * y)`
against `F.quotientMeasureFrom j`. -/
noncomputable def partialCorrelation (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) : ℂ :=
  ∫ x, k (x * g) (x * y) ∂F.quotientMeasureFrom j

/-- Unfolding lemma for `partialCorrelation`. -/
theorem partialCorrelation_def (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation j k g y = ∫ x, k (x * g) (x * y) ∂F.quotientMeasureFrom j := (rfl)

/-- The partial correlation of the zero kernel vanishes. -/
@[simp]
theorem partialCorrelation_zero (j : ℕ) (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation j (fun _ _ ↦ 0) g y = 0 := by
  simp [partialCorrelation]

/-- Above the top floors (`ϱ + 1 < j`), the partial correlation is simply `k g y`. -/
@[simp]
theorem partialCorrelation_of_gt [MeasurableSingletonClass (unitaryGroupOf (splitGram ϱ T))]
    {j : ℕ} (hj : ϱ + 1 < j)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation j k g y = k g y := by
  simp [partialCorrelation, F.quotientMeasureFrom_of_gt hj]

/-- The integral over floor `j` of the modulus of the partial correlation from floor `j + 1` on. -/
noncomputable def pivotL1Norm (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  ∫⁻ σ, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

/-- Unfolding lemma for `pivotL1Norm`. -/
theorem pivotL1Norm_def (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.pivotL1Norm j k g y =
      ∫⁻ σ, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j := (rfl)

/-- The pivot `L¹` norm of the zero kernel vanishes. -/
@[simp]
theorem pivotL1Norm_zero (j : ℕ) (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.pivotL1Norm j (fun _ _ ↦ 0) g y = 0 := by
  simp [pivotL1Norm]

/-- Above the top floors (`ϱ + 1 < j`), the pivot `L¹` norm is simply `‖k g y‖ₑ`. -/
@[simp]
theorem pivotL1Norm_of_gt [MeasurableSingletonClass (unitaryGroupOf (splitGram ϱ T))]
    {j : ℕ} (hj : ϱ + 1 < j)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.pivotL1Norm j k g y = ‖k g y‖ₑ := by
  simp [pivotL1Norm, F.floorMeasure_of_gt hj, F.partialCorrelation_of_gt (j := j + 1) (by omega)]

/-- A kernel `k` on `G × G` is a **pairing kernel** at floor `j` for `w ∈ G` when it is jointly
measurable, `w` commutes with `floorFixingSubgroup ϱ T j`, the partial correlations transform under
`unipotentBelow ϱ T l` by `ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M)`, the `L¹` norms over
`quotientMeasureFrom l` are uniformly bounded, and nonvanishing of `partialCorrelation l k g y`
implies `IsFloorNear F.box l g`. -/
structure IsPairingKernel (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (w : unitaryGroupOf (splitGram ϱ T)) : Prop where
  /-- The kernel is jointly measurable. -/
  measurable : Measurable ↿k
  /-- Left equivariance under `unipotentBelow ϱ T l` with character
  `ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M)`. -/
  equivariance : ∀ {l : ℕ} {n n' : unitaryGroupOf (splitGram ϱ T)},
    n ∈ unipotentBelow ϱ T l → n' ∈ unipotentBelow ϱ T l →
    ∀ g y : unitaryGroupOf (splitGram ϱ T),
      F.partialCorrelation (l + 1) k (n * g) (n' * y) =
        (P.ψ ((↑F.level⁻¹ : A) *
          (besselSimpleRootSum (w * n' * w⁻¹) - besselSimpleRootSum n)) : ℂ) *
          F.partialCorrelation (l + 1) k g y
  /-- The element `w` commutes with `floorFixingSubgroup ϱ T j`. -/
  conj_eq_self : ∀ s ∈ floorFixingSubgroup ϱ T j, w * s * w⁻¹ = s
  /-- The integral of `‖k (x * g) (x * y)‖ₑ` over `quotientMeasureFrom l` has a finite bound
  independent of `g` and `y`. -/
  exists_lintegral_le (l : ℕ) :
    ∃ c < ∞, ∀ g y : unitaryGroupOf (splitGram ϱ T),
      ∫⁻ x, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c
  /-- Nonvanishing of `partialCorrelation l k g y` implies that `g` is near `F.box` at `l`. -/
  isNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : unitaryGroupOf (splitGram ϱ T)},
    F.partialCorrelation l k g y ≠ 0 → IsFloorNear F.box l g

/-- The zero kernel is a pairing kernel at floor `j` for any `w` commuting with
`floorFixingSubgroup ϱ T j`. -/
theorem isPairingKernel_zero {j : ℕ} {w : unitaryGroupOf (splitGram ϱ T)}
    (hw : ∀ s ∈ floorFixingSubgroup ϱ T j, w * s * w⁻¹ = s) :
    F.IsPairingKernel j (fun _ _ ↦ 0) w where
  measurable := measurable_const
  equivariance _ _ _ _ := by simp
  conj_eq_self := hw
  exists_lintegral_le _ := ⟨0, ENNReal.zero_lt_top, fun _ _ ↦ by simp⟩
  isNear_of_partialCorrelation_ne_zero h := by simp at h

namespace IsPairingKernel

variable {F} {j l : ℕ} {k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ}
  {w g y : unitaryGroupOf (splitGram ϱ T)}

/-- A pairing kernel at floor `j` is also a pairing kernel at every floor `l ≥ j`. -/
theorem mono (hk : F.IsPairingKernel j k w) (h : j ≤ l) : F.IsPairingKernel l k w :=
  { hk with conj_eq_self := fun s hs ↦ hk.conj_eq_self s (floorFixingSubgroup_antitone h hs) }

variable [PolishSpace A] [BorelSpace A]

/-- For a pairing kernel `k`, the partial correlation from floor `l` on is jointly strongly
measurable. -/
@[fun_prop]
theorem stronglyMeasurable_partialCorrelation (hk : F.IsPairingKernel j k w) :
    StronglyMeasurable ↿(F.partialCorrelation l k) := by
  have h_meas : Measurable ↿k := hk.measurable
  exact .integral_prod_right (by fun_prop)

/-- For a pairing kernel `k`, the integrand `x ↦ k (x * g) (x * y)` is integrable against
`F.quotientMeasureFrom l`. -/
theorem integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k w) (l : ℕ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by
  obtain ⟨c, hc, h_bound⟩ := hk.exists_lintegral_le l
  have h_meas : Measurable ↿k := hk.measurable
  exact ⟨Measurable.aestronglyMeasurable (by fun_prop), (h_bound g y).trans_lt hc⟩

variable [ContinuousStar A]

/-- For a pairing kernel `k`, the partial correlation `σ ↦ F.partialCorrelation (l + 1) k (σ * g)
(σ * y)` from floor `l + 1` on is integrable in `σ` against `F.floorMeasure l`. -/
theorem integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k w) :
    Integrable (fun σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) := by
  have h_mconv : F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
    rcases le_or_gt l (ϱ + 1) with h | h
    · exact F.quotientMeasureFrom_eq_mconv h
    · rw [F.quotientMeasureFrom_of_gt h, F.quotientMeasureFrom_of_gt (by omega),
        F.floorMeasure_of_gt h, Measure.dirac_one_mconv]
  have h_int : Integrable (fun x ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) :=
    h_mconv ▸ hk.integrable_quotientMeasureFrom l g y
  have h_prod : Integrable (fun p : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T)
      ↦ k (p.1 * p.2 * g) (p.1 * p.2 * y))
      ((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) :=
    h_int.comp_measurable measurable_mul
  simp only [partialCorrelation, ← mul_assoc]
  exact h_prod.integral_prod_right

/-- For a pairing kernel `k`, the partial correlation from floor `l` on factors as the integral of
the partial correlation from floor `l + 1` on against `F.floorMeasure l`. -/
theorem partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k w) :
    F.partialCorrelation l k g y =
      ∫ σ, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  have h_mconv : F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
    rcases le_or_gt l (ϱ + 1) with h | h
    · exact F.quotientMeasureFrom_eq_mconv h
    · rw [F.quotientMeasureFrom_of_gt h, F.quotientMeasureFrom_of_gt (by omega),
        F.floorMeasure_of_gt h, Measure.dirac_one_mconv]
  have h_int : Integrable (fun x ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) :=
    h_mconv ▸ hk.integrable_quotientMeasureFrom l g y
  calc F.partialCorrelation l k g y
    _ = ∫ x, k (x * g) (x * y) ∂(F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
      rw [partialCorrelation, h_mconv]
    _ = ∫ p : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T),
          k (p.1 * p.2 * g) (p.1 * p.2 * y)
          ∂((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) :=
      integral_map measurable_mul.aemeasurable h_int.aestronglyMeasurable
    _ = ∫ σ, ∫ x, k (x * σ * g) (x * σ * y)
          ∂F.quotientMeasureFrom (l + 1) ∂F.floorMeasure l :=
      integral_prod_symm _ (h_int.comp_measurable measurable_mul)
    _ = ∫ σ, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
      simp only [partialCorrelation, mul_assoc]

/-- For a pairing kernel `k`, the modulus of `F.partialCorrelation l k g y` is bounded by
`F.pivotL1Norm l k g y`. -/
theorem eNorm_partialCorrelation_le (hk : F.IsPairingKernel j k w) :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.pivotL1Norm l k g y := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  exact eNorm_integral_le_lintegral_eNorm _

end IsPairingKernel

end PlaceData

end TauCeti
