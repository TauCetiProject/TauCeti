/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Near
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Invariance
import Mathlib.MeasureTheory.Group.IntegralConvolution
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
`unipotentBelow ϱ T l` by the character `P.ψ (F.level⁻¹ * (σ₀(w * n' * w⁻¹) - σ₀(n)))`, where
`σ₀ = TauCeti.besselSimpleRootSum`, the `L¹` norm of `x ↦ k (x * g) (x * y)` over `θ_{≥l}` is
uniformly bounded in `(g, y)`, and nonvanishing of `k_l(g, y)` implies that `g` is near `F.box` at
floor `l` (`TauCeti.IsFloorNear`).

The factorization `k_l(g, y) = ∫ σ, k_{l+1}(σ * g, σ * y) ∂θ_l` and the bound of `‖k_l(g, y)‖ₑ` by
the pivot `L¹` norm at floor `l` are the tools for bounding correlations one floor at a time, from
the top floor down.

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
* `TauCeti.PlaceData.stronglyMeasurable_partialCorrelation`: joint strong measurability of
  `partialCorrelation l k` for a jointly measurable kernel `k`.
* `TauCeti.PlaceData.integrable_partialCorrelation_succ`: integrability of
  `σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)` for `floorMeasure l`, when
  `x ↦ k (x * g) (x * y)` is integrable for `quotientMeasureFrom l`.
* `TauCeti.PlaceData.partialCorrelation_eq_integral_floorMeasure`: under the same hypothesis, the
  Fubini factorization `k_l(g, y) = ∫ σ, k_{l+1}(σ g, σ y) ∂(F.floorMeasure l)`.
* `TauCeti.PlaceData.eNorm_partialCorrelation_le`: `‖k_l(g, y)‖ₑ ≤ pivotL1Norm`, for every kernel.
* `TauCeti.PlaceData.IsPairingKernel.measurable_partialCorrelation_mul`: for a pairing kernel,
  `σ ↦ k_l(σ g, σ y)` is measurable.
* `TauCeti.PlaceData.IsPairingKernel.partialCorrelation_mul_left`: for a pairing kernel at floor
  `j` and `j ≤ l`, the partial correlation from floor `l` on is invariant under left translation of
  both points by the same element of `Q_l ∩ H_j`.
* `TauCeti.PlaceData.IsPairingKernel.integrable_quotientMeasureFrom`: for a pairing kernel `k`,
  `x ↦ k (x * g) (x * y)` is integrable for `quotientMeasureFrom l`. So the results above apply to
  pairing kernels; they are restated in the namespace `TauCeti.PlaceData.IsPairingKernel`, except
  for the bound, which has no hypothesis on `k`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Correlations.lean`, declarations
`New.Floors.PlaceData.partialCorrelation`, `New.Floors.PlaceData.IsPairingKernel`,
`New.Floors.PlaceData.pivotL1Norm`, `New.Floors.PlaceData.IsPairingKernel.mono`,
`New.Floors.PlaceData.IsPairingKernel.stronglyMeasurable_partialCorrelation`,
`New.Floors.PlaceData.IsPairingKernel.integrable_quotientMeasureFrom`,
`New.Floors.PlaceData.IsPairingKernel.integrable_partialCorrelation_succ`,
`New.Floors.PlaceData.IsPairingKernel.partialCorrelation_eq_integral_floorMeasure`,
`New.Floors.PlaceData.IsPairingKernel.enorm_partialCorrelation_le`, and
`New.Floors.PlaceData.IsPairingKernel.partialCorrelation_mul_left` (in the copy of grh-lean at
leanprover-community/riemann-hypothesis, commit bc0e48a9c6).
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
theorem partialCorrelation_of_gt {j : ℕ} (hj : ϱ + 1 < j)
    [MeasurableSingletonClass (unitaryGroupOf (splitGram ϱ T))]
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
theorem pivotL1Norm_of_gt {j : ℕ} (hj : ϱ + 1 < j)
    [MeasurableSingletonClass (unitaryGroupOf (splitGram ϱ T))]
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.pivotL1Norm j k g y = ‖k g y‖ₑ := by
  simp [pivotL1Norm, F.floorMeasure_of_gt hj, F.partialCorrelation_of_gt (j := j + 1) (by omega)]

section Integral

variable [PolishSpace A] [BorelSpace A] {F} {l : ℕ}
  {k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ}
  {g y : unitaryGroupOf (splitGram ϱ T)}

/-- For a jointly measurable kernel `k`, the partial correlation from floor `l` on is jointly
strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_partialCorrelation (hk : Measurable ↿k) :
    StronglyMeasurable ↿(F.partialCorrelation l k) :=
  .integral_prod_right (by fun_prop)

/-- If `x ↦ k (x * g) (x * y)` is integrable against `θ_{≥l} = θ_{≥l+1} ∗ θ_l`, then its pullback
under multiplication is integrable against the product of `θ_{≥l+1}` and `θ_l`. -/
private theorem integrable_prod_floorMeasure
    (hk : Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l)) :
    Integrable (fun p : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T) ↦
      k (p.1 * p.2 * g) (p.1 * p.2 * y))
      ((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) := by
  rw [F.quotientMeasureFrom_eq_mconv l, Measure.mconv] at hk
  exact hk.comp_measurable measurable_mul

variable [ContinuousStar A]

/-- If `x ↦ k (x * g) (x * y)` is integrable against `F.quotientMeasureFrom l`, then the partial
correlation `σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)` from floor `l + 1` on is integrable
against `F.floorMeasure l`. -/
theorem integrable_partialCorrelation_succ
    (hk : Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l)) :
    Integrable (fun σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) := by
  simp only [partialCorrelation, ← mul_assoc]
  exact (integrable_prod_floorMeasure hk).integral_prod_right

/-- If `x ↦ k (x * g) (x * y)` is integrable against `F.quotientMeasureFrom l`, then the partial
correlation from floor `l` on is the integral of the partial correlation from floor `l + 1` on
against `F.floorMeasure l`. -/
theorem partialCorrelation_eq_integral_floorMeasure
    (hk : Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l)) :
    F.partialCorrelation l k g y =
      ∫ σ, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  have h_prod := integrable_prod_floorMeasure hk
  simp only [partialCorrelation, ← mul_assoc]
  rw [F.quotientMeasureFrom_eq_mconv l] at hk ⊢
  rw [integral_mconv hk, integral_integral_swap h_prod]

variable (F l k g y) in
/-- The modulus of `F.partialCorrelation l k g y` is at most `F.pivotL1Norm l k g y`. This holds for
every kernel `k`: if `x ↦ k (x * g) (x * y)` is not integrable against `F.quotientMeasureFrom l`,
then the partial correlation is `0`. -/
theorem eNorm_partialCorrelation_le :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.pivotL1Norm l k g y := by
  by_cases hk : Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l)
  · rw [partialCorrelation_eq_integral_floorMeasure hk]
    exact eNorm_integral_le_lintegral_eNorm _
  · simp [partialCorrelation, integral_undef hk]

end Integral

/-- A kernel `k` on `G × G` is a **pairing kernel** at floor `j` for `w ∈ G` when it is jointly
measurable, `w` commutes with `floorFixingSubgroup ϱ T j`, the partial correlations transform under
`unipotentBelow ϱ T l` by `P.ψ (F.level⁻¹ * (σ₀(w * n' * w⁻¹) - σ₀(n)))` with
`σ₀ = besselSimpleRootSum`, the `L¹` norms over `quotientMeasureFrom l` are uniformly bounded, and
nonvanishing of `partialCorrelation l k g y` implies `IsFloorNear F.box l g`. -/
structure IsPairingKernel (j : ℕ)
    (k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ)
    (w : unitaryGroupOf (splitGram ϱ T)) : Prop where
  /-- The kernel is jointly measurable. -/
  measurable : Measurable ↿k
  /-- Left equivariance under `unipotentBelow ϱ T l` with the character
  `P.ψ (F.level⁻¹ * (σ₀(w * n' * w⁻¹) - σ₀(n)))`, where `σ₀ = besselSimpleRootSum`. -/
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
  isFloorNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : unitaryGroupOf (splitGram ϱ T)},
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
  isFloorNear_of_partialCorrelation_ne_zero h := by simp at h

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
    StronglyMeasurable ↿(F.partialCorrelation l k) :=
  PlaceData.stronglyMeasurable_partialCorrelation hk.measurable

/-- For a pairing kernel `k`, the integrand `x ↦ k (x * g) (x * y)` is integrable against
`F.quotientMeasureFrom l`. -/
theorem integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k w) (l : ℕ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    Integrable (fun x ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by
  obtain ⟨c, hc, h_bound⟩ := hk.exists_lintegral_le l
  have h_meas : Measurable ↿k := hk.measurable
  exact ⟨Measurable.aestronglyMeasurable (by fun_prop), (h_bound g y).trans_lt hc⟩

/-- For a pairing kernel `k`, the partial correlation `σ ↦ F.partialCorrelation l k (σ * g) (σ * y)`
is measurable in `σ`. -/
theorem measurable_partialCorrelation_mul (hk : F.IsPairingKernel j k w) (l : ℕ)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    Measurable fun σ ↦ F.partialCorrelation l k (σ * g) (σ * y) :=
  (hk.stronglyMeasurable_partialCorrelation (l := l)).measurable.comp
    ((measurable_mul_const g).prodMk (measurable_mul_const y))

variable [ContinuousStar A]

/-- For a pairing kernel `k`, the partial correlation `σ ↦ F.partialCorrelation (l + 1) k (σ * g)
(σ * y)` from floor `l + 1` on is integrable in `σ` against `F.floorMeasure l`. -/
theorem integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k w) :
    Integrable (fun σ ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) :=
  PlaceData.integrable_partialCorrelation_succ (hk.integrable_quotientMeasureFrom l g y)

/-- For a pairing kernel `k`, the partial correlation from floor `l` on factors as the integral of
the partial correlation from floor `l + 1` on against `F.floorMeasure l`. -/
theorem partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k w) :
    F.partialCorrelation l k g y =
      ∫ σ, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l :=
  PlaceData.partialCorrelation_eq_integral_floorMeasure (hk.integrable_quotientMeasureFrom l g y)

/-- **Left translation by the same element.** For a pairing kernel `k` at floor `j` and `j ≤ l`,
the partial correlation from floor `l` on does not change when both points are translated on the
left by the same element of `Q_l ∩ H_j`. -/
theorem partialCorrelation_mul_left (hk : F.IsPairingKernel j k w) (hl : j ≤ l)
    {s : unitaryGroupOf (splitGram ϱ T)} (hsQ : s ∈ partialUnitriangularSubgroup ϱ T l)
    (hsH : s ∈ floorFixingSubgroup ϱ T j) (g y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation l k (s * g) (s * y) = F.partialCorrelation l k g y := by
  -- descending induction on the floor `l`
  induction h_floor : ϱ + 2 - l generalizing l s g y with
  | zero =>
    -- from floor `l` on, as from floor `ϱ + 2` on, the measure is the unit mass at `1`, and `s`
    -- lies in `U = 𝒩_{<ϱ+1}` and commutes with `w`, so the character is trivial
    have h_top : ϱ + 1 < l := by omega
    have h_eq (g y : unitaryGroupOf (splitGram ϱ T)) :
        F.partialCorrelation l k g y = F.partialCorrelation (ϱ + 1 + 1) k g y := by
      simp only [partialCorrelation_def, F.quotientMeasureFrom_of_gt h_top,
        F.quotientMeasureFrom_of_gt (show ϱ + 1 < ϱ + 1 + 1 by omega)]
    have hsU : s ∈ unipotentBelow ϱ T (ϱ + 1) := by
      rw [unipotentBelow_eq_besselU (Nat.le_succ ϱ)]
      rwa [partialUnitriangularSubgroup_eq_besselU (T := T) (l := l) (by omega)] at hsQ
    rw [h_eq, h_eq, hk.equivariance hsU hsU, hk.conj_eq_self s hsH, sub_self, mul_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  | succ n ih =>
    -- the integrand over floor `l` is left invariant under `Q_{l+1} ∩ H_j` by induction, so its
    -- law does not change under right translation by `s`
    let Φ (σ : unitaryGroupOf (splitGram ϱ T)) : ℂ :=
      F.partialCorrelation (l + 1) k (σ * g) (σ * y)
    have hΦ : Measurable Φ := hk.measurable_partialCorrelation_mul (l + 1) g y
    have hΦs : Measurable fun σ ↦ Φ (σ * s) := hΦ.comp (measurable_mul_const s)
    have h_map : (F.floorMeasure l).map (fun σ ↦ Φ (σ * s)) = (F.floorMeasure l).map Φ := by
      refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
      rw [lintegral_map hφ hΦs, lintegral_map hφ hΦ]
      refine F.lintegral_mul_right_floorMeasure_of_mem_partialUnitriangularSubgroup
        (floorFixingSubgroup_antitone hl) (hφ.comp hΦ) (fun t htQ htH σ ↦ ?_) hsQ hsH
      simp only [Function.comp_apply, Φ, mul_assoc]
      rw [ih (hl.trans (Nat.le_succ l)) htQ htH _ _ (by omega)]
    rw [hk.partialCorrelation_eq_integral_floorMeasure,
      hk.partialCorrelation_eq_integral_floorMeasure]
    calc ∫ σ, F.partialCorrelation (l + 1) k (σ * (s * g)) (σ * (s * y)) ∂F.floorMeasure l
        = ∫ σ, Φ (σ * s) ∂F.floorMeasure l := by simp only [Φ, mul_assoc]
      _ = ∫ z, z ∂(F.floorMeasure l).map (fun σ ↦ Φ (σ * s)) :=
          (integral_map hΦs.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ z, z ∂(F.floorMeasure l).map Φ := by rw [h_map]
      _ = ∫ σ, Φ σ ∂F.floorMeasure l := integral_map hΦ.aemeasurable aestronglyMeasurable_id

end IsPairingKernel

end PlaceData

end TauCeti
