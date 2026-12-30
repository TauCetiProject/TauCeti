/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.CutBessel
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.PairingKernel
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge.FloorMass
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Mass
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.DiagonalConj
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# Floor forms, majorants and pairing kernels of cut Bessel functions

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form
`TauCeti.splitGram ϱ T`, and let `W` be a function on `G` with values in a finite-dimensional
Hilbert space.

The motivating identity is `TauCeti.PlaceData.Gauge.inner_besselOrbitalIntegral`. Suppose that `F`
has a gauge (`TauCeti.PlaceData.Gauge`), that `W` is a cut Bessel function
(`TauCeti.PlaceData.IsCut`), that `p` and `q` are heads of length `ϱ` for the gauge
(`TauCeti.GramSize.IsHead`), and that `x` lies in `H_ϱ = TauCeti.floorFixingSubgroup ϱ T ϱ`.
Then, for a measure on `G` that is finite on compact sets, the inner product of the orbital
integrals of `W` at `w_p x` and `w_q x`, with `w_p` and `w_q` the Weyl elements of all `ϱ`
hyperbolic pairs, is a double integral of a product of two correlations of `W`.

The floor forms organise the integrals of such products one floor at a time, for two sequences of
units `p`, `q` and a weight `ω` on `G`. For measurable `W` and `|ω| ≤ 1`, the triangle inequality
and the majorant reduce bounding a form to bounding integrals of products of two pivot `L¹` norms,
one for each correlation. When `F` has a gauge and `W` is a cut Bessel function, the correlations
are pairing kernels (`TauCeti.PlaceData.IsPairingKernel`), so the integrability and floor-by-floor
factorization of partial correlations apply to them.

## Notation

The docstrings of this file use the following notation, for a floor `j`.

* `w_p = splitWeylElement j p T` and `w_q = splitWeylElement j q T` are the Weyl elements of
  the first `j` hyperbolic pairs, for the restrictions of `p` and `q` to `Fin ϱ`.
* `k = frameCorrelation W 1` and `k' = frameCorrelation W (w_q⁻¹ w_p)` are the plain and the twisted
  frame correlation, that is `k(g, y) = ⟪W g, W y⟫` and `k'(g, y) = ⟪W g, W (w_q⁻¹ w_p y)⟫`.
* `k_l = F.partialCorrelation l k` and `k'_l = F.partialCorrelation l k'` are their partial
  correlations from floor `l` on.
* `θ_j = F.floorMeasure j` is the measure of floor `j`, `m_j = F.partialGroupMeasure 0 j` that of
  the floors below `j`, and `M = F.groupMeasure` that of the group.
* `κ_j = headDensity ϱ κ j p q` is the head density.

## Main definitions

* `TauCeti.PlaceData.partialCorrelationProduct`: the product
  `k_l(g, g x) * conj (k'_l(w⁻¹ g, w⁻¹ g x))` of two partial correlations, for any twist of `k'` and
  any `w` in `G`.
* `TauCeti.PlaceData.formIntegrand`: the form integrand of floor `j` at `x` and `g`,
  `∫ ∫ ω(σ τ⁻¹) k_{j+1}(σ g, σ g x) conj (k'_{j+1}(τ w_p⁻¹ g, τ w_p⁻¹ g x)) dθ_j(τ) dθ_j(σ)`.
* `TauCeti.PlaceData.floorForm`: the form `I_j(p, q; ω)` of floor `j`, which is `κ_j` times the
  integral of the form integrand against `dM(x) dm_j(g)`.
* `TauCeti.PlaceData.formIntegrandL1Norm`: the `L¹` norm `F_j(x; ω)` of the form integrand at the
  position `x`, for `m_j`.
* `TauCeti.PlaceData.formMajorant`: the majorant of the form at the position `x`, the integral for
  `m_j` of the product of the pivot `L¹` norms of `k` and `k'` at floor `j`.

## Main results

* `TauCeti.PlaceData.partialCorrelationProduct_succ_top_eq`: above the top floor, when `μ_H` is a
  probability measure and `⟪W ·, W ·⟫` is invariant under `H`, the partial correlations are the
  correlations themselves, and for `σ ∈ H_ϱ` the product with `w = w_p σ` and twist `w_q⁻¹ w_p` is
  `⟪W y, W (y x)⟫ ⟪W (σ⁻¹ w_q⁻¹ y x), W (σ⁻¹ w_p⁻¹ y)⟫`.
* `TauCeti.PlaceData.eNorm_floorForm_le`: `‖I_j(p, q; ω)‖ₑ ≤ κ_j ∫ F_j(x; ω) dM(x)`.
* `TauCeti.PlaceData.formIntegrandL1Norm_le_formMajorant`: for measurable `W` and `|ω| ≤ 1`,
  `F_j(x; ω)` is bounded by the majorant.
* `TauCeti.PlaceData.Gauge.isPairingKernel_frameCorrelation`,
  `TauCeti.PlaceData.Gauge.isPairingKernel_frameCorrelation_one`: when `F` has a gauge and `W` is a
  cut Bessel function, the frame correlations `k'` and `k` are pairing kernels.
* `TauCeti.PlaceData.partialCorrelationProduct_eq_formIntegrand_one`,
  `TauCeti.PlaceData.Gauge.partialCorrelationProduct_eq_formIntegrand_one`: with weight `1`, under
  integrability of the relevant frame correlations (in particular for a cut Bessel function when
  `F` has a gauge), the double integral over floor `j` factors into the product of two partial
  correlations from floor `j` on.
* `TauCeti.PlaceData.floorForm_zero_one_eq_integral`,
  `TauCeti.PlaceData.Gauge.floorForm_zero_one_eq_integral`: under almost-everywhere integrability of
  the plain frame correlation at floor `0` (in particular for a cut Bessel function when `F` has a
  gauge), the form of floor `0` for weight `1` is `∫ ‖k_0(1, z)‖² dM(z)`.

## Attribution

Adapted from `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/Densities.lean` (`New.Floors.PlaceData.partialCorrelationProduct`,
`New.Floors.PlaceData.formIntegrand`, `New.Floors.PlaceData.floorForm`,
`New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`,
`New.Floors.PlaceData.enorm_floorForm_le`,
`New.Floors.PlaceData.IsCut.formIntegrandL1Norm_le_formMajorant`,
`New.Floors.Gauge.isPairingKernel_frameCorrelation`,
`New.Floors.Gauge.isPairingKernel_frameCorrelation_one`,
`New.Floors.PlaceData.partialCorrelationProduct_eq`,
`New.Floors.PlaceData.floorForm_zero_eq_integral`) and file
`src/New/Spanning/Frames/RealBandLimits.lean`
(`New.Floors.IsCutBessel.partialCorrelationProduct_top_eq`, stated there for a cut Bessel function
at the real place).
-/

public section

open MeasureTheory Measure Matrix Set ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace TauCeti.PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {I : Type*} [Fintype I]

/-! ### Floor forms and their majorants -/

section Definitions

variable (F : PlaceData P ϱ hT ι m)

/-- At the position `x`, the partial correlation from floor `j` on of `⟪W y, W y'⟫` at `(g, g x)`
times the conjugate of that of `⟪W y, W (d y')⟫` at `(w⁻¹ g, w⁻¹ g x)`. -/
noncomputable def partialCorrelationProduct (j : ℕ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x d w g : unitaryGroupOf (splitGram ϱ T)) : ℂ :=
  F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
    conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x))

/-- The defining formula of `TauCeti.PlaceData.partialCorrelationProduct`. -/
theorem partialCorrelationProduct_def (j : ℕ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x d w g : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelationProduct j W x d w g =
      F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
        conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x)) :=
  (rfl)

/-- `dirac 1 ∗ₘ μ = μ` as soon as `{1}` is measurable, with no measurability assumption on the
multiplication. -/
private theorem dirac_one_mconv_of_measurableSet_singleton {M : Type*} [Monoid M]
    [MeasurableSpace M] (h1 : MeasurableSet ({1} : Set M)) (μ : Measure M) [SFinite μ] :
    dirac 1 ∗ₘ μ = μ := by
  have h : (fun x : M × M ↦ x.1 * x.2) =ᵐ[(dirac 1).prod μ] Prod.snd := by
    have : ∀ᵐ x ∂(dirac (1 : M)).prod μ, x.1 = 1 := by
      rw [dirac_prod]
      exact (ae_map_iff measurable_prodMk_left.aemeasurable (measurable_fst h1)).2
        (.of_forall fun _ ↦ rfl)
    filter_upwards [this] with x hx
    rw [hx, one_mul]
  unfold mconv
  rw [map_congr h, dirac_prod, map_map measurable_snd measurable_prodMk_left]
  exact map_id

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- The identity matrix is a measurable point of the group when points of the ring are. -/
private theorem measurableSet_singleton_one [MeasurableSingletonClass A] :
    MeasurableSet ({1} : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have h : ({1} : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦ ((g : GL (BesselIndex ϱ κ) A) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)) ⁻¹' {1} := by
    ext g
    simp
  have : MeasurableSingletonClass (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) :=
    inferInstanceAs (MeasurableSingletonClass (BesselIndex ϱ κ → BesselIndex ϱ κ → A))
  rw [h]
  exact ((comap_measurable Units.val).comp measurable_subtypeVal) (measurableSet_singleton 1)

/-- **The partial correlation product above the top floor.** Suppose that `F.measureH` is a
probability measure and that `⟪W u, W v⟫` is invariant under `H = besselH ϱ T`; for instance, `W`
may transform by a unitary representation of `H`. Then for `σ ∈ H_ϱ` the partial correlation product
from floor `ϱ + 1` on, for the twist `w_q⁻¹ w_p` and `w = w_p σ`, is
`⟪W y, W (y x)⟫ * ⟪W (σ⁻¹ w_q⁻¹ (y x)), W (σ⁻¹ w_p⁻¹ y)⟫`. -/
theorem partialCorrelationProduct_succ_top_eq [MeasurableSingletonClass A]
    [IsProbabilityMeasure F.measureH] {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I}
    (hW : ∀ h ∈ besselH ϱ T, ∀ u v, ⟪W (h * u), W (h * v)⟫_ℂ = ⟪W u, W v⟫_ℂ)
    (p q : ℕ → Aˣ) {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (x y : unitaryGroupOf (splitGram ϱ T)) :
    let wp := splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) T
    let wq := splitWeylElement ϱ (fun a : Fin ϱ ↦ q a) T
    F.partialCorrelationProduct (ϱ + 1) W x (wq⁻¹ * wp) (wp * σ) y =
      ⟪W y, W (y * x)⟫_ℂ * ⟪W (σ⁻¹ * wq⁻¹ * (y * x)), W (σ⁻¹ * wp⁻¹ * y)⟫_ℂ := by
  intro wp wq
  have hq_meas : F.quotientMeasureFrom (ϱ + 1) = F.measureH := by
    rw [quotientMeasureFrom_def, show ϱ + 2 - (ϱ + 1) = 1 by omega, descConv_succ, descConv_zero,
      F.floorMeasure_succ_top, dirac_one_mconv_of_measurableSet_singleton
        measurableSet_singleton_one]
  -- A twist `d` that commutes with `H` does not see the average over `H`.
  have h_avg (d : unitaryGroupOf (splitGram ϱ T)) (hd : ∀ h ∈ besselH ϱ T, d * h = h * d)
      (u v : unitaryGroupOf (splitGram ϱ T)) :
      F.partialCorrelation (ϱ + 1) (frameCorrelation W d) u v = ⟪W u, W (d * v)⟫_ℂ := by
    rw [partialCorrelation_def, hq_meas]
    refine integral_eq_const ?_
    filter_upwards [F.ae_measureH_mem_besselH] with h hh
    rw [frameCorrelation_def, ← mul_assoc, hd h hh, mul_assoc, hW h hh]
  have h_comm (r : ℕ → Aˣ) {s : unitaryGroupOf (splitGram ϱ T)}
      (hs : s ∈ floorFixingSubgroup ϱ T ϱ) :
      Commute (splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) T) s :=
    commute_splitWeylElement (fun a : Fin ϱ ↦ r a) hs
  have hd (h) (hh : h ∈ besselH ϱ T) : wq⁻¹ * wp * h = h * (wq⁻¹ * wp) :=
    have hh := floorFixingSubgroup_antitone ϱ.le_succ hh
    ((h_comm q hh).inv_left.mul_left (h_comm p hh)).eq
  have h_arg : wq⁻¹ * wp * ((wp * σ)⁻¹ * y * x) = σ⁻¹ * wq⁻¹ * (y * x) := by
    have hp : wp * σ = σ * wp := (h_comm p hσ).eq
    have hq : σ⁻¹ * wq⁻¹ = wq⁻¹ * σ⁻¹ := (h_comm q hσ).inv_inv.eq.symm
    rw [hp, hq]
    group
  rw [partialCorrelationProduct_def, h_avg 1 (fun _ _ ↦ by simp), h_avg _ hd, one_mul,
    inner_conj_symm, h_arg, _root_.mul_inv_rev]

/-- The **form integrand** of floor `j` at the position `x` and the point `g`, with weight `ω`, for
the sequences of units `p`, `q`:
`∫ ∫ ω(σ τ⁻¹) k_{j+1}(σ g, σ g x) conj (k'_{j+1}(τ w_p⁻¹ g, τ w_p⁻¹ g x)) dθ_j(τ) dθ_j(σ)`.
Here `θ_j = F.floorMeasure j`, `w_p` and `w_q` are the Weyl elements `splitWeylElement j p T` and
`splitWeylElement j q T`, and `k_{j+1}` and `k'_{j+1}` are the partial correlations from floor
`j + 1` on of `frameCorrelation W 1` and `frameCorrelation W (w_q⁻¹ w_p)`. -/
noncomputable def formIntegrand (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) (ω : unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g : unitaryGroupOf (splitGram ϱ T)) : ℂ :=
  let wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
  let wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
  ∫ σ, ∫ τ, ω (σ * τ⁻¹) *
    F.partialCorrelationProduct (j + 1) W x (wq⁻¹ * wp) (σ * wp * τ⁻¹) (σ * g)
      ∂F.floorMeasure j ∂F.floorMeasure j

/-- The defining formula of `TauCeti.PlaceData.formIntegrand`. -/
theorem formIntegrand_def (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) (ω : unitaryGroupOf (splitGram ϱ T) → ℂ)
    (g : unitaryGroupOf (splitGram ϱ T)) :
    F.formIntegrand j p q W x ω g =
      ∫ σ, ∫ τ, ω (σ * τ⁻¹) *
        F.partialCorrelationProduct (j + 1) W x
          ((splitWeylElement j (fun b : Fin ϱ ↦ q b) T)⁻¹ *
            splitWeylElement j (fun b : Fin ϱ ↦ p b) T)
          (σ * splitWeylElement j (fun b : Fin ϱ ↦ p b) T * τ⁻¹) (σ * g)
          ∂F.floorMeasure j ∂F.floorMeasure j :=
  (rfl)

@[simp]
theorem formIntegrand_zero (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x g : unitaryGroupOf (splitGram ϱ T)) :
    F.formIntegrand j p q W x 0 g = 0 := by
  simp [formIntegrand]

/-- The **form of floor `j`** `I_j(p, q; ω)`: the head density `headDensity ϱ κ j p q` times the
integral of `formIntegrand` over `(x, g)` against `F.groupMeasure × F.partialGroupMeasure 0 j`. -/
noncomputable def floorForm (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (ω : unitaryGroupOf (splitGram ϱ T) → ℂ) : ℂ :=
  (headDensity ϱ κ j p q).toReal *
    ∫ z : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T),
      F.formIntegrand j p q W z.1 ω z.2
        ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j)

/-- The defining formula of `TauCeti.PlaceData.floorForm`. -/
theorem floorForm_def (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (ω : unitaryGroupOf (splitGram ϱ T) → ℂ) :
    F.floorForm j p q W ω =
      (headDensity ϱ κ j p q).toReal *
        ∫ z : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T),
          F.formIntegrand j p q W z.1 ω z.2
            ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j) :=
  (rfl)

@[simp]
theorem floorForm_zero (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I) :
    F.floorForm j p q W 0 = 0 := by
  simp [floorForm]

/-- The `L¹` norm `F_j(x; ω)` of `formIntegrand` at the position `x`, integrated against
`F.partialGroupMeasure 0 j`. -/
noncomputable def formIntegrandL1Norm (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) (ω : unitaryGroupOf (splitGram ϱ T) → ℂ) : ℝ≥0∞ :=
  ∫⁻ g, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j

/-- The defining formula of `TauCeti.PlaceData.formIntegrandL1Norm`. -/
theorem formIntegrandL1Norm_def (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) (ω : unitaryGroupOf (splitGram ϱ T) → ℂ) :
    F.formIntegrandL1Norm j p q W x ω =
      ∫⁻ g, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j :=
  (rfl)

@[simp]
theorem formIntegrandL1Norm_zero (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) :
    F.formIntegrandL1Norm j p q W x 0 = 0 := by
  simp [formIntegrandL1Norm]

/-- The **majorant** of the form of floor `j` at the position `x`: the integral against
`F.partialGroupMeasure 0 j` of the product of the floor-`j` pivot `L¹` norms of
`frameCorrelation W 1` at `(g, g x)` and of `frameCorrelation W (w_q⁻¹ w_p)` at
`(w_p⁻¹ g, w_p⁻¹ g x)`, for the Weyl elements `w_p = splitWeylElement j p T` and
`w_q = splitWeylElement j q T`. -/
noncomputable def formMajorant (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  let wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
  let wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
  ∫⁻ g, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (wq⁻¹ * wp)) (wp⁻¹ * g) (wp⁻¹ * g * x)
      ∂F.partialGroupMeasure 0 j

/-- The defining formula of `TauCeti.PlaceData.formMajorant`. -/
theorem formMajorant_def (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) :
    F.formMajorant j p q W x =
      ∫⁻ g, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
        F.pivotL1Norm j
          (frameCorrelation W
            ((splitWeylElement j (fun b : Fin ϱ ↦ q b) T)⁻¹ *
              splitWeylElement j (fun b : Fin ϱ ↦ p b) T))
          ((splitWeylElement j (fun b : Fin ϱ ↦ p b) T)⁻¹ * g)
          ((splitWeylElement j (fun b : Fin ϱ ↦ p b) T)⁻¹ * g * x)
          ∂F.partialGroupMeasure 0 j :=
  (rfl)

/-- **Triangle inequality for the floor form.** The norm of `F.floorForm j p q W ω` is at most
`headDensity ϱ κ j p q` times the integral over `x` of `F.formIntegrandL1Norm j p q W x ω` against
`F.groupMeasure`. -/
theorem eNorm_floorForm_le (j : ℕ) (p q : ℕ → Aˣ)
    (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (ω : unitaryGroupOf (splitGram ϱ T) → ℂ) :
    ‖F.floorForm j p q W ω‖ₑ ≤
      headDensity ϱ κ j p q *
        ∫⁻ x, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure := by
  have h_density : ‖((headDensity ϱ κ j p q).toReal : ℂ)‖ₑ ≤ headDensity ϱ κ j p q := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have h_integral : ‖∫ z : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T),
        F.formIntegrand j p q W z.1 ω z.2
          ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j)‖ₑ ≤
      ∫⁻ x, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure :=
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_prod_le _)
  rw [floorForm, eNorm_mul]
  exact mul_le_mul' h_density h_integral

end Definitions

/-! ### Majorant bound -/

section Majorant

variable [PolishSpace A] [BorelSpace A]

/-- If `W` is measurable and `‖ω y‖ ≤ 1` everywhere, then `F.formIntegrandL1Norm j p q W x ω` is
bounded by the majorant `F.formMajorant j p q W x`. -/
theorem formIntegrandL1Norm_le_formMajorant (F : PlaceData P ϱ hT ι m) (j : ℕ) (p q : ℕ → Aˣ)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : Measurable W)
    (x : unitaryGroupOf (splitGram ϱ T)) {ω : unitaryGroupOf (splitGram ϱ T) → ℂ}
    (hω : ∀ y, ‖ω y‖ ≤ 1) :
    F.formIntegrandL1Norm j p q W x ω ≤ F.formMajorant j p q W x := by
  rw [formIntegrandL1Norm, formMajorant]
  refine lintegral_mono fun g ↦ ?_
  set wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
  set wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
  let plain (σ : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))‖ₑ
  let twisted (τ : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W (wq⁻¹ * wp))
      (τ * (wp⁻¹ * g)) (τ * (wp⁻¹ * g * x))‖ₑ
  have h_integrand (σ τ : unitaryGroupOf (splitGram ϱ T)) :
      ‖ω (σ * τ⁻¹) * F.partialCorrelationProduct (j + 1) W x (wq⁻¹ * wp)
        (σ * wp * τ⁻¹) (σ * g)‖ₑ ≤ plain σ * twisted τ := by
    have hω_le : ‖ω (σ * τ⁻¹)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hω _)
    grw [eNorm_mul, hω_le, one_mul]
    simp [partialCorrelationProduct, plain, twisted, mul_assoc]
  have h_meas (d u : unitaryGroupOf (splitGram ϱ T)) :
      Measurable (fun σ ↦
        ‖F.partialCorrelation (j + 1) (frameCorrelation W d) (σ * u) (σ * (u * x))‖ₑ) :=
    ((F.stronglyMeasurable_partialCorrelation (l := j + 1)
      (measurable_frameCorrelation hW d)).measurable.comp
      ((measurable_mul_const u).prodMk (measurable_mul_const (u * x)))).eNorm
  calc ‖F.formIntegrand j p q W x ω g‖ₑ
      ≤ ∫⁻ σ, ∫⁻ τ, plain σ * twisted τ ∂F.floorMeasure j ∂F.floorMeasure j :=
        (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_mono fun σ ↦
          (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono (h_integrand σ))
    _ = (∫⁻ σ, plain σ ∂F.floorMeasure j) * ∫⁻ τ, twisted τ ∂F.floorMeasure j :=
        lintegral_lintegral_mul (h_meas 1 g).aemeasurable
          (h_meas (wq⁻¹ * wp) (wp⁻¹ * g)).aemeasurable
    _ = F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
          F.pivotL1Norm j (frameCorrelation W (wq⁻¹ * wp)) (wp⁻¹ * g) (wp⁻¹ * g * x) := by
        rw [pivotL1Norm_def, pivotL1Norm_def]

end Majorant

/-! ### Pairing-kernel property of cut Bessel functions -/

section PairingKernel

variable [PolishSpace A] [BorelSpace A] [ContinuousStar A] {F : PlaceData P ϱ hT ι m}

/-- Equivariance of the partial correlations of `frameCorrelation W (w_q⁻¹ w_p)` for a cut Bessel
function `W`. -/
private theorem partialCorrelation_frameCorrelation_mul_left
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) (j l : ℕ)
    (p q : ℕ → Aˣ) {u v : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ unipotentBelow ϱ T l) (hv : v ∈ unipotentBelow ϱ T l)
    (g y : unitaryGroupOf (splitGram ϱ T)) :
    let w := (splitWeylElement j (fun b : Fin ϱ ↦ q b) T)⁻¹ *
      splitWeylElement j (fun b : Fin ϱ ↦ p b) T
    F.partialCorrelation (l + 1) (frameCorrelation W w) (u * g) (v * y) =
      (P.ψ ((↑F.level⁻¹ : A) *
        (besselSimpleRootSum (w * v * w⁻¹) - besselSimpleRootSum u)) : ℂ) *
        F.partialCorrelation (l + 1) (frameCorrelation W w) g y := by
  intro w
  have hw_diag : ((w : GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) =
      diagonal (splitWeylRatio j (fun b : Fin ϱ ↦ p b) (fun b : Fin ϱ ↦ q b)) :=
    coe_inv_splitWeylElement_mul_splitWeylElement (l := j) (T := T)
      (fun b : Fin ϱ ↦ p b) (fun b : Fin ϱ ↦ q b)
  have hw_inv_diag : (((w⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) =
      diagonal (splitWeylRatio j (fun b : Fin ϱ ↦ q b) (fun b : Fin ϱ ↦ p b)) := by
    have : w⁻¹ = (splitWeylElement j (fun b : Fin ϱ ↦ p b) T)⁻¹ *
        splitWeylElement j (fun b : Fin ϱ ↦ q b) T := by simp [w]
    rw [this]
    exact coe_inv_splitWeylElement_mul_splitWeylElement (l := j) (T := T)
      (fun b : Fin ϱ ↦ q b) (fun b : Fin ϱ ↦ p b)
  simp only [partialCorrelation_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [F.ae_quotientMeasureFrom_mem_floorFixingSubgroup (l + 1)] with σ hσ
  have hσ' : σ ∈ floorFixingSubgroup ϱ T l := floorFixingSubgroup_antitone l.le_succ hσ
  have h_left : W (σ * (u * g)) =
      (P.ψ ((↑F.level⁻¹ : A) * besselSimpleRootSum (σ * u * σ⁻¹)) : ℂ) • W (σ * g) := by
    rw [show σ * (u * g) = (σ * u * σ⁻¹) * (σ * g) by group]
    exact hW.map_unipotent_mul _
      (unipotentBelow_le_besselU l (conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ' hu)) _
  let v' : unitaryGroupOf (splitGram ϱ T) := w * (σ * v * σ⁻¹) * w⁻¹
  have hv' : v' ∈ besselU ϱ T :=
    conj_mem_besselU_of_diagonal hw_inv_diag
      (unipotentBelow_le_besselU l (conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ' hv))
  have h_right : W (w * (σ * (v * y))) =
      (P.ψ ((↑F.level⁻¹ : A) * besselSimpleRootSum v') : ℂ) • W (w * (σ * y)) := by
    rw [show w * (σ * (v * y)) = v' * (w * (σ * y)) by simp only [v']; group]
    exact hW.map_unipotent_mul v' hv' _
  have h_sum_left : besselSimpleRootSum (σ * u * σ⁻¹) = besselSimpleRootSum u :=
    besselSimpleRootSum_conj_of_mem_floorFixingSubgroup hσ hu
  have h_sum_right : besselSimpleRootSum v' = besselSimpleRootSum (w * v * w⁻¹) := by
    rw [besselSimpleRootSum_conj_diagonal hw_diag hw_inv_diag,
      besselSimpleRootSum_conj_diagonal hw_diag hw_inv_diag]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [conj_apply_besselFrame_castSucc_succ_of_mem_floorFixingSubgroup hσ hv a]
  simp only [frameCorrelation_def, h_left, h_right, h_sum_left, h_sum_right, inner_smul_left,
    inner_smul_right, mul_sub]
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  ring

/-- Uniform `L¹` bound over `quotientMeasureFrom l` for the frame correlation of a cut Bessel
function when `F` has a gauge. -/
private theorem exists_lintegral_frameCorrelation_le (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W)
    (w : unitaryGroupOf (splitGram ϱ T)) (l : ℕ) :
    ∃ c < ∞, ∀ g y : unitaryGroupOf (splitGram ϱ T),
      ∫⁻ σ, ‖frameCorrelation W w (σ * g) (σ * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  set V : ℝ≥0∞ := max 1 ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * 13) *
    volume (Γ.ofSize 11) ^ Fintype.card (FreeIndex ι m))
  have hV_lt : V < ∞ := by
    refine max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (ENNReal.pow_lt_top ?_))
    exact (Γ.volume_ofSize_le 11).trans_lt (ENNReal.pow_lt_top ENNReal.coe_lt_top)
  have hV (a : ℕ) (_ : l ≤ a) (ha : a < ϱ + 2) : F.FloorMassLe a 1 V := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
    · exact (Γ.floorMassLe_one (b := ⟨a, hlt⟩)).mono le_rfl (le_max_right _ _)
    · exact F.floorMassLe_succ_top.mono le_rfl (le_max_left _ _)
  refine ⟨ENNReal.ofReal (|C| * |C|) * V ^ (ϱ + 2 - l),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hV_lt), fun g y ↦ ?_⟩
  let near : Set (unitaryGroupOf (splitGram ϱ T)) := {σ | IsFloorNear F.box (ϱ + 2) (σ * g)}
  have h_near : MeasurableSet near :=
    measurable_mul_const g (isClosed_setOf_isFloorNear F.isCompact_box (ϱ + 2)).measurableSet
  have h_supp : Function.support (fun σ ↦ frameCorrelation W w (σ * g) (σ * y)) ⊆ near :=
    fun σ hσ ↦ hW.isFloorNear_of_ne_zero (ϱ + 2) fun h_zero ↦
      hσ (by simp [frameCorrelation_def, h_zero])
  have h_bound (σ : unitaryGroupOf (splitGram ϱ T)) :
      ‖frameCorrelation W w (σ * g) (σ * y)‖ ≤ |C| * |C| := by
    calc ‖frameCorrelation W w (σ * g) (σ * y)‖
        = ‖⟪W (σ * g), W (w * (σ * y))⟫_ℂ‖ := by rw [frameCorrelation_def]
      _ ≤ ‖W (σ * g)‖ * ‖W (w * (σ * y))‖ := norm_inner_le_norm _ _
      _ ≤ |C| * |C| := mul_le_mul ((hC _).trans (le_abs_self C)) ((hC _).trans (le_abs_self C))
          (norm_nonneg _) (abs_nonneg C)
  refine (MeasureTheory.lintegral_enorm_le_ofReal_mul_measure _ h_near h_supp h_bound).trans ?_
  gcongr
  exact F.quotientMeasureFrom_setOf_isFloorNear_le l hV g

/-- **Cut Bessel functions give pairing kernels.** Let `F` have a gauge `Γ` and let `W` be a cut
Bessel function. For any floor `j` and sequences of units `p`, `q`, the frame correlation
`⟪W g, W (w y)⟫` with `w = w_q⁻¹ w_p`, for `w_p = splitWeylElement j p T` and
`w_q = splitWeylElement j q T`, is a pairing kernel at floor `j` for `w`. -/
theorem Gauge.isPairingKernel_frameCorrelation (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) (j : ℕ)
    (p q : ℕ → Aˣ) :
    let w := (splitWeylElement j (fun b : Fin ϱ ↦ q b) T)⁻¹ *
      splitWeylElement j (fun b : Fin ϱ ↦ p b) T
    F.IsPairingKernel j (frameCorrelation W w) w where
  measurable := hW.measurable_frameCorrelation _
  equivariance hu hv g y := partialCorrelation_frameCorrelation_mul_left hW j _ p q hu hv g y
  conj_eq_self s hs := by
    have hp := commute_splitWeylElement (fun b : Fin ϱ ↦ p b) hs
    have hq := (commute_splitWeylElement (fun b : Fin ϱ ↦ q b) hs).inv_left
    rw [(hq.mul_left hp).eq, mul_inv_cancel_right]
  exists_lintegral_le := exists_lintegral_frameCorrelation_le Γ hW _
  isFloorNear_of_partialCorrelation_ne_zero {l g y} h_ne := by
    by_contra h_far
    rw [partialCorrelation_def] at h_ne
    refine h_ne (integral_eq_zero_of_ae ?_)
    filter_upwards [F.ae_quotientMeasureFrom_mem_floorFixingSubgroup l] with σ hσ
    have h_zero : W (σ * g) = 0 := by
      by_contra hσg
      exact h_far (IsFloorNear.of_floorFixingSubgroup_mul (hW.isFloorNear_of_ne_zero l hσg) hσ
        le_rfl)
    simp [frameCorrelation_def, h_zero]

/-- Specialization of `TauCeti.PlaceData.Gauge.isPairingKernel_frameCorrelation` to twist `1`:
`⟪W g, W y⟫` is a pairing kernel at every floor `j` for `1`. -/
theorem Gauge.isPairingKernel_frameCorrelation_one (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) (j : ℕ) :
    F.IsPairingKernel j (frameCorrelation W 1) 1 := by
  have h := Γ.isPairingKernel_frameCorrelation hW j (fun _ ↦ 1) (fun _ ↦ 1)
  simpa only [inv_mul_cancel] using h

/-- With weight `1`, if the plain and twisted frame correlations are integrable against
`F.quotientMeasureFrom j` at `g`, the double integral `F.formIntegrand j p q W x 1 g` over floor
`j` factors into the product of the two partial correlations from floor `j` on. -/
theorem partialCorrelationProduct_eq_formIntegrand_one (F : PlaceData P ϱ hT ι m) (j : ℕ)
    (p q : ℕ → Aˣ) {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I}
    (x g : unitaryGroupOf (splitGram ϱ T))
    (h₁ : Integrable (fun σ ↦ frameCorrelation W 1 (σ * g) (σ * (g * x)))
      (F.quotientMeasureFrom j))
    (h₂ : let wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
          let wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
          Integrable
            (fun σ ↦ frameCorrelation W (wq⁻¹ * wp) (σ * (wp⁻¹ * g)) (σ * (wp⁻¹ * g * x)))
            (F.quotientMeasureFrom j)) :
    let wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
    let wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
    F.partialCorrelationProduct j W x (wq⁻¹ * wp) wp g = F.formIntegrand j p q W x 1 g := by
  intro wp wq
  have h_plain :
      F.partialCorrelation j (frameCorrelation W 1) g (g * x) =
        ∫ σ, F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))
          ∂F.floorMeasure j :=
    F.partialCorrelation_eq_integral_floorMeasure h₁
  have h_twisted :
      F.partialCorrelation j (frameCorrelation W (wq⁻¹ * wp)) (wp⁻¹ * g) (wp⁻¹ * g * x) =
        ∫ σ, F.partialCorrelation (j + 1) (frameCorrelation W (wq⁻¹ * wp))
          (σ * (wp⁻¹ * g)) (σ * (wp⁻¹ * g * x)) ∂F.floorMeasure j :=
    F.partialCorrelation_eq_integral_floorMeasure h₂
  rw [partialCorrelationProduct, h_plain, h_twisted]
  simp [formIntegrand, partialCorrelationProduct, wp, wq, -splitWeylElement_inv, integral_conj,
    integral_const_mul, integral_mul_const, mul_assoc]

/-- Specialization of `TauCeti.PlaceData.partialCorrelationProduct_eq_formIntegrand_one` to a cut
Bessel function `W` on a place datum `F` with a gauge `Γ`. -/
theorem Gauge.partialCorrelationProduct_eq_formIntegrand_one (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) (j : ℕ)
    (p q : ℕ → Aˣ) (x : unitaryGroupOf (splitGram ϱ T)) :
    let wp := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
    let wq := splitWeylElement j (fun b : Fin ϱ ↦ q b) T
    F.partialCorrelationProduct j W x (wq⁻¹ * wp) wp = F.formIntegrand j p q W x 1 :=
  funext fun g ↦ F.partialCorrelationProduct_eq_formIntegrand_one j p q x g
    ((Γ.isPairingKernel_frameCorrelation_one hW j).integrable_quotientMeasureFrom j _ _)
    ((Γ.isPairingKernel_frameCorrelation hW j p q).integrable_quotientMeasureFrom j _ _)

/-- **The mass at floor `0`.** If the plain frame correlation is integrable against
`F.quotientMeasureFrom 0` for `F.groupMeasure`-almost every `z`, then the form of floor `0` for
weight `1` is the integral of `‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2` over `z`
against `F.groupMeasure`. -/
theorem floorForm_zero_one_eq_integral (F : PlaceData P ϱ hT ι m)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (p q : ℕ → Aˣ)
    (hW : ∀ᵐ z ∂F.groupMeasure,
      Integrable (fun σ ↦ frameCorrelation W 1 σ (σ * z)) (F.quotientMeasureFrom 0)) :
    F.floorForm 0 p q W 1 =
      (∫ z, ‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 ∂F.groupMeasure : ℝ) := by
  have h_ae : ∀ᵐ z ∂F.groupMeasure,
      F.formIntegrand 0 p q W z 1 1 =
        (‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 : ℝ) := by
    filter_upwards [hW] with z hz
    have h_int : Integrable (fun σ ↦ frameCorrelation W 1 (σ * 1) (σ * (1 * z)))
        (F.quotientMeasureFrom 0) := by
      simpa only [mul_one, one_mul] using hz
    have h_eq := F.partialCorrelationProduct_eq_formIntegrand_one 0 p q z 1 h_int
      (by simpa only [splitWeylElement_zero, inv_one, one_mul] using h_int)
    simp only [splitWeylElement_zero, inv_one, one_mul] at h_eq
    rw [← h_eq, partialCorrelationProduct_def]
    simp only [inv_one, one_mul, Complex.mul_conj', ← Complex.ofReal_pow]
  have h_emb : MeasurableEmbedding
      (fun z : unitaryGroupOf (splitGram ϱ T) ↦ (z, (1 : unitaryGroupOf (splitGram ϱ T)))) :=
    measurableEmbedding_prod_mk_right (1 : unitaryGroupOf (splitGram ϱ T))
  rw [floorForm, headDensity_zero, ENNReal.toReal_one, Complex.ofReal_one, one_mul,
    F.partialGroupMeasure_zero, Measure.prod_dirac, h_emb.integral_map,
    integral_congr_ae h_ae, integral_complex_ofReal]

/-- Specialization of `TauCeti.PlaceData.floorForm_zero_one_eq_integral` to a cut Bessel function
`W` on a place datum `F` with a gauge `Γ`. -/
theorem Gauge.floorForm_zero_one_eq_integral (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W)
    (p q : ℕ → Aˣ) :
    F.floorForm 0 p q W 1 =
      (∫ z, ‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 ∂F.groupMeasure : ℝ) :=
  F.floorForm_zero_one_eq_integral p q <| ae_of_all _ fun z ↦ by
    simpa only [mul_one] using
      (Γ.isPairingKernel_frameCorrelation_one hW 0).integrable_quotientMeasureFrom 0 1 z

end PairingKernel

end TauCeti.PlaceData
