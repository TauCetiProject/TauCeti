/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.L2Multiplier
public import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Unitary groups with a real phase on homogeneous Besov spaces over `L²`

For a continuous real phase `ω` on a finite-dimensional real inner product space `E`, the unitary
group `exp(itω(D))` acts on `L²(E, G)`, for a complex Hilbert space `G`, as the Fourier multiplier
with symbol `exp(itω(ξ))` (`TauCeti.phasePropagator`). This file extends it to the homogeneous Besov
spaces `\dot B^s_{2,q}`, among them the homogeneous Sobolev spaces `\dot H^s = \dot B^s_{2,2}`, for
every `s : ℝ` and `1 ≤ q ≤ ∞`. The elements of these spaces are tempered distributions, not `L²`
functions, and the symbol need not be smooth, as for the half-wave phase `2π ‖ξ‖`, so the group is
defined through the Littlewood–Paley blocks, on classes modulo distributions with spectrum at the
origin (`TauCeti.HomogeneousBesovSpace.fourierMultiplierCLM`).

It is a group of linear isometries, strongly continuous for `q < ∞`, and on `L²` functions it is the
group on `L²`. For functions with values in `ℂ`, the order `s = 1`, `q = 2` and dimension greater
than two, the space is the energy space `\dot H^1`
(`TauCeti.HomogeneousH1.equivHomogeneousBesovSpace`).

## Main declarations

All in the `TauCeti.HomogeneousBesovSpace` namespace.

* `phasePropagator G φ s q ω t`: the operator `exp(itω(D))` on the classes of `\dot B^s_{2,q}`.
* `phasePropagator_mk_eq_mk_iff`: its description by blocks.
* `realizationQuotientL_phasePropagator_mk_of_toDistr_eq`: its agreement with the group on `L²`.
* `phasePropagator_zero`, `phasePropagator_add`, `phasePropagator_neg`: the group law and the
  reversal of time.
* `phasePropagator_neg_apply_phasePropagator_apply`,
  `phasePropagator_apply_phasePropagator_neg_apply`: `exp(-itω(D))` is the inverse of `exp(itω(D))`.
* `norm_phasePropagator_apply`: conservation of the norm.
* `continuous_phasePropagator_apply`: strong continuity, for `q < ∞`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.1.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : C(E, ℝ))

variable (G φ s q) in
/-- The operator `exp(itω(D))` on the classes of `\dot B^s_{2,q}` modulo distributions with spectrum
at the origin: it applies the unitary operator `TauCeti.phasePropagator G ω t` of `L²` to every
Littlewood–Paley block. -/
def phasePropagator (t : ℝ) : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q) →L[ℂ]
    SeparationQuotient (HomogeneousBesovSpace G φ s 2 q) :=
  fourierMultiplierCLM G φ s q ((memLp_phaseSymbol ω t).toLp _)

theorem phasePropagator_def (t : ℝ) :
    phasePropagator G φ s q ω t =
      fourierMultiplierCLM G φ s q ((memLp_phaseSymbol ω t).toLp _) := (rfl)

/-- `exp(itω(D))` sends the class of `u` to the class of `v` exactly when it sends the blocks of `u`
to those of `v`. -/
theorem phasePropagator_mk_eq_mk_iff {t : ℝ} {u v : HomogeneousBesovSpace G φ s 2 q} :
    phasePropagator G φ s q ω t (.mk u) = .mk v ↔
      ∀ j, v.block j = TauCeti.phasePropagator G ω t (u.block j) := by
  rw [phasePropagator_def, fourierMultiplierCLM_mk_eq_mk_iff, TauCeti.phasePropagator_def]

/-- **On `L²` functions the evolution is that of `L²`.** Below the critical regularity, if
`u ∈ \dot B^s_{2,q}` is the `L²` function `f`, then the image of its class under `exp(itω(D))` is
realised by the `L²` function `exp(itω(D)) f`. -/
theorem realizationQuotientL_phasePropagator_mk_of_toDistr_eq [Nontrivial E]
    (hs : RealizationCondition E s 2 q) (t : ℝ) {u : HomogeneousBesovSpace G φ s 2 q}
    {f : Lp G 2 (volume : Measure E)} (hu : u.toDistr = f) :
    realizationQuotientL hs (phasePropagator G φ s q ω t (.mk u)) =
      TauCeti.phasePropagator G ω t f := by
  rw [phasePropagator_def, TauCeti.phasePropagator_def,
    realizationQuotientL_fourierMultiplierCLM_mk_of_toDistr_eq hs hu]

/-- `exp(i0ω(D))` is the identity. -/
@[simp]
theorem phasePropagator_zero : phasePropagator G φ s q ω 0 = ContinuousLinearMap.id ℂ _ := by
  rw [phasePropagator_def, fourierMultiplierCLM_of_ae_eq_const (c := 1) ?_, one_smul]
  filter_upwards [(memLp_phaseSymbol ω 0).coeFn_toLp] with ξ h
  rw [h, phaseSymbol_zero]

/-- **The group law** `exp(i(t₁ + t₂)ω(D)) = exp(it₁ω(D)) exp(it₂ω(D))`. -/
theorem phasePropagator_add (t₁ t₂ : ℝ) :
    phasePropagator G φ s q ω (t₁ + t₂) =
      phasePropagator G φ s q ω t₁ ∘L phasePropagator G φ s q ω t₂ := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  obtain ⟨v, hv⟩ := SeparationQuotient.surjective_mk (phasePropagator G φ s q ω t₂ (.mk u))
  obtain ⟨w, hw⟩ := SeparationQuotient.surjective_mk (phasePropagator G φ s q ω t₁ (.mk v))
  rw [ContinuousLinearMap.comp_apply, ← hv, ← hw, phasePropagator_mk_eq_mk_iff]
  intro j
  rw [(phasePropagator_mk_eq_mk_iff ω).1 hw.symm, (phasePropagator_mk_eq_mk_iff ω).1 hv.symm,
    TauCeti.phasePropagator_add_apply]

/-- The group law applied to a class. -/
theorem phasePropagator_add_apply (t₁ t₂ : ℝ)
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    phasePropagator G φ s q ω (t₁ + t₂) x =
      phasePropagator G φ s q ω t₁ (phasePropagator G φ s q ω t₂ x) := by
  rw [phasePropagator_add, ContinuousLinearMap.comp_apply]

/-- `exp(-itω(D))` is a left inverse of `exp(itω(D))`. -/
@[simp]
theorem phasePropagator_neg_apply_phasePropagator_apply (t : ℝ)
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    phasePropagator G φ s q ω (-t) (phasePropagator G φ s q ω t x) = x := by
  rw [← phasePropagator_add_apply, neg_add_cancel, phasePropagator_zero,
    ContinuousLinearMap.id_apply]

/-- `exp(-itω(D))` is a right inverse of `exp(itω(D))`. -/
@[simp]
theorem phasePropagator_apply_phasePropagator_neg_apply (t : ℝ)
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    phasePropagator G φ s q ω t (phasePropagator G φ s q ω (-t) x) = x := by
  simpa using phasePropagator_neg_apply_phasePropagator_apply ω (-t) x

/-- Reversing time reverses the phase: `exp(i(-t)ω(D)) = exp(it(-ω)(D))`. -/
theorem phasePropagator_neg (t : ℝ) :
    phasePropagator G φ s q ω (-t) = phasePropagator G φ s q (-ω) t := by
  simp only [phasePropagator_def, funext (phaseSymbol_neg ω t)]

/-- **Conservation of the norm**: `‖exp(itω(D)) x‖ = ‖x‖` in `\dot B^s_{2,q}`. -/
@[simp]
theorem norm_phasePropagator_apply (t : ℝ)
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    ‖phasePropagator G φ s q ω t x‖ = ‖x‖ := by
  have hle (t : ℝ) (y : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
      ‖phasePropagator G φ s q ω t y‖ ≤ ‖y‖ :=
    (norm_fourierMultiplierCLM_apply_le _ y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (norm_toLp_phaseSymbol_le ω t))
  refine (hle t x).antisymm ?_
  have h := hle (-t) (phasePropagator G φ s q ω t x)
  rwa [phasePropagator_neg_apply_phasePropagator_apply] at h

/-- **Strong continuity**: for `q < ∞`, `t ↦ exp(itω(D)) x` is continuous with values in
`\dot B^s_{2,q}`. -/
theorem continuous_phasePropagator_apply (hq : q ≠ ∞)
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    Continuous fun t ↦ phasePropagator G φ s q ω t x :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_fourierMultiplierCLM_apply hq
    (.of_forall fun t ↦ norm_toLp_phaseSymbol_le ω t)
    (fun f ↦ by
      simpa only [TauCeti.phasePropagator_def] using
        (TauCeti.continuous_phasePropagator_apply ω f).tendsto _) x

end TauCeti.HomogeneousBesovSpace
