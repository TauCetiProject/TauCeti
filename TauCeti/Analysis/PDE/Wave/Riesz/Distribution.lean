/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.ValueAtZero
public import TauCeti.Analysis.PDE.Wave.TestFunction
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Minkowski Riesz distributions

The continued Riesz pairings give continuous functionals in the test-function topology.
We realize them as Mathlib distributions on `ℝ × E` so that distributional support and
transport are available for every complex order, including the singular orders.

* `TauCeti.Minkowski.rieszDistribution` is the future family. Its complex-linear extension
  agrees with `TauCeti.Minkowski.rieszPairing`.
* `TauCeti.Minkowski.pastRieszDistribution` is its time reversal.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  Chapter 1, Proposition 1.2.4.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set TopologicalSpace TestFunction
open scoped Distributions ContDiff

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- At every order, the Riesz pairing is continuous on test functions on any open set `Ω`. -/
theorem continuous_rieszPairing {Ω : Opens (ℝ × E)} (α : ℂ) :
    Continuous fun φ : 𝓓(Ω, ℂ) ↦ rieszPairing μ α φ := by
  let k := ⌈(finrank ℝ E : ℝ) - α.re⌉₊
  have h : (finrank ℝ E : ℝ) - 1 < α.re + 2 * k := lt_re_add_two_mul_ceil (finrank ℝ E) α
  have hi := locallyIntegrable_rieszFunction (E := E) (μ := μ) (α := α + 2 * k)
    (by simpa using h)
  let T := Distribution.ofFun Ω (rieszFunction (α + 2 * k)) (volume.prod μ) ⊤
  refine (T.complexPairing.continuous.comp
    ((dAlembertianCLM ℂ).continuous.iterate k)).congr fun φ ↦ ?_
  rw [Function.comp_apply, rieszPairing_eq_integral_iterate φ.contDiff φ.hasCompactSupport h]
  unfold T
  rw [Distribution.complexPairing_ofFun (hi.locallyIntegrableOn _), coe_iterate_dAlembertianCLM]
  simp [mul_comm]

/-- The future Riesz distribution of order `α`, using Lebesgue measure in time and the
additive Haar measure `μ` in space. -/
def rieszDistribution (α : ℂ) : 𝓓'((⊤ : Opens (ℝ × E)), ℂ) where
  toFun φ := rieszPairing μ α (postcompCLM ofRealCLM φ)
  map_add' φ ψ := by
    rw [map_add, FunLike.coe_add]
    exact rieszPairing_add (postcompCLM ofRealCLM φ).contDiff
      (postcompCLM ofRealCLM φ).hasCompactSupport (postcompCLM ofRealCLM ψ).contDiff
      (postcompCLM ofRealCLM ψ).hasCompactSupport α
  map_smul' c φ := by
    rw [map_smul, ← Complex.coe_smul, FunLike.coe_smul, RingHom.id_apply, real_smul]
    exact rieszPairing_const_smul (postcompCLM ofRealCLM φ).contDiff
      (postcompCLM ofRealCLM φ).hasCompactSupport _ _
  cont := (continuous_rieszPairing μ (Ω := ⊤) α).comp (postcompCLM ofRealCLM).continuous

/-- The future distribution pairs a real test function through the complex test function
obtained by postcomposition with `ofRealCLM`. -/
theorem rieszDistribution_apply_eq_rieszPairing_postcompCLM (α : ℂ)
    (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    rieszDistribution μ α φ = rieszPairing μ α (postcompCLM ofRealCLM φ) :=
  (rfl)

/-- Evaluation on real tests uses their inclusion into the complex test functions. -/
theorem rieszDistribution_apply (α : ℂ) (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    rieszDistribution μ α φ = rieszPairing μ α (fun p ↦ (φ p : ℂ)) := by
  simp only [rieszDistribution_apply_eq_rieszPairing_postcompCLM, postcompCLM_apply,
    Function.comp_def, ofRealCLM_apply]

/-- Evaluation on complex tests recovers the entire continuation. -/
@[simp]
theorem complexPairing_rieszDistribution (α : ℂ) (φ : 𝓓((⊤ : Opens (ℝ × E)), ℂ)) :
    (rieszDistribution μ α).complexPairing φ = rieszPairing μ α φ := by
  let u := postcompCLM ofRealCLM (postcompCLM reCLM φ)
  let v := postcompCLM ofRealCLM (postcompCLM imCLM φ)
  have he : ⇑u + I • ⇑v = ⇑φ := by
    simpa only [FunLike.coe_add, FunLike.coe_smul, u, v] using
      congrArg (fun ψ : 𝓓((⊤ : Opens (ℝ × E)), ℂ) ↦ ⇑ψ) (postcompCLM_re_add_I_smul_im φ)
  simp only [Distribution.complexPairing_apply, rieszDistribution_apply_eq_rieszPairing_postcompCLM]
  rw [← he, rieszPairing_add (ψ := I • ⇑v) u.contDiff u.hasCompactSupport
      (v.contDiff.const_smul I) v.hasCompactSupport.smul_left,
    rieszPairing_const_smul v.contDiff v.hasCompactSupport]

/-- In the half-plane of local integrability the distribution is induced by the Riesz function. -/
theorem rieszDistribution_eq_ofFun {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) :
    rieszDistribution μ α =
      Distribution.ofFun ⊤ (rieszFunction α) (volume.prod μ) ⊤ := by
  ext φ
  rw [rieszDistribution_apply, rieszPairing_eq_integral (φ := fun p ↦ (φ p : ℂ))
    (ofRealCLM.contDiff.comp φ.contDiff)
    (φ.hasCompactSupport.comp_left ofReal_zero) hα,
    Distribution.ofFun_apply ((locallyIntegrable_rieszFunction hα).locallyIntegrableOn _)]
  simp [real_smul, mul_comm]

/-- Changing the spatial Haar measure rescales the whole continued family. -/
theorem rieszDistribution_eq_smul (ν : Measure E) [ν.IsAddHaarMeasure] (α : ℂ) :
    rieszDistribution μ α =
      (Measure.addHaarScalarFactor μ ν : ℝ) • rieszDistribution ν α := by
  ext φ
  rw [smul_apply, rieszDistribution_apply, rieszDistribution_apply, rieszPairing_def,
    rieszPairing_def]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ ν, Measure.prod_smul_right,
    ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal]

/-- The order-zero distribution with Lebesgue measure is the complex point mass. -/
@[simp]
theorem rieszDistribution_zero :
    rieszDistribution (volume : Measure E) 0 = Distribution.mapCLM ofRealCLM
      (Distribution.delta 0) := by
  ext φ
  rw [rieszDistribution_apply, rieszPairing_zero (φ := fun p ↦ (φ p : ℂ))
    (ofRealCLM.contDiff.comp φ.contDiff)
    (φ.hasCompactSupport.comp_left ofReal_zero)]
  simp

/-- Transposing the wave operator lowers the order by two. -/
@[simp]
theorem rieszDistribution_add_two_dAlembertianCLM (α : ℂ)
    (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    rieszDistribution μ (α + 2) (dAlembertianCLM ℝ φ) = rieszDistribution μ α φ := by
  simp only [rieszDistribution_apply_eq_rieszPairing_postcompCLM,
    ← dAlembertianCLM_postcompCLM, coe_dAlembertianCLM]
  exact rieszPairing_add_two_dAlembertian (postcompCLM ofRealCLM φ).contDiff
    (postcompCLM ofRealCLM φ).hasCompactSupport α

/-- The past Riesz distribution, transported by time reflection. -/
def pastRieszDistribution (α : ℂ) : 𝓓'((⊤ : Opens (ℝ × E)), ℂ) :=
  Distribution.transportCLM (LinearIsometryEquiv.negFst ℝ ℝ E).toContinuousLinearEquiv
    (by exact mapsTo_univ _ _) (rieszDistribution μ α)

/-- The past family is the transport of the future family by time reflection. -/
theorem pastRieszDistribution_def (α : ℂ) :
    pastRieszDistribution μ α =
      Distribution.transportCLM (LinearIsometryEquiv.negFst ℝ ℝ E).toContinuousLinearEquiv
        (by exact mapsTo_univ _ _) (rieszDistribution μ α) :=
  (rfl)

/-- Test the past distribution by reversing time in the test function. -/
theorem pastRieszDistribution_apply (α : ℂ) (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    pastRieszDistribution μ α φ = rieszPairing μ α (fun p ↦ (φ (-p.1, p.2) : ℂ)) := by
  simp [pastRieszDistribution_def, rieszDistribution_apply, LinearIsometryEquiv.negFst_apply]

/-- The complex-linear extension of the past distribution is the continued pairing on
the time-reversed test function. -/
@[simp]
theorem complexPairing_pastRieszDistribution (α : ℂ) (φ : 𝓓((⊤ : Opens (ℝ × E)), ℂ)) :
    (pastRieszDistribution μ α).complexPairing φ =
      rieszPairing μ α (fun p ↦ φ (-p.1, p.2)) := by
  rw [pastRieszDistribution_def, Distribution.complexPairing_transportCLM,
    complexPairing_rieszDistribution]
  congr 1
  funext p
  simp [LinearIsometryEquiv.negFst_apply]

/-- In the initial half-plane the past distribution is integration against the reflected
Riesz function. -/
theorem pastRieszDistribution_apply_eq_integral {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    pastRieszDistribution μ α φ =
      ∫ p : ℝ × E, rieszFunction α (-p.1, p.2) * φ p ∂(volume.prod μ) := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  rw [pastRieszDistribution_apply, integral_rieszFunction_neg_fst_mul α (fun p ↦ (φ p : ℂ))]
  simpa [e] using rieszPairing_eq_integral (μ := μ) (φ := fun p ↦ (φ (e p) : ℂ))
    (ofRealCLM.contDiff.comp (φ.contDiff.comp e.contDiff))
    ((φ.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left ofReal_zero) hα

/-- The past family has the same point mass at order zero. -/
@[simp]
theorem pastRieszDistribution_zero :
    pastRieszDistribution (volume : Measure E) 0 = Distribution.mapCLM ofRealCLM
      (Distribution.delta 0) := by
  ext φ
  simp [pastRieszDistribution_def]
  rfl

/-- Transposing the wave operator also lowers the order of the past family by two. -/
@[simp]
theorem pastRieszDistribution_add_two_dAlembertianCLM (α : ℂ)
    (φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ)) :
    pastRieszDistribution μ (α + 2) (dAlembertianCLM ℝ φ) = pastRieszDistribution μ α φ := by
  rw [pastRieszDistribution_def, pastRieszDistribution_def,
    Distribution.transportCLM_apply, Distribution.transportCLM_apply,
    ← rieszDistribution_add_two_dAlembertianCLM μ α]
  congr 1
  ext p
  rw [ContinuousLinearEquiv.transportTestFunction_apply, coe_dAlembertianCLM,
    coe_dAlembertianCLM, dAlembertian_apply, dAlembertian_apply]
  have he : Function.curry
      ⇑((LinearIsometryEquiv.negFst ℝ ℝ E).toContinuousLinearEquiv.transportTestFunction ℝ
        (Ω := ⊤) (by exact mapsTo_univ _ _) φ) = fun t ↦ Function.curry φ (-t) := by
    funext t x
    simp
  simp [he]

/-- Time reversal reflects the distributional support, including at singular orders. -/
theorem dsupport_pastRieszDistribution (α : ℂ) :
    Distribution.dsupport (pastRieszDistribution μ α) =
      (fun p : ℝ × E ↦ (-p.1, p.2)) ⁻¹' Distribution.dsupport (rieszDistribution μ α) := by
  rw [pastRieszDistribution_def, Distribution.dsupport_transportCLM _ _ (mapsTo_univ _ _)]
  ext p
  simp [LinearIsometryEquiv.negFst_apply]

end TauCeti.Minkowski
