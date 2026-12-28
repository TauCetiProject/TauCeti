/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Semilinear.Energy.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Symmetry

/-!
# Invariance of the energy under the symmetries of `\dot H^1`

On a Euclidean space `E` of dimension `n > 2`, the potential energy `∫ |f| ^ pₙ` and the energy
`E_μ(f) = ½ ‖∇f‖₂² + (μ / pₙ) ∫ |f| ^ pₙ` of `f ∈ \dot H^1(E)`, `pₙ = 2n / (n - 2)`, are invariant
under translations `TauCeti.HomogeneousH1.translate`, under the critical dilations
`TauCeti.HomogeneousH1.dilate` and under complex conjugation `TauCeti.complexificationConj`. Each
of these preserves `‖∇f‖₂`, and through the Sobolev embedding acts on `L^{pₙ}(E; ℂ)` by an
isometry, so preserves `∫ |f| ^ pₙ = ‖f‖_{pₙ} ^ pₙ`. Invariance under phases `f ↦ e^{iθ} f` is the
case `‖c‖ = 1` of `TauCeti.HomogeneousH1.energy_smul`.

The energy-critical equations are invariant under the same symmetries, which is why every
threshold `E(u₀) < E(W)` of the scattering theory is a condition on the orbit of `u₀`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HomogeneousH1

/-- The potential energy is invariant under translations. -/
@[simp]
theorem potentialEnergy_translate (hn : 2 < finrank ℝ E) (h : E) (f : HomogeneousH1 E) :
    potentialEnergy hn (translate h f) = potentialEnergy hn f := by
  let := Fact.mk (one_le_of_inv_add_eq_inv (inv_ofReal_criticalExponent_add_inv_eq_inv hn))
  rw [potentialEnergy_eq_norm_rpow, potentialEnergy_eq_norm_rpow,
    sobolevEmbeddingL_translate ENNReal.ofReal_ne_top, LinearIsometryEquiv.norm_map]

/-- The energy is invariant under translations. -/
@[simp]
theorem energy_translate (hn : 2 < finrank ℝ E) (μ : ℝ) (h : E) (f : HomogeneousH1 E) :
    energy hn μ (translate h f) = energy hn μ f := by
  rw [energy_def, energy_def, potentialEnergy_translate, LinearIsometryEquiv.norm_map]

/-- The potential energy is invariant under the critical dilations. -/
@[simp]
theorem potentialEnergy_dilate (hn : 2 < finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (f : HomogeneousH1 E) : potentialEnergy hn (dilate E r hr f) = potentialEnergy hn f := by
  let := Fact.mk (one_le_of_inv_add_eq_inv (inv_ofReal_criticalExponent_add_inv_eq_inv hn))
  rw [potentialEnergy_eq_norm_rpow, potentialEnergy_eq_norm_rpow,
    sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top, LinearIsometryEquiv.norm_map]

/-- The energy is invariant under the critical dilations. -/
@[simp]
theorem energy_dilate (hn : 2 < finrank ℝ E) (μ : ℝ) {r : ℝ} (hr : 0 < r)
    (f : HomogeneousH1 E) : energy hn μ (dilate E r hr f) = energy hn μ f := by
  rw [energy_def, energy_def, potentialEnergy_dilate, LinearIsometryEquiv.norm_map]

/- The conjugation rules run before simplification of the implicit type argument of
`complexificationConj`: otherwise the coercion of `⊤ : Opens E` in it is simplified first. -/

/-- The potential energy is invariant under complex conjugation. -/
@[simp↓]
theorem potentialEnergy_complexificationConj (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn (complexificationConj _ f) = potentialEnergy hn f := by
  let := Fact.mk (one_le_of_inv_add_eq_inv (inv_ofReal_criticalExponent_add_inv_eq_inv hn))
  rw [potentialEnergy_eq_norm_rpow, potentialEnergy_eq_norm_rpow,
    sobolevEmbeddingL_complexificationConj, norm_star]

/-- The energy is invariant under complex conjugation. -/
@[simp↓]
theorem energy_complexificationConj (hn : 2 < finrank ℝ E) (μ : ℝ) (f : HomogeneousH1 E) :
    energy hn μ (complexificationConj _ f) = energy hn μ f := by
  rw [energy_def, energy_def, potentialEnergy_complexificationConj, norm_complexificationConj]

end HomogeneousH1

end TauCeti
