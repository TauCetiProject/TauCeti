/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.MeasureTheory.Group.DecayMajorant

/-!
# Cut pairs of Bessel functions

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` with `ϱ` hyperbolic planes,
`S` its Bessel subgroup, `U` its unipotent Bessel group, `n = ϱ + 1` the size of the frame
and `r = #(BesselIndex ϱ κ)` the size of the matrices. Write `ℓ` for the right coset length
`(besselS ϱ (middleGram N)).rightCosetLength` and `ℓ_b = max 1 (ℓ / b ^ (6 n))` for the scaled
length `(besselS ϱ (middleGram N)).scaledRightCosetLength (b ^ (6 * n))`
(`Subgroup.rightCosetLength`, `Subgroup.scaledRightCosetLength`).

A **cut pair** of type `π` with parameters `(b, f)` for a measure `μq` (standing for the measure
of `U \ G`) is a pair of Bessel functions of type `π`, the full function `W` and its cut `Wc`
(written `W♭` in the source), such that (`TauCeti.IsCutPair`) `W` is `μq`-integrable,
`‖W‖₂² = dim E` and `‖Wc‖₂² ≤ dim E`, `Wc` vanishes where `ℓ > b ^ (6 n + 2)`,
`‖Wc - W‖₂² ≤ b ^ (-2 r³ f) · dim E`, `Wc = W` where `ℓ ≤ b ^ (6 n + 2) / 2`, and the family
`![W, Wc]` has a decay majorant (`TauCeti.IsDecayMajorant`) for the weight `ℓ_b ^ (3 r³ f)` and
the bound `b ^ (400 r²) · dim E`.

## Main definitions

* `TauCeti.IsCutPair ϱ N μq π b f W Wc`: `(W, Wc)` is a cut pair.

## Main results

* `TauCeti.IsCutPair.lintegral_sq_weighted_le`: the weighted `L²` bound of both functions.
* `TauCeti.IsCutPair.exists_enorm_le`: a common finite bound for both functions.
* `TauCeti.IsCutPair.lintegral_enorm_lt_top`: both functions have finite `L¹` norm.
* `TauCeti.IsCutPair.mono`: a cut pair for `f` is one for every smaller `f`, when `1 ≤ b`.

## Implementation notes

The quotient measure of `U \ G` is a parameter `μq`, as in `TauCeti.HasSchurBound`, and the values
lie in any complex normed space `E`, whose dimension `finrank ℂ E` replaces `#I`. The source asks
for continuous functions; continuity is not used by any field, and is left to Bessel systems.

## References

* Adapted from `New.FullOrCut` and `New.IsCutPair` in `grh-lean` (revision `72fead1`,
  `grh/src/New/Spanning/Bessel/Basic.lean`, Apache 2.0, Copyright 2026 Anthropic PBC). There the
  pair is a family indexed by `New.FullOrCut`; here it is two functions.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

private theorem one_le_weight (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (b : ℝ)
    (m : ℕ) : 1 ≤ ENNReal.ofReal
      ((besselS ϱ (middleGram (κ := κ) N)).scaledRightCosetLength (b ^ (6 * (ϱ + 1))) y ^ m) :=
  ENNReal.one_le_ofReal.mpr (one_le_pow₀ (Subgroup.one_le_scaledRightCosetLength _ _ y))

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ N) in
/-- `(W, Wc)` is a **cut pair** of type `π` with parameters `(b, f)` for the measure `μq`: `W` is
the full function and `Wc` its cut, `W♭` in the source. Here `n = ϱ + 1`,
`r = #(BesselIndex ϱ κ)` and `ℓ = (besselS ϱ (middleGram N)).rightCosetLength`. -/
structure IsCutPair (μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) (b : ℝ) (f : ℕ)
    (W Wc : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) : Prop where
  /-- The full function is a Bessel function of type `π`. -/
  isBesselFunction : IsBesselFunction ϱ N π W
  /-- The cut is a Bessel function of type `π`. -/
  isBesselFunction_cut : IsBesselFunction ϱ N π Wc
  /-- The full function is integrable. -/
  integrable : Integrable W μq
  /-- The squared `L²` norm of the full function is the dimension of `E`. -/
  lintegral_sq_eq : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq = Module.finrank ℂ E
  /-- The squared `L²` norm of the cut is at most the dimension of `E`. -/
  lintegral_sq_cut_le : ∫⁻ y, ‖Wc y‖ₑ ^ 2 ∂μq ≤ Module.finrank ℂ E
  /-- The cut vanishes where the length exceeds `b ^ (6 n + 2)`. -/
  apply_cut_eq_zero (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    b ^ (6 * (ϱ + 1) + 2) < (besselS ϱ (middleGram (κ := κ) N)).rightCosetLength y → Wc y = 0
  /-- The squared `L²` distance of the cut from the full function is at most
  `b ^ (-2 r³ f) · dim E`. -/
  lintegral_sq_sub_le : ∫⁻ y, ‖Wc y - W y‖ₑ ^ 2 ∂μq ≤
    ENNReal.ofReal (b⁻¹ ^ (Fintype.card (BesselIndex ϱ κ) ^ 3 * f)) ^ 2 * Module.finrank ℂ E
  /-- The cut agrees with the full function where the length is at most `b ^ (6 n + 2) / 2`. -/
  apply_cut_eq (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    (besselS ϱ (middleGram (κ := κ) N)).rightCosetLength y ≤ b ^ (6 * (ϱ + 1) + 2) / 2 → Wc y = W y
  /-- The two functions have a common decay majorant for the weight `ℓ_b ^ (3 r³ f)`, where
  `ℓ_b` is the right coset length at scale `b ^ (6 n)`, clipped below at `1`. -/
  exists_isDecayMajorant : ∃ (A : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℝ≥0∞)
    (a : ℝ≥0∞), IsDecayMajorant (besselS ϱ (middleGram N)).subtype μq
      (fun y ↦ ENNReal.ofReal
        ((besselS ϱ (middleGram (κ := κ) N)).scaledRightCosetLength (b ^ (6 * (ϱ + 1))) y ^
          (3 * Fintype.card (BesselIndex ϱ κ) ^ 3 * f)))
      (ENNReal.ofReal (b ^ (400 * Fintype.card (BesselIndex ϱ κ) ^ 2)) * Module.finrank ℂ E)
      ![W, Wc] A a

namespace IsCutPair

variable {μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)} {b : ℝ} {f : ℕ}
  {W Wc : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- **The weighted `L²` bound.** The full function and the cut, weighted by `ℓ_b ^ (3 r³ f)`,
have squared `L²` norm at most `b ^ (400 r²) · dim E`. -/
theorem lintegral_sq_weighted_le (h : IsCutPair ϱ N μq π b f W Wc) (t : Fin 2) :
    ∫⁻ y, (ENNReal.ofReal
        ((besselS ϱ (middleGram (κ := κ) N)).scaledRightCosetLength (b ^ (6 * (ϱ + 1))) y ^
          (3 * Fintype.card (BesselIndex ϱ κ) ^ 3 * f)) *
      ‖![W, Wc] t y‖ₑ) ^ 2 ∂μq ≤
      ENNReal.ofReal (b ^ (400 * Fintype.card (BesselIndex ϱ κ) ^ 2)) * Module.finrank ℂ E := by
  obtain ⟨A, a, hA⟩ := h.exists_isDecayMajorant
  exact hA.lintegral_sq_le t

/-- The full function and the cut are bounded by a common finite number. -/
theorem exists_enorm_le (h : IsCutPair ϱ N μq π b f W Wc) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ y, ‖W y‖ₑ ≤ a ∧ ‖Wc y‖ₑ ≤ a := by
  obtain ⟨A, a, hA⟩ := h.exists_isDecayMajorant
  exact ⟨a, hA.bound_ne_top, fun y ↦
    ⟨hA.enorm_le 0 (one_le_weight y b _), hA.enorm_le 1 (one_le_weight y b _)⟩⟩

/-- The full function and the cut have finite `L¹` norm. -/
theorem lintegral_enorm_lt_top (h : IsCutPair ϱ N μq π b f W Wc) :
    ∫⁻ y, ‖W y‖ₑ ∂μq < ∞ ∧ ∫⁻ y, ‖Wc y‖ₑ ∂μq < ∞ := by
  obtain ⟨A, a, hA⟩ := h.exists_isDecayMajorant
  have hC : ENNReal.ofReal (b ^ (400 * Fintype.card (BesselIndex ϱ κ) ^ 2)) *
      (Module.finrank ℂ E : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  exact ⟨hA.lintegral_enorm_lt_top hC (fun y ↦ one_le_weight y b _) 0,
    hA.lintegral_enorm_lt_top hC (fun y ↦ one_le_weight y b _) 1⟩

/-- For `1 ≤ b`, a cut pair for the decay rate `f` is one for every smaller rate `f'`: the `L²`
distance bound and the decay weight both weaken. -/
theorem mono (h : IsCutPair ϱ N μq π b f W Wc) (hb : 1 ≤ b) {f' : ℕ} (hf : f' ≤ f) :
    IsCutPair ϱ N μq π b f' W Wc where
  __ := h
  lintegral_sq_sub_le := h.lintegral_sq_sub_le.trans <| by
    gcongr ?_ ^ 2 * _
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hb))
      (inv_le_one_of_one_le₀ hb) (by gcongr))
  exists_isDecayMajorant := by
    obtain ⟨A, a, hA⟩ := h.exists_isDecayMajorant
    exact ⟨A, a, hA.mono_weight fun y ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ (Subgroup.one_le_scaledRightCosetLength _ _ y) (by gcongr))⟩

end IsCutPair

end TauCeti
