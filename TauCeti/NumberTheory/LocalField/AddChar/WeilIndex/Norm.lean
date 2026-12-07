/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.NumberTheory.LocalField.AddChar.Conductor
import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index has absolute value one

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K` and
`Q` a quadratic form on `K^ι` with nondegenerate polar form `B_Q`, with Gram matrix `A`. Write
`L = (P ^ m)^ι` for a coordinate box and `G = ∫_L ψ (Q x) dx` for the quadratic Gauss integral,
with `dx` the product of the self-dual measures of `ψ`.

Substituting `x = y + z` in `G · conj G = ∫_L ∫_L ψ (Q x) conj ψ (Q y) dx dy` gives
`ψ (Q (y + z) - Q y) = ψ (Q z) ψ (B_Q (y, z))`, and the character `y ↦ ψ (B_Q (y, z))` of `L`
integrates to `vol L` when `z` lies in the annihilator `L^⊥` of `L` and to zero otherwise. So
`|G|² = vol L · ∫_{L^⊥} ψ (Q z) dz`, which is `vol L · vol L^⊥` once `L` is so large that `L^⊥`
lies in `L` and `ψ ∘ Q` is trivial on `L^⊥` (`QuadraticMap.normSq_setIntegral_char_eq`).

The annihilator `L^⊥` is the preimage of the box `(P ^ (-ν(ψ) - m))^ι` under `A`
(`AddChar.coe_characterAnnihilator_valuationBox`), whose volume is `|det A|⁻¹` times that of the
box, and the boxes `(P ^ m)^ι` and `(P ^ (-ν(ψ) - m))^ι` have reciprocal volumes. Hence
`|G|² = |det A|⁻¹`, and the Weil index `γ_ψ(Q) = |det A|^{1/2} G` has absolute value one
(`AddChar.norm_weilIndex`).

## Main results

* `AddChar.exists_normSq_quadraticGaussIntegral_eq`: `|G_m|² = |det B_Q|⁻¹` for all small enough
  `m`.
* `AddChar.norm_weilIndex`: `|γ_ψ(Q)| = 1`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti Function Set LinearMap Matrix
open scoped ENNReal NNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle} [Fintype ι]
  {Q : QuadraticForm K (ι → K)} [DecidableEq ι]

/-- **The squared Gauss integrals.** For a continuous nontrivial `ψ` and a quadratic form with
nondegenerate polar form `B_Q`, `|∫_{(P ^ m)^ι} ψ (Q x) dx|² = |det B_Q|⁻¹` for all small enough
`m`. -/
theorem exists_normSq_quadraticGaussIntegral_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, Complex.normSq (ψ.quadraticGaussIntegral Q m) =
      ((normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ))⁻¹ := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  have hA : A.det ≠ 0 := (LinearMap.BilinForm.Nondegenerate.toMatrix' hQ).det_ne_zero
  obtain ⟨k, hk, m₀, hm₀k, hbox⟩ := exists_valuationBox_characterAnnihilator_le hψ h1 hQ
  refine ⟨m₀, fun m hm ↦ ?_⟩
  set L := valuationBox K ι m
  -- The annihilator `L^⊥` lies in the box `(P ^ k)^ι`, which lies in `L` and on which `ψ ∘ Q` is
  -- trivial.
  have hN := (hbox m hm).2
  have hNm : MeasurableSet (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)) :=
    (L.isClosed_characterAnnihilator fun u _ ↦ hψ.comp
      (IsModuleTopology.continuous_of_linearMap (R := K) (QuadraticMap.polarBilin Q u))
      ).measurableSet
  have h := QuadraticMap.normSq_setIntegral_char_eq ψ Q μ (isOpen_valuationBox m).measurableSet hNm
    (isCompact_valuationBox m).measure_ne_top (hN.trans (valuationBox_anti (hm.trans hm₀k)))
    (fun z hz ↦ hk z (hN hz))
    (continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))).measurable
  -- The volumes of `L` and `L^⊥`.
  have hvol : μ L * μ (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)) =
      ((normalizedAbsoluteValue K A.det : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [coe_characterAnnihilator_valuationBox hψ h1 (B := QuadraticMap.polarBilin Q) m,
      addHaar_preimage_linearMap_of_isNonarchimedeanLocalField μ
        (by rwa [Matrix.toLin'_apply', Matrix.det_mulVecLin]),
      Matrix.toLin'_apply', Matrix.det_mulVecLin, mul_left_comm,
      pi_selfDualMeasure_valuationBox, pi_selfDualMeasure_valuationBox, ← mul_pow,
      selfDualMeasure_mul_selfDualMeasure, one_pow, mul_one]
  rw [quadraticGaussIntegral_def, ← coe_valuationBox, h, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, hvol, ENNReal.toReal_inv, ENNReal.coe_toReal]
  norm_cast

/-- **The Weil index has absolute value one.** For a continuous nontrivial `ψ` and a quadratic
form `Q` on `K^ι` with nondegenerate polar form, `|γ_ψ(Q)| = 1`. -/
theorem norm_weilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : ‖ψ.weilIndex Q‖ = 1 := by
  set d := (normalizedAbsoluteValue K
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ)
  have hd : 0 < d := NNRat.cast_pos.mpr
    ((normalizedAbsoluteValue K).pos (LinearMap.BilinForm.Nondegenerate.toMatrix' hQ).det_ne_zero)
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_normSq_quadraticGaussIntegral_eq hψ h1 hQ
  have hγ := hm₀ (min m₀ m₁) (min_le_left _ _)
  have hG := hm₁ (min m₀ m₁) (min_le_right _ _)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq, hγ,
    Complex.normSq_mul, hG, Complex.normSq_ofReal, Real.mul_self_sqrt hd.le,
    mul_inv_cancel₀ hd.ne']

end AddChar
