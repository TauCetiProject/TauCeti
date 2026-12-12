/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.LabeledInterval.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Area
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius

/-!
# The orbifold area and the Duistermaat–Heckman measure of a labeled interval

Let `a : ℝ` and let `m 0, m 1` be coprime positive integer labels on the endpoints of the interval
`[0, a]`. The Delzant quotient `M` of the labeled presentation (normals `m 0, -m 1`, support
constants `0, -m 1 a`) is the toric orbifold of Lerman and Tolman attached to the labeled
interval: a sphere whose two poles, over the endpoints `0` and `a`, have isotropy of orders `m 0`
and `m 1` (`TauCeti.Toric.natCard_stabilizer_ker_facetTorusHom_labeledInterval`). The complex
coordinates of its level identify `M` with the orbit space `E / S¹` of the weighted ellipsoid
`E : m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a`
(`TauCeti.Toric.DelzantQuotient.labeledIntervalOrbitHomeomorph`). The level carries the
restriction of the standard symplectic form of `ℂ²` and the kernel torus acts on it as the
weighted circle, so this identification is the one in which orbifold areas are computed.

This file transports the orbifold area measure of `E / S¹`, which weights each slice chart by the
inverse order of its residual cyclic group (`TauCeti.Toric.weightedReducedMeasure`), to `M`
(`TauCeti.Toric.DelzantQuotient.labeledIntervalMeasure`), and computes:

* **The area.** The orbifold area of `M` is `2π a`, whatever the labels
  (`TauCeti.Toric.DelzantQuotient.labeledIntervalMeasure_univ`): the area `2π m 0 m 1 a / (m 1 m 0)`
  of the weighted ellipsoid quotient. This is the area of the smooth toric sphere over `[0, a]`
  because each chart is weighted by the inverse order of its group: the slice disc over
  `z₁ ≠ 0`, counted without weight, has area `2π m 0 a`, which depends on the labels.
* **The Duistermaat–Heckman measure.** The reduced moment map, which sends the class of `z` to the
  point `|z₀|² / (2 m 0)` of `[0, a]`
  (`TauCeti.Toric.DelzantQuotient.reducedMomentMap_labeledInterval_mk_apply_one`), pushes the
  orbifold area measure forward to `2π` times Lebesgue measure on `[0, a]`
  (`TauCeti.Toric.DelzantQuotient.map_reducedMomentMap_labeledIntervalMeasure`). This is the
  Duistermaat–Heckman theorem for the toric orbifolds of labeled intervals, the weighted projective
  lines: as for symplectic toric manifolds, the Duistermaat–Heckman measure is `(2π)ⁿ` times
  Lebesgue measure on the moment polytope, and it does not see the labels.

**Proof.** In the slice chart over `z₁ ≠ 0` of `E / S¹` (the chart
`TauCeti.Toric.weightedSliceChartSnd`, over the second coordinate), a point `u` of the disc
`m 1 |u|² < 2 m 0 m 1 a` stands for the orbit of `(u, √((2 m 0 m 1 a - m 1 |u|²) / m 0))`, whose
moment value is `|u|² / (2 m 0)`, and the orbifold area measure is Lebesgue measure on the disc
divided by the order `m 0` of the residual group of the chart
(`TauCeti.Toric.weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd`). Half the squared
modulus pushes Lebesgue measure on `ℂ` to `2π` times Lebesgue measure on `[0, ∞)`
(`TauCeti.map_volume_complex_half_sq_norm`), so `|u|² / (2 m 0)` pushes it to `2π m 0` times
Lebesgue measure on `[0, ∞)`, and the disc is the preimage of `[0, a)`.

## Main definitions

* `TauCeti.Toric.DelzantQuotient.labeledIntervalMeasure`: the orbifold area measure of the Delzant
  quotient of a labeled interval.

## Main results

* `TauCeti.Toric.DelzantQuotient.labeledIntervalMeasure_univ`: its total mass is `2π a`.
* `TauCeti.Toric.DelzantQuotient.map_reducedMomentMap_labeledIntervalMeasure`: its
  Duistermaat–Heckman measure is `2π` times Lebesgue measure on `[0, a]`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008 (toric orbifolds
  of labeled polytopes, and their Duistermaat–Heckman measures).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (integration on orbifolds, with
  each chart weighted by the inverse order of its group).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti.Toric.DelzantQuotient

variable {m : Fin 2 → ℕ} {a : ℝ} {hβ : Function.Surjective (Fintype.linearCombination ℝ
  fun j ↦ Int.castAddHom ℝ (m j • ![(1 : ℤ), -1] j))}

/-- In the slice chart over `z₁ ≠ 0` of the weighted ellipsoid quotient, the moment value of the
point `u` is `|u|² / (2 m 0)`. -/
private theorem reducedMomentMap_symm_weightedSliceChartSnd_apply
    (hm : (m 0).Coprime (m 1)) [NeZero (m 0)] (u : weightedSliceDisc (m 1) (m 0 * m 1 * a)) :
    reducedMomentMap hβ ((labeledIntervalOrbitHomeomorph hm).symm
        (weightedSliceChartSnd (m 1) (m 0) (m 0 * m 1 * a) u)) 1 =
      ‖(u : ℂ)‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹ := by
  rw [weightedSliceChartSnd_apply, labeledIntervalOrbitHomeomorph_symm_mk,
    reducedMomentMap_labeledInterval_mk_apply_one (NeZero.ne _),
    coe_labeledIntervalLevelHomeomorph_symm_apply]
  simp only [weightedSliceSnd_fst, Matrix.cons_val_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Lebesgue measure on the slice disc `m 1 |u|² < 2 m 0 m 1 a`, divided by `m 0` and pushed
forward by `|u|² / (2 m 0)`, is `2π` times Lebesgue measure on `[0, a)`. -/
private theorem smul_map_volume_restrict_weightedSliceDisc [NeZero (m 0)] [NeZero (m 1)] :
    (m 0 : ℝ≥0∞)⁻¹ • (volume.restrict (weightedSliceDisc (m 1) (m 0 * m 1 * a) : Set ℂ)).map
        (fun u : ℂ ↦ ‖u‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹) =
      ENNReal.ofReal (2 * π) • volume.restrict (Ico 0 a) := by
  have h₀ : (0 : ℝ) < m 0 := Nat.cast_pos.2 (NeZero.pos _)
  have h₁ : (0 : ℝ) < m 1 := Nat.cast_pos.2 (NeZero.pos _)
  have hf : Measurable fun u : ℂ ↦ ‖u‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹ := by fun_prop
  -- The slice disc is the set where the moment value `|u|² / (2 m 0)` is less than `a`.
  have hdisc : (weightedSliceDisc (m 1) (m 0 * m 1 * a) : Set ℂ) =
      (fun u : ℂ ↦ ‖u‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹) ⁻¹' Iio a := by
    ext u
    rw [SetLike.mem_coe, mem_weightedSliceDisc, mem_preimage, mem_Iio, ← div_eq_mul_inv,
      div_div, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  have hcomp : (fun u : ℂ ↦ ‖u‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹) =
      (· * (m 0 : ℝ)⁻¹) ∘ fun u : ℂ ↦ ‖u‖ ^ 2 / 2 :=
    (rfl)
  rw [hdisc, ← Measure.restrict_map hf measurableSet_Iio, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_volume_complex_half_sq_norm,
    Measure.map_smul _ (by fun_prop), map_volume_restrict_Ici_mul_right (inv_pos.2 h₀), zero_mul,
    Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ici, smul_smul, smul_smul]
  -- What remains is the scalar identity `(m 0)⁻¹ * (2π * m 0) = 2π` in `ℝ≥0∞`.
  congr 1
  rw [inv_inv, ENNReal.ofReal_natCast, mul_right_comm,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne _)) (ENNReal.natCast_ne_top _), one_mul]

variable [MeasurableSpace (DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
    (fun j ↦ m j * ![0, -a] j))]

/-- The **orbifold area measure** of the Delzant quotient of the interval `[0, a]` with coprime
labels `m 0, m 1`, `m 1 > 0`: the weighted area measure of the weighted ellipsoid quotient
`E / S¹`, `E : m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a` (`TauCeti.Toric.weightedReducedMeasure`),
carried to the Delzant quotient by the identification of the complex coordinates
(`TauCeti.Toric.DelzantQuotient.labeledIntervalOrbitHomeomorph`). In each slice chart it is
Lebesgue measure, the area measure of the symplectic form, divided by the order of the residual
cyclic group of the chart; so the cone points over the endpoints keep their isotropy. -/
def labeledIntervalMeasure (hm : (m 0).Coprime (m 1)) [NeZero (m 1)] :
    Measure (DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :=
  (weightedReducedMeasure (m 1) (m 0) (m 0 * m 1 * a)).map (labeledIntervalOrbitHomeomorph hm).symm

/-- The defining formula of the orbifold area measure of a labeled interval: the weighted area
measure of the weighted ellipsoid quotient, carried to the Delzant quotient. -/
theorem labeledIntervalMeasure_def (hm : (m 0).Coprime (m 1)) [NeZero (m 1)] :
    labeledIntervalMeasure (a := a) hm =
      (weightedReducedMeasure (m 1) (m 0) (m 0 * m 1 * a)).map
        (labeledIntervalOrbitHomeomorph hm).symm := by
  rw [labeledIntervalMeasure]

variable [BorelSpace (DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
    (fun j ↦ m j * ![0, -a] j))]

/-- The identification of the weighted ellipsoid quotient with the Delzant quotient of the labeled
interval is measurable, for the quotient σ-algebra on the orbit space. -/
theorem measurable_labeledIntervalOrbitHomeomorph_symm (hm : (m 0).Coprime (m 1)) :
    Measurable (labeledIntervalOrbitHomeomorph (a := a) hm).symm :=
  measurable_from_quotient.2
    ((labeledIntervalOrbitHomeomorph hm).symm.continuous.comp continuous_quotient_mk').measurable

/-- The orbifold area of a measurable set of the Delzant quotient of a labeled interval is the
weighted area of the corresponding set of orbits of the weighted ellipsoid. -/
theorem labeledIntervalMeasure_apply (hm : (m 0).Coprime (m 1)) [NeZero (m 1)]
    {S : Set (DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j))} (hS : MeasurableSet S) :
    labeledIntervalMeasure hm S =
      weightedReducedMeasure (m 1) (m 0) (m 0 * m 1 * a)
        ((labeledIntervalOrbitHomeomorph hm).symm ⁻¹' S) := by
  rw [labeledIntervalMeasure_def,
    Measure.map_apply (measurable_labeledIntervalOrbitHomeomorph_symm hm) hS]

/-- Integration against the orbifold area measure of the Delzant quotient of a labeled interval is
integration against the weighted area measure of the weighted ellipsoid quotient. -/
theorem lintegral_labeledIntervalMeasure (hm : (m 0).Coprime (m 1)) [NeZero (m 1)]
    {g : DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂labeledIntervalMeasure hm =
      ∫⁻ z, g ((labeledIntervalOrbitHomeomorph hm).symm z)
        ∂weightedReducedMeasure (m 1) (m 0) (m 0 * m 1 * a) := by
  rw [labeledIntervalMeasure_def,
    lintegral_map hg (measurable_labeledIntervalOrbitHomeomorph_symm hm)]

/-- **The orbifold area of a labeled interval** `[0, a]` is `2π a`, whatever the coprime positive
labels: the weighted area `2π m 0 m 1 a / (m 1 m 0)` of the weighted ellipsoid quotient. For
`a ≤ 0` both sides vanish. -/
theorem labeledIntervalMeasure_univ (hm : (m 0).Coprime (m 1)) [NeZero (m 0)] [NeZero (m 1)] :
    labeledIntervalMeasure (a := a) hm univ = ENNReal.ofReal (2 * π * a) := by
  have h₀ : (m 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have h₁ : (m 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [labeledIntervalMeasure_apply hm MeasurableSet.univ, preimage_univ,
    weightedReducedMeasure_univ]
  congr 1
  field_simp

/-- The orbifold area measure of a labeled interval is finite. -/
instance isFiniteMeasure_labeledIntervalMeasure (hm : (m 0).Coprime (m 1)) [NeZero (m 0)]
    [NeZero (m 1)] : IsFiniteMeasure (labeledIntervalMeasure (a := a) hm) :=
  ⟨by rw [labeledIntervalMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- **The Duistermaat–Heckman measure of a labeled interval.** For coprime positive labels, the
reduced moment map of the Delzant quotient of the labeled interval `[0, a]`, read as the point
`|z₀|² / (2 m 0)` of `[0, a]`, pushes the orbifold area measure forward to `2π` times Lebesgue
measure on `[0, a]`. As for the smooth toric sphere, the density is the period `2π` of the circle,
whatever the labels. -/
theorem map_reducedMomentMap_labeledIntervalMeasure (hm : (m 0).Coprime (m 1)) [NeZero (m 0)]
    [NeZero (m 1)] :
    (labeledIntervalMeasure (a := a) hm).map (fun x ↦ reducedMomentMap hβ x 1) =
      ENNReal.ofReal (2 * π) • volume.restrict (Icc 0 a) := by
  have hμ : Measurable fun x : DelzantQuotient (Int.castAddHom ℝ)
      (fun j ↦ m j • ![(1 : ℤ), -1] j) (fun j ↦ m j * ![0, -a] j) ↦ reducedMomentMap hβ x 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (continuous_reducedMomentMap hβ)).measurable
  have hchart : ((fun x ↦ reducedMomentMap hβ x 1) ∘ (labeledIntervalOrbitHomeomorph hm).symm) ∘
      weightedSliceChartSnd (m 1) (m 0) (m 0 * m 1 * a) =
        (fun u : ℂ ↦ ‖u‖ ^ 2 / 2 * (m 0 : ℝ)⁻¹) ∘ Subtype.val :=
    funext fun u ↦ reducedMomentMap_symm_weightedSliceChartSnd_apply (hβ := hβ) hm u
  -- Lebesgue measure on the slice disc, read on the subtype and pushed back to `ℂ`.
  have hdisc : (volume.comap (Subtype.val : weightedSliceDisc (m 1) (m 0 * m 1 * a) → ℂ)).map
      Subtype.val = volume.restrict (weightedSliceDisc (m 1) (m 0 * m 1 * a) : Set ℂ) :=
    map_comap_subtypeVal (weightedSliceDisc (m 1) (m 0 * m 1 * a)).isOpen.measurableSet _
  have hΦ := measurable_labeledIntervalOrbitHomeomorph_symm (a := a) hm
  rw [labeledIntervalMeasure_def, Measure.map_map hμ hΦ,
    weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd,
    Measure.map_smul _ (hμ.comp hΦ).aemeasurable,
    Measure.map_map (hμ.comp hΦ) measurable_weightedSliceChartSnd, hchart,
    ← Measure.map_map (by fun_prop) measurable_subtypeVal, hdisc,
    smul_map_volume_restrict_weightedSliceDisc, Measure.restrict_congr_set Ico_ae_eq_Icc]

end TauCeti.Toric.DelzantQuotient
