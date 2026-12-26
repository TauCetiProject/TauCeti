/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Cube
public import TauCeti.MeasureTheory.Integral.MaximalFunction.WeightedUncentered
-- `TauCeti.MeasureTheory.Measure.WithDensity` is imported privately: it supplies
-- `MeasurableEmbedding.map_withDensity_comp`, used only in proofs.
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted estimates for the uncentred cube maximal function

Fix an orthonormal basis `b` of a finite-dimensional real inner product space `E` of dimension
`d`, and let `M_Q` be the uncentred maximal function over the open cubes with edges parallel to
`b` (`TauCeti.uncenteredCubeMaximalFunction`); for the standard basis of `EuclideanSpace ℝ ι` these
are the axis-parallel cubes. This file proves the weighted maximal inequality of Fefferman and
Stein for `M_Q`, with the same constants as for the uncentred maximal function over balls. A
weight is any function `w` with values in `ℝ≥0∞`; the output measure is `μ.withDensity w` and the
input measure is `μ.withDensity (M_Q w)`.

* **Weak type `(1, 1)`** (`TauCeti.mul_setLIntegral_lt_uncenteredCubeMaximalFunction_le`): for an
  additive Haar measure `μ`, every weight `w`, every `f` and every `t`,

  `t * ∫⁻ x in {x | t < M_Q f x}, w x ∂μ ≤ 3 ^ d * ∫⁻ x, ‖f x‖ₑ * M_Q w x ∂μ`.

* **Type `(∞, ∞)`** (`TauCeti.eLpNormEssSup_uncenteredCubeMaximalFunction_withDensity_le`): for a
  measure `μ` finite on compact sets, the essential supremum of `M_Q f` for `μ.withDensity w` is at
  most that of `f` for `μ.withDensity (M_Q w)`.
* **Strong type `(p, p)`** (`TauCeti.eLpNorm_uncenteredCubeMaximalFunction_withDensity_le`): for an
  additive Haar measure `μ` and `1 < p < ∞`,

  `‖M_Q f‖_{Lᵖ(w)} ≤ 3 ^ (d / p) p' ‖f‖_{Lᵖ(M_Q w)}`, where `p' = p / (p - 1)`.

The weight `w = 1` gives the unweighted bounds `t μ {t < M_Q f} ≤ 3 ^ d ‖f‖₁`
(`TauCeti.mul_measure_lt_uncenteredCubeMaximalFunction_le`) and
`‖M_Q f‖_p ≤ 3 ^ (d / p) p' ‖f‖_p` (`TauCeti.eLpNorm_uncenteredCubeMaximalFunction_le`).

The proof is a change of variables. In the coordinates `e = b.toBasis.equivFunL : E ≃L[ℝ] (ι → ℝ)`
of `b`, the cubes are the balls of the sup norm on `ι → ℝ`, so `M_Q f = M_u (f ∘ e.symm) ∘ e`,
where `M_u` is the uncentred maximal function over balls for the Haar measure `μ.map e`
(`TauCeti.uncenteredCubeMaximalFunction_eq_uncenteredMaximalFunction_map`). The estimates for
`M_u` in `TauCeti.MeasureTheory.Integral.MaximalFunction.WeightedUncentered` hold in every
finite-dimensional real normed space, in particular for the sup norm, and the weighted measures
are carried along `e` (`MeasurableEmbedding.map_withDensity_comp`). In particular, on `ι → ℝ`
itself, where the balls of the sup norm are already the axis-parallel open cubes, those estimates
apply directly to `TauCeti.uncenteredMaximalFunction`.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), Lemma 1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Section 3.2.c, pp. 193–196.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uncentred maximal function for the sup norm of a function pulled back along the inverse of
the coordinate map `φ` of `b`, seen as a measurable equivalence, is the pull-back of the uncentred
cube maximal function.

The coordinate map is a variable `φ` with the equation `hφ` rather than the explicit term, so that
`simp only` can rewrite with this lemma in proofs where `φ` is a `let`-bound local: `simp` does not
unfold `let` values, so a statement about the explicit term would not match `φ` syntactically. At
those call sites `hφ` is closed by `rfl`, which holds because `φ` is defined as this term. -/
private theorem uncenteredMaximalFunction_map_comp_symm (μ : Measure E) (b : OrthonormalBasis ι ℝ E)
    (φ : E ≃ᵐ (ι → ℝ)) (hφ : φ = b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv) {G : Type*}
    [ENorm G] (g : E → G) :
    uncenteredMaximalFunction (μ.map φ) (g ∘ φ.symm) =
      uncenteredCubeMaximalFunction μ b g ∘ φ.symm := by
  subst hφ
  ext y
  simp [uncenteredCubeMaximalFunction_eq_uncenteredMaximalFunction_map]

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- A measurable equivalence `φ` carries the weighted measure `μ.withDensity v` to
`(μ.map φ).withDensity (v ∘ φ.symm)`. With `v = w` and `v = M_Q w`, this moves both weighted
measures of the cube estimates back to `E`. -/
private theorem withDensity_comp_symm_map (μ : Measure E) (φ : E ≃ᵐ (ι → ℝ)) (v : E → ℝ≥0∞) :
    (μ.map φ).withDensity (v ∘ φ.symm) = (μ.withDensity v).map φ :=
  (φ.map_withDensity μ v).symm

/-- **The weighted weak-type `(1, 1)` inequality for the uncentred cube maximal function**, with the
constant `3 ^ d` in dimension `d`: for every weight `w`,

`t * ∫⁻ x in {x | t < M_Q f x}, w x ∂μ ≤ 3 ^ d * ∫⁻ x, ‖f x‖ₑ * M_Q w x ∂μ`.

No hypothesis is needed on `f` or on `w`. -/
theorem mul_setLIntegral_lt_uncenteredCubeMaximalFunction_le {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (f : E → F)
    (w : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ x in {x | t < uncenteredCubeMaximalFunction μ b f x}, w x ∂μ ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ * uncenteredCubeMaximalFunction μ b w x ∂μ := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have : (μ.map φ).IsAddHaarMeasure := b.toBasis.equivFunL.isAddHaarMeasure_map μ
  have h := (mul_withDensity_lt_uncenteredMaximalFunction_le (μ.map φ) (f ∘ φ.symm)
    (w ∘ φ.symm) t).trans (mul_le_mul_right (lintegral_withDensity_le_lintegral_mul _
      (measurable_uncenteredMaximalFunction _ _) _) _)
  rw [withDensity_apply _ (measurableSet_lt measurable_const
      (measurable_uncenteredMaximalFunction _ _)), ← b.toBasis.equivFunL.toLinearEquiv.finrank_eq,
    φ.restrict_map, lintegral_map_equiv, lintegral_map_equiv] at h
  simpa only [uncenteredMaximalFunction_map_comp_symm μ b φ rfl, preimage_ofPred_eq,
    Function.comp_apply, Pi.mul_apply, φ.symm_apply_apply, mul_comm] using h

/-- **The weak-type `(1, 1)` inequality for the uncentred cube maximal function**, with constant
`3 ^ d` in dimension `d`: `t μ {t < M_Q f} ≤ 3 ^ d ‖f‖₁`. -/
theorem mul_measure_lt_uncenteredCubeMaximalFunction_le {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredCubeMaximalFunction μ b f x} ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have : (μ.map φ).IsAddHaarMeasure := b.toBasis.equivFunL.isAddHaarMeasure_map μ
  have h := mul_measure_lt_uncenteredMaximalFunction_le (μ.map φ) (f ∘ φ.symm) t
  rw [← b.toBasis.equivFunL.toLinearEquiv.finrank_eq, φ.map_apply, lintegral_map_equiv] at h
  simpa only [uncenteredMaximalFunction_map_comp_symm μ b φ rfl, preimage_ofPred_eq,
    Function.comp_apply, φ.symm_apply_apply] using h

/-- **The weighted `L^∞` bound for the uncentred cube maximal function**, with constant `1`: for
every weight `w`, the essential supremum of `M_Q f` with respect to `μ.withDensity w` is at most
that of `f` with respect to `μ.withDensity (M_Q w)`. No hypothesis is needed on `f` or on `w`. -/
theorem eLpNormEssSup_uncenteredCubeMaximalFunction_withDensity_le {F : Type*} [ENorm F]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (b : OrthonormalBasis ι ℝ E) (f : E → F)
    (w : E → ℝ≥0∞) :
    eLpNormEssSup (uncenteredCubeMaximalFunction μ b f) (μ.withDensity w) ≤
      eLpNormEssSup f (μ.withDensity (uncenteredCubeMaximalFunction μ b w)) := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have : IsFiniteMeasureOnCompacts (μ.map φ) :=
    Measure.IsFiniteMeasureOnCompacts.map μ b.toBasis.equivFunL.toHomeomorph
  have h := eLpNormEssSup_uncenteredMaximalFunction_withDensity_le (μ := μ.map φ) (f ∘ φ.symm)
    (w ∘ φ.symm)
  -- Carry both weighted measures back to `E` along `φ`.
  simp only [uncenteredMaximalFunction_map_comp_symm μ b φ rfl, withDensity_comp_symm_map,
    eLpNormEssSup_eq_essSup_eNorm, φ.measurableEmbedding.essSup_map_measure (β := ℝ≥0∞)] at h
  simpa only [eLpNormEssSup_eq_essSup_eNorm, Function.comp_def, φ.symm_apply_apply] using h

/-- **The weighted strong-type `(p, p)` inequality for the uncentred cube maximal function**, with
constant `3 ^ (d / p) p'` in dimension `d`: for `1 < p < ∞` and every weight `w`,

`‖M_Q f‖_{Lᵖ(w)} ≤ 3 ^ (d / p) p / (p - 1) ‖f‖_{Lᵖ(M_Q w)}`.

No hypothesis is needed on `f` or on `w`. -/
theorem eLpNorm_uncenteredCubeMaximalFunction_withDensity_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    (f : E → F) (w : E → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredCubeMaximalFunction μ b f) p (μ.withDensity w) ≤
      ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p (μ.withDensity (uncenteredCubeMaximalFunction μ b w)) := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have : (μ.map φ).IsAddHaarMeasure := b.toBasis.equivFunL.isAddHaarMeasure_map μ
  have h := eLpNorm_uncenteredMaximalFunction_withDensity_le (μ.map φ) (f ∘ φ.symm)
    (w ∘ φ.symm) hp hp_top
  -- Carry both weighted measures back to `E` along `φ`.
  simpa only [← b.toBasis.equivFunL.toLinearEquiv.finrank_eq,
    uncenteredMaximalFunction_map_comp_symm μ b φ rfl, withDensity_comp_symm_map,
    φ.measurableEmbedding.eLpNorm_map_measure, Function.comp_assoc, φ.symm_comp_self,
    Function.comp_id] using h

/-- **The strong-type `(p, p)` inequality for the uncentred cube maximal function**, with constant
`3 ^ (d / p) p'` in dimension `d`: for `1 < p < ∞`, `‖M_Q f‖_p ≤ 3 ^ (d / p) p / (p - 1) ‖f‖_p`. -/
theorem eLpNorm_uncenteredCubeMaximalFunction_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    (f : E → F) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredCubeMaximalFunction μ b f) p μ ≤
      ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p μ := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have : (μ.map φ).IsAddHaarMeasure := b.toBasis.equivFunL.isAddHaarMeasure_map μ
  have h := eLpNorm_uncenteredMaximalFunction_le (μ.map φ) (f ∘ φ.symm) hp hp_top
  simpa only [← b.toBasis.equivFunL.toLinearEquiv.finrank_eq,
    uncenteredMaximalFunction_map_comp_symm μ b φ rfl, φ.measurableEmbedding.eLpNorm_map_measure,
    Function.comp_assoc, φ.symm_comp_self, Function.comp_id] using h

end TauCeti
