/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.MeasurableSpace.Projection

/-!
# The area formula for a measurable family of maps

Let `F · x` be a jointly measurable family of self-maps of a finite-dimensional real inner product
space `E`, indexed by a space with an s-finite measure `ν`, and suppose that `ν`-almost every
`F · x` is differentiable at the points of a Borel set `B`. Integrating the area formula with
multiplicity over the index gives, for a weight `g ≥ 0` and a set `A` of pairs `(t, x)`,

`∫_B ∫ |det DF(t, x)| g(x, F t x) 1_A(t, x) dν(x) dt = ∫ #{t ∈ B | F t x = y, (t, x) ∈ A} g(x, y)`,

where the right side is an integral in `(x, y)` against the product of `ν` and the volume. The set
`A` and the weight `g` need only be measurable up to null sets. The points to check are that the
number of solutions `t` is almost everywhere measurable in `(x, y)`, and that for almost every
`(x, y)` no solution lies in a given null set of pairs `(t, x)`.

## Main results

* `TauCeti.aemeasurable_encard_fiber_prod`: the number of solutions is almost everywhere measurable
  in the index and the value.
* `TauCeti.aemeasurable_abs_det_fderiv_mul_comp_mul_indicator`: the integrand on the left side is
  almost everywhere measurable in the point and the index.
* `TauCeti.setLIntegral_lintegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul`: the area formula
  for a measurable family of maps.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the area formula).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 E : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure 𝓧} {F : E → 𝓧 → E}
  {B : Set E} {A : Set (E × 𝓧)}

/-- The set of triples `(t, x, y)` with `t ∈ B`, `F t x = y` and `(t, x) ∈ A` is measurable. -/
private theorem measurableSet_solutions (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hA : MeasurableSet A) :
    MeasurableSet {q : E × (𝓧 × E) | q.1 ∈ B ∧ F q.1 q.2.1 = q.2.2 ∧ (q.1, q.2.1) ∈ A} :=
  (measurable_fst hB).inter <| (measurableSet_eq_fun
    (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)).inter
      (hA.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- The integrand of the area formula is almost everywhere measurable, for a measurable weight. -/
private theorem aemeasurable_integrand (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {g : 𝓧 × E → ℝ≥0∞}
    (hg : Measurable g) (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) :
    AEMeasurable (fun q : E × 𝓧 ↦ ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| *
      g (q.2, F q.1 q.2) * A.indicator 1 q) ((volume.restrict B).prod ν) :=
  ((aemeasurable_ofReal_abs_det_fderiv_left_of_ae_differentiableAt hF.stronglyMeasurable
    (ae_prod_differentiableAt_left hB.nullMeasurableSet hd)).mul
      (hg.comp (measurable_snd.prodMk hF)).aemeasurable).mul (aemeasurable_one.indicator₀ hA)

variable [SFinite ν]

/-- The area formula for a measurable family of maps, for a measurable weight and a measurable set
of pairs of a point and an index. -/
private theorem setLIntegral_lintegral_of_measurableSet (hF : Measurable (uncurry F))
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hA : MeasurableSet A) {g : 𝓧 × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * g (x, F t x) *
        A.indicator 1 (t, x) ∂ν =
      ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) * g z ∂ν.prod volume := by
  -- The count is almost everywhere measurable in `(x, y)`, so Tonelli's theorem applies to it.
  have hcount : AEMeasurable (fun z : 𝓧 × E ↦
      ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) * g z) (ν.prod volume) :=
    (measurableSet_solutions hF hB hA).aemeasurable_encard_section.mul hg.aemeasurable
  rw [lintegral_lintegral_swap (aemeasurable_integrand hF hB hd hg hA.nullMeasurableSet),
    lintegral_prod _ hcount]
  refine lintegral_congr_ae (hd.mono fun x hx ↦ ?_)
  have hAx : MeasurableSet ((·, x) ⁻¹' A) := hA.preimage measurable_prodMk_right
  have hind (t : E) : ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * g (x, F t x) *
      A.indicator 1 (t, x) = ((·, x) ⁻¹' A).indicator (fun t ↦
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * g (x, F t x)) t := by
    rw [← indicator_comp_right (·, x), Pi.one_comp, ← indicator_mul_right _ fun t ↦
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * g (x, F t x)]
    simp only [Pi.one_apply, mul_one]
  have hset (y : E) : {t ∈ B | F t x = y ∧ (t, x) ∈ A} =
      ((·, x) ⁻¹' A ∩ B) ∩ (fun t ↦ F t x) ⁻¹' {y} := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    tauto
  simp_rw [hind, hset]
  rw [setLIntegral_indicator hAx]
  exact setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul
    (hAx.inter hB).nullMeasurableSet (fun t ht ↦ hx t ht.2) (g := fun y ↦ g (x, y))
    (hg.comp measurable_prodMk_left).aemeasurable

/-- A null-measurable set of pairs `(t, x)` may be replaced by a measurable one without changing the
solutions `t` of `F t x = y`, for almost every `(x, y)`. -/
private theorem exists_measurableSet_solutions_ae_eq (hF : Measurable (uncurry F))
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) :
    ∃ A', MeasurableSet A' ∧ A =ᵐ[(volume.restrict B).prod ν] A' ∧
      ∀ᵐ z ∂ν.prod volume, {t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A} =
        {t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A'} := by
  obtain ⟨A', hA', hAA'⟩ := hA
  refine ⟨A', hA', hAA', ?_⟩
  -- Outside a measurable null set `N` of pairs, membership in `A` and in `A'` agree.
  obtain ⟨N, hNsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAA'.mem_iff)
  -- Almost surely no solution belongs to `N`, by the formula for `N`.
  have h : ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ N}.encard : ℝ≥0∞) ∂ν.prod volume = 0 := by
    have hN1 := setLIntegral_lintegral_of_measurableSet hF hB hd hN measurable_one
    simp only [Pi.one_apply, mul_one] at hN1
    rw [← hN1]
    refine lintegral_eq_zero_of_ae_eq_zero ((Measure.ae_ae_of_ae_prod
      (measure_eq_zero_iff_ae_notMem.1 hN0)).mono fun t ht ↦ ?_)
    exact lintegral_eq_zero_of_ae_eq_zero (ht.mono fun x hx ↦ by simp [hx])
  filter_upwards [(lintegral_eq_zero_iff'
    (measurableSet_solutions hF hB hN).aemeasurable_encard_section).1 h] with z hz
  have hz' : {t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ N} = ∅ := by simpa using hz
  ext t
  refine and_congr_right fun htB ↦ and_congr_right fun htF ↦ not_not.1 fun h ↦ ?_
  exact (eq_empty_iff_forall_notMem.1 hz' t) ⟨htB, htF, hNsub h⟩

/-- **The number of solutions is measurable in the index and the value.** Let `F` be a jointly
measurable family of self-maps of a finite-dimensional real inner product space such that `F · x` is
differentiable at every point of the Borel set `B` for almost every index `x`. For a null-measurable
set `A` of pairs, the number of `t ∈ B` with `F t x = y` and `(t, x) ∈ A` is almost everywhere
measurable in `(x, y)`. -/
theorem aemeasurable_encard_fiber_prod (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) :
    AEMeasurable (fun z : 𝓧 × E ↦ ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞))
      (ν.prod volume) := by
  obtain ⟨A', hA', -, h⟩ := exists_measurableSet_solutions_ae_eq hF hB hd hA
  exact (measurableSet_solutions hF hB hA').aemeasurable_encard_section.congr
    (h.mono fun z hz ↦ by simp only [← hz, mem_ofPred_eq])

/-- Weights that agree almost everywhere in `(x, y)` agree at `(x, F t x)` for almost every `(t, x)`
at which the Jacobian does not vanish. -/
private theorem ae_abs_det_fderiv_mul_comp_eq (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {g g' : 𝓧 × E → ℝ≥0∞}
    (hg : g =ᵐ[ν.prod volume] g') :
    ∀ᵐ q ∂(volume.restrict B).prod ν,
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| * g (q.2, F q.1 q.2) =
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| * g' (q.2, F q.1 q.2) := by
  -- The weights agree outside a measurable null set `N`.
  obtain ⟨N, hNsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  have hNm : Measurable (N.indicator (1 : 𝓧 × E → ℝ≥0∞)) := measurable_one.indicator hN
  -- By the formula for the weight `1_N`, the Jacobian vanishes at almost every pair sent into `N`.
  have hm := aemeasurable_integrand hF hB hd hNm MeasurableSet.univ.nullMeasurableSet
  have h := (lintegral_prod _ hm).trans <|
    (setLIntegral_lintegral_of_measurableSet hF hB hd .univ hNm).trans <|
      lintegral_eq_zero_of_ae_eq_zero <| (measure_eq_zero_iff_ae_notMem.1 hN0).mono
        fun z hz ↦ by simp [hz]
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with q hq
  have hq' : ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| = 0 ∨ (q.2, F q.1 q.2) ∉ N := by
    simpa using hq
  rcases hq' with h | h
  · simp only [h, zero_mul]
  · rw [not_not.1 fun hne ↦ h (hNsub hne)]

/-- **The integrand of the area formula is measurable in the point and the index.** Let `F` be a
jointly measurable family of self-maps of a finite-dimensional real inner product space such that
`F · x` is differentiable at every point of the Borel set `B` for `ν`-almost every index `x`. For a
null-measurable set `A` of pairs and an almost everywhere measurable weight `g ≥ 0`, the function
`|det DF(t, x)| g(x, F t x) 1_A(t, x)` is almost everywhere measurable in `(t, x)`. The composite
`g(x, F t x)` alone need not be, since `F` may map a set of positive measure into a null set. -/
theorem aemeasurable_abs_det_fderiv_mul_comp_mul_indicator (hF : Measurable (uncurry F))
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) {g : 𝓧 × E → ℝ≥0∞}
    (hg : AEMeasurable g (ν.prod volume)) :
    AEMeasurable (fun q : E × 𝓧 ↦ ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| *
      g (q.2, F q.1 q.2) * A.indicator 1 q) ((volume.restrict B).prod ν) :=
  (aemeasurable_integrand hF hB hd hg.measurable_mk hA).congr
    ((ae_abs_det_fderiv_mul_comp_eq hF hB hd hg.ae_eq_mk).mono fun q hq ↦ by simp only [hq])

/-- **The area formula for a measurable family of maps.** Let `F` be a jointly measurable family of
self-maps of a finite-dimensional real inner product space such that `F · x` is differentiable at
every point of the Borel set `B` for `ν`-almost every index `x`. For a null-measurable set `A` of
pairs and an almost everywhere measurable weight `g ≥ 0`, the integral of
`|det DF(t, x)| g(x, F t x) 1_A(t, x)` over `t ∈ B` and `x` is the integral of
`#{t ∈ B | F t x = y, (t, x) ∈ A} g(x, y)` over `x` and `y`. Both sides may be infinite, and the
derivatives may be singular. -/
theorem setLIntegral_lintegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul
    (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) {g : 𝓧 × E → ℝ≥0∞}
    (hg : AEMeasurable g (ν.prod volume)) :
    ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * g (x, F t x) *
        A.indicator 1 (t, x) ∂ν =
      ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) * g z ∂ν.prod volume := by
  obtain ⟨A', hA', hAA', hcount⟩ := exists_measurableSet_solutions_ae_eq hF hB hd hA
  calc
    _ = ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * hg.mk g (x, F t x) *
          A'.indicator 1 (t, x) ∂ν := by
      refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod
        ((ae_abs_det_fderiv_mul_comp_eq hF hB hd hg.ae_eq_mk).and hAA'.mem_iff)).mono fun t ht ↦
          lintegral_congr_ae (ht.mono fun x hx ↦ ?_))
      have hA1 : A.indicator (1 : E × 𝓧 → ℝ≥0∞) (t, x) = A'.indicator 1 (t, x) :=
        indicator_eq_indicator hx.2 rfl
      dsimp only at hx ⊢
      rw [hA1, hx.1]
    _ = _ := setLIntegral_lintegral_of_measurableSet hF hB hd hA' hg.measurable_mk
    _ = _ := lintegral_congr_ae <| by
      filter_upwards [hcount, hg.ae_eq_mk] with z hz hgz
      rw [hz, hgz]

end TauCeti
