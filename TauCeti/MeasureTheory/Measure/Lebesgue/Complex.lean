/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Coordinates
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Topology.MetricSpace.Annulus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar area of coordinate lines, graphs and rectangles

Mathlib's measurable equivalence `Complex.measurableEquivRealProd` is the map
`Complex.equivRealProdCLM` (`Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM`).
The set `s ×ℂ t = {z | z.re ∈ s ∧ z.im ∈ t}` is measurable when `s` and `t` are
(`MeasurableSet.reProdIm`).
Coordinate lines and continuous graphs over compact intervals have zero planar Lebesgue measure,
so a half-disc `Ω ∩ {0 ≤ im}` agrees almost everywhere with its interior
(`TauCeti.inter_setOf_im_nonneg_ae_eq_interior`), and an integral over `ℂ` is the integral over
the open upper half-plane of the function plus its composition with conjugation
(`Complex.integral_eq_setIntegral_add_comp_conj`), and an almost-everywhere property on the upper
part of a set containing the conjugates of its lower points holds at the conjugate points of its
lower part (`TauCeti.ae_restrict_im_neg_of_ae_restrict_im_pos`).
Interchanging the real and imaginary coordinates preserves planar area. On a rectangle
`s ×ℂ t`, planar measure is the product of the restrictions to the sides
(`Complex.volume_reProdIm`, `Complex.volume_real_reProdIm_Icc` for the area), so a function of the
imaginary part integrable on a rectangle of positive width is integrable on the vertical side,
and a function of the real or imaginary part integrates by Fubini as the length of the other
side times its one-dimensional integral (`Complex.setLIntegral_reProdIm_comp_re`,
`Complex.setLIntegral_reProdIm_comp_im`).
Splitting complex vectors into real and imaginary blocks preserves product volume, using
Mathlib's `Complex.volume_preserving_equiv_real_prod` coordinatewise and
`PiLp.volume_preserving_toLp` for the Euclidean volume normalization.
The coordinates `z ↦ (Re z, Im z)` of the plane and their inverse `(x, y) ↦ x + y i` preserve area
(`Complex.measurePreserving_equivRealProdCLM`, `Complex.measurePreserving_equivRealProdCLM_symm`),
so integrals over preimages under the real coordinates are integrals over the plane
(`Complex.setIntegral_preimage_equivRealProdCLM_symm`). Since the disc `|w| ≤ r`, read in the
real coordinates, lies in the square `‖z‖ ≤ r`, the integral of a nonnegative function over the
disc is at most its integral over any square `‖z‖ ≤ s` with `r ≤ s`
(`TauCeti.setIntegral_setOf_norm_equivRealProdCLM_symm_le_le`). Likewise a function integrable on
the square `‖z - z₀‖ < R`, read in the complex coordinate, is integrable on the disc of radius `R`
about the point with real coordinates `z₀` (`TauCeti.integrableOn_comp_equivRealProdCLM_ball`).
For `w` in the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`, the integral of a nonnegative continuous
function over the sup-norm ball of radius `|w - w₀| / 8` about the real coordinates of `w` is at
most its integral over the annulus `a / 4 ≤ |w - w₀| ≤ 2b`
(`TauCeti.setIntegral_ball_le_setIntegral_setOf_le_norm_sub_le`).
Multiplication by a complex number of modulus one is a rotation, so it preserves integrals
(`Complex.integral_comp_mul_left_of_norm_eq_one`).
Reflection across the imaginary axis transports integrability and integrals along preimages
(`Complex.integrableOn_comp_negConj_preimage`, `Complex.setIntegral_preimage_negConj`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The set `s ×ℂ t` is measurable when `s` and `t` are. -/
theorem MeasurableSet.reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) := by
  rw [Complex.reProdIm]
  exact (Complex.continuous_re.measurable hs).inter (Complex.continuous_im.measurable ht)

namespace Complex

/-- Reflection across the imaginary axis preserves integrability on the preimage of a set. -/
theorem integrableOn_comp_negConj_preimage {E : Type*} [NormedAddCommGroup E]
    (g : ℂ → E) (s : Set ℂ) :
    IntegrableOn (fun z ↦ g (-starRingEnd ℂ z)) ((negConjLIE : ℂ → ℂ) ⁻¹' s) ↔
      IntegrableOn g s := by
  simpa only [Function.comp_def, negConjLIE_apply] using
    negConjLIE.measurePreserving.integrableOn_comp_preimage
      negConjLIE.toHomeomorph.measurableEmbedding (f := g) (s := s)

/-- A set integral over the reflected preimage of a set equals the original set integral. -/
theorem setIntegral_preimage_negConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (s : Set ℂ) :
    ∫ z in (negConjLIE : ℂ → ℂ) ⁻¹' s, g (-starRingEnd ℂ z) = ∫ z in s, g z := by
  simpa only [Function.comp_def, negConjLIE_apply] using
    negConjLIE.measurePreserving.setIntegral_preimage_emb
      negConjLIE.toHomeomorph.measurableEmbedding g s

/-- Mathlib's measurable equivalence `ℂ ≃ᵐ ℝ × ℝ`, along which `volume` is preserved, is the map
`equivRealProdCLM`. -/
theorem coe_measurableEquivRealProd_eq_equivRealProdCLM :
    (measurableEquivRealProd : ℂ → ℝ × ℝ) = equivRealProdCLM :=
  funext fun w ↦ by rw [measurableEquivRealProd_apply, equivRealProdCLM_apply]

/-- A vertical coordinate line has zero planar area. -/
theorem volume_setOf_re_eq (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have ht := volume_preserving_equiv_real_prod.measure_preimage_equiv
    ({c} ×ˢ (univ : Set ℝ))
  have hzero : (volume.prod volume) ({c} ×ˢ (univ : Set ℝ)) = 0 := by simp
  convert ht.trans hzero using 2
  ext z
  simp only [mem_preimage, measurableEquivRealProd_apply, mem_prod,
    mem_singleton_iff, mem_univ, and_true, mem_ofPred_eq]

/-- A horizontal coordinate line has zero planar area. -/
theorem volume_setOf_im_eq (c : ℝ) : volume {z : ℂ | z.im = c} = 0 := by
  have ht := volume_preserving_equiv_real_prod.measure_preimage_equiv
    ((univ : Set ℝ) ×ˢ {c})
  have hzero : (volume.prod volume) ((univ : Set ℝ) ×ˢ {c}) = 0 := by simp
  convert ht.trans hzero using 2
  ext z
  simp only [mem_preimage, measurableEquivRealProd_apply, mem_prod,
    mem_singleton_iff, mem_univ, true_and, mem_ofPred_eq]

/-- A continuous graph over a compact interval has zero planar area. -/
theorem volume_setOf_re_mem_Icc_im_eq {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    volume {z : ℂ | z.re ∈ Icc a b ∧ z.im = f z.re} = 0 := by
  let S := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 = f p.1}
  have hS : MeasurableSet S := by
    have hc : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b} :=
      isClosed_Icc.preimage continuous_fst
    have hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) {p : ℝ × ℝ | p.1 ∈ Icc a b} :=
      hf.comp continuous_fst.continuousOn (fun _ hx ↦ hx)
    exact (hc.isClosed_eq continuous_snd.continuousOn hf').measurableSet
  have hzero : (volume.prod volume) S = 0 := by
    apply Measure.measure_prod_null_of_ae_null hS
    apply Filter.Eventually.of_forall
    intro x
    simp only [S, Set.preimage_ofPred_eq, Pi.zero_apply]
    by_cases hx : x ∈ Icc a b
    · simp only [hx, true_and, Set.ofPred_eq_eq_singleton, measure_singleton]
    · simp only [hx, false_and, Set.ofPred_false, measure_empty]
  have ht := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv S
  simpa only [S, preimage_ofPred_eq, Complex.measurableEquivRealProd_apply] using ht.trans hzero

/-- A horizontal line has zero area, so the closed and open half-planes above it agree almost
everywhere. -/
theorem setOf_le_im_ae_eq (c : ℝ) : {z : ℂ | c ≤ z.im} =ᵐ[volume] {z : ℂ | c < z.im} := by
  refine (ae_eq_set).2 ⟨measure_mono_null (fun z hz => ?_) (volume_setOf_im_eq c),
    measure_mono_null (fun z hz => ?_) (volume_setOf_im_eq c)⟩
  · have h1 : c ≤ z.im := hz.1
    have h2 : ¬ c < z.im := hz.2
    exact le_antisymm (not_lt.1 h2) h1
  · have h1 : c < z.im := hz.1
    exact absurd h1.le hz.2

/-- Almost every complex number is off the real axis. -/
theorem ae_im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (volume_setOf_im_eq 0)

/-- An integral over `ℂ` is the integral over the open upper half-plane of the function plus its
composition with conjugation: the real axis is null and `z ↦ conj z` preserves the measure. -/
theorem integral_eq_setIntegral_add_comp_conj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} (hf : Integrable f) :
    ∫ z, f z = ∫ z in {z : ℂ | 0 < z.im}, (f z + f (starRingEnd ℂ z)) := by
  have hH : MeasurableSet {z : ℂ | 0 ≤ z.im} := measurableSet_le measurable_const measurable_im
  have hpre : (conjLIE : ℂ → ℂ) ⁻¹' {z : ℂ | 0 ≤ z.im}ᶜ = {z : ℂ | 0 < z.im} := by
    ext z
    simp
  rw [integral_add (g := fun z => f (starRingEnd ℂ z)) hf.integrableOn
      ((integrable_comp conjLIE f).2 hf).integrableOn,
    ← integral_add_compl hH hf,
    setIntegral_congr_set (setOf_le_im_ae_eq 0),
    ← conjLIE.measurePreserving.setIntegral_preimage_emb
      conjLIE.toHomeomorph.measurableEmbedding f {z : ℂ | 0 ≤ z.im}ᶜ, hpre]
  simp only [conjLIE_apply]

/-- Restricted to a rectangle, planar Lebesgue measure is the product of the restrictions to its
sides. -/
theorem measurePreserving_measurableEquivRealProd_reProdIm {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    MeasurePreserving measurableEquivRealProd (volume.restrict (s ×ℂ t))
      ((volume.restrict s).prod (volume.restrict t)) := by
  have h := volume_preserving_equiv_real_prod.restrict_preimage (hs.prod ht)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h

/-- The planar measure of a rectangle `s ×ℂ t` is the product of the lengths of its sides. -/
@[simp]
theorem volume_reProdIm (s t : Set ℝ) : volume (s ×ℂ t) = volume s * volume t := by
  have h := volume_preserving_equiv_real_prod.measure_preimage_equiv (s ×ˢ t)
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h
  rwa [← preimage_equivRealProd_prod]

/-- The planar measure of a closed rectangle `[a, b] × [c, d]`, as a real number. -/
theorem volume_real_reProdIm_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ℂ Icc c d) = (b - a) * (d - c) := by
  rw [measureReal_def, volume_reProdIm, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- A function of the imaginary part integrable on a rectangle of positive width is integrable
on the vertical side. -/
theorem integrableOn_of_integrableOn_comp_im_reProdIm {E : Type*} [NormedAddCommGroup E]
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (hs0 : volume s ≠ 0) {g : ℝ → E}
    (h : IntegrableOn (fun z : ℂ => g z.im) (s ×ℂ t)) : IntegrableOn g t := by
  refine Integrable.of_comp_snd (μ := volume.restrict s) ?_ (by simpa using hs0)
  refine ((measurePreserving_measurableEquivRealProd_reProdIm hs ht).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (g := fun q : ℝ × ℝ => g q.2)).1 ?_
  simpa only [Function.comp_def, measurableEquivRealProd_apply, IntegrableOn] using h

/-- Interchanging the coordinates preserves planar area. -/
theorem measurePreserving_coordinateSwapCLE :
    MeasurePreserving coordinateSwapCLE (volume : Measure ℂ) volume := by
  have heq : (coordinateSwapCLE : ℂ → ℂ) =
      measurableEquivRealProd.symm ∘ Prod.swap ∘ measurableEquivRealProd := by
    funext z
    simp only [Function.comp_apply, coordinateSwapCLE_apply, measurableEquivRealProd_apply,
      Prod.swap_prod_mk, measurableEquivRealProd_symm_apply]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    (Measure.measurePreserving_swap.comp Complex.volume_preserving_equiv_real_prod)

/-- The coordinates `z ↦ (Re z, Im z)` of the plane preserve area: as a map, the continuous linear
equivalence `Complex.equivRealProdCLM` is the measurable equivalence
`Complex.measurableEquivRealProd`. -/
theorem measurePreserving_equivRealProdCLM :
    MeasurePreserving (equivRealProdCLM : ℂ → ℝ × ℝ) volume volume :=
  coe_measurableEquivRealProd_eq_equivRealProdCLM ▸ volume_preserving_equiv_real_prod

/-- The real coordinates `(x, y) ↦ x + y i` of the plane preserve area: as a map, the inverse of
the continuous linear equivalence `Complex.equivRealProdCLM` is the inverse of the measurable
equivalence `Complex.measurableEquivRealProd`. -/
theorem measurePreserving_equivRealProdCLM_symm :
    MeasurePreserving equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume := by
  have heq : (equivRealProdCLM.symm : ℝ × ℝ → ℂ) = measurableEquivRealProd.symm := by
    funext p
    rw [equivRealProdCLM_symm_apply, measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  rw [heq]
  exact volume_preserving_equiv_real_prod.symm

/-- An integral over the preimage of a set `s` of the plane under the real coordinates
`(x, y) ↦ x + y i` is the integral over `s` itself, read through `Complex.equivRealProdCLM`. -/
theorem setIntegral_preimage_equivRealProdCLM_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × ℝ → E) (s : Set ℂ) :
    ∫ z in equivRealProdCLM.symm ⁻¹' s, f z = ∫ w in s, f (equivRealProdCLM w) := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    measurePreserving_equivRealProdCLM_symm.setIntegral_preimage_emb
      equivRealProdCLM.symm.toHomeomorph.measurableEmbedding (fun w ↦ f (equivRealProdCLM w)) s

/-- On a rectangle `s ×ℂ t`, a function of the real part integrates as `volume t` times its
integral over `s`. -/
theorem setLIntegral_reProdIm_comp_re (s t : Set ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in s ×ℂ t, F z.re = volume t * ∫⁻ x in s, F x := by
  have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q : ℝ × ℝ => F q.1) (s ×ˢ t)
  have h2 := lintegral_prod_mul (μ := volume.restrict s) (ν := volume.restrict t) (f := F)
    (g := fun _ => 1) hF.aemeasurable aemeasurable_const
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
  simp only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ] at h2
  rw [mul_comm, ← h2, ← h]
  rfl

/-- On a rectangle `s ×ℂ t`, a function of the imaginary part integrates as `volume s` times its
integral over `t`. -/
theorem setLIntegral_reProdIm_comp_im (s t : Set ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in s ×ℂ t, F z.im = volume s * ∫⁻ y in t, F y := by
  have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q : ℝ × ℝ => F q.2) (s ×ˢ t)
  have h2 := lintegral_prod_mul (μ := volume.restrict s) (ν := volume.restrict t)
    (f := fun _ => 1) (g := F) aemeasurable_const hF.aemeasurable
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at h2
  rw [← h2, ← h]
  rfl

/-- Multiplication by a complex number of modulus one preserves Lebesgue measure on `ℂ`, so it
does not change integrals. -/
theorem integral_comp_mul_left_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℂ} (hc : ‖c‖ = 1) (g : ℂ → E) :
    ∫ z, g (c * z) = ∫ z, g z := by
  set a : Circle := ⟨c, by simpa [Submonoid.unitSphere] using hc⟩
  simpa only [rotation_apply] using MeasureTheory.integral_comp (rotation a) g

end Complex

namespace TauCeti

open TopologicalSpace

/-- The integral of a nonnegative function over the disc `|w| ≤ r`, read in the real coordinates,
is at most its integral over the square `‖z‖ ≤ s` of any side `s ≥ r`. -/
theorem setIntegral_setOf_norm_equivRealProdCLM_symm_le_le {μ : Measure (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {r s : ℝ} (hf : IntegrableOn f (Metric.closedBall 0 s) μ)
    (hf0 : 0 ≤ᵐ[μ.restrict (Metric.closedBall 0 s)] f) (hrs : r ≤ s) :
    ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ r}, f z ∂μ ≤
      ∫ z in Metric.closedBall 0 s, f z ∂μ :=
  setIntegral_mono_set hf hf0 (Filter.Eventually.of_forall fun _ hz ↦
    Metric.closedBall_subset_closedBall hrs
      (setOf_norm_equivRealProdCLM_symm_le_subset_closedBall r hz))

/-- A function integrable on the sup-norm ball `B_R(z₀)` of `ℝ × ℝ`, read in the complex
coordinate, is integrable on the disc of radius `R` about the complex coordinate of `z₀`, which
lies in that ball. -/
theorem integrableOn_comp_equivRealProdCLM_ball {E : Type*} [NormedAddCommGroup E]
    {ρ : ℝ × ℝ → E} {z₀ : ℝ × ℝ} {R : ℝ} (hρ : IntegrableOn ρ (Metric.ball z₀ R)) :
    IntegrableOn (fun w ↦ ρ (Complex.equivRealProdCLM w))
      (Metric.ball (Complex.equivRealProdCLM.symm z₀) R) :=
  ((Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).2 hρ).mono_set
      (mapsTo_equivRealProdCLM_ball z₀ R)

/-- For `w` in the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`, the integral of a function `f`, continuous
and nonnegative on the annulus `A : a / 4 ≤ |w - w₀| ≤ 2b` read in the real coordinates, over the
sup-norm ball of radius `|w - w₀| / 8` about the real coordinates of `w` is at most its integral
over `A`: the ball lies in `A`. -/
theorem setIntegral_ball_le_setIntegral_setOf_le_norm_sub_le {f : ℝ × ℝ → ℝ} {w₀ w : ℂ}
    {a b : ℝ} (hw : a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2)
    (hf : ContinuousOn f
      (Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | a / 4 ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ 2 * b}))
    (hf0 : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | a / 4 ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ 2 * b},
      0 ≤ f z) :
    ∫ z in Metric.ball (Complex.equivRealProdCLM w) (‖w - w₀‖ / 8), f z ≤
      ∫ z in {z : ℂ | a / 4 ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ 2 * b}, f (Complex.equivRealProdCLM z) := by
  have hAc : IsCompact
      (Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | a / 4 ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ 2 * b}) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_setOf_le_norm_sub_le w₀ _ _)
  rw [← Complex.setIntegral_preimage_equivRealProdCLM_symm]
  exact setIntegral_mono_set (hf.integrableOn_compact hAc)
    ((ae_restrict_iff' hAc.isClosed.measurableSet).2 (Filter.Eventually.of_forall hf0))
    (Filter.Eventually.of_forall (Metric.ball_subset_closedBall.trans
      (closedBall_equivRealProdCLM_subset_preimage_setOf_le_norm_sub_le hw)))

/-- The half-disc `Ω ∩ {0 ≤ im}` and its interior `Ω ∩ {0 < im}` agree up to a null set: they
differ by a subset of the real axis. So the half-disc and its interior carry the same restricted
Lebesgue measure. -/
theorem inter_setOf_im_nonneg_ae_eq_interior (Ω : Opens ℂ) :
    ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im} : Set ℂ) =ᵐ[volume]
      (Opens.interior ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) : Set ℂ) := by
  rw [Opens.coe_interior, interior_inter_setOf_im_nonneg Ω.isOpen]
  exact ae_eq_set_inter (by rfl) (Complex.setOf_le_im_ae_eq 0)

/-- Almost every point, indeed every point, of the interior `Ω ∩ {0 < im}` of the half-disc
`Ω ∩ {0 ≤ im}` lies in the open upper half-plane. -/
theorem ae_restrict_interior_inter_setOf_im_nonneg_im_pos (Ω : Opens ℂ) :
    ∀ᵐ z ∂volume.restrict (Opens.interior ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) : Set ℂ),
      0 < z.im := by
  refine (ae_restrict_iff' (Opens.interior _).isOpen.measurableSet).2 (.of_forall fun z hz => ?_)
  rw [Opens.coe_interior, interior_inter_setOf_im_nonneg Ω.isOpen] at hz
  exact hz.2

/-- An almost-everywhere property on the upper part `Ω ∩ {0 < im}` of a set containing the
conjugates of its lower points, read at the conjugate point, holds almost everywhere on the lower
part `Ω ∩ {im < 0}`: conjugation preserves the measure and exchanges the two parts. -/
theorem ae_restrict_im_neg_of_ae_restrict_im_pos {Ω : Set ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → starRingEnd ℂ z ∈ Ω) {P : ℂ → Prop}
    (h : ∀ᵐ z ∂volume.restrict (Ω ∩ {z | 0 < z.im}), P z) :
    ∀ᵐ z ∂volume.restrict (Ω ∩ {z | z.im < 0}), P (starRingEnd ℂ z) := by
  have hconj := (Complex.conjLIE.measurePreserving.restrict_preimage_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding (Ω ∩ {z | 0 < z.im})).quasiMeasurePreserving
  refine ae_restrict_of_ae_restrict_of_subset (fun z hz ↦ ?_) (by simpa using hconj.ae h)
  exact ⟨hΩ z hz.1 hz.2, by simpa using hz.2⟩

/-- Splitting complex coordinates into their real and imaginary blocks preserves volume,
including on an empty coordinate type. -/
theorem volume_preserving_complexToRealEuclidean {ι : Type*} [Fintype ι] :
    MeasurePreserving (complexToRealEuclidean ι) volume volume := by
  have h₁ := volume_preserving_pi (fun _ : ι ↦ Complex.volume_preserving_equiv_real_prod)
  have h₂ := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
  have h₃ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι ↦ ℝ)
  have h₄ := PiLp.volume_preserving_toLp (ι ⊕ ι)
  rw [volume_pi] at h₄
  exact (h₄.comp (h₃.comp (h₂.comp h₁))).congr (by fun_prop) (ae_of_all _ fun z ↦ by
    ext j
    cases j <;> simp [Function.comp_def, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.arrowProdEquivProdArrow])

/-- Splitting complex coordinates into plain functions on real and imaginary blocks preserves
volume. -/
theorem volume_preserving_complexToRealPi {ι : Type*} [Fintype ι] :
    MeasurePreserving (complexToRealPi ι) volume volume := by
  convert (PiLp.volume_preserving_ofLp (ι ⊕ ι)).comp
    (volume_preserving_complexToRealEuclidean (ι := ι)) using 1
  ext z k
  simp

/-- The real coordinates `(x, y) ↦ (xᵢ + yᵢ i)ᵢ` of `ℂⁿ`, from the product of two real Euclidean
spaces. -/
noncomputable def euclideanReImEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (Fin n → ℂ) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
    ((show ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ × ℝ) from
      { (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.toEquiv with
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.piCongrRight fun _ ↦ Complex.equivRealProdCLM.symm))

@[simp]
theorem euclideanReImEquiv_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanReImEquiv n p i = ⟨p.1 i, p.2 i⟩ := (rfl)

@[simp]
theorem euclideanReImEquiv_symm_apply_fst (n : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    ((euclideanReImEquiv n).symm z).1 i = (z i).re := (rfl)

@[simp]
theorem euclideanReImEquiv_symm_apply_snd (n : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    ((euclideanReImEquiv n).symm z).2 i = (z i).im := (rfl)

/-- The real coordinates `TauCeti.euclideanReImEquiv` preserve volume. -/
theorem measurePreserving_euclideanReImEquiv (n : ℕ) :
    MeasurePreserving (euclideanReImEquiv n) volume volume := by
  have h₁ := (PiLp.volume_preserving_ofLp (Fin n)).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h₂ := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  have h₃ := volume_preserving_pi fun _ : Fin n ↦ Complex.measurePreserving_equivRealProdCLM_symm
  exact h₃.comp (h₂.comp h₁)

end TauCeti
