/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The volume on the unit torus

Mathlib states its results on Fourier series on the unit torus `UnitAddTorus d = (ℝ / ℤ)^d`, such
as `UnitAddTorus.orthonormal_mFourier` and the definition of `UnitAddTorus.mFourierCoeff`, for a
file-local measure: the product of the Haar probability measures `AddCircle.haarAddCircle` on the
circle factors. This file records that this product is the global `volume` on the torus, so that
those results can be read for `volume`.

## Main results

* An instance stating that the volume on the unit circle `UnitAddCircle` is a probability measure.
* `TauCeti.UnitAddCircle.map_mul_toCircle_haarAddCircle`: rotating the circle-valued variable
  `z ↦ z.toCircle` of Haar probability by a fixed point of the circle preserves its law.
* `TauCeti.UnitAddCircle.volume_eq_haarAddCircle`: the volume on the unit circle is the Haar
  probability measure.
* `TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`: the volume on the unit torus is the product of
  the Haar probability measures on its circle factors.
* `TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume`: the Fourier coefficients on the unit
  torus are integrals for the volume.
* `TauCeti.UnitAddCircle.map_coe_restrict_Ioc` and `TauCeti.UnitAddTorus.map_coe_restrict_pi_Ioc`:
  an interval of length `n` covers the circle evenly, and a cube of side `n` the torus: Lebesgue
  measure on it, pushed forward, is `n`, or `nᵈ`, times the Haar probability measure.
* `TauCeti.UnitAddTorus.measurePreserving_coe_pi_Ioc`: the covering map of the torus carries
  Lebesgue measure on any half-open unit cube to the volume.
* `TauCeti.UnitAddCircle.measurePreserving_coe_Icc` and
  `TauCeti.UnitAddCircle.measurePreserving_equivIoc`: the covering map restricted to the
  fundamental domain `[0, 1]`, and its inverse reading a point of the circle in `(0, 1]`,
  identify Lebesgue measure on `[0, 1]` with the Haar probability measure.
* `UnitAddCircle.halfBit_add_half` and
  `TauCeti.UnitAddCircle.volume_halfBit_preimage_singleton`: the half-period bit
  `UnitAddCircle.halfBit` of the unit circle is flipped by translation by half a period, and is a
  fair bit.
* `open scoped TauCeti.UnitAddTorus.Haar` makes the Haar probability measure the volume on the
  unit circle, as in Mathlib's own proofs, so that results such as
  `UnitAddTorus.orthonormal_mFourier` apply to `volume` directly;
  `TauCeti.UnitAddTorus.Haar.isProbabilityMeasure_volume` and
  `TauCeti.UnitAddTorus.Haar.isAddHaarMeasure_volume` record that this volume is a probability
  measure and an additive Haar measure.
-/

public section

open MeasureTheory Set UnitAddTorus
open scoped NNReal

namespace TauCeti

/-- The volume on the unit circle `ℝ / ℤ` is a probability measure. -/
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

namespace UnitAddCircle

/-- Rotating the circle-valued variable `z ↦ z.toCircle` of Haar probability on `AddCircle 1` by
a fixed point of the circle does not change its law. -/
theorem map_mul_toCircle_haarAddCircle (a : Circle) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (fun z ↦ a * z.toCircle) =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map AddCircle.toCircle := by
  let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm a
  have hrot : (fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle) = AddCircle.toCircle ∘ (· + θ) := by
    funext z
    rw [Function.comp_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero θ,
      (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply, mul_comm]
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  rw [hrot, ← Measure.map_map hm (measurable_add_const θ),
    (measurePreserving_add_right AddCircle.haarAddCircle θ).map_eq]

/-- The volume on the unit circle `ℝ / ℤ`, of length one, is the Haar probability measure. -/
theorem volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- **An interval of length `n` covers the circle `n` times**: Lebesgue measure on `(a, a + n]`,
pushed to the circle `ℝ / ℤ`, is `n` times the Haar probability measure. -/
theorem map_coe_restrict_Ioc (a : ℝ) (n : ℕ) :
    (volume.restrict (Ioc a (a + n))).map ((↑) : ℝ → UnitAddCircle) =
      (n : ℝ≥0) • AddCircle.haarAddCircle := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hU : Ioc a (a + ↑(n + 1)) = Ioc a (a + n) ∪ Ioc (a + n) (a + n + 1) := by
      push_cast
      rw [← add_assoc, Ioc_union_Ioc_eq_Ioc (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)]
    rw [hU, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Measure.map_add _ _ (by fun_prop), ih, (UnitAddCircle.measurePreserving_mk (a + n)).map_eq,
      volume_eq_haarAddCircle]
    push_cast
    rw [add_smul, one_smul]

/-- A measure-preserving coordinate in the unit additive circle gives a circle-valued variable
whose law is unchanged by rotation. -/
theorem _root_.MeasureTheory.MeasurePreserving.map_mul_toCircle
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → AddCircle (1 : ℝ)}
    (hu : MeasurePreserving u μ volume) (a : Circle) :
    μ.map (fun ω ↦ a * (u ω).toCircle) = μ.map (fun ω ↦ (u ω).toCircle) := by
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  calc μ.map (fun ω ↦ a * (u ω).toCircle)
      = (μ.map u).map (fun z ↦ a * z.toCircle) :=
        (Measure.map_map (g := fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle)
          ((measurable_const_mul a).comp hm) hu.measurable).symm
    _ = (μ.map u).map AddCircle.toCircle := by
        rw [hu.map_eq, volume_eq_haarAddCircle, map_mul_toCircle_haarAddCircle]
    _ = μ.map (fun ω ↦ (u ω).toCircle) := Measure.map_map hm hu.measurable

/-- The covering map `ℝ → ℝ / ℤ` carries Lebesgue measure on the fundamental domain `[0, 1]` to
the Haar probability measure. -/
theorem measurePreserving_coe_Icc :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Icc 0 1))
      AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc, volume_eq_haarAddCircle] at h

/-- Reading a point of the unit circle `ℝ / ℤ` in `(0, 1]` carries the Haar probability measure
to Lebesgue measure on `[0, 1]`. -/
theorem measurePreserving_equivIoc :
    MeasurePreserving (fun y : UnitAddCircle ↦ (AddCircle.equivIoc 1 0 y : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Icc 0 1)) := by
  have hI : (volume : Measure ℝ).restrict (Icc 0 1) = volume.restrict (Ioc 0 (0 + 1)) := by
    rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hI, ← volume_eq_haarAddCircle]
  exact (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (T := 1) (a := 0))

end UnitAddCircle

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The volume on the unit torus is the product of the Haar probability measures on its circle
factors. -/
theorem volume_eq_pi_haarAddCircle :
    (volume : Measure (UnitAddTorus d)) = Measure.pi fun _ ↦ AddCircle.haarAddCircle := by
  rw [volume_pi]
  congr 1
  funext
  simp [AddCircle.volume_eq_smul_haarAddCircle]

/-- The Fourier coefficients of `f` are integrals for the volume of the torus. Mathlib defines
`mFourierCoeff` using the Haar probability measure on each circle factor; this is the volume. -/
theorem mFourierCoeff_eq_integral_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff f n = ∫ z, mFourier (-n) z • f z := by
  rw [volume_eq_pi_haarAddCircle]
  -- Mathlib defines `mFourierCoeff` with its file-local normalization
  -- `volume = haarAddCircle` on `UnitAddCircle`, whose product measure is the measure above.
  rfl

/-- **A cube of side `n` covers the torus `nᵈ` times**: Lebesgue measure on `∏ᵢ (aᵢ, aᵢ + n]`,
pushed to the torus `(ℝ / ℤ)ᵈ`, is `nᵈ` times the product of the Haar probability measures on the
circle factors. -/
theorem map_coe_restrict_pi_Ioc (a : d → ℝ) (n : ℕ) :
    ((volume : Measure (d → ℝ)).restrict (univ.pi fun i ↦ Ioc (a i) (a i + n))).map
        (fun x i ↦ (x i : UnitAddCircle)) =
      ((n : ℝ≥0) ^ Fintype.card d) • Measure.pi fun _ : d ↦ AddCircle.haarAddCircle := by
  rw [volume_pi, Measure.restrict_pi_pi, Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  simp_rw [UnitAddCircle.map_coe_restrict_Ioc]
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]

/-- Reducing coordinates modulo `1` carries Lebesgue measure on the half-open unit cube
`∏ᵢ (aᵢ, aᵢ + 1]` with any lower corner `a` to the volume of the torus `(ℝ / ℤ)^d`. -/
theorem measurePreserving_coe_pi_Ioc (a : d → ℝ) :
    MeasurePreserving (fun (t : d → ℝ) i ↦ (t i : UnitAddCircle))
      (volume.restrict (univ.pi fun i ↦ Ioc (a i) (a i + 1))) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [volume_eq_pi_haarAddCircle]
  simpa only [Nat.cast_one, one_pow, one_smul] using map_coe_restrict_pi_Ioc a 1

/-- Reducing the angles modulo `1` carries the uniform measure on `[0,1]^d` to the Haar measure of
the torus `(ℝ / ℤ)^d`. -/
theorem measurePreserving_coe_pi_Icc :
    MeasurePreserving (fun (t : d → ℝ) i ↦ (t i : UnitAddCircle))
      (volume.restrict (univ.pi fun _ : d ↦ Icc (0 : ℝ) 1)) volume := by
  rw [volume_pi, volume_eq_pi_haarAddCircle, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ ↦ UnitAddCircle.measurePreserving_coe_Icc

end UnitAddTorus

/-! ### The half-period bit

The half-period bit of a point of the unit circle records in which half of `[0, 1)` its
representative lies. Under the Haar probability measure it is a fair bit, and translation by half a
period flips it. -/

namespace UnitAddCircle

/-- The half-period bit of a point of the unit circle `ℝ / ℤ`: `true` exactly when its
representative in `[0, 1)` lies in `[0, 1/2)`. -/
noncomputable def _root_.UnitAddCircle.halfBit (t : UnitAddCircle) : Bool :=
  decide ((AddCircle.equivIco 1 0 t).val < 2⁻¹)

/-- The half-period bit is `true` exactly when the representative in `[0, 1)` lies below `1/2`. -/
theorem _root_.UnitAddCircle.halfBit_eq_true_iff (t : UnitAddCircle) :
    t.halfBit = true ↔ (AddCircle.equivIco 1 0 t).val < 2⁻¹ := by
  rw [UnitAddCircle.halfBit, decide_eq_true_iff]

/-- The half-period bit of the image of a point of `[0, 1)` records whether it lies below `1/2`. -/
theorem halfBit_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    UnitAddCircle.halfBit x = decide (x < 2⁻¹) := by
  rw [UnitAddCircle.halfBit, AddCircle.equivIco_coe_of_mem (by simpa using hx)]

/-- The half-period bit is measurable. -/
theorem measurable_halfBit : Measurable UnitAddCircle.halfBit := by
  refine measurable_to_bool ?_
  have hm : Measurable fun t : UnitAddCircle ↦ (AddCircle.equivIco 1 0 t : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  simpa [Set.preimage, UnitAddCircle.halfBit_eq_true_iff] using
    measurableSet_lt hm measurable_const

/-- Translation by half a period flips the half-period bit. -/
@[simp]
theorem _root_.UnitAddCircle.halfBit_add_half (t : UnitAddCircle) :
    (t + ((2⁻¹ : ℝ) : UnitAddCircle)).halfBit = !t.halfBit := by
  set x : ℝ := (AddCircle.equivIco 1 0 t).val with hx
  have hmem : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco 1 0 t).property
  have ht : t = (x : UnitAddCircle) := by simp [hx]
  rw [ht, halfBit_coe_of_mem_Ico hmem, ← AddCircle.coe_add]
  rcases lt_or_ge x (2⁻¹) with hlt | hge
  · rw [halfBit_coe_of_mem_Ico ⟨by linarith [hmem.1], by linarith⟩]
    simp [hlt, not_lt.mpr (by linarith [hmem.1] : 2⁻¹ ≤ x + 2⁻¹)]
  · have hcoe : ((x + 2⁻¹ : ℝ) : UnitAddCircle) = ((x - 2⁻¹ : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add_period (1 : ℝ) (x - 2⁻¹)]
      ring_nf
    rw [hcoe, halfBit_coe_of_mem_Ico ⟨by linarith, by linarith [hmem.2]⟩]
    simp [not_lt.mpr hge, (by linarith [hmem.2] : x - 2⁻¹ < 2⁻¹)]

/-- The half-period bit is a fair bit for the Haar probability measure on the unit circle. -/
theorem volume_halfBit_preimage_singleton (b : Bool) :
    volume (UnitAddCircle.halfBit ⁻¹' {b}) = 2⁻¹ := by
  have hflip (b : Bool) :
      volume (UnitAddCircle.halfBit ⁻¹' {b}) = volume (UnitAddCircle.halfBit ⁻¹' {!b}) := by
    rw [← measure_preimage_add_right volume ((2⁻¹ : ℝ) : UnitAddCircle)
      (UnitAddCircle.halfBit ⁻¹' {!b})]
    congr 1
    ext t
    simp
  have hsum := sum_measure_preimage_singleton (μ := volume) (f := UnitAddCircle.halfBit)
    Finset.univ fun b _ ↦ measurable_halfBit (measurableSet_singleton b)
  rw [Fintype.sum_bool, Finset.coe_univ, preimage_univ, measure_univ] at hsum
  have htrue : volume (UnitAddCircle.halfBit ⁻¹' {true}) = 2⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_two]
    nth_rw 2 [hflip true]
    exact hsum
  cases b
  · rw [hflip false]
    exact htrue
  · exact htrue

end UnitAddCircle

/-! ### The Haar probability measure as the volume

Mathlib states its Fourier results on the torus, such as `UnitAddTorus.orthonormal_mFourier`, for
the measure space `instMeasureSpaceUnitAddCircle` on the unit circle, whose volume is the Haar
probability measure `AddCircle.haarAddCircle`, but makes it an instance only locally, as it does
the facts that this volume is a probability measure and an additive Haar measure. Opening the
scope `TauCeti.UnitAddTorus.Haar` makes it the measure space on the unit circle, with those two
facts as instances, and hence gives the product of the Haar probability measures as the volume on
the torus. -/

namespace UnitAddTorus.Haar

attribute [scoped instance 2000] instMeasureSpaceUnitAddCircle

/-- With the scope `TauCeti.UnitAddTorus.Haar` open, the volume on the unit circle is the Haar
probability measure, so it is a probability measure. -/
scoped instance isProbabilityMeasure_volume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- With the scope `TauCeti.UnitAddTorus.Haar` open, the volume on the unit circle is the Haar
probability measure, so it is an additive Haar measure. -/
scoped instance isAddHaarMeasure_volume :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

end UnitAddTorus.Haar

end TauCeti
