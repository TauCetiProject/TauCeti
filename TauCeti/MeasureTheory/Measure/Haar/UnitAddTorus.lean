/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AddCircle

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
* `TauCeti.UnitAddTorus.measurableEmbedding_coe_measurableEquivPiIoc` gives a measurable
  embedding of the torus into the covering space by choosing half-open unit cube representatives.
* `TauCeti.UnitAddTorus.measurePreserving_coe_measurableEquivPiIoc` transports Haar probability
  to Lebesgue measure restricted to the corresponding closed cube.
* `TauCeti.UnitAddTorus.eLpNorm_comp_coe_pi_restrict` identifies the `Lᵖ` seminorm of a periodic
  lift on any closed unit cube with the seminorm on the torus.
* `TauCeti.UnitAddCircle.measurePreserving_coe_Icc` and
  `TauCeti.UnitAddCircle.measurePreserving_equivIoc`: the covering map restricted to the
  fundamental domain `[0, 1]`, and its inverse reading a point of the circle in `(0, 1]`,
  identify Lebesgue measure on `[0, 1]` with the Haar probability measure.
* `TauCeti.UnitAddCircle.measurePreserving_coe_Ioo` and
  `TauCeti.UnitAddCircle.measurePreserving_coe_equivIco_Ioo`: the covering map restricted to any
  open fundamental interval `(a, b)` of length `1`, and the chart reading a circle point in
  `[a, b)`, identify Lebesgue measure on `(a, b)` with the Haar probability measure.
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

/-- The covering map `ℝ → ℝ / ℤ` carries Lebesgue measure on any open fundamental interval
`(a, b)` of length `1` (`b = a + 1`) to the Haar probability measure. -/
theorem measurePreserving_coe_Ioo {a b : ℝ} (hab : b = a + 1) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioo a b))
      AddCircle.haarAddCircle := by
  subst hab
  simpa only [volume_eq_haarAddCircle] using AddCircle.measurePreserving_mk_Ioo (T := 1) a

/-- Reading a point of the unit circle `ℝ / ℤ` in `[a, b)` (`b = a + 1`) carries the Haar
probability measure to Lebesgue measure restricted to the open interval `(a, b)`. -/
theorem measurePreserving_coe_equivIco_Ioo {a b : ℝ} (hab : b = a + 1) :
    MeasurePreserving (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 a θ : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Ioo a b)) := by
  subst hab
  simpa only [volume_eq_haarAddCircle] using
    AddCircle.measurePreserving_coe_equivIco_Ioo (T := 1) a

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

omit [Fintype d] in
private theorem measurableSet_setOf_forall_mem_Ioc [Countable d] (a : d → ℝ) :
    MeasurableSet {x : d → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioc

omit [Fintype d] in
/-- Choosing the representative in `∏ᵢ (aᵢ, aᵢ + 1]` is a measurable embedding. -/
theorem measurableEmbedding_coe_measurableEquivPiIoc [Countable d] (a : d → ℝ) :
    MeasurableEmbedding fun x : UnitAddTorus d ↦ ((measurableEquivPiIoc a x : _) : d → ℝ) :=
  (MeasurableEmbedding.subtypeVal (measurableSet_setOf_forall_mem_Ioc a)).comp
    (measurableEquivPiIoc a).measurableEmbedding

/-- Choosing representatives in `∏ᵢ (aᵢ, aᵢ + 1]` carries the product of Haar probabilities
to Lebesgue measure on the corresponding closed unit cube. -/
theorem measurePreserving_coe_measurableEquivPiIoc (a : d → ℝ) :
    MeasurePreserving (fun x : UnitAddTorus d ↦ ((measurableEquivPiIoc a x : _) : d → ℝ))
      (Measure.pi fun _ ↦ AddCircle.haarAddCircle)
      (volume.restrict (univ.pi fun i ↦ Icc (a i) (a i + 1))) := by
  have heq : {x : d → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} =
      univ.pi fun i ↦ Ioc (a i) (a i + 1) := by ext; simp
  have hae : (univ.pi fun i ↦ Ioc (a i) (a i + 1)) =ᵐ[volume]
      univ.pi fun i ↦ Icc (a i) (a i + 1) := Measure.pi_Ioc_ae_eq_pi_Icc
  rw [← Measure.restrict_congr_set hae, ← heq]
  -- In Mathlib's `measurePreserving_equivPiIoc`, the file-local volume on each
  -- `UnitAddCircle` is `haarAddCircle`, so the product is definitionally the measure above.
  exact (measurePreserving_subtypeVal (measurableSet_setOf_forall_mem_Ioc a)).comp
    (measurePreserving_equivPiIoc a)

-- Simplify before the product of intervals is rewritten as a single interval.
/-- The periodic lift has the same `Lᵖ` seminorm on any closed unit cube as the function
on the torus with Haar probability, even without a.e. strong measurability. -/
@[simp↓]
theorem eLpNorm_comp_coe_pi_restrict {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : UnitAddTorus d → E) (p : ENNReal) (a : d → ℝ) :
    eLpNorm (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) p
      (volume.restrict (univ.pi fun i ↦ Icc (a i) (a i + 1))) = eLpNorm f p volume := by
  rw [volume_eq_pi_haarAddCircle, ← (measurePreserving_coe_measurableEquivPiIoc a).map_eq,
    (measurableEmbedding_coe_measurableEquivPiIoc a).eLpNorm_map_measure]
  simp [Function.comp_def]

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
