/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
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
* `TauCeti.UnitAddCircle.haarAddCircle_eq_volume`: on the unit circle the Haar probability
  measure is the volume.
* `TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`: the volume on the unit torus is the product of
  the Haar probability measures on its circle factors.
* `TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume`: the Fourier coefficients on the unit
  torus are integrals for the volume.
* `TauCeti.UnitAddCircle.map_coe_restrict_Ioc` and `TauCeti.UnitAddTorus.map_coe_restrict_pi_Ioc`:
  an interval of length `n` covers the circle evenly, and a cube of side `n` the torus: Lebesgue
  measure on it, pushed forward, is `n`, or `nᵈ`, times the Haar probability measure.
* `TauCeti.UnitAddTorus.map_coe_smul_restrict_pi_Ioc_le`: Lebesgue measure restricted to
  `(-A, A]ᵈ`, pushed forward by dilation by `R ≥ 1` followed by torus projection, is at most
  `(4A)ᵈ` times Haar probability.
* `TauCeti.UnitAddCircle.volume_eq_haarAddCircle`: the volume on the unit circle is the Haar
  probability measure.
* `TauCeti.UnitAddCircle.measurePreserving_coe_Icc` and
  `TauCeti.UnitAddCircle.measurePreserving_equivIoc`: the covering map restricted to the
  fundamental domain `[0, 1]`, and its inverse reading a point of the circle in `(0, 1]`,
  identify Lebesgue measure on `[0, 1]` with the Haar probability measure.
* `open scoped TauCeti.UnitAddTorus.Haar` makes the Haar probability measure the volume on the
  unit circle, as in Mathlib's own proofs, so that results such as
  `UnitAddTorus.orthonormal_mFourier` apply to `volume` directly;
  `TauCeti.UnitAddTorus.Haar.isProbabilityMeasure_volume` records that this volume is a
  probability measure.
-/

public section

open MeasureTheory Set UnitAddTorus
open scoped NNReal ENNReal

namespace TauCeti

/-- The volume on the unit circle `ℝ / ℤ` is a probability measure. -/
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

namespace UnitAddCircle

/-- On the unit circle `ℝ / ℤ`, of length one, the Haar probability measure is the volume. -/
theorem haarAddCircle_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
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
      ← haarAddCircle_eq_volume]
    push_cast
    rw [add_smul, one_smul]

/-- The volume on the unit circle `ℝ / ℤ` is the Haar probability measure. -/
theorem volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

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

private theorem dilation_cube_coefficient_le (A : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (R⁻¹ ^ Fintype.card d) *
      ((2 * A * ⌈R⌉₊ : ℕ) : ℝ≥0∞) ^ Fintype.card d ≤
      ENNReal.ofReal ((4 * (A : ℝ)) ^ Fintype.card d) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have hn : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  push_cast
  rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
  nlinarith [Nat.cast_nonneg (α := ℝ) A]

/-- Lebesgue measure restricted to the original fixed cube, pushed forward by dilation
by a factor at least one followed by projection onto the unit torus, is bounded by a fixed
multiple of Haar probability independently of the dilation factor. This bound permits localization
of measurable periodic functions. -/
theorem map_coe_smul_restrict_pi_Ioc_le (A : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ((volume : Measure (d → ℝ)).restrict (univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)).map
        (fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)) ≤
      ENNReal.ofReal ((4 * (A : ℝ)) ^ Fintype.card d) • (volume : Measure (UnitAddTorus d)) := by
  let n : ℕ := ⌈R⌉₊
  let S : Set (d → ℝ) := univ.pi fun _ ↦ Ioc (-(A : ℝ) * n) (-(A : ℝ) * n + (2 * A * n : ℕ))
  let e : (d → ℝ) ≃L[ℝ] (d → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 R (by linarith))
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ (x i : UnitAddCircle)
  have he (x : d → ℝ) (i : d) : e x i = R * x i := by
    simp [e, Pi.smul_apply, smul_eq_mul]
  have hq : Measurable q := by fun_prop
  have hsub : (univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A) ⊆ e ⁻¹' S := by
    intro x hx
    simp only [mem_preimage, S, mem_univ_pi, he, mem_Ioc] at *
    have hn : R ≤ (n : ℝ) := Nat.le_ceil R
    intro i
    have hi := hx i
    have hA := Nat.cast_nonneg (α := ℝ) A
    have hl : -(A : ℝ) * n ≤ R * (-(A : ℝ)) := by nlinarith [hA]
    have hu : R * (A : ℝ) ≤ (A : ℝ) * n := by nlinarith
    push_cast
    constructor
    · exact hl.trans_lt (mul_lt_mul_of_pos_left hi.1 (by linarith))
    · nlinarith [hu, mul_le_mul_of_nonneg_left hi.2 (by linarith : 0 ≤ R)]
  have hem : MeasurableEmbedding (e : (d → ℝ) → (d → ℝ)) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.measurableEmbedding
  have hecoe : (e : (d → ℝ) → (d → ℝ)) = fun x ↦ R • x := by
    ext x i
    simpa only [Pi.smul_apply, smul_eq_mul] using he x i
  have hdilate : ((volume : Measure (d → ℝ)).restrict (e ⁻¹' S)).map e =
      ENNReal.ofReal (R⁻¹ ^ Fintype.card d) • volume.restrict S := by
    rw [← hem.restrict_map, hecoe, Measure.map_addHaar_smul volume (by linarith : R ≠ 0)]
    simp [abs_of_pos (by linarith : 0 < R), inv_pow]
  have hcube : ((volume : Measure (d → ℝ)).restrict S).map q =
      ((2 * A * n : ℕ) : ℝ≥0∞) ^ Fintype.card d • (volume : Measure (UnitAddTorus d)) := by
    simpa only [q, S, ← volume_eq_pi_haarAddCircle, ← Measure.coe_nnreal_smul,
      ENNReal.coe_pow, ENNReal.coe_natCast] using
      map_coe_restrict_pi_Ioc (fun _ : d ↦ -(A : ℝ) * n) (2 * A * n)
  -- Dilation contributes R⁻ᵈ; the covering cube contributes (2An)ᵈ.
  have hmap : ((volume : Measure (d → ℝ)).restrict (e ⁻¹' S)).map (q ∘ e) =
      ENNReal.ofReal (R⁻¹ ^ Fintype.card d) •
        ((2 * A * n : ℕ) : ℝ≥0∞) ^ Fintype.card d • (volume : Measure (UnitAddTorus d)) := by
    rw [← Measure.map_map hq e.continuous.measurable, hdilate,
      Measure.map_smul _ hq.aemeasurable, hcube]
  have hcoef := dilation_cube_coefficient_le (d := d) A hR
  have hproj : (fun (x : d → ℝ) i ↦ ((R * x i : ℝ) : UnitAddCircle)) = q ∘ e :=
    funext fun x ↦ funext fun i ↦ congrArg (fun t : ℝ ↦ (t : UnitAddCircle)) (he x i).symm
  rw [hproj]
  refine (Measure.map_mono (Measure.restrict_mono hsub le_rfl)
    (hq.comp e.continuous.measurable)).trans ?_
  rw [hmap, smul_smul]
  apply Measure.le_iff.mpr
  intro s _
  simpa only [smul_apply, smul_eq_mul] using mul_le_mul_left hcoef (volume s)

end UnitAddTorus

/-! ### The Haar probability measure as the volume

Mathlib states its Fourier results on the torus, such as `UnitAddTorus.orthonormal_mFourier`, for
the measure space `instMeasureSpaceUnitAddCircle` on the unit circle, whose volume is the Haar
probability measure `AddCircle.haarAddCircle`, but makes it an instance only locally. Opening the
scope `TauCeti.UnitAddTorus.Haar` makes it the measure space on the unit circle, and hence gives
the product of the Haar probability measures as the volume on the torus. -/

namespace UnitAddTorus.Haar

attribute [scoped instance 2000] instMeasureSpaceUnitAddCircle

/-- With the scope `TauCeti.UnitAddTorus.Haar` open, the volume on the unit circle is the Haar
probability measure, so it is a probability measure. -/
scoped instance isProbabilityMeasure_volume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

end UnitAddTorus.Haar

end TauCeti
