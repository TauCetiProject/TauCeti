/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import Mathlib.RingTheory.Complex
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
public import TauCeti.RingTheory.NormTrace.Pi
public import TauCeti.RingTheory.NormTrace.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.RingTheory.Norm.NonZeroDivisors

/-!
# The volume scaling of multiplication on the mixed space

Multiplication by a fixed point `c` of the mixed space is an `ℝ`-linear endomorphism whose
determinant is the `ℝ`-algebra norm of `c`, so it scales Lebesgue measure by the absolute value
of that norm.  The norm is computed here as one factor per real place and one `Complex.normSq`
per complex place. This algebra-norm calculation holds for any field with finitely many infinite
places. For a number field, its absolute value is `mixedEmbedding.norm c`.

Specialising to the image of a unit, which has mixed norm one, gives that the unit action on the
mixed space leaves the volume of every set unchanged.

## Main results

* `NumberField.mixedEmbedding.algebraNorm_apply`: the `ℝ`-algebra norm of `c`, as a product over
  the places;
* `NumberField.mixedEmbedding.abs_algebraNorm`: the absolute value of that norm is
  `mixedEmbedding.norm c`;
* `NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero`: `c` is a unit exactly when
  `mixedEmbedding.norm c` is nonzero;
* `NumberField.mixedEmbedding.abs_det_changeOfVariables`: the absolute value of the real
  determinant of the `mixedSpace K`-linear change of variables `z ↦ ∑ i, z i • b i` of
  `ι → mixedSpace K`, for any family `b` of vectors of `ι → K`, is `|N (det b)|`;
* `NumberField.mixedEmbedding.volume_image_mul_left`: multiplication by `c` scales volume by
  `mixedEmbedding.norm c`;
* `NumberField.mixedEmbedding.volume_preimage_mul_left`: taking the preimage under multiplication
  by `c` of nonzero norm scales volume by `(mixedEmbedding.norm c)⁻¹`;
* `NumberField.mixedEmbedding.mixedSpace.map_volume_mul_left`: the corresponding pushforward
  of volume for a multiplier of nonzero algebra norm;
* `NumberField.mixedEmbedding.integral_comp_mul_left`: the corresponding change of variables
  `∫ g (c * x) = (mixedEmbedding.norm c)⁻¹ • ∫ g` in an integral;
* `MeasureTheory.SMulInvariantMeasure (𝓞 K)ˣ (mixedSpace K) volume`: the unit action preserves
  volume, so Mathlib's `measure_smul` and `measure_preimage_smul` apply.
-/

public section

open MeasureTheory NumberField NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]

open scoped Classical in
/-- **The `ℝ`-algebra norm of a point of the mixed space.**  Each real coordinate contributes
its own factor and each complex coordinate contributes the norm of multiplication by a complex
number, namely `Complex.normSq`. -/
theorem algebraNorm_apply [Fintype (InfinitePlace K)] (c : mixedSpace K) :
    Algebra.norm ℝ c = (∏ w, c.1 w) * ∏ w, Complex.normSq (c.2 w) := by
  simp [TauCeti.Algebra.norm_prod, TauCeti.Algebra.norm_pi, Algebra.norm_complex_apply]

variable [NumberField K]

/-- **The absolute `ℝ`-algebra norm of `c` is the mixed norm of `c`.**  Reach for this rather
than `algebraNorm_apply` when the norm feeds a measure-scaling lemma such as
`Measure.addHaar_image_linearMap`, which asks for the absolute value. -/
theorem abs_algebraNorm (c : mixedSpace K) : |Algebra.norm ℝ c| = mixedEmbedding.norm c := by
  -- Both sides are the same product of local absolute values: a real place contributes `|c.1 w|`,
  -- a complex place `Complex.normSq (c.2 w) = ‖c.2 w‖ ^ 2`.
  classical
  rw [algebraNorm_apply, abs_mul, Finset.abs_prod, Finset.abs_prod,
    mixedEmbedding.norm_eq_prod_mul_prod]
  simp [Complex.normSq_eq_norm_sq]

/-- A point of the mixed space is a unit exactly when its mixed norm is nonzero. -/
theorem isUnit_iff_norm_ne_zero {c : mixedSpace K} : IsUnit c ↔ mixedEmbedding.norm c ≠ 0 := by
  rw [← Algebra.isUnit_norm_iff (R := ℝ), isUnit_iff_ne_zero, ← abs_ne_zero, abs_algebraNorm]

open scoped Classical in
/-- **Multiplication by `c` scales volume by the mixed norm of `c`.**  The set `A` is arbitrary,
so there is no measurability hypothesis to discharge.  Its specialisation to the action of a
unit, where the factor is one, is the `SMulInvariantMeasure` instance below. -/
theorem volume_image_mul_left (c : mixedSpace K) (A : Set (mixedSpace K)) :
    volume ((c * ·) '' A) = ENNReal.ofReal (mixedEmbedding.norm c) * volume A := by
  have h : (c * ·) = ⇑(Algebra.lmul ℝ (mixedSpace K) c) := funext fun _ ↦ by simp
  rw [h, Measure.addHaar_image_linearMap, ← Algebra.norm_apply, abs_algebraNorm]

open scoped Classical in
/-- **The preimage of a set under multiplication by `c`** of nonzero mixed norm has the volume of
the set divided by the mixed norm of `c`. The set `A` is arbitrary, as in
`volume_image_mul_left`. -/
theorem volume_preimage_mul_left {c : mixedSpace K} (hc : mixedEmbedding.norm c ≠ 0)
    (A : Set (mixedSpace K)) :
    volume ((c * ·) ⁻¹' A) = ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ * volume A := by
  have h : (c * ·) = ⇑(Algebra.lmul ℝ (mixedSpace K) c) := funext fun _ ↦ by simp
  rw [← abs_algebraNorm, abs_ne_zero] at hc
  rw [h, Measure.addHaar_preimage_linearMap _ (by rwa [← Algebra.norm_apply]),
    ← Algebra.norm_apply, abs_inv, abs_algebraNorm]

open scoped Classical in
/-- Left multiplication by `c` of nonzero algebra norm pushes volume on the mixed space
forward to volume scaled by the reciprocal of the mixed norm of `c`. -/
theorem mixedSpace.map_volume_mul_left (c : mixedSpace K) (hc : Algebra.norm ℝ c ≠ 0) :
    (volume : Measure (mixedSpace K)).map (c * ·) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (f := Algebra.lmul ℝ (mixedSpace K) c) (by rwa [← Algebra.norm_apply])
  have hmul : ⇑(Algebra.lmul ℝ (mixedSpace K) c) = (c * ·) := funext fun _ ↦ by simp
  rwa [← Algebra.norm_apply, abs_inv, abs_algebraNorm, hmul] at h

open scoped Classical in
/-- **Change of variables for multiplication on the mixed space.** The substitution `x ↦ c * x`
divides an integral over the mixed space by `mixedEmbedding.norm c`; if that norm is `0`, both
sides are `0`. No integrability or measurability hypothesis on `g` is needed. -/
theorem integral_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : mixedSpace K → E) (c : mixedSpace K) :
    ∫ x, g (c * x) = (mixedEmbedding.norm c)⁻¹ • ∫ x, g x := by
  have h := Measure.integral_comp_linearMap volume g (Algebra.lmul ℝ (mixedSpace K) c)
  have hc : ⇑(Algebra.lmul ℝ (mixedSpace K) c) = (c * ·) := funext fun _ ↦ by simp
  rwa [hc, ← Algebra.norm_apply, abs_algebraNorm] at h

open scoped Classical in
/-- **The unit action preserves volume.**  With it, `measure_smul` and `measure_preimage_smul`
are the volume equations for `u • A` and `(u • ·) ⁻¹' A`, and `measurePreserving_smul` and the
`IsFundamentalDomain` lemmas apply to the unit action.  For a general multiplier `c`, where the
factor is `mixedEmbedding.norm c`, use `volume_image_mul_left`. -/
instance : SMulInvariantMeasure (𝓞 K)ˣ (mixedSpace K) volume :=
  -- A unit has mixed norm one, so the factor `volume_image_mul_left` supplies is one.
  have h (v : (𝓞 K)ˣ) (A : Set (mixedSpace K)) : volume (v • A) = volume A := by
    simp [← Set.image_smul, volume_image_mul_left]
  -- The preimage under `u` is the image under `u⁻¹`.
  ⟨fun u s _ ↦ by rw [Set.preimage_smul, h]⟩

open scoped Classical in
/-- The absolute value of the real determinant of the change of variables `z ↦ ∑ i, z i • b i` of
`ι → mixedSpace K` is the absolute value of the algebra norm of `det b`. -/
theorem abs_det_changeOfVariables {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ι → K) :
    |LinearMap.det
      ((Matrix.toLin' (Matrix.of fun j i ↦ mixedEmbedding K (b i j))).restrictScalars ℝ)| =
      |(Algebra.norm ℚ (Matrix.of b).det : ℝ)| := by
  have hA : (Matrix.of fun j i ↦ mixedEmbedding K (b i j)) =
      ((Matrix.of b).map (mixedEmbedding K)).transpose := rfl
  rw [LinearMap.det_restrictScalars, Matrix.toLin'_apply', Matrix.det_mulVecLin, hA,
    Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, abs_algebraNorm,
    norm_eq_norm]
  simp

end NumberField.mixedEmbedding
