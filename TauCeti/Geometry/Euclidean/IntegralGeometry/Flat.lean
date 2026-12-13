/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Motion
import TauCeti.Data.Fintype.Fin

/-!
# The invariant measure on affine flats

An affine `k`-flat of `ℝ^d = EuclideanSpace ℝ (Fin d)` is parametrized as `ϑ (L_k + y)`, where
`L_k` is the span of the first `k` coordinate vectors, `ϑ` is an orthogonal matrix and `y` is a
point of the complementary coordinates `i ≥ k`. The coordinate flat `L_k + y` is
`TauCeti.standardFlat k y`, its rotation by `ϑ` is `TauCeti.affineFlat k ϑ y`, and the **flat
measure** `TauCeti.flatMeasure d k` on the parameters `(ϑ, y)` is the product of the rotation
probability `TauCeti.rotationMeasure d` and Lebesgue measure on the coordinates `i ≥ k`. No
quotient by the stabilizer of a flat is taken: the parameters describe each flat many times, and
the flat measure is a measure on the parameters.

A rigid motion `x ↦ η x + s` carries the flat with parameters `(ϑ, y)` to the flat with
parameters `(η ϑ, y + π((η ϑ)⁻¹ s))`, where `π` keeps the coordinates `i ≥ k`. This map of the
parameters is a left translation in `ϑ` followed by a translation in `y` depending on `ϑ`, so
it preserves the flat measure. Every affine isometry of `ℝ^d` is a rigid motion. The flat
`ϑ (L_k + y)` meets the closed ball of radius `r` about `0` exactly when the Euclidean norm of
`y` is at most `r`; hence the flats meeting the closed unit ball have flat measure `ω_{d-k}`, the
volume of the unit ball of `ℝ^{d-k}`. For `k ≥ d` there are no coordinates `i ≥ k`, every flat
is the whole space, and this value is `ω_0 = 1`.

## Main definitions

* `TauCeti.standardFlat`: the coordinate flat `L_k + y`.
* `TauCeti.affineFlat`: the affine flat `ϑ (L_k + y)`.
* `TauCeti.flatMeasure`: the invariant measure on affine `k`-flats, in the parameters `(ϑ, y)`.

## Main results

* `TauCeti.image_motion_affineFlat`, `TauCeti.image_affineIsometryEquiv_affineFlat`: the image of
  an affine flat under a rigid motion or an affine isometry, in the parameters.
* `TauCeti.measurePreserving_flatMeasure_motion`: a rigid motion acts on the parameters of the
  flats by a map that preserves the flat measure.
* `TauCeti.affineFlat_inter_closedBall_nonempty_iff`: the flat `ϑ (L_k + y)` meets the closed
  ball of radius `r` about `0` if and only if `‖y‖ ≤ r`.
* `TauCeti.flatMeasure_setOf_affineFlat_inter_closedBall_nonempty`: the flats meeting the closed
  unit ball have flat measure `ω_{d-k}`.
* `TauCeti.flatMeasure_spec`: every affine isometry acts on the parameters by a measure-preserving
  map, and the flats meeting the closed unit ball have flat measure `ω_{d-k}`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 13.2.12
  and (13.9), p. 588.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, (6.3.6)–(6.3.7),
  p. 144.
-/

public section

noncomputable section

open MeasureTheory Metric Set Function
open Matrix.UnitaryGroup (toLinearIsometryEquiv)

namespace TauCeti

variable {d k : ℕ}

/-- The **coordinate flat** `L_k + y` of `ℝ^d`: the points whose coordinates `i ≥ k` are the
coordinates `y i` of `y`. -/
def standardFlat (k : ℕ) (y : {i : Fin d // k ≤ i.val} → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i.val = y i}

/-- The coordinate flat `L_k + y` is the set of points whose coordinates `i ≥ k` are those of
`y`. -/
theorem standardFlat_def (k : ℕ) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    standardFlat k y = {x | ∀ i, x.ofLp i.val = y i} :=
  (rfl)

/-- A point lies on the coordinate flat `L_k + y` if and only if its coordinates `i ≥ k` are
those of `y`. -/
@[simp]
theorem mem_standardFlat {y : {i : Fin d // k ≤ i.val} → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ standardFlat k y ↔ ∀ i, x.ofLp i.val = y i := by
  rw [standardFlat_def, mem_ofPred_eq]

/-- Translating the coordinate flat `L_k + y` by a vector `v` gives the coordinate flat through
`y` plus the coordinates `i ≥ k` of `v`. -/
theorem image_add_right_standardFlat (y : {i : Fin d // k ≤ i.val} → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (· + v) '' standardFlat k y = standardFlat k (y + fun i ↦ v.ofLp i.val) := by
  ext x
  simp only [image_add_right, mem_preimage, mem_standardFlat, WithLp.ofLp_add, WithLp.ofLp_neg,
    Pi.add_apply, Pi.neg_apply, add_neg_eq_iff_eq_add]

/-- The **affine flat** `ϑ (L_k + y)` of `ℝ^d`: the image of the coordinate flat `L_k + y` under
the rotation given by the orthogonal matrix `ϑ`. -/
def affineFlat (k : ℕ) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  toLinearIsometryEquiv g '' standardFlat k y

/-- The affine flat `ϑ (L_k + y)` is the image of `L_k + y` under the rotation `ϑ`. -/
theorem affineFlat_def (k : ℕ) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) :
    affineFlat k g y = toLinearIsometryEquiv g '' standardFlat k y :=
  (rfl)

/-- A point lies on the affine flat `ϑ (L_k + y)` if and only if its inverse rotation has
coordinates `y` for `i ≥ k`. -/
@[simp]
theorem mem_affineFlat {g : Matrix.orthogonalGroup (Fin d) ℝ}
    {y : {i : Fin d // k ≤ i.val} → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ affineFlat k g y ↔ ∀ i, ((toLinearIsometryEquiv g).symm x).ofLp i.val = y i := by
  rw [affineFlat_def, LinearIsometryEquiv.image_eq_preimage_symm,
    mem_preimage, mem_standardFlat]

/-- The affine flat with rotation `1` is the coordinate flat. -/
@[simp]
theorem affineFlat_one (y : {i : Fin d // k ≤ i.val} → ℝ) :
    affineFlat k 1 y = standardFlat k y := by
  rw [affineFlat_def, map_one, LinearIsometryEquiv.coe_one, image_id]

/-- A rigid motion `x ↦ η x + s` carries the affine flat with parameters `(ϑ, y)` to the affine
flat with parameters `(η ϑ, y + π((η ϑ)⁻¹ s))`, where `π` keeps the coordinates `i ≥ k`. -/
theorem image_motion_affineFlat (h g : Matrix.orthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    motion h s '' affineFlat k g y =
      affineFlat k (h * g) (y + fun i ↦ ((toLinearIsometryEquiv (h * g)).symm s).ofLp i.val) := by
  have hcomp : motion h s ∘ toLinearIsometryEquiv g =
      toLinearIsometryEquiv (h * g) ∘ (· + (toLinearIsometryEquiv (h * g)).symm s) := by
    ext1 x
    rw [comp_apply, comp_apply, map_add, LinearIsometryEquiv.apply_symm_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, motion_def]
  rw [affineFlat_def, affineFlat_def, ← image_comp, hcomp, image_comp,
    image_add_right_standardFlat]

/-- An affine isometry `f` of `ℝ^d` carries the affine flat with parameters `(ϑ, y)` to the affine
flat with parameters `(A ϑ, y + π((A ϑ)⁻¹ f(0)))`, where `A` is the orthogonal matrix of the linear
part of `f` and `π` keeps the coordinates `i ≥ k`. -/
theorem image_affineIsometryEquiv_affineFlat
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    f '' affineFlat k g y =
      affineFlat k (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv * g)
        (y + fun i ↦ ((toLinearIsometryEquiv
          (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv * g)).symm
            (f 0)).ofLp i.val) := by
  have h := image_motion_affineFlat
    (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv) g (f 0) y
  rwa [motion_ofLinearIsometryEquiv] at h

/-- The coordinate flat `L_k + y` meets the closed ball of radius `r` about `0` if and only if
the Euclidean norm of `y` is at most `r`: the point of the flat nearest to `0` has the
coordinates of `y` for `i ≥ k` and `0` for `i < k`. -/
theorem standardFlat_inter_closedBall_nonempty_iff (y : {i : Fin d // k ≤ i.val} → ℝ) (r : ℝ) :
    (standardFlat k y ∩ closedBall 0 r).Nonempty ↔ ‖WithLp.toLp 2 y‖ ≤ r := by
  have hsplit := fun x : EuclideanSpace ℝ (Fin d) ↦
    Fintype.sum_subtype_add_sum_subtype (fun i : Fin d ↦ k ≤ i.val) fun i ↦ x i ^ 2
  constructor
  · rintro ⟨x, hx, hxr⟩
    rw [mem_closedBall_zero_iff] at hxr
    refine le_trans ?_ hxr
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← hsplit x]
    simp only [← mem_standardFlat.1 hx]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · intro hy
    refine ⟨WithLp.toLp 2 fun j ↦ if hj : k ≤ j.val then y ⟨j, hj⟩ else 0,
      mem_standardFlat.2 fun i ↦ by rw [WithLp.ofLp_toLp, dite_eq_left i.property],
      mem_closedBall_zero_iff.2 (le_trans (le_of_eq ?_) hy)⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← hsplit]
    refine (add_eq_left.2 (Finset.sum_eq_zero fun i _ ↦ ?_)).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [WithLp.ofLp_toLp, dite_eq_right i.property, sq, zero_mul]
    · rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, dite_eq_left i.property]

/-- The affine flat `ϑ (L_k + y)` meets the closed ball of radius `r` about `0` if and only if the
Euclidean norm of `y` is at most `r`. -/
theorem affineFlat_inter_closedBall_nonempty_iff (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) (r : ℝ) :
    (affineFlat k g y ∩ closedBall 0 r).Nonempty ↔ ‖WithLp.toLp 2 y‖ ≤ r := by
  rw [affineFlat_def, image_inter_nonempty_iff, LinearIsometryEquiv.preimage_closedBall,
    map_zero]
  exact standardFlat_inter_closedBall_nonempty_iff y r

/-- The **invariant measure on affine `k`-flats** of `ℝ^d`, in the parameters `(ϑ, y)` of the flat
`ϑ (L_k + y)`: the product of the rotation probability on `O(d)` and Lebesgue measure on the
coordinates `i ≥ k`. -/
def flatMeasure (d k : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) :=
  (rotationMeasure d).prod volume

/-- The flat measure is the product of the rotation probability and Lebesgue measure. -/
theorem flatMeasure_def (d k : ℕ) : flatMeasure d k = (rotationMeasure d).prod volume :=
  (rfl)

instance instSigmaFiniteFlatMeasure (d k : ℕ) : SigmaFinite (flatMeasure d k) := by
  rw [flatMeasure_def]
  infer_instance

/-- The flat measure of a product set is the product of the measures of its factors. -/
@[simp]
theorem flatMeasure_prod (S : Set (Matrix.orthogonalGroup (Fin d) ℝ))
    (A : Set ({i : Fin d // k ≤ i.val} → ℝ)) :
    flatMeasure d k (S ×ˢ A) = rotationMeasure d S * volume A := by
  rw [flatMeasure_def, Measure.prod_prod]

/-- A rigid motion `x ↦ η x + s` acts on the parameters of the affine `k`-flats by
`(ϑ, y) ↦ (η ϑ, y + π((η ϑ)⁻¹ s))` (`TauCeti.image_motion_affineFlat`), and this map preserves
the flat measure. -/
theorem measurePreserving_flatMeasure_motion (h : Matrix.orthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ) ↦
      (h * p.1, p.2 + fun i ↦ ((toLinearIsometryEquiv (h * p.1)).symm s).ofLp i.val))
      (flatMeasure d k) (flatMeasure d k) := by
  have hc : Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      fun i : {i : Fin d // k ≤ i.val} ↦ ((toLinearIsometryEquiv (h * g)).symm s).ofLp i.val := by
    have h1 := (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv (ι := Fin d)
      (𝕜 := ℝ)).clm_apply (continuous_const (y := s))
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      at h1
    have h2 := h1.comp (f := fun g ↦ (h * g)⁻¹) (continuous_const.mul continuous_id).inv
    simp only [Function.comp_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply] at h2
    exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.val).comp h2
  have hm : Measurable (uncurry fun (g : Matrix.orthogonalGroup (Fin d) ℝ)
      (y : {i : Fin d // k ≤ i.val} → ℝ) ↦
        y + fun i ↦ ((toLinearIsometryEquiv (h * g)).symm s).ofLp i.val) :=
    measurable_snd.add (hc.measurable.comp measurable_fst)
  exact (measurePreserving_mul_left (rotationMeasure d) h).skew_product hm
    (ae_of_all _ fun _ ↦ (measurePreserving_add_right volume _).map_eq)

/-- The affine `k`-flats of `ℝ^d` that meet the closed unit ball have flat measure `ω_{d-k}`, the
volume of the unit ball of `ℝ^{d-k}`; for `k ≥ d` this is `ω_0 = 1`. -/
theorem flatMeasure_setOf_affineFlat_inter_closedBall_nonempty (d k : ℕ) :
    flatMeasure d k {p | (affineFlat k p.1 p.2 ∩ closedBall 0 1).Nonempty} =
      unitBallVolume (d - k) := by
  have hset : {p : Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ) |
      (affineFlat k p.1 p.2 ∩ closedBall 0 1).Nonempty} =
        univ ×ˢ (WithLp.toLp 2 ⁻¹' closedBall 0 1) := by
    ext p
    rw [mem_ofPred_eq, affineFlat_inter_closedBall_nonempty_iff, mem_prod,
      and_iff_right (mem_univ _), mem_preimage, mem_closedBall_zero_iff]
  have hcard : Fintype.card {i : Fin d // k ≤ i.val} = d - k := by
    rw [Fintype.card_subtype, Fin.card_filter_le_val]
  rw [hset, flatMeasure_prod, measure_univ, one_mul,
    (PiLp.volume_preserving_toLp _).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    volume_closedBall_eq_unitBallVolume_mul _ zero_le_one, ENNReal.ofReal_one, one_pow, mul_one,
    finrank_euclideanSpace, hcard]

/-- **The flat measure.** Every affine isometry `f` of `ℝ^d` acts on the parameters `(ϑ, y)` of
the affine `k`-flats by a map `T` that preserves the flat measure and satisfies
`affineFlat (T p) = f '' affineFlat p`, and the affine `k`-flats meeting the closed unit ball have
flat measure `ω_{d-k}`, the volume of the unit ball of `ℝ^{d-k}`. -/
theorem flatMeasure_spec (d k : ℕ) :
    (∀ f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), ∃ T,
      MeasurePreserving T (flatMeasure d k) (flatMeasure d k) ∧
        ∀ p, affineFlat k (T p).1 (T p).2 = f '' affineFlat k p.1 p.2) ∧
      flatMeasure d k {p | (affineFlat k p.1 p.2 ∩ closedBall 0 1).Nonempty} =
        unitBallVolume (d - k) :=
  ⟨fun f ↦ ⟨_, measurePreserving_flatMeasure_motion _ (f 0),
    fun p ↦ (image_affineIsometryEquiv_affineFlat f p.1 p.2).symm⟩,
    flatMeasure_setOf_affineFlat_inter_closedBall_nonempty d k⟩

end TauCeti
