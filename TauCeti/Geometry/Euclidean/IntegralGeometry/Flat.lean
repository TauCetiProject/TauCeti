/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Grassmannian
public import TauCeti.Geometry.Euclidean.IntegralGeometry.Motion
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Fintype.Fin
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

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

The direction of the flat `ϑ (L_k + y)` is the rotated coordinate subspace `ϑ L_k`
(`TauCeti.rotateSubspace`), so two flats that are translates of each other have the same rotated
coordinate subspace. For fixed `ϑ`, `y` and `ϑ'`, the offsets `y'` for which `ϑ (L_k + y)` and
`ϑ' (L_k + y')` meet lie in an affine subspace whose direction is an image of `ϑ L_k`, of dimension
at most `k`; for `2k < d` this is less than the dimension `d - k` of the offsets, so these offsets
form a Lebesgue null set. These facts give the general position of Poisson flat processes.

## Main definitions

* `TauCeti.standardFlat`: the coordinate flat `L_k + y`.
* `TauCeti.affineFlat`: the affine flat `ϑ (L_k + y)`.
* `TauCeti.flatMeasure`: the invariant measure on affine `k`-flats, in the parameters `(ϑ, y)`.

## Main results

* `TauCeti.image_motion_affineFlat`, `AffineIsometryEquiv.image_affineFlat`: the image of
  an affine flat under a rigid motion or an affine isometry, in the parameters.
* `TauCeti.measurePreserving_flatMeasure_motion`: a rigid motion acts on the parameters of the
  flats by a map that preserves the flat measure.
* `TauCeti.affineFlat_inter_closedBall_nonempty_iff`: the flat `ϑ (L_k + y)` meets the closed
  ball of radius `r` about `0` if and only if `‖y‖ ≤ r`.
* `TauCeti.flatMeasure_setOf_affineFlat_inter_closedBall_nonempty`: the flats meeting the closed
  unit ball have flat measure `ω_{d-k}`.
* `TauCeti.flatMeasure_spec`: every affine isometry acts on the parameters by a measure-preserving
  map, and the flats meeting the closed unit ball have flat measure `ω_{d-k}`.
* `TauCeti.sub_mem_rotateSubspace_coordSubspace_iff`: the direction of `ϑ (L_k + y)` is `ϑ L_k`.
* `TauCeti.rotateSubspace_coordSubspace_eq_of_image_add_affineFlat`: flats that are translates of
  each other have the same direction.
* `TauCeti.measurableSet_setOf_affineFlat_inter_nonempty`: the pairs of parameters whose flats meet
  form a measurable set.
* `TauCeti.volume_setOf_affineFlat_inter_nonempty`: for `2k < d`, the offsets of the flats with a
  given rotation that meet a fixed flat form a Lebesgue null set.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 13.2.12
  and (13.9), p. 588.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, (6.3.6)–(6.3.7),
  p. 144.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Function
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

/-- For `k ≥ d` the coordinate flat imposes no constraints. -/
@[simp]
theorem standardFlat_eq_univ (hk : d ≤ k) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    standardFlat k y = univ :=
  eq_univ_of_forall fun _ ↦ mem_standardFlat.2 fun i ↦ absurd i.property (by lia)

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

/-- For `k ≥ d` there are no coordinates `i ≥ k`, and every flat is the whole space. -/
@[simp]
theorem affineFlat_eq_univ (hk : d ≤ k) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) : affineFlat k g y = univ := by
  rw [affineFlat_def, standardFlat_eq_univ hk, image_univ,
    (toLinearIsometryEquiv g).surjective.range_eq]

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
theorem _root_.AffineIsometryEquiv.image_affineFlat
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    f '' affineFlat k g y =
      affineFlat k (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv * g)
        (y + fun i ↦ ((toLinearIsometryEquiv
          (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv * g)).symm
            (f 0)).ofLp i.val) := by
  have h := image_motion_affineFlat
    (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv) g (f 0) y
  rwa [f.motion_ofLinearIsometryEquiv] at h

/-- The coordinate flat `L_k + y` meets the closed ball of radius `r` about `0` if and only if
the Euclidean norm of `y` is at most `r`: the point of the flat nearest to `0` has the
coordinates of `y` for `i ≥ k` and `0` for `i < k`. -/
theorem standardFlat_inter_closedBall_nonempty_iff (y : {i : Fin d // k ≤ i.val} → ℝ) (r : ℝ) :
    (standardFlat k y ∩ closedBall 0 r).Nonempty ↔ ‖WithLp.toLp 2 y‖ ≤ r := by
  have hmem (x : EuclideanSpace ℝ (Fin d)) : x ∈ standardFlat k y ↔
      (EuclideanSpace.sumComplEquivProd ℝ (fun i : Fin d ↦ k ≤ i.val) x).1 = WithLp.toLp 2 y := by
    simp only [mem_standardFlat, PiLp.ext_iff, EuclideanSpace.sumComplEquivProd_apply_fst]
  have hsplit := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
    (𝕜 := ℝ) (p := fun i : Fin d ↦ k ≤ i.val)
  constructor
  · rintro ⟨x, hx, hxr⟩
    refine le_trans ?_ (mem_closedBall_zero_iff.1 hxr)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hsplit x, ← (hmem x).1 hx]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro hy
    refine ⟨(EuclideanSpace.sumComplEquivProd ℝ (fun i : Fin d ↦ k ≤ i.val)).symm
      (WithLp.toLp 2 y, 0), (hmem _).2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · rw [ContinuousLinearEquiv.apply_symm_apply]
    · refine le_trans (le_of_eq ?_) hy
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hsplit]
      simp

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
    have hrot := (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_apply s).comp
      (f := fun g ↦ (h * g)⁻¹) (continuous_const.mul continuous_id).inv
    simp only [Function.comp_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply] at hrot
    exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.val).comp hrot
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
    simp [affineFlat_inter_closedBall_nonempty_iff]
  have hcard : Fintype.card {i : Fin d // k ≤ i.val} = d - k := by
    rw [Fintype.card_subtype, Fin.card_filter_le_val]
  rw [hset, flatMeasure_prod,
    (PiLp.volume_preserving_toLp _).measure_preimage measurableSet_closedBall.nullMeasurableSet]
  simp [volume_closedBall_eq_unitBallVolume_mul, hcard]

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
    fun p ↦ (f.image_affineFlat p.1 p.2).symm⟩,
    flatMeasure_setOf_affineFlat_inter_closedBall_nonempty d k⟩

/-! ### Directions and intersections of flats -/

/-- Every affine flat is nonempty. -/
theorem affineFlat_nonempty (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) : (affineFlat k g y).Nonempty := by
  refine ⟨toLinearIsometryEquiv g (WithLp.toLp 2 fun i ↦ if h : k ≤ i.val then y ⟨i, h⟩ else 0),
    ?_⟩
  rw [mem_affineFlat, LinearIsometryEquiv.symm_apply_apply]
  intro i
  simp [i.property]

/-- The direction of the affine flat `ϑ (L_k + y)` is the rotated coordinate subspace `ϑ L_k`:
for a point `x` of the flat, `x'` lies on the flat exactly when `x' - x` lies in `ϑ L_k`. -/
theorem sub_mem_rotateSubspace_coordSubspace_iff {g : Matrix.orthogonalGroup (Fin d) ℝ}
    {y : {i : Fin d // k ≤ i.val} → ℝ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ affineFlat k g y) :
    x' - x ∈ (rotateSubspace g (coordSubspace d k)).toSubmodule ↔ x' ∈ affineFlat k g y := by
  rw [mem_affineFlat] at hx
  simp only [mem_rotateSubspace_iff, mem_coordSubspace_iff, mem_affineFlat, map_sub,
    PiLp.sub_apply]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [← hx i, ← sub_eq_zero]
    exact h i i.property
  · rw [h ⟨i, hi⟩, hx ⟨i, hi⟩, sub_self]

/-- Two affine flats that are translates of each other have the same direction: if
`ϑ (L_k + y) + x = ϑ' (L_k + y')`, then `ϑ L_k = ϑ' L_k`. -/
theorem rotateSubspace_coordSubspace_eq_of_image_add_affineFlat
    {g g' : Matrix.orthogonalGroup (Fin d) ℝ} {y y' : {i : Fin d // k ≤ i.val} → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : (· + x) '' affineFlat k g y = affineFlat k g' y') :
    rotateSubspace g (coordSubspace d k) = rotateSubspace g' (coordSubspace d k) := by
  obtain ⟨z, hz⟩ := affineFlat_nonempty (k := k) g y
  rw [image_add_right] at h
  -- A point `w` lies on the first flat exactly when `w + x` lies on the second.
  have hmem (w : EuclideanSpace ℝ (Fin d)) : w ∈ affineFlat k g y ↔ w + x ∈ affineFlat k g' y' := by
    rw [← h, mem_preimage, add_neg_cancel_right]
  have hzx := (hmem z).1 hz
  ext v
  calc v ∈ (rotateSubspace g (coordSubspace d k)).toSubmodule
      ↔ z + v ∈ affineFlat k g y := by
        rw [← sub_mem_rotateSubspace_coordSubspace_iff hz, add_sub_cancel_left]
    _ ↔ z + v + x ∈ affineFlat k g' y' := hmem _
    _ ↔ v ∈ (rotateSubspace g' (coordSubspace d k)).toSubmodule := by
        rw [← sub_mem_rotateSubspace_coordSubspace_iff hzx, add_right_comm, add_sub_cancel_left]

/-- The pairs of parameters whose affine `k`-flats meet form a measurable set. -/
theorem measurableSet_setOf_affineFlat_inter_nonempty :
    MeasurableSet {p : (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) ×
      (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) |
        (affineFlat k p.1.1 p.1.2 ∩ affineFlat k p.2.1 p.2.2).Nonempty} := by
  -- `P` is the parameter space of the flats.
  let P := Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)
  -- Membership `x ∈ ϑ (L_k + y)` is a closed condition on `(ϑ, y, x)`.
  have hclosed : IsClosed {q : P × EuclideanSpace ℝ (Fin d) | q.2 ∈ affineFlat k q.1.1 q.1.2} := by
    have h : Continuous fun q : P × EuclideanSpace ℝ (Fin d) ↦
        (toLinearIsometryEquiv q.1.1).symm q.2 := by
      simpa using ((Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_symm (ι := Fin d)
        (𝕜 := ℝ)).comp continuous_fst.fst).clm_apply continuous_snd
    simp only [mem_affineFlat, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq ((PiLp.continuous_apply 2 _ i.val).comp h)
      ((continuous_apply i).comp continuous_fst.snd)
  have hset : {p : P × P | (affineFlat k p.1.1 p.1.2 ∩ affineFlat k p.2.1 p.2.2).Nonempty} =
      ⋃ n : ℕ, Prod.fst '' {q : (P × P) × closedBall (0 : EuclideanSpace ℝ (Fin d)) n |
        (q.2 : EuclideanSpace ℝ (Fin d)) ∈ affineFlat k q.1.1.1 q.1.1.2 ∧
          (q.2 : EuclideanSpace ℝ (Fin d)) ∈ affineFlat k q.1.2.1 q.1.2.2} := by
    ext p
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.2 ⟨n, (p, ⟨x, mem_closedBall_zero_iff.2 hn⟩), hx, rfl⟩
    · obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨q.2, hq⟩
  rw [hset]
  refine MeasurableSet.iUnion fun n ↦ IsClosed.measurableSet ?_
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hval : Continuous fun q : (P × P) × closedBall (0 : EuclideanSpace ℝ (Fin d)) n ↦
      (q.2 : EuclideanSpace ℝ (Fin d)) := continuous_subtypeVal.comp continuous_snd
  exact isClosedMap_fst_of_compactSpace _ ((hclosed.preimage (continuous_fst.fst.prodMk hval)).inter
    (hclosed.preimage (continuous_fst.snd.prodMk hval)))

/-- For `2k < d`, the affine `k`-flats `ϑ' (L_k + y')` that meet a fixed affine `k`-flat
`ϑ (L_k + y)` have offsets `y'` of Lebesgue measure zero, whatever the rotation `ϑ'`. -/
theorem volume_setOf_affineFlat_inter_nonempty (hk : 2 * k < d)
    (g g' : Matrix.orthogonalGroup (Fin d) ℝ) (y : {i : Fin d // k ≤ i.val} → ℝ) :
    volume {y' : {i : Fin d // k ≤ i.val} → ℝ |
      (affineFlat k g y ∩ affineFlat k g' y').Nonempty} = 0 := by
  rcases eq_empty_or_nonempty {y' : {i : Fin d // k ≤ i.val} → ℝ |
      (affineFlat k g y ∩ affineFlat k g' y').Nonempty} with hS | ⟨y₀, x₀, hx₀, hx₀'⟩
  · rw [hS, measure_empty]
  -- The offset `y'` of a flat through a point `x` of `ϑ (L_k + y)` is the image of `x` under
  -- `Φ`, and two such points differ by a vector of `ϑ L_k`, a space of dimension `k`.
  let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ({i : Fin d // k ≤ i.val} → ℝ) :=
    (LinearMap.pi fun i ↦ EuclideanSpace.projₗ (i : Fin d)) ∘ₗ
      ((toLinearIsometryEquiv g').symm.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  let U := (rotateSubspace g (coordSubspace d k)).toSubmodule.map Φ
  have hU : U ≠ ⊤ := by
    intro hU
    have h : finrank ℝ U ≤ _ :=
      Submodule.finrank_map_le Φ (rotateSubspace g (coordSubspace d k)).toSubmodule
    rw [hU] at h
    simp [finrank_rotateSubspace, finrank_coordSubspace, Fintype.card_subtype,
      Fin.card_filter_le_val] at h
    omega
  have hsub : {y' : {i : Fin d // k ≤ i.val} → ℝ |
      (affineFlat k g y ∩ affineFlat k g' y').Nonempty} ⊆ (· + -y₀) ⁻¹' U := by
    rintro y' ⟨x, hx, hx'⟩
    refine ⟨x - x₀, (sub_mem_rotateSubspace_coordSubspace_iff hx₀).2 hx, ?_⟩
    ext i
    rw [mem_affineFlat] at hx' hx₀'
    simp [Φ, hx', hx₀', sub_eq_add_neg]
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule _ _ hU

end TauCeti
