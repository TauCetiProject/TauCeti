/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Convex.Parallel
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Intrinsic volumes

For a set `K` in `ℝ^d = EuclideanSpace ℝ (Fin d)`, the *Steiner polynomial*
`TauCeti.steinerPolynomial K` is the polynomial of degree at most `d` interpolating the parallel
volumes `ε ↦ V_d(K + ε B^d)` at the nodes `ε = 0, 1, …, d`. The *intrinsic volume*
`TauCeti.intrinsicVolume j K = V_j(K)` is its coefficient of `ε^{d-j}` divided by the volume
`κ_{d-j}` of the unit ball of `ℝ^{d-j}`, and `0` for `j > d`. For a convex body the Steiner
formula (Schneider and Weil, (14.5)–(14.6), p. 600) says that the parallel volume is this
polynomial for every `ε ≥ 0`, so `V_j(K)` is the classical Steiner coefficient; on the empty set
every `V_j` is `0`.

The volume, the motion invariance and the additivity of the intrinsic volumes hold for this
definition without the Steiner formula: each is a property of the interpolation data.

## Main results

* `TauCeti.intrinsicVolume_top`: `V_d(K)` is the volume of `K`, for every set `K`.
* `TauCeti.intrinsicVolume_image_affineIsometryEquiv`: `V_j` is invariant under every affine
  isometry, for every set.
* `TauCeti.intrinsicVolume_ball`: `V_j(B^d) = (d choose j) κ_d / κ_{d-j}` (Schneider and Weil,
  (14.8), p. 601).
* `TauCeti.IsConvexValuation`, `TauCeti.IsHausdorffContinuous`, `TauCeti.IsMotionInvariant`:
  additivity on convex bodies, continuity for the Hausdorff metric, and invariance under proper
  rigid motions on convex bodies, of a functional on sets.
* `TauCeti.isConvexValuation_intrinsicVolume`, `TauCeti.isMotionInvariant_intrinsicVolume`:
  every `V_j` is an additive, motion-invariant functional on convex bodies.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Section 14.2.
* M. Kiderlen, *Introduction to integral geometry and stereology*, in *Stochastic Geometry,
  Spatial Statistics and Random Fields*, Lecture Notes in Math. 2068, Springer, 2013, Section 2.

The definitions and the proofs are adapted from `MSSS/StochasticGeometry/IntegralGeometry.lean`
of https://github.com/bjbraams/lean-MSSS (`steinerPolynomial`, `intrinsicVolume`,
`intrinsicVolume_top`, `intrinsicVolume_ball`, `isConvexValuation_intrinsicVolume`,
`isMotionInvariant_intrinsicVolume`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Polynomial
open scoped Pointwise

namespace TauCeti

section IntrinsicVolume

variable {d : ℕ}

/-- The *Steiner polynomial* of a set `K` in `ℝ^d`: the polynomial of degree at most `d`
interpolating the parallel volumes `ε ↦ V_d(K + ε B^d)` at the nodes `ε = 0, 1, …, d`. -/
@[expose]
def steinerPolynomial (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (d + 1)) (fun i : ℕ ↦ (i : ℝ))
    (fun i ↦ volume.real (K + closedBall (0 : EuclideanSpace ℝ (Fin d)) i))

/-- The *intrinsic volume* `V_j(K)` of a set `K` in `ℝ^d`: the coefficient of `ε^{d-j}` in the
Steiner polynomial of `K` divided by the volume `κ_{d-j}` of the unit ball of `ℝ^{d-j}`, and `0`
for `j > d`. For a convex body it is the coefficient of the Steiner formula. -/
@[expose]
def intrinsicVolume (j : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if j ≤ d then (steinerPolynomial K).coeff (d - j) / (unitBallVolume (d - j)).toReal else 0

theorem steinerPolynomial_def (K : Set (EuclideanSpace ℝ (Fin d))) :
    steinerPolynomial K = Lagrange.interpolate (Finset.range (d + 1)) (fun i : ℕ ↦ (i : ℝ))
      (fun i ↦ volume.real (K + closedBall (0 : EuclideanSpace ℝ (Fin d)) i)) :=
  rfl

theorem intrinsicVolume_def (j : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    intrinsicVolume j K =
      if j ≤ d then (steinerPolynomial K).coeff (d - j) / (unitBallVolume (d - j)).toReal
      else 0 :=
  rfl

theorem intrinsicVolume_of_le {j : ℕ} (hj : j ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    intrinsicVolume j K = (steinerPolynomial K).coeff (d - j) / (unitBallVolume (d - j)).toReal :=
  ite_eq_left hj

/-- The intrinsic volumes of index above the dimension vanish. -/
theorem intrinsicVolume_of_lt {j : ℕ} (hj : d < j) (K : Set (EuclideanSpace ℝ (Fin d))) :
    intrinsicVolume j K = 0 :=
  ite_eq_right (not_le.mpr hj)

/-- At the node `i ≤ d` the Steiner polynomial takes the value `V_d(K + i B^d)`. -/
theorem eval_natCast_steinerPolynomial (K : Set (EuclideanSpace ℝ (Fin d))) {i : ℕ}
    (hi : i ≤ d) :
    (steinerPolynomial K).eval (i : ℝ) =
      volume.real (K + closedBall (0 : EuclideanSpace ℝ (Fin d)) i) :=
  Lagrange.eval_interpolate_at_node _ Nat.cast_injective.injOn
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- The Steiner polynomial has degree at most `d`. -/
theorem degree_steinerPolynomial_le (K : Set (EuclideanSpace ℝ (Fin d))) :
    (steinerPolynomial K).degree ≤ d := by
  have h := Lagrange.degree_interpolate_le (s := Finset.range (d + 1))
    (v := fun i : ℕ ↦ (i : ℝ))
    (fun i ↦ volume.real (K + closedBall (0 : EuclideanSpace ℝ (Fin d)) i))
    Nat.cast_injective.injOn
  rw [Finset.card_range, Nat.add_sub_cancel] at h
  rwa [steinerPolynomial_def]

@[simp]
theorem steinerPolynomial_empty : steinerPolynomial (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [steinerPolynomial_def]

/-- Every intrinsic volume of the empty set is `0`. -/
@[simp]
theorem intrinsicVolume_empty (j : ℕ) :
    intrinsicVolume j (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [intrinsicVolume_def]

/-- `V_d(K)` is the volume of `K`, for every set `K`: the constant term of the Steiner polynomial
is its value at the node `0`. -/
theorem intrinsicVolume_top (K : Set (EuclideanSpace ℝ (Fin d))) :
    intrinsicVolume d K = volume.real K := by
  rw [intrinsicVolume_of_le le_rfl, Nat.sub_self, unitBallVolume_zero, ENNReal.toReal_one,
    div_one, coeff_zero_eq_eval_zero, ← Nat.cast_zero,
    eval_natCast_steinerPolynomial K (Nat.zero_le d)]
  simp

/-- The Steiner polynomial is invariant under every affine isometry, for every set. -/
theorem steinerPolynomial_image_affineIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) : steinerPolynomial (f '' K) = steinerPolynomial K := by
  have hvol (r : ℝ) : volume.real (f '' K + closedBall 0 r) = volume.real (K + closedBall 0 r) := by
    rw [← f.image_add_closedBall_zero, measureReal_def, measureReal_def,
      Set.image_eq_preimage_of_inverse f.symm_apply_apply f.apply_symm_apply,
      f.symm.measurePreserving.measure_preimage_emb f.symm.toHomeomorph.measurableEmbedding]
  simp only [steinerPolynomial_def, hvol]

/-- Every intrinsic volume is invariant under every affine isometry, for every set. -/
theorem intrinsicVolume_image_affineIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : intrinsicVolume j (f '' K) = intrinsicVolume j K := by
  simp only [intrinsicVolume_def, steinerPolynomial_image_affineIsometryEquiv]

/-- The Steiner polynomial of the closed unit ball is `κ_d (ε + 1)^d`. -/
theorem steinerPolynomial_closedBall :
    steinerPolynomial (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      C (unitBallVolume d).toReal * (X + 1) ^ d := by
  have hnat : (C (unitBallVolume d).toReal * (X + 1) ^ d).natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    simpa only [C_1] using (natDegree_pow_X_add_C (R := ℝ) d 1).le
  have hdeg : (C (unitBallVolume d).toReal * (X + 1) ^ d).degree <
      ((Finset.range (d + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  refine (Lagrange.eq_interpolate_of_eval_eq _ Nat.cast_injective.injOn hdeg
    fun i _ ↦ ?_).symm
  rw [closedBall_add_closedBall zero_le_one (Nat.cast_nonneg i), zero_add, measureReal_def,
    volume_closedBall_eq_unitBallVolume_mul _ (by positivity), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  simp [add_comm]

/-- The intrinsic volumes of the closed unit ball: `V_j(B^d) = (d choose j) κ_d / κ_{d-j}`. For
`j > d` both sides are `0`. -/
theorem intrinsicVolume_ball (j : ℕ) :
    intrinsicVolume j (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      d.choose j * (unitBallVolume d).toReal / (unitBallVolume (d - j)).toReal := by
  rcases le_or_gt j d with hj | hj
  · rw [intrinsicVolume_of_le hj, steinerPolynomial_closedBall, coeff_C_mul,
      coeff_X_add_one_pow, Nat.choose_symm hj, mul_comm]
  · rw [intrinsicVolume_of_lt hj, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul,
      zero_div]

end IntrinsicVolume

section Valuation

variable {E : Type*}

/-- A functional `φ` on sets is *additive on convex bodies*, a convex valuation, if
`φ (K ∪ M) + φ (K ∩ M) = φ K + φ M` whenever `K`, `M` and `K ∪ M` are compact and convex. -/
def IsConvexValuation [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (φ : Set E → ℝ) :
    Prop :=
  ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → Convex ℝ (K ∪ M) →
    φ (K ∪ M) + φ (K ∩ M) = φ K + φ M

/-- A functional `φ` on sets is *continuous for the Hausdorff metric* if its restriction to the
nonempty compact convex sets, Mathlib's `ConvexBody`, is continuous. -/
def IsHausdorffContinuous [SeminormedAddCommGroup E] [NormedSpace ℝ E] (φ : Set E → ℝ) : Prop :=
  Continuous fun K : ConvexBody E ↦ φ (K : Set E)

/-- A functional `φ` on sets is *invariant under proper rigid motions* on convex bodies if
`φ (f '' K) = φ K` for every compact convex `K` and every affine isometry `f` whose linear part
has determinant `1`. -/
def IsMotionInvariant [SeminormedAddCommGroup E] [NormedSpace ℝ E] (φ : Set E → ℝ) : Prop :=
  ∀ f : E ≃ᵃⁱ[ℝ] E, LinearMap.det (f.linear : E →ₗ[ℝ] E) = 1 →
    ∀ K, IsCompact K → Convex ℝ K → φ (f '' K) = φ K

theorem isConvexValuation_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : Set E → ℝ} :
    IsConvexValuation φ ↔ ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M →
      Convex ℝ (K ∪ M) → φ (K ∪ M) + φ (K ∩ M) = φ K + φ M :=
  Iff.rfl

theorem isHausdorffContinuous_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Set E → ℝ} :
    IsHausdorffContinuous φ ↔ Continuous fun K : ConvexBody E ↦ φ (K : Set E) :=
  Iff.rfl

theorem isMotionInvariant_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ} :
    IsMotionInvariant φ ↔ ∀ f : E ≃ᵃⁱ[ℝ] E, LinearMap.det (f.linear : E →ₗ[ℝ] E) = 1 →
      ∀ K, IsCompact K → Convex ℝ K → φ (f '' K) = φ K :=
  Iff.rfl

variable {d : ℕ}

/-- Every intrinsic volume is additive on convex bodies: for compact `K` and `M` with convex
union, the parallel sets of `K ∪ M` and `K ∩ M` are the union and the intersection of those of
`K` and `M`, so the parallel volumes, and with them the Steiner polynomials, are additive. -/
theorem isConvexValuation_intrinsicVolume (j : ℕ) :
    IsConvexValuation (intrinsicVolume (d := d) j) := by
  intro K M hK _ hM _ hKM
  have hpol : steinerPolynomial (K ∪ M) + steinerPolynomial (K ∩ M) =
      steinerPolynomial K + steinerPolynomial M := by
    simp only [steinerPolynomial_def, ← map_add]
    congr 1
    funext i
    have hKb := hK.add (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (i : ℝ))
    have hMb := hM.add (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (i : ℝ))
    simp only [Pi.add_apply, union_add, hKM.inter_add_closedBall_of_union hK.isClosed hM.isClosed]
    exact measureReal_union_add_inter hMb.measurableSet hKb.measure_ne_top hMb.measure_ne_top
  by_cases hj : j ≤ d
  · simp only [intrinsicVolume_of_le hj, ← add_div, ← coeff_add, hpol]
  · simp only [intrinsicVolume_of_lt (not_le.mp hj), add_zero]

/-- Every intrinsic volume is invariant under proper rigid motions on convex bodies. -/
theorem isMotionInvariant_intrinsicVolume (j : ℕ) :
    IsMotionInvariant (intrinsicVolume (d := d) j) :=
  fun f _ K _ _ ↦ intrinsicVolume_image_affineIsometryEquiv f j K

end Valuation

end TauCeti
