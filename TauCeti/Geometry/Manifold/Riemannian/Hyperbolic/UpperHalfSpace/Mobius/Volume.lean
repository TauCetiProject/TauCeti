/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# The hyperbolic volume of `ℍ³` and the Möbius action

On hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ`, the measure `volume` is the Riemannian volume
of the hyperbolic metric `(|dw|² + dt²) / t²`. In the coordinates `(w, t)`, `w = x + y i`, it is

`dV = t⁻³ dx dy dt`,

and it is invariant under the Möbius action of `SL(2, ℂ)` and `PSL(2, ℂ)`, since that action is
by Riemannian isometries. This is the measure against which fundamental domains and covolumes of
Kleinian groups, the discrete subgroups of `PSL(2, ℂ)`, are computed, in the setting of Mathlib's
`MeasureTheory.IsFundamentalDomain` and `MeasureTheory.covolume`. The remaining hypotheses of that
setting are existing instances: `PSL(2, ℂ)` is second countable
(`Matrix.SpecialLinearGroup.instSecondCountableTopology` and
`QuotientGroup.instSecondCountableTopology`), `ℍ³` is proper, hence locally compact
(`TauCeti.UpperHalfSpace.instProperSpace`), and each `g • ·` is an isometry, hence continuous and
measurable (`IsIsometricSMul PSL(2, ℂ) (UpperHalfSpace ℂ)`).

The fixed points of a nontrivial element of `PSL(2, ℂ)` form a null set. A point `(w, t)` fixed
by `A = (a b; c d)` has `J = |c w + d|² + |c|² t² = 1`, since `A` multiplies heights by `J⁻¹`. If
`c ≠ 0`, this is the Euclidean sphere of radius `|c|⁻¹` about `(-d / c, 0)`. If `c = 0`, then `A`
acts by `w ↦ a² w + a b` on the horizontal coordinate, so its fixed points lie on the vertical
line over `a b / (1 - a²)` when `a² ≠ 1`, and there are none when `a² = 1` unless `A = ±1`. Spheres
and vertical lines are null for Lebesgue measure, hence for the hyperbolic volume. This is the
input that makes the points with nontrivial stabilizer in a countable subgroup of `PSL(2, ℂ)` a
null set, even though a single elliptic element fixes uncountably many points, a whole geodesic.

## Main results

* `SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume` and
  `SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume`: the Möbius action preserves volume.
* `TauCeti.UpperHalfSpace.volume_fixedBy_eq_zero`,
  `TauCeti.UpperHalfSpace.volume_fixedBy_psl_eq_zero`: the fixed points of a noncentral matrix of
  `SL(2, ℂ)`, or of a nontrivial element of `PSL(2, ℂ)`, form a null set.

The density formula `TauCeti.UpperHalfSpace.volume_eq_withDensity` and the box volumes
`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_height_mem_Icc` and
`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_le_height` do not involve the action;
they are in `TauCeti/Geometry/Manifold/Riemannian/Hyperbolic/UpperHalfSpace/Volume.lean`.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1, §1 (the hyperbolic volume of `ℍ³` and its invariance under `PSL(2, ℂ)`).
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019), §4.6
  (the hyperbolic volume element of the upper half-space model).
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §4.3 (the fixed points
  of Möbius transformations of `ℍ³`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- The Möbius action of `SL(2, ℂ)` on `ℍ³` preserves volume, since each matrix acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul A s hs := by
    have h := (slToIsom A).measurePreserving_riemannianVolume
    have hA : ⇑(slToIsom A) = (A • ·) := funext (slToIsom_apply A)
    rw [hA, ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³` preserves volume, since each element acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul g s hs := by
    have h := (pslToIsom g).measurePreserving_riemannianVolume
    have hg : ⇑(pslToIsom g) = (g • ·) := funext (pslToIsom_apply g)
    rw [hg, ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

/-! ### Fixed points are null -/

/-- A point `(w, t)` fixed by an upper triangular `A = (a b; 0 a⁻¹)` satisfies
`(1 - a²) w = a b`. -/
private theorem one_sub_sq_mul_fst_eq_of_smul_eq {A : SL(2, ℂ)} (hc : A 1 0 = 0)
    {p : UpperHalfSpace ℂ} (hp : A • p = p) :
    (1 - A 0 0 ^ 2) * (p : WithLp 2 (ℂ × ℝ)).fst = A 0 0 * A 0 1 := by
  have h := congrArg (fun q : UpperHalfSpace ℂ ↦ (q : WithLp 2 (ℂ × ℝ)).fst) hp
  simp only [fst_smul_of_apply_one_zero_eq_zero hc] at h
  linear_combination -h

/-- A point fixed by `A = (a b; c d)` with `c ≠ 0` lies on the Euclidean sphere of radius
`|c|⁻¹` about `(-d / c, 0)`: the fixed point has `J = |c w + d|² + |c|² t² = 1`. -/
private theorem mem_sphere_of_smul_eq {A : SL(2, ℂ)} (hc : A 1 0 ≠ 0) {p : UpperHalfSpace ℂ}
    (hp : A • p = p) :
    (p : WithLp 2 (ℂ × ℝ)) ∈
      Metric.sphere (WithLp.toLp 2 (-(A 1 1 / A 1 0), (0 : ℝ))) ‖A 1 0‖⁻¹ := by
  have hd : denom A p = 1 := by
    have hh := congrArg height hp
    rw [height_smul, div_eq_iff (denom_ne_zero A p)] at hh
    exact mul_left_cancel₀ (height_pos p).ne' (by linarith)
  rw [denom_def] at hd
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    WithLp.prod_norm_sq_eq_of_L2]
  have hw : A 1 0 * ((p : WithLp 2 (ℂ × ℝ)).fst + A 1 1 / A 1 0) =
      A 1 0 * (p : WithLp 2 (ℂ × ℝ)).fst + A 1 1 := by
    field_simp
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_neg_eq_add,
    sub_zero, snd_coe, Real.norm_eq_abs, sq_abs, inv_pow, ← Complex.normSq_eq_norm_sq]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hd, ← hw, Complex.normSq_mul]
  ring

/-- **The fixed points of a noncentral Möbius transformation are null**: a matrix
`A ∈ SL(2, ℂ)` other than `±1` fixes a set of points of `ℍ³` of volume zero. The set is a
geodesic or empty; it lies on a Euclidean sphere or on a vertical line. -/
theorem volume_fixedBy_eq_zero {A : SL(2, ℂ)} (hA : A ∉ Subgroup.center SL(2, ℂ)) :
    volume (MulAction.fixedBy (UpperHalfSpace ℂ) A) = 0 := by
  rcases ne_or_eq (A 1 0) 0 with hc | hc
  · exact measure_mono_null (fun p hp ↦ mem_sphere_of_smul_eq hc hp)
      (volume_preimage_coe_null (Measure.addHaar_sphere volume _ _))
  by_cases ha : A 0 0 ^ 2 = 1
  · -- `A = (a b; 0 a)` with `a = ±1`: a fixed point forces `b = 0`, so `A = ±1`
    refine measure_mono_null (fun p (hp : A • p = p) ↦ hA ?_) measure_empty
    have hb : A 0 1 = 0 := by
      have h := one_sub_sq_mul_fst_eq_of_smul_eq hc hp
      rw [ha, sub_self, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left fun h0 ↦ by simp [h0] at ha
    have hn : Complex.normSq (A 0 0) = 1 := by
      have h := congrArg Complex.normSq ha
      rwa [map_pow, map_one, pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) two_ne_zero] at h
    refine mem_center_iff_forall_smul_eq.mpr fun q ↦ ext_fst_height ?_ ?_
    · rw [fst_smul_of_apply_one_zero_eq_zero hc, hb, add_zero, ← mul_assoc, ← sq, ha, one_mul]
    · rw [height_smul_of_apply_one_zero_eq_zero hc, hn, one_mul]
  · -- the fixed points lie on the vertical line over `a b / (1 - a²)`
    refine measure_mono_null (t := {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈
        ({A 0 0 * A 0 1 / (1 - A 0 0 ^ 2)} : Set ℂ) ∧ height p ∈ univ})
      (fun p (hp : A • p = p) ↦ ⟨eq_div_of_mul_eq (sub_ne_zero.mpr (Ne.symm ha))
        (by rw [mul_comm]; exact one_sub_sq_mul_fst_eq_of_smul_eq hc hp), mem_univ _⟩) ?_
    rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem
      (measurableSet_singleton _) MeasurableSet.univ, measure_singleton, zero_mul]

/-- **The fixed points of a nontrivial element of `PSL(2, ℂ)` are null**: an element `g ≠ 1`
of `PSL(2, ℂ)` fixes a set of points of `ℍ³` of volume zero. -/
theorem volume_fixedBy_psl_eq_zero {g : PSL(2, ℂ)} (hg : g ≠ 1) :
    volume (MulAction.fixedBy (UpperHalfSpace ℂ) g) = 0 := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  exact volume_fixedBy_eq_zero fun hA ↦ hg ((QuotientGroup.eq_one_iff A).mpr hA)

end TauCeti.UpperHalfSpace
