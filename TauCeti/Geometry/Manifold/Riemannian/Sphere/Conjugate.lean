/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.ConstantCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.InjectivityRadius

/-!
# Conjugate points and critical values of the exponential map of the round sphere

Let `Sⁿ` be the unit sphere of a real inner product space of dimension `n + 1`, with its round
metric of constant sectional curvature `1`, and let `n ≥ 2`. Along the radial geodesic
`t ↦ exp_p (t v)`, a parameter `b` is conjugate to `0` exactly when `b ‖v‖` is a nonzero
integer multiple of `π`. Equivalently, the differential of `exp_p` at `v` is singular exactly
when `‖v‖` is a nonzero integer multiple of `π`. At such a vector `exp_p v = ±p`, so the set of
critical values of `exp_p` consists of the two points `p` and `-p`: vectors of norm `π` are sent
to the antipode, and vectors of norm `2π` back to `p`.

The conjugate multiplicity `n - 1` of the antipode is
`TauCeti.conjugateMultiplicity_sphere_of_norm_eq_pi`.

## Main results

* `TauCeti.isConjugateOn_riemannianExp_smul_sphere_iff`: the conjugate parameters along a radial
  geodesic.
* `TauCeti.not_injective_mfderiv_riemannianExp_sphere_iff`: the critical points of `exp_p` are
  the vectors whose norm is a nonzero multiple of `π`.
* `TauCeti.riemannianExp_sphere_image_setOf_not_injective_mfderiv`: the critical values of
  `exp_p` are `p` and `-p`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 10 (conjugate
  points in constant curvature).
-/

public section

open Bundle CovariantDerivative Function Metric Module Set TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **Conjugate points of the round sphere.** For `n ≥ 2`, along the radial geodesic
`t ↦ exp_p (t v)`, a parameter `b` is conjugate to `0` exactly when `b ‖v‖` is a nonzero integer
multiple of `π`. -/
theorem isConjugateOn_riemannianExp_smul_sphere_iff (hn : 2 ≤ n) (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) (b : ℝ) :
    IsConjugateOn (𝓡 n) (fun t : ℝ ↦ riemannianExp (𝓡 n) (sphere (0 : E) 1) p (t • v))
        univ 0 b ↔ ∃ k : ℤ, k ≠ 0 ∧ b * ‖v‖ = k * Real.pi := by
  rcases eq_or_ne b 0 with rfl | hb
  · refine iff_of_false (fun h ↦ (isConjugateOn_iff.1 h).2.2.1 rfl) ?_
    rintro ⟨k, hk, hk0⟩
    exact mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero (hk0.symm.trans (zero_mul _))
  have hvel : ‖curveVelocityWithin (𝓡 n)
      (fun t : ℝ ↦ riemannianExp (𝓡 n) (sphere (0 : E) 1) p (t • v)) univ 0‖ = ‖v‖ := by
    rw [curveVelocityWithin_univ, curveVelocity_riemannianExp_smul_zero, zero_smul,
      riemannianExp_zero]
  rw [isConjugateOn_iff_exists_int_mul_pi_div_sqrt
    (isGeodesicCurveOn_riemannianExp_smul_sphere_univ p v) isPreconnected_univ
    (geodesicInterval_sphere p v).symm.subset (mem_univ 0) (mem_univ b) hb
    (by rwa [finrank_euclideanSpace_fin]) one_pos
    (fun _ _ ↦ hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt _),
    hvel, one_mul, Real.sqrt_sq (norm_nonneg v)]
  rcases eq_or_ne ‖v‖ 0 with hv | hv
  · simp only [hv, div_zero, mul_zero, hb, exists_const, false_iff, not_exists, not_and]
    exact fun k hk h ↦ mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero h.symm
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_, ?_⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, (eq_div_iff hv).2 hk⟩⟩
  · rintro rfl
    simp [hb] at hk
  · rwa [eq_div_iff hv] at hk

/-- **Critical points of the exponential map of the round sphere.** For `n ≥ 2`, the
differential of `exp_p` at `v` is singular exactly when `‖v‖` is a nonzero integer multiple
of `π`. -/
theorem not_injective_mfderiv_riemannianExp_sphere_iff (hn : 2 ≤ n) (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    ¬ Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n)
        (riemannianExp (𝓡 n) (sphere (0 : E) 1) p) v) ↔
      ∃ k : ℤ, k ≠ 0 ∧ ‖v‖ = k * Real.pi := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine iff_of_false
      (not_not.2 (injective_mfderiv_riemannianExp_sphere_of_norm_lt_pi
        (by simpa using Real.pi_pos)))
      ?_
    rintro ⟨k, hk, h⟩
    exact mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero (h.symm.trans norm_zero)
  have ha : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u : TangentSpace (𝓡 n) p := ‖v‖⁻¹ • v with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha]
  have h := isConjugateOn_iff_not_injective_mfderiv_riemannianExp (I := 𝓡 n)
    (M := sphere (0 : E) 1) (isGeodesicCurveOn_riemannianExp_smul_sphere_univ p u)
    isPreconnected_univ (geodesicInterval_sphere p u).symm.subset (mem_univ 0) (mem_univ ‖v‖) ha
  rw [hu_def, smul_inv_smul₀ ha v] at h
  rw [← h, isConjugateOn_riemannianExp_smul_sphere_iff hn p, ← hu_def, hu, mul_one]

/-- **Critical values of the exponential map of the round sphere.** For `n ≥ 2`, the critical
values of `exp_p` are `p` and its antipode `-p`: vectors of norm `π` are sent to `-p` and vectors
of norm `2π` back to `p`, each with singular differential. -/
theorem riemannianExp_sphere_image_setOf_not_injective_mfderiv (hn : 2 ≤ n)
    (p : sphere (0 : E) 1) :
    riemannianExp (𝓡 n) (sphere (0 : E) 1) p ''
        {v | ¬ Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n)
          (riemannianExp (𝓡 n) (sphere (0 : E) 1) p) v)} = {p, -p} := by
  ext q
  simp only [mem_image, mem_ofPred_eq, not_injective_mfderiv_riemannianExp_sphere_iff hn,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨v, ⟨k, -, hk⟩, rfl⟩
    have h := coe_riemannianExp_sphere_of_norm_eq_int_mul_pi p hk
    rcases Int.even_or_odd k with he | ho
    · exact Or.inl (Subtype.ext (by rw [h, he.neg_one_zpow, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [h, ho.neg_one_zpow, neg_one_smul, coe_neg_sphere]))
  · obtain ⟨v, hv, -⟩ := exists_norm_eq_pi_tangentSpace_sphere (n := n) (by omega) p
    have htwo : ‖(2 : ℝ) • v‖ = (2 : ℤ) * Real.pi := by
      rw [norm_smul, hv]
      norm_num
    rintro (rfl | rfl)
    · refine ⟨(2 : ℝ) • v, ⟨2, two_ne_zero, htwo⟩, Subtype.ext ?_⟩
      rw [coe_riemannianExp_sphere_of_norm_eq_int_mul_pi q htwo]
      norm_num
    · exact ⟨v, ⟨1, one_ne_zero, by simpa using hv⟩,
        riemannianExp_sphere_eq_neg_of_norm_eq_pi hv⟩

end TauCeti
