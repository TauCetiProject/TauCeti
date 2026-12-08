/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Equidistant point families

In a Euclidean affine space, pairwise equidistant points with nonzero separation are affinely
independent, and every finite equidistant family is cospherical, with the circumcentre supplied
by Mathlib's simplex circumsphere. These are the centres of the simplicial clusters of
Milman and Neeman.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), definition of simplicial clusters in §1.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*}

section EuclideanAffine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A family of vectors with a common nonzero distance between distinct members is affinely
independent. -/
private theorem affineIndependent_of_pairwise_norm_sub_eq {p : ι → V} {r : ℝ} (hr : r ≠ 0)
    (hp : Pairwise fun i j ↦ ‖p i - p j‖ = r) : AffineIndependent ℝ p := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hsum i hiS
  have hi (i : ι) :
      ∑ j ∈ s, w j * ‖p j - p i‖ ^ 2 = ∑ j ∈ s, w j * ‖p j‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero]
    have hinner : ∑ j ∈ s, w j * ⟪p j, p i⟫ = 0 := by
      simp_rw [← real_inner_smul_left, ← sum_inner, hsum, inner_zero_left]
    have hzero : ∑ j ∈ s, w j * (2 * ⟪p j, p i⟫) = 0 := by
      calc
        _ = 2 * ∑ j ∈ s, w j * ⟪p j, p i⟫ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ ↦ by ring)
        _ = 0 := by rw [hinner, mul_zero]
    rw [hzero, sub_zero]
  have hj (i : ι) (hi : i ∈ s) : ∑ j ∈ s, w j * ‖p j - p i‖ ^ 2 = -(w i) * r ^ 2 := by
    have he : (∑ j ∈ s.erase i, w j) = -(w i) := by
      have h := Finset.sum_erase_add (s := s) w hi
      linarith
    rw [← Finset.sum_erase_add _ _ hi, sub_self, norm_zero, zero_pow (by decide),
      mul_zero, add_zero, ← he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hp (Finset.ne_of_mem_erase hj)]
  have hall (j : ι) (hjS : j ∈ s) : w j = w i := by
    have h : -(w j) * r ^ 2 = -(w i) * r ^ 2 := (hj j hjS).symm.trans
      ((hi j).trans ((hi i).symm.trans (hj i hiS)))
    exact neg_injective ((mul_right_cancel₀ (pow_ne_zero 2 hr)) h)
  have hcard : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiS⟩)).ne'
  have hz : (s.card : ℝ) * w i = 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hw]
    exact Finset.sum_congr rfl fun j hjS ↦ (hall j hjS).symm
  exact (mul_eq_zero.mp hz).resolve_left hcard

include V in
/-- A family of points with a common nonzero distance between distinct members is affinely
independent. -/
theorem affineIndependent_of_pairwise_dist_eq {p : ι → P} {r : ℝ} (hr : r ≠ 0)
    (hp : Pairwise fun i j ↦ dist (p i) (p j) = r) : AffineIndependent ℝ p := by
  let f : P →ᵃ[ℝ] V := (AffineEquiv.vaddConst ℝ (AddTorsor.nonempty (G := V)).some).symm.toAffineMap
  refine AffineIndependent.of_comp f (affineIndependent_of_pairwise_norm_sub_eq hr ?_)
  intro i j hij
  simp only [Function.comp_apply, f, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_symm_apply,
    vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, hp hij]

include V in
/-- The points of a finite equidistant family are cospherical: they have a circumcentre
equidistant from all of them. -/
theorem cospherical_range_of_pairwise_dist_eq [Finite ι] {p : ι → P} {d : ℝ}
    (hp : Pairwise fun i j ↦ dist (p i) (p j) = d) :
    EuclideanGeometry.Cospherical (Set.range p) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨(AddTorsor.nonempty (G := V)).some, 0, by simp⟩
  by_cases hd : d = 0
  · refine ⟨p i₀, 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · simp
    · exact (hp hi).trans hd
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by rintro rfl; exact (e i₀).elim0)
  let s : Affine.Simplex ℝ P m :=
    ⟨p ∘ e.symm, (affineIndependent_of_pairwise_dist_eq hd hp).comp_embedding e.symm.toEmbedding⟩
  refine ⟨s.circumcenter, s.circumradius, ?_⟩
  rintro _ ⟨i, rfl⟩
  simpa [s] using s.dist_circumcenter_eq_circumradius (e i)

end EuclideanAffine

end TauCeti
