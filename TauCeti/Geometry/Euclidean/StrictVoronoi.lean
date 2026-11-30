/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Strict Voronoi cells of equidistant centres

In a Euclidean affine space, pairwise equidistant points with nonzero separation are affinely
independent, and every finite equidistant family is cospherical. Strict Voronoi cells are
defined in any pseudometric space and transported by homotheties of the sites together with
the test point. In a real inner product space, each strict Voronoi cell is an intersection of
strict affine half-spaces, hence convex. For centres on a common sphere these half-spaces pass
through its centre, and positive scaling of the centres about it leaves each cell unchanged.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), definition of simplicial clusters in §1.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*}

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The strict Voronoi cell consists of the points strictly closer to the selected centre
than to every other centre. For finite families see `isOpen_strictVoronoiCell`. -/
def strictVoronoiCell (p : ι → X) (i : ι) : Set X :=
  {x | ∀ j, j ≠ i → dist x (p i) < dist x (p j)}

@[simp]
theorem mem_strictVoronoiCell {p : ι → X} {i : ι} {x : X} :
    x ∈ strictVoronoiCell p i ↔ ∀ j, j ≠ i → dist x (p i) < dist x (p j) :=
  Iff.rfl

/-- For finitely many centres, the strict Voronoi cells are open. -/
theorem isOpen_strictVoronoiCell [Finite ι] (p : ι → X) (i : ι) :
    IsOpen (strictVoronoiCell p i) := by
  have he : strictVoronoiCell p i = ⋂ j : {j : ι // j ≠ i},
      {x | dist x (p i) < dist x (p j.val)} := by
    ext x
    simp [Subtype.forall]
  rw [he]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

end Metric

section Homothety

variable {𝕜 V P : Type*} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- A nonzero homothety applied to both the centres and the test point preserves strict
Voronoi cell membership. -/
theorem homothety_mem_strictVoronoiCell_homothety_comp_iff {p : ι → P} {i : ι} {c x : P}
    {t : 𝕜} (ht : t ≠ 0) :
    AffineMap.homothety c t x ∈ strictVoronoiCell (AffineMap.homothety c t ∘ p) i ↔
      x ∈ strictVoronoiCell p i := by
  simp only [mem_strictVoronoiCell, Function.comp_apply, dist_homothety]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ht)

end Homothety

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

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparing distances from two sites is equivalent to a strict affine bisector inequality,
written relative to an arbitrary basepoint. -/
theorem norm_sub_lt_norm_sub_iff_inner_sub_lt {x p q c : E} :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫ < (‖q - c‖ ^ 2 - ‖p - c‖ ^ 2) / 2 := by
  have hp : x - p = (x - c) - (p - c) := by abel
  have hq : x - q = (x - c) - (q - c) := by abel
  have hqp : q - p = (q - c) - (p - c) := by abel
  rw [hp, hq, hqp, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (x - c),
    norm_sub_sq_real (x - c), inner_sub_right (x - c) (q - c)]
  constructor <;> intro h <;> linarith

/-- Relative to an equidistant centre, the strict Voronoi comparison is a strict affine
half-space. -/
theorem norm_sub_lt_norm_sub_iff_inner_sub_lt_zero {x p q c : E}
    (h : ‖p - c‖ = ‖q - c‖) :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫ < 0 := by
  rw [norm_sub_lt_norm_sub_iff_inner_sub_lt (c := c), h, sub_self, zero_div]

/-- Each strict Voronoi cell is an intersection of strict affine half-spaces, written relative
to an arbitrary basepoint. -/
theorem strictVoronoiCell_eq_iInter_inner_sub_lt (p : ι → E) (i : ι) (c : E) :
    strictVoronoiCell p i = ⋂ j : {j : ι // j ≠ i},
      {x | ⟪x - c, p j - p i⟫ < (‖p j - c‖ ^ 2 - ‖p i - c‖ ^ 2) / 2} := by
  ext x
  simp only [mem_strictVoronoiCell, dist_eq_norm, mem_iInter, mem_ofPred_eq, Subtype.forall]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ norm_sub_lt_norm_sub_iff_inner_sub_lt

/-- When the centres lie on a common sphere, each strict Voronoi cell is an intersection
of strict half-spaces through the circumcentre. -/
theorem strictVoronoiCell_eq_iInter (p : ι → E) (i : ι)
    {c : E} {r : ℝ} (h : ∀ j, ‖p j - c‖ = r) :
    strictVoronoiCell p i = ⋂ j : {j : ι // j ≠ i},
      {x | ⟪x - c, p j - p i⟫ < 0} := by
  simp only [strictVoronoiCell_eq_iInter_inner_sub_lt p i c, h, sub_self, zero_div]

/-- Strict Voronoi cells are convex for arbitrary families of centres. -/
theorem convex_strictVoronoiCell (p : ι → E) (i : ι) :
    Convex ℝ (strictVoronoiCell p i) := by
  simp only [strictVoronoiCell_eq_iInter_inner_sub_lt p i 0, sub_zero]
  exact convex_iInter fun j ↦ convex_halfSpace_lt (f := fun x ↦ ⟪x, p j.val - p i⟫)
    ⟨fun _ _ ↦ inner_add_left .., fun _ _ ↦ real_inner_smul_left ..⟩ _

/-- The cell is a cone from its circumcentre: moving along a ray by a positive factor
does not change cell membership. -/
theorem homothety_mem_strictVoronoiCell_iff (p : ι → E) (i : ι)
    {c x : E} {r t : ℝ} (h : ∀ j, ‖p j - c‖ = r) (ht : 0 < t) :
    AffineMap.homothety c t x ∈ strictVoronoiCell p i ↔ x ∈ strictVoronoiCell p i := by
  rw [strictVoronoiCell_eq_iInter p i h]
  simp only [mem_iInter, mem_ofPred_eq, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right, real_inner_smul_left]
  exact forall_congr' fun _ ↦
    ⟨fun hneg ↦ neg_of_mul_neg_right hneg ht.le, mul_neg_of_pos_of_neg ht⟩

/-- Positive homotheties of the centres about their circumcentre preserve each strict
Voronoi cell. -/
theorem strictVoronoiCell_homothety (p : ι → E) (i : ι) {c : E} {r t : ℝ}
    (h : ∀ j, ‖p j - c‖ = r) (ht : 0 < t) :
    strictVoronoiCell (AffineMap.homothety c t ∘ p) i = strictVoronoiCell p i := by
  ext x
  have hx : AffineMap.homothety c t (AffineMap.homothety c t⁻¹ x) = x := by
    rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ ht.ne', AffineMap.homothety_one,
      AffineMap.id_apply]
  rw [← hx, homothety_mem_strictVoronoiCell_homothety_comp_iff ht.ne',
    homothety_mem_strictVoronoiCell_iff p i h ht]

end InnerProduct

end TauCeti
