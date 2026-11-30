/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Strict Voronoi cells

Strict Voronoi cells are defined in any pseudometric space. Distinct cells of the same centres
are disjoint, and cells are transported by homotheties of the sites together with the test
point. In a real inner product space, each strict Voronoi cell is an intersection of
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

open Function in
/-- Distinct strict Voronoi cells of the same centres are disjoint. -/
theorem pairwise_disjoint_strictVoronoiCell (p : ι → X) :
    Pairwise (Disjoint on strictVoronoiCell p) := by
  intro i j hij
  rw [onFun, Set.disjoint_left]
  intro x hi hj
  exact lt_asymm (hi j hij.symm) (hj i hij)

/-- For finitely many centres, the strict Voronoi cells are open. -/
theorem isOpen_strictVoronoiCell [Finite ι] (p : ι → X) (i : ι) :
    IsOpen (strictVoronoiCell p i) := by
  have he : strictVoronoiCell p i = ⋂ j : {j : ι // j ≠ i},
      {x | dist x (p i) < dist x (p j.val)} := by
    ext x
    simp [Subtype.forall]
  rw [he]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

/-- In a metric space, each of pairwise distinct centres lies in its own strict Voronoi
cell. -/
theorem mem_strictVoronoiCell_self {Y : Type*} [MetricSpace Y] {p : ι → Y}
    (hp : Function.Injective p) (i : ι) : p i ∈ strictVoronoiCell p i := by
  intro j hji
  rw [dist_self]
  exact dist_pos.mpr fun h ↦ hji (hp h).symm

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
theorem norm_sub_lt_norm_sub_iff_inner_sub_neg {x p q c : E}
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
theorem strictVoronoiCell_eq_iInter_inner_sub_neg (p : ι → E) (i : ι)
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
  rw [strictVoronoiCell_eq_iInter_inner_sub_neg p i h]
  simp only [mem_iInter, mem_ofPred_eq, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right, real_inner_smul_left]
  exact forall_congr' fun _ ↦
    ⟨fun hneg ↦ neg_of_mul_neg_right hneg ht.le, mul_neg_of_pos_of_neg ht⟩

/-- Positive homotheties of the centres about their circumcentre preserve each strict
Voronoi cell. -/
theorem strictVoronoiCell_homothety_comp (p : ι → E) (i : ι) {c : E} {r t : ℝ}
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
