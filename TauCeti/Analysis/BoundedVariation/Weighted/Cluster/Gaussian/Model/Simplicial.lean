/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Cylinder
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import TauCeti.Geometry.Euclidean.Voronoi.Strict
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Simplicial clusters are cylinders over the canonical model clusters

Let `p_0, …, p_{q−1}` be points of a finite-dimensional real inner product space `E` at a common
positive distance `d` from each other. Their strict Voronoi cells
`Ω_i = {y | ‖y − p_i‖ < ‖y − p_j‖ for all j ≠ i}` (`TauCeti.strictVoronoiCell`) are the cells of
the simplicial cluster with centres `p`. This file identifies them with the canonical model cells
on the tangent space `simplexTangent (Fin q)` of the probability simplex.

The linear map `ι(z) = (√2 / d) Σ_k z_k p_k` on `simplexTangent (Fin q)`
(`TauCeti.simplicialEmbedding`) is a linear isometric embedding into `E`
(`TauCeti.inner_simplicialEmbedding`, `TauCeti.simplicialEmbeddingₗᵢ`): on sum-zero vectors the
Gram matrix `⟪p_k, p_l⟫` acts as `d²/2` times the identity, because its off-diagonal part
`−‖p_k − p_l‖²/2 = −d²/2` is constant (`TauCeti.inner_sum_smul_sum_smul_of_norm_sub_eq`). It
sends the normal `e_j − e_i` to `(√2 / d)(p_j − p_i)`
(`TauCeti.simplicialEmbedding_modelCellNormal`). With `ι*` the adjoint of `ι`, the Voronoi cell
`Ω_i` is the preimage under `ι*` of the translated model cell `x + Ω^m_i`
(`TauCeti.strictVoronoiCell_eq_preimage_translatedModelCell`), where the apex `x` is
`TauCeti.simplicialApex p d`, the sum-zero vector with coordinate differences
`x_j − x_i = (‖p_j‖² − ‖p_i‖²) / (√2 d)`; this identity holds for any centres and any `d > 0`.
For centres at common distance `d`, `ι* ∘ ι = id`
(`TauCeti.adjoint_simplicialEmbedding_simplicialEmbedding`) and `ker ι* = (range ι)ᗮ`, so this
preimage is `ι(x + Ω^m_i) ⊕ (range ι)ᗮ`. When `c` is equidistant from all the centres, as their
circumcentre is, the apex is `ι* c` (`TauCeti.adjoint_simplicialEmbedding_eq_simplicialApex`); for
centres at common distance `d`, `ι(x)` is then the orthogonal projection of `c` onto the range
of `ι`.

So the simplicial cluster (`TauCeti.simplicialCluster`) is the cylinder over the translated model
cluster `x + Ω^m` along `ι`. Its cells have the same Gaussian measures as the cells `x + Ω^m_i`
(`TauCeti.stdGaussian_strictVoronoiCell`) and it has the same total Gaussian perimeter
(`TauCeti.perimeter_simplicialCluster`). Conversely, for every linear isometric embedding `ι` of
`simplexTangent (Fin q)` and every apex `x`, the cylinder over `x + Ω^m` along `ι` is a simplicial
cluster (`TauCeti.cylinder_modelCluster`).

## Main statements

* `TauCeti.simplicialEmbedding`, `TauCeti.simplicialEmbeddingₗᵢ`: the embedding `ι`;
* `TauCeti.simplicialApex`: the apex `x`;
* `TauCeti.adjoint_simplicialEmbedding_simplicialEmbedding`: `ι* ∘ ι = id`;
* `TauCeti.strictVoronoiCell_eq_preimage_translatedModelCell`: `Ω_i = ι*⁻¹(x + Ω^m_i)`;
* `TauCeti.adjoint_simplicialEmbedding_eq_simplicialApex`: `x = ι* c` for an equidistant `c`;
* `TauCeti.simplicialCluster`: the simplicial cluster as a Gaussian cluster;
* `TauCeti.stdGaussian_strictVoronoiCell`, `TauCeti.perimeter_simplicialCluster`: its cell measures
  and its total perimeter are those of `x + Ω^m`;
* `TauCeti.cylinder_modelCluster`: every cylinder over a translated model cluster is simplicial.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022). Simplicial clusters and their reduction to the canonical model follow
  this paper.
-/

public section

noncomputable section

open Set Module MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : ℕ}

/-- The linear map `ι(z) = (√2 / d) Σ_k z_k p_k` from the tangent space of the probability simplex
into `E`. For centres `p` at common distance `d > 0` from each other it is a linear isometric
embedding (`TauCeti.inner_simplicialEmbedding`). -/
def simplicialEmbedding (p : Fin q → E) (d : ℝ) : simplexTangent (Fin q) →ₗ[ℝ] E :=
  (√2 / d) • (Fintype.linearCombination ℝ p ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap ∘ₗ
    (simplexTangent (Fin q)).subtype)

/-- Unfolding `TauCeti.simplicialEmbedding`. -/
theorem simplicialEmbedding_apply (p : Fin q → E) (d : ℝ) (z : simplexTangent (Fin q)) :
    simplicialEmbedding p d z = (√2 / d) • ∑ k, z.val k • p k :=
  (rfl)

/-- The embedding sends the normal `e_j − e_i` of the model cells to `(√2 / d)(p_j − p_i)`. -/
@[simp]
theorem simplicialEmbedding_modelCellNormal (p : Fin q → E) (d : ℝ) (i j : Fin q) :
    simplicialEmbedding p d (modelCellNormal i j) = (√2 / d) • (p j - p i) := by
  classical
  rw [simplicialEmbedding_apply]
  congr 1
  simp only [coe_modelCellNormal, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib,
    PiLp.ofLp_single, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **The embedding is isometric.** For centres at common distance `d > 0` from each other,
`⟪ι z, ι w⟫ = ⟪z, w⟫`. -/
theorem inner_simplicialEmbedding {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) (z w : simplexTangent (Fin q)) :
    ⟪simplicialEmbedding p d z, simplicialEmbedding p d w⟫ = ⟪z, w⟫ := by
  rw [simplicialEmbedding_apply, simplicialEmbedding_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sum_smul_sum_smul_of_norm_sub_eq hp
      (mem_simplexTangent.1 z.property) (mem_simplexTangent.1 w.property),
    Submodule.coe_inner, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (w.val _)]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- The embedding `ι` as a linear isometry, for centres at common distance `d > 0`. -/
def simplicialEmbeddingₗᵢ {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) : simplexTangent (Fin q) →ₗᵢ[ℝ] E :=
  (simplicialEmbedding p d).isometryOfInner (inner_simplicialEmbedding hd hp)

/-- The linear isometry `simplicialEmbeddingₗᵢ` is the map `simplicialEmbedding p d`. -/
@[simp]
theorem coe_simplicialEmbeddingₗᵢ {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    ⇑(simplicialEmbeddingₗᵢ hd hp) = simplicialEmbedding p d :=
  (rfl)

/-- The linear map underlying `simplicialEmbeddingₗᵢ` is `simplicialEmbedding p d`. -/
@[simp]
theorem toLinearMap_simplicialEmbeddingₗᵢ {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    (simplicialEmbeddingₗᵢ hd hp).toLinearMap = simplicialEmbedding p d :=
  LinearMap.isometryOfInner_toLinearMap _ _

/-- The apex of the simplicial cluster in the model: the sum-zero vector
`x_k = ‖p_k‖² / (√2 d) − (1/q) Σ_l ‖p_l‖² / (√2 d)`, with coordinate differences
`x_j − x_i = (‖p_j‖² − ‖p_i‖²) / (√2 d)`. -/
def simplicialApex (p : Fin q → E) (d : ℝ) : simplexTangent (Fin q) :=
  ⟨WithLp.toLp 2 fun k => ‖p k‖ ^ 2 / (√2 * d) - (∑ l, ‖p l‖ ^ 2 / (√2 * d)) / q, by
    rw [mem_simplexTangent]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · field_simp
      ring⟩

/-- The scalar identity `(√2 / d)(a / 2) = a / (√2 d)` relating `ι*` to the apex. -/
private theorem sqrt_two_div_mul_half (d a : ℝ) : √2 / d * (a / 2) = a / (√2 * d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring

omit [InnerProductSpace ℝ E] in
/-- The coordinates of the apex. -/
theorem simplicialApex_apply (p : Fin q → E) (d : ℝ) (k : Fin q) :
    (simplicialApex p d).val k =
      ‖p k‖ ^ 2 / (√2 * d) - (∑ l, ‖p l‖ ^ 2 / (√2 * d)) / q :=
  (rfl)

omit [InnerProductSpace ℝ E] in
/-- The coordinate differences of the apex. -/
theorem simplicialApex_sub (p : Fin q → E) (d : ℝ) (i j : Fin q) :
    (simplicialApex p d).val j - (simplicialApex p d).val i =
      (‖p j‖ ^ 2 - ‖p i‖ ^ 2) / (√2 * d) := by
  rw [simplicialApex_apply, simplicialApex_apply]
  ring

omit [InnerProductSpace ℝ E] in
/-- When every centre has the same norm, the apex of the simplicial cluster is `0`. -/
theorem simplicialApex_eq_zero {p : Fin q → E} {r : ℝ} (d : ℝ) (hp : ∀ k, ‖p k‖ = r) :
    simplicialApex p d = 0 :=
  simplexTangent.ext_of_sub fun i j => by simp [simplicialApex_sub, hp]

variable [FiniteDimensional ℝ E]

/-- The coordinate differences of `ι* y` are `(√2 / d) ⟪y, p_j − p_i⟫`. -/
theorem adjoint_simplicialEmbedding_sub (p : Fin q → E) (d : ℝ) (y : E) (i j : Fin q) :
    (LinearMap.adjoint (simplicialEmbedding p d) y).val j -
        (LinearMap.adjoint (simplicialEmbedding p d) y).val i =
      (√2 / d) * ⟪y, p j - p i⟫ := by
  rw [← inner_modelCellNormal, real_inner_comm, LinearMap.adjoint_inner_right,
    simplicialEmbedding_modelCellNormal, real_inner_smul_left, real_inner_comm]

/-- **`ι* ∘ ι = id`.** For centres at common distance `d > 0` from each other, the adjoint of the
isometric embedding `ι` is a left inverse of `ι`. -/
theorem adjoint_simplicialEmbedding_simplicialEmbedding {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) (z : simplexTangent (Fin q)) :
    LinearMap.adjoint (simplicialEmbedding p d) (simplicialEmbedding p d z) = z :=
  LinearMap.congr_fun (LinearIsometry.adjoint_comp_self' (simplicialEmbeddingₗᵢ hd hp)) z

/-- **Simplicial clusters come from the canonical model.** For any centres `p` and any `d > 0`,
the strict Voronoi cell of `p_i` is the preimage, under the adjoint `ι*` of the map
`ι = simplicialEmbedding p d`, of the translated model cell `x + Ω^m_i` with apex
`x = simplicialApex p d`. When the centres are at common distance `d` from each other, `ι` is a
linear isometric embedding with `ι* ∘ ι = id`
(`TauCeti.adjoint_simplicialEmbedding_simplicialEmbedding`), so this preimage is
`ι(x + Ω^m_i) ⊕ (range ι)ᗮ`. -/
theorem strictVoronoiCell_eq_preimage_translatedModelCell {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (i : Fin q) :
    strictVoronoiCell p i = LinearMap.adjoint (simplicialEmbedding p d) ⁻¹'
      translatedModelCell (simplicialApex p d) i := by
  ext y
  rw [strictVoronoiCell_eq_iInter_inner_sub_lt p i 0, mem_preimage, mem_translatedModelCell,
    mem_modelCell]
  simp only [sub_zero, mem_iInter, mem_ofPred_eq, Subtype.forall, Submodule.coe_sub,
    PiLp.sub_apply]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have h := adjoint_simplicialEmbedding_sub p d y i j
  have ha := simplicialApex_sub p d i j
  have hs : 0 < √2 := Real.sqrt_pos.2 zero_lt_two
  have hc := sqrt_two_div_mul_half d (‖p j‖ ^ 2 - ‖p i‖ ^ 2)
  constructor
  · intro hlt
    have := mul_lt_mul_of_pos_left hlt (div_pos hs hd)
    linarith
  · intro hlt
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) (div_pos hs hd).le
    linarith

/-- **The apex is the image of a circumcentre.** If `c` is at the same distance from every centre,
then `ι* c` is the apex `simplicialApex p d`. When the centres are at common distance `d > 0` from
each other, so that `ι* ∘ ι = id`, `ι(x)` is therefore the orthogonal projection of `c` onto the
range of `ι`. -/
theorem adjoint_simplicialEmbedding_eq_simplicialApex {p : Fin q → E} {d : ℝ}
    {c : E} {r : ℝ} (hc : ∀ k, ‖p k - c‖ = r) :
    LinearMap.adjoint (simplicialEmbedding p d) c = simplicialApex p d := by
  -- Both are sum-zero vectors with the same coordinate differences.
  refine simplexTangent.ext_of_sub fun i j => ?_
  rw [adjoint_simplicialEmbedding_sub, simplicialApex_sub]
  have hj := norm_sub_sq_real (p j) c
  have hi := norm_sub_sq_real (p i) c
  rw [hc] at hj hi
  have hinner : ⟪c, p j - p i⟫ = (‖p j‖ ^ 2 - ‖p i‖ ^ 2) / 2 := by
    rw [inner_sub_right, real_inner_comm (p j) c, real_inner_comm (p i) c]
    linarith
  rw [hinner, sqrt_two_div_mul_half]

/-! ### The converse: every cylinder over a model cluster is simplicial -/

omit [FiniteDimensional ℝ E] in
/-- For a linear isometric embedding `ι` and any `x`, the points `ι(x + r_k)`, with
`r_k = q e_k − (1, …, 1)` the cell rays, are at common distance `q √2` from each other. -/
theorem norm_map_add_modelCellRay_sub (ι : simplexTangent (Fin q) →ₗᵢ[ℝ] E)
    (x : simplexTangent (Fin q)) {i j : Fin q} (hij : i ≠ j) :
    ‖ι (x + modelCellRay i) - ι (x + modelCellRay j)‖ = q * √2 := by
  rw [← map_sub, ι.norm_map, add_sub_add_left_eq_sub, modelCellRay_sub, norm_smul,
    norm_modelCellNormal hij.symm, Real.norm_natCast]

/-- **Every cylinder over a translated model cell is a strict Voronoi cell.** For a linear isometric
embedding `ι : simplexTangent (Fin q) → E` and any apex `x`, the cylinder
`ι(x + Ω^m_i) ⊕ (range ι)ᗮ`, the preimage of `x + Ω^m_i` under the adjoint of `ι`, is the strict
Voronoi cell of the `i`-th of the points `ι(x + r_k)`, with `r_k = q e_k − (1, …, 1)`. These
centres are at common distance from each other (`TauCeti.norm_map_add_modelCellRay_sub`). -/
theorem strictVoronoiCell_map_add_modelCellRay (ι : simplexTangent (Fin q) →ₗᵢ[ℝ] E)
    (x : simplexTangent (Fin q)) (i : Fin q) :
    strictVoronoiCell (fun k => ι (x + modelCellRay k)) i =
      LinearMap.adjoint ι.toLinearMap ⁻¹' translatedModelCell x i := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Fin.pos i)
  have hr (k : Fin q) : ‖ι (x + modelCellRay k) - ι x‖ = √(q * (q - 1)) := by
    rw [← map_sub, ι.norm_map, add_sub_cancel_left, ← norm_modelCellRay_sq k,
      Real.sqrt_sq (norm_nonneg _)]
  rw [strictVoronoiCell_eq_iInter_inner_sub_neg _ i hr, translatedModelCell_eq_iInter,
    preimage_iInter]
  refine iInter_congr fun j => ?_
  ext y
  have hsub : ι (x + modelCellRay j) - ι (x + modelCellRay i) =
      (q : ℝ) • ι (modelCellNormal i j) := by
    rw [← map_sub, add_sub_add_left_eq_sub, modelCellRay_sub, map_smul]
  have hadj : ⟪y - ι x, ι (modelCellNormal i j)⟫ =
      ⟪LinearMap.adjoint ι.toLinearMap y - x, modelCellNormal i j⟫ := by
    rw [inner_sub_left, inner_sub_left, LinearMap.adjoint_inner_left, ι.coe_toLinearMap,
      ι.inner_map_map]
  rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, hsub, real_inner_smul_right, hadj,
    inner_sub_left]
  exact ⟨fun h => sub_neg.1 (neg_of_mul_neg_right h hq.le),
    fun h => mul_neg_of_pos_of_neg hq (sub_neg.2 h)⟩

/-! ### Simplicial Gaussian clusters -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The **simplicial cluster** with centres `p_0, …, p_{q−1}` at common distance `d > 0` from each
other, `2 ≤ q`: the Gaussian cluster of `E` whose cells are the strict Voronoi cells
`{y | ‖y − p_i‖ < ‖y − p_j‖ for all j ≠ i}` of the centres. It is the cylinder over the translated
model cluster `x + Ω^m`, `x = simplicialApex p d`, along `simplicialEmbeddingₗᵢ`
(`TauCeti.simplicialCluster_eq_cylinder`). -/
def simplicialCluster (hq : 2 ≤ q) {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) : Cluster (gaussianWeight E) q :=
  (modelCluster hq (simplicialApex p d)).cylinder (simplicialEmbeddingₗᵢ hd hp)

/-- The simplicial cluster is the cylinder over the translated model cluster. -/
theorem simplicialCluster_eq_cylinder (hq : 2 ≤ q) {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    simplicialCluster hq hd hp =
      (modelCluster hq (simplicialApex p d)).cylinder (simplicialEmbeddingₗᵢ hd hp) :=
  (rfl)

/-- The cells of the simplicial cluster are the strict Voronoi cells of its centres. -/
@[simp]
theorem simplicialCluster_cell (hq : 2 ≤ q) {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) (i : Fin q) :
    (simplicialCluster hq hd hp).cell i = strictVoronoiCell p i := by
  rw [simplicialCluster_eq_cylinder, Cluster.cylinder_cell, modelCluster_cell,
    toLinearMap_simplicialEmbeddingₗᵢ]
  exact (strictVoronoiCell_eq_preimage_translatedModelCell hd i).symm

/-- **The cylinder over a translated model cluster is a simplicial cluster**, with centres
`ι(x + r_k)`, `r_k = q e_k − (1, …, 1)`, at common distance `q √2`. -/
theorem cylinder_modelCluster (hq : 2 ≤ q) (ι : simplexTangent (Fin q) →ₗᵢ[ℝ] E)
    (x : simplexTangent (Fin q)) :
    (modelCluster hq x).cylinder ι =
      simplicialCluster hq (p := fun k => ι (x + modelCellRay k)) (d := q * √2) (by positivity)
        fun _ _ hij => norm_map_add_modelCellRay_sub ι x hij := by
  refine Cluster.ext (funext fun i => ?_)
  rw [Cluster.cylinder_cell, modelCluster_cell, simplicialCluster_cell,
    strictVoronoiCell_map_add_modelCellRay]

/-- **The Gaussian measures of the cells of a simplicial cluster** are those of the cells of the
translated model cluster: `γ_E(Ω_i) = γ(x + Ω^m_i)` for the standard Gaussian measures of `E` and
of `simplexTangent (Fin q)`, with `x = simplicialApex p d`. -/
theorem stdGaussian_strictVoronoiCell {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) (i : Fin q) :
    stdGaussian E (strictVoronoiCell p i) =
      stdGaussian (simplexTangent (Fin q)) (translatedModelCell (simplicialApex p d) i) := by
  rw [strictVoronoiCell_eq_preimage_translatedModelCell hd i,
    ← toLinearMap_simplicialEmbeddingₗᵢ hd hp]
  exact (simplicialEmbeddingₗᵢ hd hp).stdGaussian_preimage_adjoint _

/-- **The total Gaussian perimeter of a simplicial cluster** is that of the translated model
cluster: `P_γ(Ω) = P_γ(x + Ω^m)`, with `x = simplicialApex p d`. -/
theorem perimeter_simplicialCluster (hq : 2 ≤ q) {p : Fin q → E} {d : ℝ} (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    (simplicialCluster hq hd hp).perimeter = (modelCluster hq (simplicialApex p d)).perimeter :=
  Cluster.perimeter_cylinder _ _

end TauCeti
