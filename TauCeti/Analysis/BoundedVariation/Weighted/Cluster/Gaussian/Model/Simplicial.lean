/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import TauCeti.Geometry.Euclidean.StrictVoronoi
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Simplicial clusters are pulled back from the canonical model cells

Let `p_0, …, p_{q−1}` be points of a finite-dimensional real inner product space `E` at a common
positive distance `d` from each other. Their strict Voronoi cells
`Ω_i = {y | ‖y − p_i‖ < ‖y − p_j‖ for all j ≠ i}` (`TauCeti.strictVoronoiCell`) are the cells of
the simplicial cluster with centres `p`. This file identifies them with the canonical model cells
on the tangent space `simplexTangent (Fin q)` of the probability simplex.

The linear map `ι(z) = (√2 / d) Σ_k z_k p_k` on `simplexTangent (Fin q)`
(`TauCeti.simplicialEmbedding`) is a linear isometric embedding into `E`
(`TauCeti.inner_simplicialEmbedding`, `TauCeti.simplicialEmbeddingₗᵢ`): on sum-zero vectors the
Gram matrix `⟪p_k, p_l⟫` acts as `d²/2` times the identity, because its off-diagonal part
`−‖p_k − p_l‖²/2 = −d²/2` is constant. It sends the normal `e_j − e_i` to `(√2 / d)(p_j − p_i)`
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

## Main statements

* `TauCeti.simplicialEmbedding`, `TauCeti.simplicialEmbeddingₗᵢ`: the embedding `ι`;
* `TauCeti.simplicialApex`: the apex `x`;
* `TauCeti.adjoint_simplicialEmbedding_simplicialEmbedding`: `ι* ∘ ι = id`;
* `TauCeti.strictVoronoiCell_eq_preimage_translatedModelCell`: `Ω_i = ι*⁻¹(x + Ω^m_i)`;
* `TauCeti.adjoint_simplicialEmbedding_eq_simplicialApex`: `x = ι* c` for an equidistant `c`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022). Simplicial clusters and their reduction to the canonical model follow
  this paper.
-/

public section

noncomputable section

open Set Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : ℕ}

/-- The linear map `ι(z) = (√2 / d) Σ_k z_k p_k` from the tangent space of the probability simplex
into `E`. For centres `p` at common distance `d > 0` from each other it is a linear isometric
embedding (`TauCeti.inner_simplicialEmbedding`). -/
def simplicialEmbedding (p : Fin q → E) (d : ℝ) : simplexTangent (Fin q) →ₗ[ℝ] E where
  toFun z := (√2 / d) • ∑ k, z.val k • p k
  map_add' z w := by
    simp only [Submodule.coe_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a z := by
    simp only [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply]
    rw [smul_comm]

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
  classical
  have hz := mem_simplexTangent.1 z.property
  have hw := mem_simplexTangent.1 w.property
  -- The Gram matrix: `⟪p_k, p_l⟫ = (‖p_k‖² + ‖p_l‖² − d²)/2 + (d²/2) δ_kl`.
  have hgram (k l : Fin q) : ⟪p k, p l⟫ =
      (‖p k‖ ^ 2 + ‖p l‖ ^ 2 - d ^ 2) / 2 + (if k = l then d ^ 2 / 2 else 0) := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    by_cases hkl : k = l
    · subst hkl
      simp only [sub_self, norm_zero, ↓reduceIte]
      ring
    · simp only [hp k l hkl, hkl, ↓reduceIte, add_zero]
      ring
  have key : ⟪∑ k, z.val k • p k, ∑ l, w.val l • p l⟫ = d ^ 2 / 2 * ∑ k, z.val k * w.val k := by
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hgram]
    have h (k l : Fin q) : z.val k * (w.val l * ((‖p k‖ ^ 2 + ‖p l‖ ^ 2 - d ^ 2) / 2 +
        if k = l then d ^ 2 / 2 else 0)) =
        z.val k * (‖p k‖ ^ 2 / 2) * w.val l + z.val k * (w.val l * (‖p l‖ ^ 2 / 2)) -
          d ^ 2 / 2 * (z.val k * w.val l) +
            (if k = l then d ^ 2 / 2 * (z.val k * w.val l) else 0) := by
      split_ifs <;> ring
    simp_rw [h]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hw, hz, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero, zero_mul,
      zero_add, sub_zero]
  rw [simplicialEmbedding_apply, simplicialEmbedding_apply, real_inner_smul_left,
    real_inner_smul_right, key, Submodule.coe_inner, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have h2 : √2 / d * (√2 / d * (d ^ 2 / 2)) = 1 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (√2 / d), h2, one_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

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

end TauCeti
