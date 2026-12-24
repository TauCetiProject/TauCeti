/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Archimedean coordinates in a framed hermitian space

The inverse archimedean frame of a framed hermitian space `V` turns an infinite adelic vector `z`
into complex coordinates `V.adeleCoords z`, one for each index and infinite place, with the
Euclidean norm on all of them together. A rational vector `y` has the archimedean coordinates
`V.archCoords y` of its diagonal image, and its length `V.vectorLength y` is their norm. The
coordinates define a rational linear map with dense image and determine the rational vector, so
the length is a norm on rational vectors and bounds the coordinates at each infinite place, and
those of bounded combinations of short vectors
(`TauCeti.FramedHermitianSpace.norm_inv_frame_mulVec_sum_apply_le`). Lengths in two framed
spaces compare as the local coordinates do at every infinite place
(`TauCeti.FramedHermitianSpace.vectorLength_le_mul_of_forall_norm_archCoordsAt_le`).
When the archimedean frame is the identity, the coordinates of `y` are the images
`w.embedding (y i)` (`TauCeti.FramedHermitianSpace.archCoords_apply_eq_embedding`).

These are the coordinates in which the first minimum of `V`
(`TauCeti.FramedHermitianSpace.firstMinimum`) is measured.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The coordinates of an infinite adelic vector in the inverse archimedean frame, read in `ℂ`
at each infinite place, with the Euclidean norm on all coordinates together. -/
def adeleCoords (z : ι → InfiniteAdeleRing E) : EuclideanSpace ℂ (ι × InfinitePlace E) :=
  WithLp.toLp 2 fun p ↦ InfinitePlace.Completion.extensionEmbedding p.2
    (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z) p.1 p.2)

/-- A single coordinate of an infinite adelic vector in the inverse frame. -/
@[simp]
theorem adeleCoords_apply (z : ι → InfiniteAdeleRing E) (i : ι) (w : InfinitePlace E) :
    V.adeleCoords z (i, w) = InfinitePlace.Completion.extensionEmbedding w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z) i w) :=
  (rfl)

/-- The coordinates of a rational vector in the inverse archimedean frame: the adelic
coordinates of its diagonal image. -/
def archCoords (y : ι → E) : EuclideanSpace ℂ (ι × InfinitePlace E) :=
  V.adeleCoords (algebraMap E (InfiniteAdeleRing E) ∘ y)

/-- The archimedean coordinates of a rational vector are the adelic coordinates of its image. -/
theorem archCoords_eq_adeleCoords (y : ι → E) :
    V.archCoords y = V.adeleCoords (algebraMap E (InfiniteAdeleRing E) ∘ y) :=
  (rfl)

/-- A single archimedean coordinate in the inverse frame. -/
@[simp]
theorem archCoords_apply (y : ι → E) (i : ι) (w : InfinitePlace E) :
    V.archCoords y (i, w) = InfinitePlace.Completion.extensionEmbedding w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w) :=
  (rfl)

/-- If the archimedean component of the frame is the identity, the archimedean coordinates of a
rational vector are its images under the embeddings `w.embedding`. -/
theorem archCoords_apply_eq_embedding (hV : V.frame.1 = 1) (y : ι → E) (i : ι)
    (w : InfinitePlace E) : V.archCoords y (i, w) = w.embedding (y i) := by
  rw [archCoords_apply, hV, inv_one, Units.val_one, one_mulVec, Function.comp_apply,
    InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]

/-- The archimedean coordinates of a rational vector at a single infinite place `w`. -/
def archCoordsAt (w : InfinitePlace E) (y : ι → E) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ V.archCoords y (i, w)

/-- A single coordinate of `V.archCoordsAt w y`. -/
@[simp]
theorem archCoordsAt_apply (w : InfinitePlace E) (y : ι → E) (i : ι) :
    V.archCoordsAt w y i = V.archCoords y (i, w) :=
  (rfl)

/-- The zero vector has zero archimedean coordinates. -/
@[simp]
theorem archCoords_zero : V.archCoords 0 = 0 := by
  have h : algebraMap E (InfiniteAdeleRing E) ∘ (0 : ι → E) = 0 := by
    ext _
    exact map_zero _
  ext ⟨i, w⟩
  rw [archCoords_apply, h, mulVec_zero]
  exact map_zero _

/-- The archimedean coordinates are additive. -/
@[simp]
theorem archCoords_add (y z : ι → E) : V.archCoords (y + z) = V.archCoords y + V.archCoords z := by
  have h : algebraMap E (InfiniteAdeleRing E) ∘ (y + z) =
      algebraMap E (InfiniteAdeleRing E) ∘ y + algebraMap E (InfiniteAdeleRing E) ∘ z := by
    ext i
    exact map_add _ _ _
  ext ⟨i, w⟩
  simp only [PiLp.add_apply, archCoords_apply, h, mulVec_add, Pi.add_apply,
    InfiniteAdeleRing.add_apply, map_add]

/-- The unscaled archimedean coordinates as a rational linear map. -/
def archCoordsLinearMap : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  AddMonoidHom.toRatLinearMap
    { toFun := V.archCoords
      map_zero' := V.archCoords_zero
      map_add' := V.archCoords_add }

/-- The rational linear map gives the unscaled coordinates. -/
@[simp] theorem archCoordsLinearMap_apply (x : ι → E) :
    V.archCoordsLinearMap x = V.archCoords x := by
  rw [archCoordsLinearMap, AddMonoidHom.coe_toRatLinearMap]
  rfl

/-- The rational points are dense in the unscaled archimedean coordinates. -/
theorem denseRange_archCoordsLinearMap : DenseRange V.archCoordsLinearMap := by
  let A := V.frame.1
  have hsurj : Function.Surjective V.adeleCoords := by
    intro u
    have h (i : ι) (w : InfinitePlace E) : ∃ z : w.Completion,
        InfinitePlace.Completion.extensionEmbedding w z = u (i, w) :=
      InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
        ((inferInstance : IsTotallyComplex E).isComplex w) _
    choose z hz using h
    refine ⟨(A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z, ?_⟩
    ext ⟨i, w⟩
    simp [A, mulVec_mulVec, hz]
  have hcont : Continuous V.adeleCoords := by
    unfold adeleCoords
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, w⟩ ↦ ?_)
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      ((continuous_apply w).comp ((continuous_apply i).comp
        (continuous_const.matrix_mulVec continuous_id)))
  have hcomp : ⇑V.archCoordsLinearMap =
      V.adeleCoords ∘ Pi.map (fun _ : ι ↦ algebraMap E (InfiniteAdeleRing E)) := by
    funext x
    have hx : Pi.map (fun _ : ι ↦ algebraMap E (InfiniteAdeleRing E)) x =
        algebraMap E (InfiniteAdeleRing E) ∘ x :=
      funext fun i ↦ by rw [Pi.map_apply, Function.comp_apply]
    rw [V.archCoordsLinearMap_apply, V.archCoords_eq_adeleCoords, Function.comp_apply, hx]
  rw [hcomp]
  exact hsurj.denseRange.comp
    (DenseRange.piMap fun _ : ι ↦ InfiniteAdeleRing.denseRange_algebraMap E) hcont

/-- A rationally spanning submodule has full real span in the unscaled archimedean
coordinates. -/
theorem span_map_archCoordsLinearMap_eq_top (L : Submodule ℤ (ι → E))
    (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤) :
    Submodule.span ℝ (L.map (V.archCoordsLinearMap.restrictScalars ℤ) :
      Set (EuclideanSpace ℂ (ι × InfinitePlace E))) = ⊤ := by
  simpa only [Submodule.map_coe, LinearMap.coe_restrictScalars] using
    V.denseRange_archCoordsLinearMap.span_image_eq_top (𝕜 := ℝ) hL

/-- Negating a vector negates its archimedean coordinates. -/
@[simp]
theorem archCoords_neg (y : ι → E) : V.archCoords (-y) = -V.archCoords y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← archCoords_add, neg_add_cancel, archCoords_zero]

/-- Subtraction of rational vectors becomes subtraction in the inverse frame. -/
@[simp]
theorem archCoords_sub (y z : ι → E) : V.archCoords (y - z) = V.archCoords y - V.archCoords z := by
  simp only [sub_eq_add_neg, archCoords_add, archCoords_neg]

/-- Scaling a rational vector scales each archimedean coordinate by the image of the scalar
at that place. -/
theorem archCoords_smul_apply (a : E) (y : ι → E) (i : ι) (w : InfinitePlace E) :
    V.archCoords (a • y) (i, w) =
      InfinitePlace.Completion.extensionEmbedding w (algebraMap E (InfiniteAdeleRing E) a w) *
        V.archCoords y (i, w) := by
  have hy : algebraMap E (InfiniteAdeleRing E) ∘ (a • y) =
      algebraMap E (InfiniteAdeleRing E) a • (algebraMap E (InfiniteAdeleRing E) ∘ y) := by
    funext j
    exact map_mul _ _ _
  simp only [archCoords_apply, hy, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    InfiniteAdeleRing.mul_apply, map_mul]

/-- The zero vector has zero local archimedean coordinates. -/
@[simp]
theorem archCoordsAt_zero (w : InfinitePlace E) : V.archCoordsAt w 0 = 0 := by
  ext i
  simp [archCoordsAt_apply]

/-- The local archimedean coordinates at an infinite place `w` are additive. -/
@[simp]
theorem archCoordsAt_add (w : InfinitePlace E) (y z : ι → E) :
    V.archCoordsAt w (y + z) = V.archCoordsAt w y + V.archCoordsAt w z := by
  ext i
  simp [archCoordsAt_apply]

/-- Negating a vector negates its local archimedean coordinates. -/
@[simp]
theorem archCoordsAt_neg (w : InfinitePlace E) (y : ι → E) :
    V.archCoordsAt w (-y) = -V.archCoordsAt w y := by
  ext i
  simp [archCoordsAt_apply]

/-- Subtraction of rational vectors becomes subtraction in the inverse frame at each infinite
place. -/
@[simp]
theorem archCoordsAt_sub (w : InfinitePlace E) (y z : ι → E) :
    V.archCoordsAt w (y - z) = V.archCoordsAt w y - V.archCoordsAt w z := by
  ext i
  simp only [archCoordsAt_apply, PiLp.sub_apply, archCoords_sub]

/-- The archimedean coordinates determine the rational vector. -/
theorem archCoords_injective : Function.Injective V.archCoords := by
  intro y z h
  have hcoords :
      (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ y) =
        (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ z) := by
    funext i w
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    simpa only [archCoords_apply] using
      congrArg (fun a : EuclideanSpace ℂ (ι × InfinitePlace E) ↦ a (i, w)) h
  have heq := mulVec_injective_of_isUnit V.frame.1⁻¹.isUnit hcoords
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  funext i
  exact (algebraMap E w.Completion).injective (congrArg (fun a ↦ a i w) heq)

/-- The Euclidean length of a rational vector in the inverse archimedean frame. -/
def vectorLength (y : ι → E) : ℝ := ‖V.archCoords y‖

/-- The length is the norm of all archimedean coordinates together. -/
theorem vectorLength_def (y : ι → E) : V.vectorLength y = ‖V.archCoords y‖ :=
  (rfl)

/-- The squared length of a rational vector is the sum over the infinite places of the squared
norms of its local archimedean coordinates. -/
theorem vectorLength_sq_eq_sum_norm_archCoordsAt_sq (y : ι → E) :
    V.vectorLength y ^ 2 = ∑ w : InfinitePlace E, ‖V.archCoordsAt w y‖ ^ 2 := by
  simp only [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
    archCoordsAt_apply]

/-- The zero vector has length zero. -/
@[simp]
theorem vectorLength_zero : V.vectorLength 0 = 0 := by
  rw [vectorLength_def, archCoords_zero, norm_zero]

/-- Lengths are nonnegative. -/
theorem vectorLength_nonneg (y : ι → E) : 0 ≤ V.vectorLength y := norm_nonneg _

/-- In the standard space, every standard basis vector has length `√f`, where `f` is the
number of infinite places. -/
@[simp]
theorem vectorLength_standard_single {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ) :
    (standard E κ).vectorLength (Pi.single j 1) = √(Fintype.card (InfinitePlace E) : ℝ) := by
  rw [← Real.sqrt_sq (vectorLength_nonneg _ _), vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
  simp [EuclideanSpace.norm_sq_eq, Pi.single_apply, apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]

/-- In the standard space, the squared length of a rational vector `y` is
`∑_i ∑_w w(y_i)²`, the sum over all coordinates and infinite places. -/
theorem vectorLength_standard_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → E) :
    (standard E κ).vectorLength y ^ 2 = ∑ i, ∑ w : InfinitePlace E, w (y i) ^ 2 := by
  rw [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [archCoords_apply_eq_embedding _ (congrArg Prod.fst (frame_standard (E := E) (ι := κ))),
    InfinitePlace.norm_embedding_eq]

/-- Only the zero vector has length zero. -/
@[simp]
theorem vectorLength_eq_zero_iff {y : ι → E} : V.vectorLength y = 0 ↔ y = 0 := by
  rw [vectorLength_def, norm_eq_zero, ← V.archCoords_zero, V.archCoords_injective.eq_iff]

/-- Negation preserves length. -/
@[simp]
theorem vectorLength_neg (y : ι → E) : V.vectorLength (-y) = V.vectorLength y := by
  rw [vectorLength_def, archCoords_neg, norm_neg, vectorLength_def]

/-- Every nonzero rational vector has positive length. -/
theorem vectorLength_pos {y : ι → E} (hy : y ≠ 0) : 0 < V.vectorLength y :=
  lt_of_le_of_ne (V.vectorLength_nonneg y) (Ne.symm (V.vectorLength_eq_zero_iff.not.2 hy))

/-- Length satisfies the triangle inequality. -/
theorem vectorLength_add_le (y z : ι → E) :
    V.vectorLength (y + z) ≤ V.vectorLength y + V.vectorLength z := by
  rw [vectorLength_def, archCoords_add]
  exact norm_add_le _ _

/-- **Comparing lengths place by place.** If at every infinite place the local archimedean
coordinates of `a` in `V` have norm at most `r` times those of `b` in `V'`, then
`‖a‖_V ≤ r ‖b‖_{V'}`. -/
theorem vectorLength_le_mul_of_forall_norm_archCoordsAt_le {V' : FramedHermitianSpace E s}
    {a b : ι → E} {r : ℝ}
    (h : ∀ w : InfinitePlace E, ‖V.archCoordsAt w a‖ ≤ r * ‖V'.archCoordsAt w b‖) :
    V.vectorLength a ≤ r * V'.vectorLength b := by
  rcases le_or_gt 0 r with hr | hr
  · refine (pow_le_pow_iff_left₀ (V.vectorLength_nonneg a)
      (mul_nonneg hr (V'.vectorLength_nonneg b)) two_ne_zero).1 ?_
    rw [mul_pow, vectorLength_sq_eq_sum_norm_archCoordsAt_sq,
      vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.mul_sum]
    gcongr with w
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h w) 2
  · -- for `r < 0` all coordinates of `a` and `b` vanish
    have hb (w : InfinitePlace E) : ‖V'.archCoordsAt w b‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h w)) hr) (norm_nonneg _)
    have ha (w : InfinitePlace E) : ‖V.archCoordsAt w a‖ = 0 :=
      le_antisymm ((h w).trans_eq (by rw [hb w, mul_zero])) (norm_nonneg _)
    have h_zero {W : FramedHermitianSpace E s} {y : ι → E}
        (hy : ∀ w : InfinitePlace E, ‖W.archCoordsAt w y‖ = 0) : W.vectorLength y = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by simp [vectorLength_sq_eq_sum_norm_archCoordsAt_sq, hy])
    rw [h_zero ha, h_zero hb, mul_zero]

/-- A uniform lower bound for the absolute values of a scalar at the infinite places
bounds the factor by which it scales a vector's length from below. -/
theorem mul_vectorLength_le_vectorLength_smul (a : E) (y : ι → E) {R : ℝ}
    (hR : ∀ w : InfinitePlace E, R ≤ w a) :
    R * V.vectorLength y ≤ V.vectorLength (a • y) := by
  by_cases h : 0 ≤ R
  · rw [vectorLength_def, vectorLength_def, ← norm_smul_of_nonneg h]
    apply PiLp.norm_mono
    rintro ⟨i, w⟩
    simpa only [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg h, archCoords_smul_apply,
      norm_mul, InfinitePlace.Completion.norm_extensionEmbedding,
      InfiniteAdeleRing.norm_algebraMap_apply] using
      mul_le_mul_of_nonneg_right (hR w) (norm_nonneg (V.archCoords y (i, w)))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (V.vectorLength_nonneg y)).trans
      (V.vectorLength_nonneg _)

/-- Each local coordinate is bounded by the Euclidean length. -/
theorem norm_inv_frame_mulVec_apply_le_vectorLength (y : ι → E) (i : ι) (w : InfinitePlace E) :
    ‖((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w‖ ≤ V.vectorLength y := by
  have hnorm := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero _) (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w)
  rw [← hnorm, vectorLength_def, ← archCoords_apply]
  exact PiLp.norm_apply_le (V.archCoords y) (i, w)

/-- The entries of the coordinates `x_∞⁻¹ Z` of a matrix `Z` whose columns have length at most
`r` have norm at most `r` at every infinite place. -/
theorem norm_inv_frame_mul_apply_le {m : Type*} {Z : Matrix ι m E} {r : ℝ}
    (hZ : ∀ j, V.vectorLength (Z.col j) ≤ r) (i : ι) (j : m) (w : InfinitePlace E) :
    ‖((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      Z.map (algebraMap E (InfiniteAdeleRing E))) i j w‖ ≤ r := by
  have h : ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      Z.map (algebraMap E (InfiniteAdeleRing E))) i j =
      ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ Z.col j)) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [h]
  exact (V.norm_inv_frame_mulVec_apply_le_vectorLength _ i w).trans (hZ j)

/-- The local coordinates of `x_∞⁻¹ ∑ c i • z i` at an infinite place `w`, for vectors `z i`
(`i ∈ κ`) of length at most `δ` and coefficients `c i ∈ E_∞` whose components at `w` have norm at
most `R`, have norm at most `|κ| R δ`. -/
theorem norm_inv_frame_mulVec_sum_apply_le {κ : Type*} [Fintype κ] {δ R : ℝ} (z : κ → ι → E)
    (c : κ → InfiniteAdeleRing E) (hz : ∀ i, V.vectorLength (z i) ≤ δ) (k : ι)
    (w : InfinitePlace E) (hc : ∀ i, ‖c i w‖ ≤ R) :
    ‖((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        ∑ i, c i • (algebraMap E (InfiniteAdeleRing E) ∘ z i)) k w‖ ≤
      Fintype.card κ * R * δ := by
  simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_apply]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hc i) ((V.norm_inv_frame_mulVec_apply_le_vectorLength _ k w).trans (hz i))
    (norm_nonneg _) ((norm_nonneg _).trans (hc i))

/-- The local Euclidean norm at a single infinite place is bounded by the total length. -/
theorem norm_archCoordsAt_le_vectorLength (w : InfinitePlace E) (y : ι → E) :
    ‖V.archCoordsAt w y‖ ≤ V.vectorLength y := by
  have hsq : ‖V.archCoordsAt w y‖ ^ 2 ≤ V.vectorLength y ^ 2 := by
    rw [vectorLength_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (f := fun v : InfinitePlace E ↦ ∑ i : ι, ‖V.archCoords y (i, v)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
  exact le_of_sq_le_sq hsq (V.vectorLength_nonneg y)

-- Not `@[simp]`: `simp` rewrites `N • y` to `↑N * y` on `ι → E` first (`nsmul_eq_mul`).
/-- Scaling a vector by a natural number scales its archimedean coordinates. -/
theorem archCoords_nsmul (N : ℕ) (y : ι → E) : V.archCoords (N • y) = N • V.archCoords y :=
  map_nsmul (AddMonoidHom.mk' V.archCoords V.archCoords_add) N y

-- Not `@[simp]`, for the same reason as `archCoords_nsmul`.
/-- Scaling a vector by a natural number scales its local archimedean coordinates. -/
theorem archCoordsAt_nsmul (w : InfinitePlace E) (N : ℕ) (y : ι → E) :
    V.archCoordsAt w (N • y) = N • V.archCoordsAt w y :=
  map_nsmul (AddMonoidHom.mk' (V.archCoordsAt w) (V.archCoordsAt_add w)) N y

-- Not `@[simp]`, for the same reason as `archCoords_nsmul`.
/-- Scaling a vector by a natural number scales its length. -/
theorem vectorLength_nsmul (N : ℕ) (y : ι → E) : V.vectorLength (N • y) = N * V.vectorLength y := by
  rw [vectorLength_def, archCoords_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
    vectorLength_def]

end TauCeti.FramedHermitianSpace
