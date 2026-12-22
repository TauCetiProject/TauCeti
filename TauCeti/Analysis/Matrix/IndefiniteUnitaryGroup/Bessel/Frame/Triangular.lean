/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Volume
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Inverse

/-!
# Triangular negative frames at a point of the Bessel group

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` indexed by `κ` and one
vector `z` of norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `V₋` be the `-1`
eigenspace of `J`. For `y` in the unitary group of `J` and a matrix `P` of prescribed products
with the frame, a *triangular frame* (`TauCeti.IsBesselTriangularFrame`) is a family `ω` of
vectors of `y V₋` with `J`-Gram matrix `-1` whose products `fᴴ J ω` with the frame are `P L` for
a lower triangular `L`, which is then invertible
(`TauCeti.IsBesselTriangularFrame.det_ne_zero`).

Triangular frames exist as soon as `P` has independent columns
(`TauCeti.exists_isBesselTriangularFrame`): the vectors of `y V₋` with products `P` are
orthonormalised by Gram–Schmidt. The products of `ω` with each frame vector `e` are bounded by
the length of `y⁻¹ e` (`TauCeti.IsBesselTriangularFrame.norm_mul_apply_le`, from the bound
for any vector, `TauCeti.IsBesselTriangularFrame.norm_star_dotProduct_col_le`), so if some rows of
`P` form the identity, `|det L|` is bounded by the product of these lengths
(`TauCeti.IsBesselTriangularFrame.norm_det_le_prod`), so by `ρ ^ card m` when these lengths are
at most `ρ` (`TauCeti.IsBesselTriangularFrame.norm_det_le`).

These frames are used to bound from below the ratio of the volumes of the projections of `γ f`
and `f` to `y V₋`, whose negative powers are the weights of Schur's test at one real place.

## Main definitions and results

* `TauCeti.IsBesselTriangularFrame`: a triangular frame at `y` with products `P`.
* `TauCeti.exists_isBesselTriangularFrame`: existence for `P` with independent columns.
* `TauCeti.IsBesselTriangularFrame.norm_star_dotProduct_col_le`,
  `TauCeti.IsBesselTriangularFrame.norm_mul_apply_le`: the products with a vector `w` are bounded
  by the length of `y⁻¹ w`, in particular those with a frame vector `e`.
* `TauCeti.IsBesselTriangularFrame.norm_det_le_prod` and
  `TauCeti.IsBesselTriangularFrame.norm_det_le`: the bounds for `|det L|`.
* `TauCeti.IsBesselTriangularFrame.isBesselNegativeFrame`: a triangular frame whose products are
  dual to a subframe of the image of the frame under `γ` is a negative frame.
* `TauCeti.IsBesselTriangularFrame.norm_det_mul_le_besselFrameVolumeRatio`: the lower bound for
  the volume ratio `ν_γ(y)` in terms of `|det L|`.

Adapted from `New.RealPlace.IsTriangularBasis`, `New.RealPlace.exists_isTriangularBasis`,
`New.RealPlace.IsTriangularBasis.norm_dotProduct_J₁_mul_col_le_norm`,
`New.RealPlace.IsTriangularBasis.norm_det_le`, `New.RealPlace.IsTriangularBasis.isNegativeBasis`
and `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio`
(`src/New/Spanning/RemainingTerms/OneRealPlace.lean`)
in https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends
from lsernau/grh-lean. Here the products `P` are arbitrary with independent columns, instead of
the products of the frame with a dual basis of a subframe of its image under `γ`.
-/

public section

open Matrix WithLp
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {m : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J

/-- A *triangular frame* at `y` with products `P`: the columns of `ω` lie in `y V₋`, `V₋` the
`-1` eigenspace of `J`, they have `J`-Gram matrix `-1`, and their products `fᴴ J ω` with the
frame `f = (e₀, …, e_{r-1}, z)` are `P L` for a lower triangular `L`. Such an `L` is invertible
(`TauCeti.IsBesselTriangularFrame.det_ne_zero`). -/
structure IsBesselTriangularFrame (y : G) (P : Matrix (Fin (r + 1)) m ℂ)
    (ω : Matrix (BesselIndex r κ) m ℂ) (L : Matrix m m ℂ) : Prop where
  /-- The columns of `y⁻¹ ω` lie in `V₋`. -/
  splitGram_mul : J * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The `J`-Gram matrix of `ω` is `-1`. -/
  gram_eq_neg_one : ωᴴ * J * ω = -1
  /-- The products of the frame with `ω` are `P L`. -/
  products_eq : (J * ω).submatrix besselFrame id = P * L
  /-- `L` is lower triangular. -/
  isLowerTriangular : L.IsLowerTriangular

omit [Fintype κ] in
/-- `J` is Hermitian. -/
private theorem splitGram_conjTranspose : Jᴴ = J :=
  (isHermitian_hyperbolicGram (isHermitian_middleGram (star_one ℂ))).eq

/-- The products of the columns of `ω` with the vectors at `g`, read as rows, are the conjugate
transpose of the products read as columns. -/
private theorem conjTranspose_mul_splitGram_submatrix {n o : Type*}
    (ω : Matrix (BesselIndex r κ) n ℂ) (g : o → BesselIndex r κ) :
    (ωᴴ * J).submatrix id g = ((J * ω).submatrix g id)ᴴ := by
  rw [conjTranspose_submatrix, conjTranspose_mul, splitGram_conjTranspose]

/-- `J (1 - J) = -(1 - J)`, as `J * J = 1`. -/
private theorem splitGram_mul_one_sub {n : Type*} (M : Matrix (BesselIndex r κ) n ℂ) :
    J * ((1 - J) * M) = -((1 - J) * M) := by
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, splitGram_middleGram_one_mul_self,
    ← neg_sub, Matrix.neg_mul]

/-- The products of the frame `f` with `y (1 - J) f` form an invertible matrix. -/
private theorem isUnit_det_submatrix_one_sub_mul (y : G) :
    IsUnit (((1 - J) * y⁻¹.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)).submatrix
      besselFrame besselFrame).det := by
  have hvol := besselFrameVolume_pos y
  rw [besselFrameVolume_def, norm_pos_iff] at hvol
  simpa using hvol.isUnit

/-- If `y⁻¹ ω = (1 - J) F c`, `F` the frame, then the products of the frame with `ω` are
`-Qᴴ c`, `Q` the products of the frame with `y (1 - J) F`. -/
private theorem submatrix_splitGram_mul_eq_neg {n : Type*} {y : G}
    {ω : Matrix (BesselIndex r κ) n ℂ} {c : Matrix (Fin (r + 1)) n ℂ}
    (hc : y⁻¹.val.val * ω = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c)) :
    (J * ω).submatrix besselFrame id = -((((1 - J) * y⁻¹.val.val *
      (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)).submatrix besselFrame besselFrame)ᴴ *
        c) := by
  rw [← conjTranspose_conjTranspose ((J * ω).submatrix besselFrame id),
    ← conjTranspose_mul_splitGram_submatrix, ← Matrix.mul_one (ωᴴ * J),
    conjTranspose_mul_splitGram_mul_submatrix_besselFrame hc, conjTranspose_mul, conjTranspose_neg,
    conjTranspose_conjTranspose, Matrix.mul_neg]

/-- **Existence of triangular frames.** If the matrix `P` of products has independent columns,
then at every `y` there is a triangular frame with products `P`. -/
theorem exists_isBesselTriangularFrame (y : G) {P : Matrix (Fin (r + 1)) m ℂ}
    (hP : Function.Injective P.mulVec) :
    ∃ (ω : Matrix (BesselIndex r κ) m ℂ) (L : Matrix m m ℂ), IsBesselTriangularFrame y P ω L := by
  -- `Q` holds the products of `f` with `y (1 - J) f`; it is invertible.
  set F : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame
  set Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ((1 - J) * y⁻¹.val.val * 1).submatrix besselFrame besselFrame with hQ_def
  have hQ : IsUnit Q.det := isUnit_det_submatrix_one_sub_mul y
  -- `W = (1 - J) F c` lies in `V₋`, and `ω₀ = y W` has products `P` with the frame.
  set c : Matrix (Fin (r + 1)) m ℂ := -((Q⁻¹)ᴴ * P)
  set W : Matrix (BesselIndex r κ) m ℂ := (1 - J) * (F * c)
  set ω₀ : Matrix (BesselIndex r κ) m ℂ := y.val.val * W
  have hyW : y⁻¹.val.val * ω₀ = W := by
    simp only [ω₀, ← Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.one_mul]
  have hW : J * W = -W := splitGram_mul_one_sub _
  have h_prod : (J * ω₀).submatrix besselFrame id = P := by
    rw [submatrix_splitGram_mul_eq_neg (c := c) hyW, ← hQ_def, Matrix.mul_neg, neg_neg,
      ← Matrix.mul_assoc, ← conjTranspose_mul, nonsing_inv_mul _ hQ, conjTranspose_one,
      Matrix.one_mul]
  have h_gram : ω₀ᴴ * J * ω₀ = -(Wᴴ * W) := by
    rw [Matrix.mul_assoc, show ω₀ = y.val.val * W from rfl, conjTranspose_mul,
      Matrix.mul_assoc, unitaryGroupOf.conjTranspose_mul_mul_mul_cancel y W, hW, Matrix.mul_neg]
  -- The columns of `W` are independent, since those of `P` are.
  have hW_inj : Function.Injective W.mulVec := by
    intro x x' hx
    apply hP
    have hω₀ : (J * ω₀) *ᵥ x = (J * ω₀) *ᵥ x' := by
      simp only [ω₀, ← mulVec_mulVec, hx]
    rw [← h_prod, submatrix_id_mulVec, submatrix_id_mulVec, hω₀]
  -- Gram–Schmidt in the reversed order gives a lower triangular change of basis.
  obtain ⟨b, hb_tri, hb⟩ :=
    exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective
      (OrderDual.toDual : m → mᵒᵈ) hW_inj
  refine ⟨ω₀ * b.val, b.val,
    { splitGram_mul := ?_, gram_eq_neg_one := ?_, products_eq := ?_,
      isLowerTriangular := hb_tri }⟩
  · rw [← Matrix.mul_assoc y⁻¹.val.val ω₀, hyW, ← Matrix.mul_assoc, hW, Matrix.neg_mul]
  · calc (ω₀ * b.val)ᴴ * J * (ω₀ * b.val) = (b.val)ᴴ * (ω₀ᴴ * J * ω₀) * b.val := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = -((W * b.val)ᴴ * (W * b.val)) := by
          rw [h_gram]
          simp only [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hb]
  · rw [← Matrix.mul_assoc, submatrix_mul _ _ besselFrame id id Function.bijective_id, h_prod,
      submatrix_id_id]

namespace IsBesselTriangularFrame

variable {P : Matrix (Fin (r + 1)) m ℂ} {ω : Matrix (BesselIndex r κ) m ℂ} {L : Matrix m m ℂ}

/-- The columns of `y⁻¹ ω` are orthonormal. -/
theorem conjTranspose_inv_mul_mul_inv_mul_eq_one {y : G} (h : IsBesselTriangularFrame y P ω L) :
    (y⁻¹.val.val * ω)ᴴ * (y⁻¹.val.val * ω) = 1 := by
  have h_gram : (y⁻¹.val.val * ω)ᴴ * (J * (y⁻¹.val.val * ω)) = ωᴴ * J * ω := by
    rw [conjTranspose_mul, Matrix.mul_assoc, unitaryGroupOf.conjTranspose_mul_mul_mul_cancel y⁻¹ ω,
      Matrix.mul_assoc]
  rw [h.splitGram_mul, Matrix.mul_neg, h.gram_eq_neg_one] at h_gram
  exact neg_inj.1 h_gram

/-- The products `P L` of a triangular frame with the frame have independent columns. -/
private theorem mul_mulVec_injective {y : G} (h : IsBesselTriangularFrame y P ω L) :
    Function.Injective (P * L).mulVec := by
  -- With `y⁻¹ ω = (1 - J) F c`, the products are `P L = -Qᴴ c` for the invertible `Q`.
  obtain ⟨c, hc⟩ := exists_eq_one_sub_splitGram_mul_submatrix h.splitGram_mul
  set Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := ((1 - J) * y⁻¹.val.val *
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)).submatrix besselFrame besselFrame
    with hQ_def
  have hQ : IsUnit Qᴴ.det := by
    rw [det_conjTranspose]
    exact (isUnit_det_submatrix_one_sub_mul y).star
  have h_cols : P * L = -(Qᴴ * c) := by
    rw [← h.products_eq, submatrix_splitGram_mul_eq_neg hc, ← hQ_def]
  refine (injective_iff_map_eq_zero (P * L).mulVecLin).2 fun u hu ↦ ?_
  rw [Matrix.mulVecLin_apply] at hu
  -- `Qᴴ (c u) = 0`, so `c u = 0`, `y⁻¹ ω u = 0` and `u = 0`.
  have hcu : c *ᵥ u = 0 := by
    have h0 : Qᴴ *ᵥ (c *ᵥ u) = 0 := by
      rw [mulVec_mulVec, ← neg_eq_zero, ← neg_mulVec, ← h_cols, hu]
    have h1 := congrArg (Matrix.mulVec (Qᴴ)⁻¹) h0
    rwa [mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec, mulVec_zero] at h1
  have hWu : (y⁻¹.val.val * ω) *ᵥ u = 0 := by
    rw [hc, ← mulVec_mulVec, ← mulVec_mulVec, hcu, mulVec_zero, mulVec_zero]
  have h1 := congrArg (Matrix.mulVec (y⁻¹.val.val * ω)ᴴ) hWu
  rwa [mulVec_mulVec, h.conjTranspose_inv_mul_mul_inv_mul_eq_one, one_mulVec, mulVec_zero] at h1

/-- The matrix `L` of a triangular frame is invertible. -/
theorem det_ne_zero {y : G} (h : IsBesselTriangularFrame y P ω L) : L.det ≠ 0 := by
  have hL : Function.Injective L.mulVec := fun u v huv ↦
    h.mul_mulVec_injective (by rw [← mulVec_mulVec, ← mulVec_mulVec, huv])
  exact ((isUnit_iff_isUnit_det L).1 (mulVec_injective_iff_isUnit.1 hL)).ne_zero

/-- **The products determine the frame.** The matrix `P` of products of a triangular frame has
independent columns. -/
theorem mulVec_injective {y : G} (h : IsBesselTriangularFrame y P ω L) :
    Function.Injective P.mulVec := by
  have hL : IsUnit L.det := isUnit_iff_ne_zero.2 h.det_ne_zero
  have hP : P.mulVec = (P * L).mulVec ∘ L⁻¹.mulVec := funext fun x ↦ by
    rw [Function.comp_apply, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hL,
      Matrix.mul_one]
  rw [hP]
  exact h.mul_mulVec_injective.comp
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hL)))

/-- **The products with one vector.** The product of a vector `w` with a column `ω_l` of a
triangular frame at `y` is at most the length of `y⁻¹ w`. -/
theorem norm_star_dotProduct_col_le {y : G} (h : IsBesselTriangularFrame y P ω L)
    (w : BesselIndex r κ → ℂ) (l : m) :
    ‖star w ⬝ᵥ (J * ω).col l‖ ≤ ‖toLp 2 (y⁻¹.val.val *ᵥ w)‖ := by
  set W : Matrix (BesselIndex r κ) m ℂ := y⁻¹.val.val * ω
  -- `J ω = J y W = (y⁻¹)ᴴ J W = -(y⁻¹)ᴴ W`.
  have hω : J * ω = -((y⁻¹.val.val)ᴴ * W) := by
    have hyW : ω = y.val.val * W := by
      simp only [W, ← Matrix.mul_assoc, Subgroup.coe_inv, Units.mul_inv, Matrix.one_mul]
    have hJy : J * y.val.val = (y⁻¹.val.val)ᴴ * J := by
      simpa only [star_eq_conjTranspose, Subgroup.coe_inv] using
        mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf y.property
    rw [hyW, ← Matrix.mul_assoc, hJy, Matrix.mul_assoc, h.splitGram_mul, Matrix.mul_neg]
  have h_entry : star w ⬝ᵥ (J * ω).col l = -⟪toLp 2 (y⁻¹.val.val *ᵥ w), toLp 2 (W.col l)⟫_ℂ := by
    have hcol : (-((y⁻¹.val.val)ᴴ * W)).col l = -((y⁻¹.val.val)ᴴ *ᵥ W.col l) := by
      ext k
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [EuclideanSpace.inner_toLp_toLp, hω, hcol, dotProduct_comm (W.col l),
      Matrix.star_mulVec_dotProduct, dotProduct_neg]
  have h_col : ‖toLp 2 (W.col l)‖ = 1 := by
    have h_inner : ⟪toLp 2 (W.col l), toLp 2 (W.col l)⟫_ℂ = 1 := by
      have hWW : Wᴴ * W = 1 := h.conjTranspose_inv_mul_mul_inv_mul_eq_one
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, ← one_apply_eq (α := ℂ) l, ← hWW,
        Matrix.mul_apply']
      simp [dotProduct]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner, RCLike.one_re, Real.sqrt_one]
  rw [h_entry, norm_neg]
  exact (norm_inner_le_norm _ _).trans (by rw [h_col, mul_one])

/-- **The frame box bound.** The product of a frame vector `e` of `f = (e₀, …, e_{r-1}, z)` with a
column `ω_l` of a triangular frame is at most the length of the column of `y⁻¹` at that frame
vector. -/
theorem norm_mul_apply_le {y : G} (h : IsBesselTriangularFrame y P ω L) (a : Fin (r + 1))
    (l : m) :
    ‖(P * L) a l‖ ≤ ‖toLp 2 ((y⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame a))‖ := by
  simpa [← h.products_eq, single_dotProduct, mulVec_single_one] using
    h.norm_star_dotProduct_col_le (Pi.single (besselFrame a) 1) l

/-- **The bound for `|det L|`.** If the rows of `P` at `e a` form the identity, then `|det L|` is
at most the product of the lengths of the columns of `y⁻¹` at the frame vectors `e a`. -/
theorem norm_det_le_prod {y : G} (h : IsBesselTriangularFrame y P ω L) {e : m → Fin (r + 1)}
    (he : P.submatrix e id = 1) :
    ‖L.det‖ ≤ ∏ l, ‖toLp 2 ((y⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame (e l)))‖ := by
  have hL : (P * L).submatrix e id = L := by
    rw [submatrix_mul _ _ e id id Function.bijective_id, he, submatrix_id_id, Matrix.one_mul]
  rw [det_of_isLowerTriangular L h.isLowerTriangular, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
  calc ‖L l l‖ = ‖(P * L) (e l) l‖ := by rw [← congrFun₂ hL l l, submatrix_apply, id_eq]
    _ ≤ _ := h.norm_mul_apply_le _ _

/-- **The uniform bound for `|det L|`.** If the rows of `P` at `e a` form the identity and the
columns of `y⁻¹` at the frame vectors `e a` have length at most `ρ`, then
`|det L| ≤ ρ ^ card m`. -/
theorem norm_det_le {y : G} (h : IsBesselTriangularFrame y P ω L) {e : m → Fin (r + 1)}
    (he : P.submatrix e id = 1) {ρ : ℝ}
    (hρ : ∀ l, ‖toLp 2 ((y⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame (e l)))‖ ≤ ρ) :
    ‖L.det‖ ≤ ρ ^ Fintype.card m := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact (h.norm_det_le_prod he).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hρ l)

end IsBesselTriangularFrame

/-- If the rows of `P` at `e` form the identity, then the products of `ω` with the frame vectors at
`e` form `Lᴴ`. -/
theorem IsBesselTriangularFrame.submatrix_conjTranspose_mul_splitGram {y : G}
    {P : Matrix (Fin (r + 1)) m ℂ} {ω : Matrix (BesselIndex r κ) m ℂ} {L : Matrix m m ℂ}
    (h : IsBesselTriangularFrame y P ω L) {e : m → Fin (r + 1)} (he : P.submatrix e id = 1) :
    (ωᴴ * J).submatrix id (besselFrame ∘ e) = Lᴴ := by
  have h_rows : (J * ω).submatrix (besselFrame ∘ e) id = L := by
    rw [← Function.comp_id (id : m → m), ← submatrix_submatrix, h.products_eq,
      submatrix_mul _ _ e id id Function.bijective_id, he, submatrix_id_id, Matrix.one_mul]
  rw [conjTranspose_mul_splitGram_submatrix, h_rows]

/-- Triangular frames with products `P` exist exactly when `P` has independent columns. -/
theorem exists_isBesselTriangularFrame_iff (y : G) {P : Matrix (Fin (r + 1)) m ℂ} :
    (∃ (ω : Matrix (BesselIndex r κ) m ℂ) (L : Matrix m m ℂ), IsBesselTriangularFrame y P ω L) ↔
      Function.Injective P.mulVec :=
  ⟨fun ⟨_, _, h⟩ ↦ h.mulVec_injective, exists_isBesselTriangularFrame y⟩

section Subframe

variable {i : ℕ}

local notation "F" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) id
  (besselFrame (ϱ := r) (κ := κ))

/-- The frame products `frameGram γ = fᴴ J γ f` are the products of the columns of `F` with
those of `γ F`. -/
private theorem frameGram_eq (γ : G) :
    frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val = Fᴴ * J * (γ.val.val * F) := by
  simpa only [Equiv.coe_refl] using
    (frameColumns_gram (ϱ := r) (middleGram (κ := κ) (1 : ℂ)) γ.val.val).symm

/-- The Gram matrix `Fᴴ J F` of the frame is `-1` at the corner of `z` and `0` elsewhere. -/
private theorem frame_selfGram :
    Fᴴ * J * F = single (Fin.last r) (Fin.last r) (-1 : ℂ) := by
  simpa only [Equiv.coe_refl] using besselFrame_selfGram (R := ℂ) (ϱ := r) (κ := κ) (N := 1)

/-- The value of the form of `Fᴴ J F` at `v` is `-|v_z|²`. -/
private theorem star_dotProduct_frame_selfGram_mulVec (v : Fin (r + 1) → ℂ) :
    star v ⬝ᵥ (Fᴴ * J * F) *ᵥ v = -(star (v (Fin.last r)) * v (Fin.last r)) := by
  rw [frame_selfGram, single_mulVec]
  simp [dotProduct, Function.update_apply]

/-- `γ` preserves the Gram matrix of the frame: `(γ F)ᴴ J (γ F) = Fᴴ J F`. -/
private theorem conjTranspose_mul_splitGram_mul_frame (γ : G) :
    (γ.val.val * F)ᴴ * J * (γ.val.val * F) = Fᴴ * J * F := by
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    unitaryGroupOf.conjTranspose_mul_mul_mul_cancel, ← Matrix.mul_assoc]

/-- If a combination `f x` of the frame with no `z` coefficient is a combination `γ f x'` of its
image under `γ`, then `x'` has no `z` coefficient either. -/
private theorem last_eq_zero_of_mulVec_eq {γ : G} {x x' : Fin (r + 1) → ℂ}
    (hx : x (Fin.last r) = 0) (hshare : F *ᵥ x = (γ.val.val * F) *ᵥ x') :
    x' (Fin.last r) = 0 := by
  have h := star_dotProduct_frame_selfGram_mulVec (r := r) (κ := κ) x
  rw [Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, hshare,
    ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_mul_splitGram_mul_frame,
    star_dotProduct_frame_selfGram_mulVec] at h
  simpa [hx] using h

/-- **A triangular frame for the dual products is a negative frame.** Let `Z = fᴴ J γ f` be the
matrix of products of the frame `f` with its image under `γ`, with block `B` at the subframe
`e₀, …, e_{i-1}, z`. A triangular frame at `y` whose products with `f` are the columns of `Z` at
the subframe times `B⁻¹` is a negative frame in the sense of `TauCeti.IsBesselNegativeFrame`: it
lies in `y V₋`, is orthogonal for `J` to the vectors `f x = γ f x'` with no `z` coefficient in
`x`, and pairs perfectly with the subframe. -/
theorem IsBesselTriangularFrame.isBesselNegativeFrame {hi : i ≤ r} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (h : IsBesselTriangularFrame y
      ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
          (besselSubframe hi))⁻¹) ω L) :
    IsBesselNegativeFrame hi γ y ω := by
  set Z := frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val with hZ_def
  set B := Z.submatrix (besselSubframe hi) (besselSubframe hi)
  -- `B` is the block `(Z.submatrix id e).submatrix e id`, by `submatrix_submatrix`.
  have hB : IsUnit B.det := isUnit_det_submatrix_of_mulVec_injective h.mulVec_injective
  -- The products of `ω` with the frame, read as rows.
  have h_rows : (ωᴴ * J).submatrix id besselFrame =
      Lᴴ * (B⁻¹)ᴴ * ((Z.submatrix id (besselSubframe hi))ᴴ) := by
    rw [conjTranspose_mul_splitGram_submatrix, h.products_eq, conjTranspose_mul, conjTranspose_mul,
      Matrix.mul_assoc]
  refine ⟨h.splitGram_mul, fun x x' hx hshare ↦ ?_, ?_⟩
  · -- `Zᴴ x` is the product of `γ f` with `f x = γ f x'`, that is `(fᴴ J f) x' = 0`.
    rw [← Matrix.mul_one γ.val.val, ← mul_submatrix_id_left] at hshare
    have hx' := last_eq_zero_of_mulVec_eq hx hshare
    have hZx : Zᴴ *ᵥ x = 0 := by
      have hZc : Zᴴ = (γ.val.val * F)ᴴ * J * F := by
        rw [hZ_def, frameGram_eq]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, splitGram_conjTranspose,
          Matrix.mul_assoc]
      rw [hZc, ← mulVec_mulVec, hshare, mulVec_mulVec, conjTranspose_mul_splitGram_mul_frame,
        frame_selfGram, single_mulVec, hx', mul_zero]
      simp
    have hZsub : (Z.submatrix id (besselSubframe hi))ᴴ *ᵥ x = 0 := by
      rw [conjTranspose_submatrix, submatrix_id_mulVec, hZx, Pi.zero_comp]
    rw [h_rows, ← mulVec_mulVec, hZsub, mulVec_zero]
  · -- The rows of the products at the subframe form the identity.
    rw [h.submatrix_conjTranspose_mul_splitGram (submatrix_mul_nonsing_inv_submatrix hB),
      det_conjTranspose]
    exact star_ne_zero.2 h.det_ne_zero

/-- Multiplying by `Fᴴ` selects the rows at the frame indices. -/
private theorem conjTranspose_frame_mul {n : Type*} (M : Matrix (BesselIndex r κ) n ℂ) :
    Fᴴ * M = M.submatrix besselFrame id := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  simpa using one_submatrix_mul besselFrame (Equiv.refl _) M

/-- **A lower bound for the volume ratio.** Let norm-one pairs occur for `γ` from `j`, with
`min r j ≤ i`. Let `Z = fᴴ J γ f` have block `B` at the subframe `f' = (e₀, …, e_{i-1}, z)`, and
let `(ω, L)` be a triangular frame at `y` whose products with `f` are the columns of `Z` at the
subframe times `B⁻¹` (such frames exist only when `B` is invertible). Let the columns of `D` be
the parts in `X₀` of `γ f' B⁻¹ L - ω`. Then the ratio `ν_γ(y)` of the volumes of the
projections of `γ f` and `f` to `y V₋` satisfies
`|det B| · det (1 + D Dᴴ) ≤ 2 ^ (i + 1) · |det L|² · ν_γ(y)`. -/
theorem IsBesselTriangularFrame.norm_det_mul_le_besselFrameVolumeRatio {hi : i ≤ r} {j : ℕ}
    {γ y : G} {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ}
    {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (h : IsBesselTriangularFrame y
      ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
          (besselSubframe hi))⁻¹) ω L)
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hij : min r j ≤ i) :
    let B := (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)
    let D := (γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi) * (B⁻¹ * L) - ω).submatrix
        (fun k : κ ↦ Sum.inr (Sum.inl (Sum.inl k))) id
    ‖B.det‖ * ‖(1 + D * Dᴴ).det‖ ≤ 2 ^ (i + 1) * ‖L.det‖ ^ 2 * besselFrameVolumeRatio γ y := by
  intro B D
  set Z := frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val with hZ_def
  -- `B` is the block `(Z.submatrix id e).submatrix e id`, by `submatrix_submatrix`.
  have hB : IsUnit B.det := isUnit_det_submatrix_of_mulVec_injective h.mulVec_injective
  -- `E` selects the subframe, and `V = γ F E` holds the image of the subframe.
  set E : Matrix (Fin (r + 1)) (Fin (i + 1)) ℂ :=
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi)
  set V : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ :=
    γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi)
  have hFE : (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi) = F * E := by
    rw [mul_submatrix_id_left F 1 (besselSubframe hi), Matrix.mul_one, submatrix_submatrix,
      Function.comp_id]
  have hV : V = γ.val.val * F * E := by rw [Matrix.mul_assoc, ← hFE]
  -- The image of the subframe is nonpositive: its Gram matrix is `-1` at `z` and `0` elsewhere.
  have hV_neg : (-(Vᴴ * J * V)).PosSemidef := by
    have h_gram : Vᴴ * J * V = Eᴴ * single (Fin.last r) (Fin.last r) (-1 : ℂ) * E := by
      rw [hV, ← frame_selfGram (r := r) (κ := κ), ← conjTranspose_mul_splitGram_mul_frame γ]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h_gram, ← single_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← diagonal_single]
    exact (PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)).conjTranspose_mul_mul_same E
  -- The products of the frame with the image of the subframe are `Z E = (Z E B⁻¹) B`.
  have hVB : (J * V).submatrix besselFrame id = Z.submatrix id (besselSubframe hi) * B⁻¹ * B := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one, ← Matrix.mul_one Z,
      ← mul_submatrix_id_left, ← conjTranspose_frame_mul, hZ_def, frameGram_eq, hV]
    simp only [Matrix.mul_assoc, E]
  have key := Matrix.norm_det_mul_le_of_besselFrame_pairing (N := 1) ω V B L
    (C := Z.submatrix id (besselSubframe hi) * B⁻¹)
  simp only [Complex.ofReal_one, Fintype.card_fin] at key
  have h_bound := key h.gram_eq_neg_one hV_neg h.products_eq hVB
  -- `ν = |det (ωᴴ J V)| / |det L|`, from the formula modulo the shared vectors.
  have h_ratio := h.isBesselNegativeFrame.besselFrameVolumeRatio_eq hγ hij
  have h_num : (ωᴴ * J * γ.val.val).submatrix id (besselFrame ∘ besselSubframe hi) =
      ωᴴ * J * V := by
    simp only [V, mul_submatrix_id_left, Matrix.mul_one]
  have h_den := h.submatrix_conjTranspose_mul_splitGram (submatrix_mul_nonsing_inv_submatrix hB)
  rw [h_num, h_den, det_conjTranspose, norm_star] at h_ratio
  have hL : 0 < ‖L.det‖ := norm_pos_iff.2 h.det_ne_zero
  have h_det : ‖(ωᴴ * J * V).det‖ = besselFrameVolumeRatio γ y * ‖L.det‖ := by
    rw [h_ratio, div_mul_cancel₀ _ hL.ne']
  calc ‖B.det‖ * ‖(1 + D * Dᴴ).det‖ ≤ 2 ^ (i + 1) * ‖L.det‖ * ‖(ωᴴ * J * V).det‖ := h_bound
    _ = 2 ^ (i + 1) * ‖L.det‖ ^ 2 * besselFrameVolumeRatio γ y := by rw [h_det]; ring

end Subframe

end TauCeti
