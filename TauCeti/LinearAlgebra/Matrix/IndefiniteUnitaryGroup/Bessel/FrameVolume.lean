/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Projection volumes of Bessel frames

The Bessel frame consists of the first isotropic half of a split Hermitian basis and one
negative vector. Its projection onto any translate of the negative eigenspace has full rank:
a vector in the kernel would be both nonpositive for the split form and in its positive
eigenspace. The resulting positive volume ratios can be used as weights in Schur estimates.

The normalization is that of `New.frameVolume` and `New.volumeRatio` in
`grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J

/-- The split form `J` of the Bessel frame is an involution: `J * J = 1`. -/
theorem splitGram_middleGram_one_mul_self : J * J = 1 := by
  rw [splitGram_mul_splitGram]
  ext (a | (k | u) | a) (b | (l | v) | b) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The volume of the projection of the Bessel frame onto the translate by `y` of the negative
eigenspace, with the constant normalization obtained by projecting onto the rows of `1 - J`
at the frame indices. -/
noncomputable def besselFrameVolume (y : G) : ℝ :=
  ‖(((1 - J) * y⁻¹.val.val).submatrix besselFrame besselFrame).det‖

/-- Compute the normalized volume from the inverse matrix and the standard frame indices. -/
theorem besselFrameVolume_def (y : G) : besselFrameVolume y =
    ‖(((1 - J) * y⁻¹.val.val).submatrix besselFrame besselFrame).det‖ := (rfl)

-- Vanishing at the frame indices of `(1 - J)w` implies vanishing at all indices:
-- the omitted isotropic coordinates are the negatives of their matching frame coordinates,
-- and the positive middle coordinates vanish identically.
private theorem splitGram_mulVec_eq_self_of_frame {w : BesselIndex r κ → ℂ}
    (h : ∀ i : Fin (r + 1), ((1 - J) *ᵥ w) (besselFrame i) = 0) : J *ᵥ w = w := by
  have hE (i : Fin r) := h i.castSucc
  have hZ := h (Fin.last r)
  simp only [besselFrame_castSucc, besselFrame_last, sub_mulVec, one_mulVec, Pi.sub_apply,
    sub_eq_zero] at hE hZ
  ext (i | (i | u) | i)
  · exact (hE i).symm
  · simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · cases u
    exact hZ.symm
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using hE i

/-- The Bessel frame projects with full rank onto the translate of the negative eigenspace. -/
theorem besselFrameVolume_pos (y : G) : 0 < besselFrameVolume y := by
  rw [besselFrameVolume_def, norm_pos_iff]
  intro hs
  obtain ⟨x, hx, hker⟩ := exists_mulVec_eq_zero_iff.mpr hs
  let F := (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame
  let w := y⁻¹.val.val *ᵥ (F *ᵥ x)
  have hmul (A : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
      A * F = A.submatrix id besselFrame :=
    mul_submatrix_one (Equiv.refl _) besselFrame A
  have hfix : J *ᵥ w = w := by
    apply splitGram_mulVec_eq_self_of_frame
    intro i
    dsimp only [w]
    rw [mulVec_mulVec, mulVec_mulVec, hmul]
    exact congrFun hker i
  have hgram : Fᴴ * J * F = single (Fin.last r) (Fin.last r) (-1 : ℂ) := by
    dsimp only [F]
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    ext i j
    simpa only [frameGram_apply, Matrix.mul_one, middleGram_inr_inr, submatrix_apply] using
      congrFun (congrFun (frameGram_one (ϱ := r) (middleGram (κ := κ) (1 : ℂ))) i) j
  have hform : star w ⬝ᵥ (J *ᵥ w) = -(star (x (Fin.last r)) * x (Fin.last r)) := by
    dsimp only [w]
    rw [mem_unitaryGroupOf_iff_forall_dotProduct.mp (y⁻¹).property,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, hgram]
    simp [Matrix.single_mulVec_eq, dotProduct_smul, mul_comm]
  have hw : w = 0 := by
    by_contra hw
    have hp := dotProduct_star_self_pos_iff.mpr hw
    have hnonpos : star w ⬝ᵥ (J *ᵥ w) ≤ 0 := by
      rw [hform]
      exact neg_nonpos.mpr (star_mul_self_nonneg _)
    exact (not_lt_of_ge (by simpa only [hfix] using hnonpos)) hp
  have hFx : F *ᵥ x = 0 := by
    simpa [w, mulVec_mulVec, ← Units.val_mul] using congrArg (y.val.val *ᵥ ·) hw
  apply hx
  have hinj : Function.Injective (besselFrame (ϱ := r) (κ := κ)) := by
    intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp_all
  have hFF : Fᴴ * F = 1 := by
    dsimp only [F]
    rw [conjTranspose_submatrix, conjTranspose_one]
    exact Matrix.submatrix_one_mul_submatrix_one ⟨besselFrame, hinj⟩
  simpa [mulVec_mulVec, hFF] using congrArg (Fᴴ *ᵥ ·) hFx

/-- Moving the negative space by an isometry fixing each frame vector does not change the
projection volume. -/
theorem besselFrameVolume_mul_left {u : G} (hu : u ∈ frameFixingSubgroup r (middleGram 1))
    (y : G) : besselFrameVolume (u * y) = besselFrameVolume y := by
  have hf := (mem_frameFixingSubgroup _ _).mp (inv_mem hu)
  simp only [besselFrameVolume_def, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul,
    ← Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, hf _ _ (Set.mem_range_self j)]
  simp [Matrix.one_apply, mul_ite]

/-- The normalized projection volume varies continuously with the negative space parameter. -/
@[fun_prop] theorem continuous_besselFrameVolume :
    Continuous (besselFrameVolume (r := r) (κ := κ)) := by
  unfold besselFrameVolume
  have hv : Continuous (fun y : G ↦ y⁻¹.val.val) :=
    unitaryGroupOf.continuous_val.comp continuous_inv
  exact ((continuous_const.matrix_mul hv).matrix_submatrix _ _).matrix_det.norm

/-- The volume of the shifted Bessel frame projected onto `y`'s negative space, divided by the
volume of the standard frame projected onto the same space. -/
noncomputable def besselFrameVolumeRatio (γ y : G) : ℝ :=
  besselFrameVolume (γ⁻¹ * y) / besselFrameVolume y

/-- Express the frame ratio as the quotient of two normalized volumes. -/
theorem besselFrameVolumeRatio_def (γ y : G) : besselFrameVolumeRatio γ y =
    besselFrameVolume (γ⁻¹ * y) / besselFrameVolume y := (rfl)

/-- Compute the ratio by pairing the same negative basis with the shifted and unshifted frames.
The shift acts on the right of the inverse matrix of the projection-space parameter. -/
theorem besselFrameVolumeRatio_eq_norm_det_div (γ y : G) : besselFrameVolumeRatio γ y =
    ‖(((1 - J) * y⁻¹.val.val * γ.val.val).submatrix besselFrame besselFrame).det‖ /
      besselFrameVolume y := by
  rw [besselFrameVolumeRatio_def, besselFrameVolume_def (γ⁻¹ * y)]
  simp only [_root_.mul_inv_rev, inv_inv, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]

/-- The ratio is strictly positive, even when there are no hyperbolic planes. -/
theorem besselFrameVolumeRatio_pos (γ y : G) : 0 < besselFrameVolumeRatio γ y :=
  div_pos (besselFrameVolume_pos _) (besselFrameVolume_pos _)

/-- Exchanging the two frames inverts the ratio. -/
@[simp] theorem besselFrameVolumeRatio_inv_mul (γ y : G) :
    besselFrameVolumeRatio γ⁻¹ (γ⁻¹ * y) = (besselFrameVolumeRatio γ y)⁻¹ := by
  simp [besselFrameVolumeRatio_def, inv_div]

/-- Comparing the frame with itself gives ratio one. -/
@[simp] theorem besselFrameVolumeRatio_one (y : G) : besselFrameVolumeRatio 1 y = 1 := by
  simp [besselFrameVolumeRatio_def, (besselFrameVolume_pos y).ne']

/-- Transport the projection space by a frame-fixing isometry, or apply its inverse to the
shifted frame instead. -/
theorem besselFrameVolumeRatio_mul_left {u : G} (hu : u ∈ frameFixingSubgroup r (middleGram 1))
    (γ y : G) : besselFrameVolumeRatio γ (u * y) = besselFrameVolumeRatio (u⁻¹ * γ) y := by
  simp [besselFrameVolumeRatio_def, besselFrameVolume_mul_left hu, mul_assoc]

/-- The projection ratio is continuous jointly in the frame shift and the negative space. -/
@[fun_prop] theorem continuous_besselFrameVolumeRatio :
    Continuous (fun p : G × G ↦ besselFrameVolumeRatio p.1 p.2) := by
  unfold besselFrameVolumeRatio
  exact (continuous_besselFrameVolume.comp (continuous_fst.inv.mul continuous_snd)).div
    (continuous_besselFrameVolume.comp continuous_snd) fun p ↦ (besselFrameVolume_pos p.2).ne'

end TauCeti
