/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphPair
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.LagrangianCrossing
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# The crossing form formula for the Maslov index of a path of unitary frames

Let `γ` be a path of unitary frames `γ t = X t + i Y t` of the Lagrangians `Λ t = γ t ℝⁿ` of `ℂⁿ`,
with `X t` and `Y t` real matrices. The path meets `ℝⁿ` at the parameters where `Y t` is singular,
its *crossings*, and at a crossing its crossing form relative to `ℝⁿ` is Robbin and Salamon's
quadratic form `u ↦ Im ⟪X u + i Y u, X' u + i Y' u⟫ = ⟨X u, Y' u⟩ - ⟨Y u, X' u⟩` on the vectors `u`
that the frame sends into `ℝⁿ`, the kernel of `Y t`
(`TauCeti.SymplecticForm.lagrangianCrossingForm`, `Matrix.im_inner_complexFrame`). If every crossing
is regular, the Maslov index of `γ` relative to `ℝⁿ` is the sum of the signatures of the crossing
forms, those at the endpoints counting one half
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`):

`μ(γ) = (sign Γ(0) + sign Γ(1)) / 2 + ∑ᶠ t ∈ (0, 1), sign Γ(t)`.

This extends the formula for paths of graphs `{x + i A x}` over `ℝⁿ`
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_souriau_eq_cayley`) to
arbitrary paths of frames, which need not be transverse to `i ℝⁿ`.

The frame `X t + i Y t` in which the crossing forms are read need not be the unitary frame `γ t`
itself: any frame `X t + i Y t = γ t g t`, for invertible real matrices `g t`, with `X` and `Y`
continuous, will do
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_range_complexFrame_le`).
Such a frame is again invertible and spans a Lagrangian, `Xᵀ Y = Yᵀ X`, because its Gram matrix
`gᵀ g` is real, and the rotated charts below only see the Lagrangians it frames. This is the form
in which the formula applies to a differentiable frame of a path of Lagrangian subspaces, whose
unitary frames need not be differentiable.

* **Rotated graph charts.** Rotating by a unit complex number `a - i b`, a unitary hence symplectic
  map, takes the frame `X + i Y` to `(a X + b Y) + i (a Y - b X)`. Where `a X + b Y` is invertible
  this frames the graph of the symmetric matrix `Ã = (a Y - b X) (a X + b Y)⁻¹`, and for `a ≠ 0` the
  rotated `ℝⁿ` is the graph of `B = -(b / a) • 1`. By naturality of the index of a pair, the index
  of `γ` relative to `ℝⁿ` is the index of the pair of paths of graphs of `Ã` and `B`, which is
  computed by `Matrix.UnitaryGroup.pairMaslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley`.
  The matrix `a X + b Y` carries the kernel of `Y` onto that of `Ã - B` and the crossing form of
  the frame onto the crossing form of `Ã - B` and the derivative of `Ã`.
* **Every frame lies in such a chart.** For a unitary frame `X + i Y`, `det (X + s Y)` is a
  polynomial in `s` which does not vanish at `s = i`, so `X + s Y` is invertible for some real `s`,
  and so is `a X + b Y` for `(a, b)` proportional to `(1, s)`.
* **Subdivision.** By compactness one rotation serves on each piece of a fine enough subdivision
  of `[0, 1]`. The index is additive over the pieces
  (`Matrix.UnitaryGroup.maslovIndex_subpath_eq_add`), and so are the crossing sums, because
  regular crossings are isolated
  (`ContinuousLinearMap.eventually_nhdsWithin_Icc_diff_nondegenerate_of_crossingForm_nondegenerate`)
  and hence finite in number.

## Main results

* `Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`: the crossing form
  formula for a path of unitary frames with regular crossings.
* `Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_range_complexFrame_le`:
  the same formula, read in any continuous frame of the same Lagrangians.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Sections 1 and 2 (the crossing form of a path of Lagrangians in a frame `X + i Y`, its
  computation in a graph chart, and the Maslov index of a path with regular crossings as the sum of
  the signatures of its crossing forms, with half weights at the endpoints).
-/

public section

open Complex Module Set TauCeti
open scoped Topology unitInterval

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Rotated graph charts -/

variable {X Y X' Y' : Matrix n n ℝ} {a b : ℝ}

/-- Rotating the frame `X + i Y` by `a - i b` gives the frame `(a X + b Y) + i (a Y - b X)`. When
`a X + b Y` is invertible its image is the graph of this symmetric matrix. -/
private noncomputable def rotatedGraph (a b : ℝ) (X Y : Matrix n n ℝ) : Matrix n n ℝ :=
  (a • Y - b • X) * (a • X + b • Y)⁻¹

/-- The velocity of `rotatedGraph` along a path of frames `X + i Y` with velocity `X' + i Y'`. -/
private noncomputable def rotatedGraphVelocity (a b : ℝ) (X Y X' Y' : Matrix n n ℝ) :
    Matrix n n ℝ :=
  ((a • Y' - b • X') - rotatedGraph a b X Y * (a • X' + b • Y')) * (a • X + b • Y)⁻¹

private theorem rotatedGraph_mul (hdet : IsUnit (a • X + b • Y).det) :
    rotatedGraph a b X Y * (a • X + b • Y) = a • Y - b • X := by
  rw [rotatedGraph, nonsing_inv_mul_cancel_right _ _ hdet]

private theorem rotatedGraphVelocity_mul (hdet : IsUnit (a • X + b • Y).det) :
    rotatedGraphVelocity a b X Y X' Y' * (a • X + b • Y) =
      (a • Y' - b • X') - rotatedGraph a b X Y * (a • X' + b • Y') := by
  rw [rotatedGraphVelocity, nonsing_inv_mul_cancel_right _ _ hdet]

/-- The rotated graph differs from the graph `-(b / a) • 1` of the rotated `ℝⁿ` by `a⁻¹ Y`, read in
the rotated frame. -/
private theorem rotatedGraph_sub_mul (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hdet : IsUnit (a • X + b • Y).det) :
    (rotatedGraph a b X Y - (-(b / a)) • (1 : Matrix n n ℝ)) * (a • X + b • Y) = a⁻¹ • Y := by
  rw [Matrix.sub_mul, rotatedGraph_mul hdet, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  field_simp
  linear_combination Y i j * hab

private theorem isSymm_rotatedGraph (a b : ℝ) (hXY : Xᵀ * Y = Yᵀ * X) :
    (rotatedGraph a b X Y).IsSymm := by
  refine isSymm_mul_nonsing_inv_of_transpose_mul_eq ?_
  have hYX : Yᵀ * X = Xᵀ * Y := hXY.symm
  simp only [transpose_add, transpose_sub, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hYX]
  module

/-- **The crossing form in a rotated chart.** For a Lagrangian frame `X + i Y` with velocity
`X' + i Y'`, the map `u ↦ (a X + b Y) u` carries the crossing form of the frame relative to `ℝⁿ`
isometrically onto the crossing form of the pair of graphs of the rotated chart. -/
private noncomputable def rotatedGraphIsometryEquiv (hXY : Xᵀ * Y = Yᵀ * X)
    (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hdet : IsUnit (a • X + b • Y).det) :
    ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame X Y) (complexFrame X' Y')).IsometryEquiv
      (crossingForm (rotatedGraph a b X Y - (-(b / a)) • 1)
        (rotatedGraphVelocity a b X Y X' Y')) where
  toLinearEquiv := LinearEquiv.ofSubmodules
    (toLinearEquiv' (a • X + b • Y) (invertibleOfIsUnitDet _ hdet)) _ _ <| by
      rw [comap_complexFrame_realSubspace]
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply, toLinearEquiv'_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mulVec_mulVec, rotatedGraph_sub_mul hab ha hdet, smul_mulVec, hu, smul_zero]
      · intro hx
        refine ⟨(a • X + b • Y)⁻¹ *ᵥ x, ?_, by rw [mulVec_mulVec,
          mul_nonsing_inv _ hdet, one_mulVec]⟩
        have h := congrArg (fun M ↦ a • (M * (a • X + b • Y)⁻¹) *ᵥ x)
          (rotatedGraph_sub_mul hab ha hdet)
        simp only [mul_nonsing_inv_cancel_right _ _ hdet, smul_smul, mul_inv_cancel₀ ha, one_smul,
          smul_mulVec, ← mulVec_mulVec, hx, smul_zero] at h
        exact h.symm
  map_app' u := by
    obtain ⟨u, hu⟩ := u
    have hsymm := isSymm_rotatedGraph a b hXY
    -- `x ⬝ Ã w = Ã x ⬝ w` by symmetry, and `Ã (a X + b Y) u = (a Y - b X) u`.
    have hvec : ((a • X + b • Y) *ᵥ u) ᵥ* rotatedGraph a b X Y = (a • Y - b • X) *ᵥ u := by
      rw [← mulVec_transpose, hsymm.eq, mulVec_mulVec, rotatedGraph_mul hdet]
    have he : toLinearEquiv' (a • X + b • Y) (invertibleOfIsUnitDet _ hdet) u =
        (a • X + b • Y) *ᵥ u :=
      LinearMap.congr_fun (toLinearEquiv'_apply _ _) u
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.ofSubmodules_apply, he, crossingForm_apply,
      SymplecticForm.lagrangianCrossingForm_apply, imInnerSymplecticForm_apply,
      im_inner_complexFrame]
    rw [mulVec_mulVec, rotatedGraphVelocity_mul hdet, sub_mulVec, dotProduct_sub,
      ← mulVec_mulVec, dotProduct_mulVec _ (rotatedGraph a b X Y), hvec]
    simp only [add_mulVec, sub_mulVec, smul_mulVec, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (X *ᵥ u ⬝ᵥ Y' *ᵥ u - Y *ᵥ u ⬝ᵥ X' *ᵥ u) * hab

/-- The signature of the crossing form relative to `ℝⁿ` of the frame `X + i Y` with velocity
`X' + i Y'`. -/
private noncomputable def frameSig (X Y X' Y' : Matrix n n ℝ) : ℤ :=
  (sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame X Y) (complexFrame X' Y')) : ℤ) -
    sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame X Y) (complexFrame X' Y'))

private theorem frameSig_eq (hXY : Xᵀ * Y = Yᵀ * X) (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hdet : IsUnit (a • X + b • Y).det) :
    frameSig X Y X' Y' =
      (sigPos (crossingForm (rotatedGraph a b X Y - (-(b / a)) • 1)
          (rotatedGraphVelocity a b X Y X' Y')) : ℤ) -
        sigNeg (crossingForm (rotatedGraph a b X Y - (-(b / a)) • 1)
          (rotatedGraphVelocity a b X Y X' Y')) := by
  have h : QuadraticMap.Equivalent _ _ :=
    ⟨rotatedGraphIsometryEquiv (X' := X') (Y' := Y') hXY hab ha hdet⟩
  rw [frameSig, h.sigPos_eq, h.sigNeg_eq]

omit [DecidableEq n] in
/-- Rescaling the velocity by a positive factor does not change the signature. -/
private theorem frameSig_smul {c : ℝ} (hc : 0 < c) :
    frameSig X Y (c • X') (c • Y') = frameSig X Y X' Y' := by
  rw [frameSig, frameSig, complexFrame_smul, SymplecticForm.lagrangianCrossingForm_smul,
    QuadraticForm.sigPos_smul_of_pos _ hc, QuadraticForm.sigNeg_smul_of_pos _ hc]

/-- Away from the crossings, where `Y` is invertible, the crossing form lives on `0`. -/
private theorem frameSig_eq_zero (h : Y.det ≠ 0) : frameSig X Y X' Y' = 0 := by
  have hfin : finrank ℝ ((realSubspace n).comap (complexFrame X Y)) = 0 := by
    rw [Submodule.finrank_eq_zero, comap_complexFrame_realSubspace, ker_mulVecLin_eq_bot_iff]
    exact fun v hv ↦ eq_zero_of_mulVec_eq_zero h hv
  rw [frameSig, QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ hfin,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ hfin, sub_self]

/-- The crossings of the rotated chart are those of the frame: `Ã - B` is singular exactly when
`Y` is. -/
private theorem det_rotatedGraph_sub_eq_zero_iff (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hdet : IsUnit (a • X + b • Y).det) :
    (rotatedGraph a b X Y - (-(b / a)) • (1 : Matrix n n ℝ)).det = 0 ↔ Y.det = 0 := by
  have h := congrArg det (rotatedGraph_sub_mul hab ha hdet)
  rw [det_mul, det_smul] at h
  constructor
  · intro h0
    rw [h0, zero_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ha))
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hdet.ne_zero

/-- Entrywise derivatives of the rotated graph along a path of frames. -/
private theorem hasDerivWithinAt_rotatedGraph {X Y : ℝ → Matrix n n ℝ} {X' Y' : Matrix n n ℝ}
    {s : Set ℝ} {t : ℝ} (hX : ∀ i j, HasDerivWithinAt (fun r ↦ X r i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun r ↦ Y r i j) (Y' i j) s t)
    (hdet : IsUnit (a • X t + b • Y t).det) (i j : n) :
    HasDerivWithinAt (fun r ↦ rotatedGraph a b (X r) (Y r) i j)
      (rotatedGraphVelocity a b (X t) (Y t) X' Y' i j) s t := by
  have hXr (i j : n) : HasDerivWithinAt (fun r ↦ (a • X r + b • Y r) i j)
      ((a • X' + b • Y') i j) s t := by
    simpa using ((hX i j).const_mul a).fun_add ((hY i j).const_mul b)
  have hYr (i j : n) : HasDerivWithinAt (fun r ↦ (a • Y r - b • X r) i j)
      ((a • Y' - b • X') i j) s t := by
    simpa using ((hY i j).const_mul a).fun_sub ((hX i j).const_mul b)
  have hv : rotatedGraphVelocity a b (X t) (Y t) X' Y' =
      (a • Y' - b • X') * (a • X t + b • Y t)⁻¹ + (a • Y t - b • X t) *
        -((a • X t + b • Y t)⁻¹ * (a • X' + b • Y') * (a • X t + b • Y t)⁻¹) := by
    rw [rotatedGraphVelocity, rotatedGraph]
    noncomm_ring
  simp only [rotatedGraph, hv]
  exact hasDerivWithinAt_mul_of_entries hYr (hasDerivWithinAt_inv_of_entries hXr hdet) i j

/-- Entrywise derivatives of the rotated graph, shifted by the graph `-(b / a) • 1` of the rotated
`ℝⁿ`. -/
private theorem hasDerivWithinAt_rotatedGraph_sub {X Y : ℝ → Matrix n n ℝ}
    {X' Y' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun r ↦ X r i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun r ↦ Y r i j) (Y' i j) s t)
    (hdet : IsUnit (a • X t + b • Y t).det) (i j : n) :
    HasDerivWithinAt
      (fun r ↦ (rotatedGraph a b (X r) (Y r) - (-(b / a)) • (1 : Matrix n n ℝ)) i j)
      (rotatedGraphVelocity a b (X t) (Y t) X' Y' i j) s t := by
  simp only [Matrix.sub_apply]
  exact (hasDerivWithinAt_rotatedGraph hX hY hdet i j).sub_const _

/-- A regular crossing of the frame is a regular crossing of the rotated chart. -/
private theorem nondegenerate_crossingForm_rotatedGraph_sub (hXY : Xᵀ * Y = Yᵀ * X)
    (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hdet : IsUnit (a • X + b • Y).det)
    (hreg : ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame X Y) (complexFrame X' Y')).Nondegenerate) :
    (crossingForm (rotatedGraph a b X Y - (-(b / a)) • 1)
      (rotatedGraphVelocity a b X Y X' Y')).Nondegenerate :=
  (rotatedGraphIsometryEquiv hXY hab ha hdet).nondegenerate_iff.1 hreg

/-- The unitary scalar matrix `(a - i b) • 1`, for `a ^ 2 + b ^ 2 = 1`. -/
private noncomputable def rotation (hab : a ^ 2 + b ^ 2 = 1) : unitaryGroup n ℂ :=
  ⟨(⟨a, -b⟩ : ℂ) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul]
    convert one_smul ℂ (1 : Matrix n n ℂ)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re]
      linear_combination hab
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_im]
      ring⟩

private theorem coe_rotation (hab : a ^ 2 + b ^ 2 = 1) :
    (rotation (n := n) hab : Matrix n n ℂ) = (⟨a, -b⟩ : ℂ) • 1 :=
  (rfl)

/-- The rotated unitary frame `(a - i b) U` of the Lagrangian framed by `X + i Y = U g`, for an
invertible real matrix `g`, frames the graph of `rotatedGraph a b X Y`. -/
private theorem souriau_rotation_mul_eq_cayley (hab : a ^ 2 + b ^ 2 = 1) {U : unitaryGroup n ℂ}
    {g : Matrix n n ℝ} (hg : IsUnit g)
    (hU : X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map (↑) = (U : Matrix n n ℂ) * g.map (↑))
    (hXY : Xᵀ * Y = Yᵀ * X) (hdet : IsUnit (a • X + b • Y).det) :
    (UnitaryGroup.souriau (rotation hab * U) : Matrix n n ℂ) =
      cayley ((rotatedGraph a b X Y).map (↑)) := by
  refine UnitaryGroup.souriau_eq_cayley_of_coe_eq_mul (M := (a • X + b • Y) * g⁻¹)
    (isHermitian_iff_isSymm.2 (isSymm_rotatedGraph a b hXY)) ?_
  have hmap : (rotatedGraph a b X Y).map ((↑) : ℝ → ℂ) * (a • X + b • Y).map (↑) =
      (a • Y - b • X).map (↑) := by
    rw [← rotatedGraph_mul hdet]
    exact (map_ofReal_mul _ _).symm
  have hU' : (U : Matrix n n ℂ) = (X.map (↑) + Complex.I • Y.map (↑)) * g⁻¹.map (↑) := by
    rw [hU, Matrix.mul_assoc, ← map_ofReal_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hg),
      map_ofReal_one, Matrix.mul_one]
  rw [Submonoid.coe_mul, coe_rotation, hU', map_ofReal_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul Complex.I, hmap]
  ext i j
  apply Complex.ext
  · simp
  · simp only [Algebra.smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.add_apply, map_apply,
      smul_eq_mul, mul_im, add_im, ofReal_im, I_re, mul_zero, I_im, ofReal_re, zero_add, add_re,
      mul_re, zero_mul, sub_self, add_zero, neg_mul, ofReal_add, ofReal_mul, Matrix.sub_apply,
      ofReal_sub, sub_im, sub_re, sub_zero]
    ring

/-- The rotated `ℝⁿ`, framed by `a - i b`, is the graph of `-(b / a) • 1`. -/
private theorem souriau_rotation_eq_cayley (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) :
    (UnitaryGroup.souriau (rotation (n := n) hab) : Matrix n n ℂ) =
      cayley (((-(b / a)) • (1 : Matrix n n ℝ)).map (↑)) := by
  refine UnitaryGroup.souriau_eq_cayley_of_coe_eq_mul (M := a • 1)
    (isHermitian_one.smul (IsSelfAdjoint.all _)) ?_
  have hmap (r : ℝ) : (r • (1 : Matrix n n ℝ)).map ((↑) : ℝ → ℂ) = (r : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [coe_rotation, hmap, hmap, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    apply Complex.ext
    · simp
    · simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ofReal_neg, ofReal_div,
        neg_smul, smul_neg, Matrix.add_apply, Matrix.neg_apply, mul_im, ofReal_re, add_im, one_im,
        neg_im, I_re, div_ofReal_im, ofReal_im, zero_div, mul_zero, I_im, div_ofReal_re, one_mul,
        zero_add, mul_neg, add_re, one_re, neg_re, mul_re, zero_mul, sub_self, neg_zero, add_zero,
        neg_inj]
      field_simp
  · simp [hij]

/-- The real and imaginary parts `X` and `Y` of a path of unitary frames are continuous on
`[0, 1]`. -/
private theorem continuousOn_of_coe_eq {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑)) :
    ContinuousOn X (Icc 0 1) ∧ ContinuousOn Y (Icc 0 1) := by
  have hc : Continuous fun t ↦ ((γ.extend t : unitaryGroup n ℂ) : Matrix n n ℂ) :=
    continuous_subtypeVal.comp γ.continuous_extend
  have hext (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((γ.extend t : unitaryGroup n ℂ) : Matrix n n ℂ) =
        (X t).map (↑) + Complex.I • (Y t).map (↑) := by
    rw [γ.extend_apply ht, hγ]
  refine ⟨(hc.matrix_map Complex.continuous_re).continuousOn.congr fun t ht ↦ ?_,
    (hc.matrix_map Complex.continuous_im).continuousOn.congr fun t ht ↦ ?_⟩ <;>
  · ext i j
    simp [hext t ht]

/-- A frame `X + i Y = U g` of the Lagrangian `U ℝⁿ`, for a unitary `U` and an invertible real
matrix `g`, is invertible and spans a Lagrangian: `Xᵀ Y = Yᵀ X`, since its Gram matrix
`(U g)ᴴ (U g) = gᵀ g` is real. -/
private theorem det_ne_zero_and_transpose_mul_eq_of_eq_mul {U : unitaryGroup n ℂ}
    {g : Matrix n n ℝ} (hg : IsUnit g)
    (hU : X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ) = (U : Matrix n n ℂ) * g.map (↑)) :
    (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)).det ≠ 0 ∧ Xᵀ * Y = Yᵀ * X := by
  refine ⟨?_, transpose_mul_eq_transpose_mul_of_conjTranspose_mul_self_eq (N := gᵀ * g) ?_⟩
  · rw [hU, det_mul, det_map_ofReal]
    exact mul_ne_zero (UnitaryGroup.det_isUnit U).ne_zero
      (Complex.ofReal_ne_zero.2 ((isUnit_iff_isUnit_det _).1 hg).ne_zero)
  · rw [hU, conjTranspose_mul, conjTranspose_map_ofReal, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (U : Matrix n n ℂ), ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 U.property, Matrix.one_mul, map_ofReal_mul, transpose_map]

/-- Along a path `γ` of unitary frames with `X t + i Y t = γ t g t` for invertible real matrices
`g t`, each frame `X t + i Y t` is invertible and spans a Lagrangian. -/
private theorem det_ne_zero_and_transpose_mul_eq_of_exists_eq_mul {U V : unitaryGroup n ℂ}
    (γ : Path U V) {X Y : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑))
    {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ)).det ≠ 0 ∧
      (X t)ᵀ * Y t = (Y t)ᵀ * X t :=
  have ⟨_, hg, hU⟩ := hγ ⟨t, ht⟩
  det_ne_zero_and_transpose_mul_eq_of_eq_mul hg hU

/-- **Normalizing a rotation.** If `X + s Y` is invertible, so is `a X + b Y` for the unit vector
`(a, b)` proportional to `(1, s)`, which has `a ≠ 0`. -/
private theorem exists_sq_add_sq_eq_one_isUnit_det (s : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ≠ 0 ∧
      ∀ X Y : Matrix n n ℝ, (X + s • Y).det ≠ 0 → IsUnit (a • X + b • Y).det := by
  have hpos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(√(1 + s ^ 2))⁻¹, s * (√(1 + s ^ 2))⁻¹, ?_, inv_ne_zero hpos.ne', fun X Y h ↦ ?_⟩
  · rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  · rw [mul_comm, ← smul_smul, ← smul_add, det_smul]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hpos.ne')) h)

/-- **Rotated charts along a subdivision.** `[0, 1]` subdivides into intervals on each of which one
rotation `a - i b` makes all the frames `X t + i Y t` graphs over `ℝⁿ`: by
`Matrix.exists_det_add_smul_ne_zero`, the open sets of parameters at which `X + s Y` is invertible,
one for each `s`, cover `[0, 1]`. -/
private theorem exists_monotone_forall_isUnit_det {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑)) :
    ∃ τ : ℕ → I, τ 0 = 0 ∧ Monotone τ ∧ (∃ N, ∀ m ≥ N, τ m = 1) ∧
      ∀ m, ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ≠ 0 ∧
        ∀ t ∈ Icc (τ m : ℝ) (τ (m + 1)), IsUnit (a • X t + b • Y t).det := by
  have hXI : Continuous fun t : I ↦ X t := hX.comp_continuous continuous_subtypeVal Subtype.prop
  have hYI : Continuous fun t : I ↦ Y t := hY.comp_continuous continuous_subtypeVal Subtype.prop
  obtain ⟨τ, hτ0, hτ, hN, hτc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s : ℝ ↦ {t : I | (X t + s • Y t).det ≠ 0})
    (fun s ↦ isOpen_ne_fun (hXI.add (hYI.const_smul s)).matrix_det continuous_const)
    fun t _ ↦ mem_iUnion.2 (exists_det_add_smul_ne_zero
      (det_ne_zero_and_transpose_mul_eq_of_exists_eq_mul γ hγ t.property).1)
  refine ⟨τ, hτ0, hτ, hN, fun m ↦ ?_⟩
  obtain ⟨s, hs⟩ := hτc m
  obtain ⟨a, b, hab, ha, hunit⟩ := exists_sq_add_sq_eq_one_isUnit_det (n := n) s
  refine ⟨a, b, hab, ha, fun t ht ↦ hunit _ _ ?_⟩
  exact hs (a := ⟨t, Icc_subset_Icc (unitInterval.nonneg _) (unitInterval.le_one _) ht⟩)
    ⟨Subtype.coe_le_coe.1 ht.1, Subtype.coe_le_coe.1 ht.2⟩

namespace UnitaryGroup

/-- The crossings of a path of unitary frames with regular crossings are finite in number. -/
private theorem finite_setOf_det_eq_zero {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    {t ∈ Icc (0 : ℝ) 1 | (Y t).det = 0}.Finite := by
  have hXY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t)ᵀ * Y t = (Y t)ᵀ * X t :=
    (det_ne_zero_and_transpose_mul_eq_of_exists_eq_mul γ hγ ht).2
  -- The crossings form a closed, hence compact, subset of `[0, 1]` without accumulation points.
  have hclosed : IsClosed {t ∈ Icc (0 : ℝ) 1 | (Y t).det = 0} :=
    (continuous_id.matrix_det.comp_continuousOn hY).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  refine (isCompact_Icc.of_isClosed_subset hclosed (sep_subset _ _)).finite
    (isDiscrete_iff_nhdsNE.2 fun t₀ ht₀ ↦ ?_)
  rw [Filter.inf_principal_eq_bot]
  -- In a rotated chart around `t₀` the crossings are those of the path of graphs, which are
  -- isolated since they are regular.
  obtain ⟨s, hs⟩ := exists_det_add_smul_ne_zero
    (det_ne_zero_and_transpose_mul_eq_of_exists_eq_mul γ hγ ht₀.1).1
  obtain ⟨a, b, hab, ha, hunit⟩ := exists_sq_add_sq_eq_one_isUnit_det (n := n) s
  have hunit₀ := hunit _ _ hs
  have hball : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 → IsUnit (a • X t + b • Y t).det := by
    refine eventually_nhdsWithin_iff.1 ?_
    filter_upwards [(continuous_id.matrix_det.comp_continuousOn ((hX.const_smul a).add
      (hY.const_smul b)) t₀ ht₀.1).eventually_ne hunit₀.ne_zero] with t ht
    exact isUnit_iff_ne_zero.2 ht
  have hsymm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (rotatedGraph a b (X t) (Y t) - (-(b / a)) • (1 : Matrix n n ℝ)).IsSymm :=
    (isSymm_rotatedGraph a b (hXY t ht)).sub (isSymm_one.smul _)
  have hiso :=
    ContinuousLinearMap.eventually_nhdsWithin_Icc_diff_nondegenerate_of_crossingForm_nondegenerate
      (V := fun t ↦ (rotatedGraph a b (X t) (Y t) - (-(b / a)) • 1).toContinuousLinearMap₂')
      ht₀.1 (fun t ht ↦ isSymm_toBilinForm_toContinuousLinearMap₂' (hsymm t ht))
      (hasDerivWithinAt_toContinuousLinearMap₂' (hasDerivWithinAt_rotatedGraph_sub
        (fun i j ↦ (hd t₀ ht₀.1 ht₀.2 i j).1) (fun i j ↦ (hd t₀ ht₀.1 ht₀.2 i j).2) hunit₀))
      ((crossingFormIsometryEquiv (hsymm t₀ ht₀.1) _).nondegenerate_iff.2
        (nondegenerate_crossingForm_rotatedGraph_sub (hXY t₀ ht₀.1) hab ha hunit₀
          (hreg t₀ ht₀.1 ht₀.2)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hiso),
    nhdsWithin_le_nhds hball] with t hne h₁ h₂ ⟨htI, hYt⟩
  exact (nondegenerate_toBilinForm_toContinuousLinearMap₂'_iff_det_ne_zero _).1 (h₁ ⟨htI, hne⟩)
    ((det_rotatedGraph_sub_eq_zero_iff hab ha (h₂ htI)).2 hYt)

/-- **The crossing form formula in one rotated chart.** If the rotated frames
`(a - i b) (X t + i Y t)` are graphs over `ℝⁿ` for all `t ∈ [0, 1]`, that is `a X t + b Y t` is
invertible, the crossing form formula follows from the formula for pairs of paths of graphs,
applied to the rotated path and the rotated `ℝⁿ`. -/
private theorem maslovIndex_eq_frameSig_of_isUnit_det {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hchart : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (a • X t + b • Y t).det) :
    maslovIndex γ =
      ((frameSig (X 0) (Y 0) (X' 0) (Y' 0) + frameSig (X 1) (Y 1) (X' 1) (Y' 1) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1, frameSig (X t) (Y t) (X' t) (Y' t) : ℤ) : ℝ) := by
  have hXY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t)ᵀ * Y t = (Y t)ᵀ * X t :=
    (det_ne_zero_and_transpose_mul_eq_of_exists_eq_mul γ hγ ht).2
  set A : ℝ → Matrix n n ℝ := fun t ↦ rotatedGraph a b (X t) (Y t)
  set B : Matrix n n ℝ := (-(b / a)) • 1
  set C : ℝ → Matrix n n ℝ := fun t ↦ rotatedGraphVelocity a b (X t) (Y t) (X' t) (Y' t)
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A t).IsHermitian :=
    isHermitian_iff_isSymm.2 (isSymm_rotatedGraph a b (hXY t ht))
  -- The rotated path frames the graphs of `A`, and the rotated `ℝⁿ` the graph of `B`.
  let Ψ := Path.refl (rotation (n := n) hab)
  have hγA (t : I) : (souriau ((Ψ.mul γ) t) : Matrix n n ℂ) = cayley ((A t).map (↑)) := by
    rw [Path.mul_apply, Path.refl_apply]
    obtain ⟨g, hg, hU⟩ := hγ t
    exact souriau_rotation_mul_eq_cayley hab hg hU (hXY t t.property) (hchart t t.property)
  have hδB (t : I) : (souriau ((Ψ.mul (Path.refl 1)) t) : Matrix n n ℂ) = cayley (B.map (↑)) := by
    rw [Path.mul_apply, Path.refl_apply, Path.refl_apply, mul_one]
    exact souriau_rotation_eq_cayley hab ha
  -- The path of graphs `A` is continuous on `[0, 1]`, since `a X + b Y` stays invertible.
  have hAc : ContinuousOn A (Icc 0 1) := by
    have hXr : ContinuousOn (fun t ↦ a • X t + b • Y t) (Icc 0 1) :=
      (hX.const_smul a).add (hY.const_smul b)
    have hYr : ContinuousOn (fun t ↦ a • Y t - b • X t) (Icc 0 1) :=
      (hY.const_smul a).sub (hX.const_smul b)
    refine hYr.mul fun t ht ↦ ?_
    refine (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hXr t ht)
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hchart t ht).ne_zero
  have key := pairMaslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley (Ψ.mul γ)
    (Ψ.mul (Path.refl 1)) (A := A) (B := fun _ ↦ B) (C' := C) hAc continuousOn_const hA
    (fun _ _ ↦ isHermitian_one.smul (IsSelfAdjoint.all _)) hγA hδB (fun t ht h0 i j ↦ ?_)
    (fun t ht h0 ↦ ?_)
  · have hsig (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (sigPos (crossingForm (A t - B) (C t)) : ℤ) - sigNeg (crossingForm (A t - B) (C t)) =
          frameSig (X t) (Y t) (X' t) (Y' t) :=
      (frameSig_eq (hXY t ht) hab ha (hchart t ht)).symm
    rw [← pairMaslovIndex_refl_one γ, ← pairMaslovIndex_mul_mul Ψ, key,
      hsig 0 (left_mem_Icc.2 zero_le_one), hsig 1 (right_mem_Icc.2 zero_le_one),
      finsum_mem_congr rfl fun t ht ↦ hsig t (Ioo_subset_Icc_self ht)]
  · have hY0 := (det_rotatedGraph_sub_eq_zero_iff hab ha (hchart t ht)).1 h0
    exact hasDerivWithinAt_rotatedGraph_sub (fun i j ↦ (hd t ht hY0 i j).1)
      (fun i j ↦ (hd t ht hY0 i j).2) (hchart t ht) i j
  · have hY0 := (det_rotatedGraph_sub_eq_zero_iff hab ha (hchart t ht)).1 h0
    exact nondegenerate_crossingForm_rotatedGraph_sub (hXY t ht) hab ha (hchart t ht)
      (hreg t ht hY0)

/-- **The crossing form formula on a subinterval in one chart.** On a subinterval `[p, q]` of
`[0, 1]` on which `a X + b Y` stays invertible, the subpath of `γ` from `p` to `q` satisfies the
crossing form formula, with the crossings of `γ` in `[p, q]`. -/
private theorem maslovIndex_subpath_eq_frameSig {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate)
    {p q : I} (hpq : p < q) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hchart : ∀ t ∈ Icc (p : ℝ) q, IsUnit (a • X t + b • Y t).det) :
    maslovIndex (γ.subpath p q) =
      ((frameSig (X p) (Y p) (X' p) (Y' p) + frameSig (X q) (Y q) (X' q) (Y' q) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (p : ℝ) q, frameSig (X t) (Y t) (X' t) (Y' t) : ℤ) : ℝ) := by
  have hpq' : (p : ℝ) < q := Subtype.coe_lt_coe.2 hpq
  -- Reparametrize `[p, q]` by `φ r = (1 - r) p + r q`, with speed `q - p`.
  set φ : ℝ → ℝ := fun r ↦ (1 - r) * p + r * q with hφ
  have hφI : MapsTo φ (Icc 0 1) (Icc p q) := fun r hr ↦
    ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have hpqI : Icc (p : ℝ) q ⊆ Icc 0 1 := Icc_subset_Icc p.property.1 q.property.2
  have hφ' (r : ℝ) : HasDerivWithinAt φ (q - p) (Icc 0 1) r := by
    have h := ((hasDerivAt_id r).mul_const ((q : ℝ) - p)).const_add (p : ℝ)
    rw [one_mul] at h
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [hφ, id]; ring)).hasDerivWithinAt
  have hφc : ContinuousOn φ (Icc 0 1) := by fun_prop
  have key := maslovIndex_eq_frameSig_of_isUnit_det (γ.subpath p q) (X := fun r ↦ X (φ r))
    (Y := fun r ↦ Y (φ r)) (X' := fun r ↦ (q - p : ℝ) • X' (φ r))
    (Y' := fun r ↦ (q - p : ℝ) • Y' (φ r)) (hX.comp hφc (hφI.mono_right hpqI))
    (hY.comp hφc (hφI.mono_right hpqI)) (fun r ↦ hγ (Icc.convexComb p q r))
    (fun r hr h0 i j ↦ ?_) (fun r hr h0 ↦ ?_) hab ha fun r hr ↦ hchart _ (hφI hr)
  · simp only [frameSig_smul (sub_pos.2 hpq'), hφ, sub_zero, one_mul, zero_mul, add_zero,
      sub_self, zero_add] at key
    -- The affine map `r ↦ (q - p) r + p` carries `(0, 1)` onto `(p, q)`.
    have himg : (fun r : ℝ ↦ ((q : ℝ) - p) * r + p) '' Ioo 0 1 = Ioo (p : ℝ) q := by
      rw [image_affine_Ioo (sub_pos.2 hpq')]
      congr 1 <;> ring
    rw [key, ← himg, finsum_mem_image (g := fun r : ℝ ↦ ((q : ℝ) - p) * r + p)
      fun x _ y _ h ↦ mul_left_cancel₀ (sub_pos.2 hpq').ne' (add_right_cancel h)]
    congr 2
    refine finsum_mem_congr rfl fun r _ ↦ ?_
    rw [show (1 - r) * (p : ℝ) + r * q = (q - p) * r + p by ring]
  · obtain ⟨hXd, hYd⟩ := hd (φ r) (hpqI (hφI hr)) h0 i j
    exact ⟨by simpa [Function.comp_def] using hXd.scomp r (hφ' r) (hφI.mono_right hpqI),
      by simpa [Function.comp_def] using hYd.scomp r (hφ' r) (hφI.mono_right hpqI)⟩
  · rw [complexFrame_smul, SymplecticForm.lagrangianCrossingForm_smul,
      QuadraticMap.nondegenerate_smul_iff (isUnit_iff_ne_zero.2 (sub_pos.2 hpq').ne')]
    exact hreg (φ r) (hpqI (hφI hr)) h0

/-- **Assembling the pieces.** Let `F` vanish at all but finitely many points of `[0, 1]`, and let
`τ` be a monotone subdivision of `[0, 1]`. If
`μ(γ|[τ k, τ (k + 1)]) = (F (τ k) + F (τ (k + 1))) / 2 + ∑ᶠ t ∈ (τ k, τ (k + 1)), F t` on every
nondegenerate piece, then the same formula holds for `γ` on `[0, 1]`: both sides are additive under
subdivision. -/
private theorem maslovIndex_eq_of_monotone {U V : unitaryGroup n ℂ} (γ : Path U V) {F : ℝ → ℤ}
    (hfin : (Icc (0 : ℝ) 1 ∩ Function.support F).Finite) {τ : ℕ → I} (hτ0 : τ 0 = 0)
    (hτ : Monotone τ) {N : ℕ} (hN : τ N = 1)
    (piece : ∀ k, τ k < τ (k + 1) → maslovIndex (γ.subpath (τ k) (τ (k + 1))) =
      ((F (τ k) + F (τ (k + 1)) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (τ k : ℝ) (τ (k + 1)), F t : ℤ) : ℝ)) :
    maslovIndex γ = ((F 0 + F 1 : ℤ) : ℝ) / 2 + ((∑ᶠ t ∈ Ioo (0 : ℝ) 1, F t : ℤ) : ℝ) := by
  -- The formula on `[0, τ k]` for `τ k > 0`, by induction on `k`.
  have key (k : ℕ) (hk : 0 < τ k) : maslovIndex (γ.subpath 0 (τ k)) =
      ((F 0 + F (τ k) : ℤ) : ℝ) / 2 + ((∑ᶠ t ∈ Ioo (0 : ℝ) (τ k), F t : ℤ) : ℝ) := by
    induction k with
    | zero => exact absurd hk (by simp [hτ0])
    | succ k ih =>
      rcases (hτ k.le_succ).eq_or_lt with heq | hlt
      · rw [← heq] at hk ⊢
        exact ih hk
      rcases (unitInterval.nonneg' (t := τ k)).eq_or_lt with h0 | hpos
      · have h := piece k hlt
        rw [← h0, Icc.coe_zero] at h
        exact h
      rw [maslovIndex_subpath_eq_add γ 0 (τ k) (τ (k + 1)), ih hpos, piece k hlt,
        TauCeti.finsum_mem_Ioo_eq_add (unitInterval.coe_pos.2 hpos) (Subtype.coe_lt_coe.2 hlt)
          (hfin.subset (inter_subset_inter_left _ (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc le_rfl (unitInterval.le_one _)))))]
      push_cast
      ring
  have h := key N (by simp [hN])
  rw [hN, Path.subpath_zero_one, Icc.coe_one] at h
  rw [← h]
  exact maslovIndex_eq_of_souriau_eq _ _ fun t ↦ by rw [Path.cast_coe]

/-- **The crossing form formula**, with the signatures written through `frameSig`. The path is cut
into finitely many pieces, each inside one rotated chart, and the formulas on the pieces add up,
since the crossings are finite in number. -/
private theorem maslovIndex_eq_frameSig {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hγ : ∀ t : I, ∃ g : Matrix n n ℝ, IsUnit g ∧
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map ((↑) : ℝ → ℂ) =
        (γ t : Matrix n n ℂ) * g.map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    maslovIndex γ =
      ((frameSig (X 0) (Y 0) (X' 0) (Y' 0) + frameSig (X 1) (Y 1) (X' 1) (Y' 1) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1, frameSig (X t) (Y t) (X' t) (Y' t) : ℤ) : ℝ) := by
  set F : ℝ → ℤ := fun t ↦ frameSig (X t) (Y t) (X' t) (Y' t)
  have hfin : (Icc (0 : ℝ) 1 ∩ Function.support F).Finite :=
    (finite_setOf_det_eq_zero γ hX hY hγ hd hreg).subset fun t ⟨ht, hFt⟩ ↦
      ⟨ht, by_contra fun h ↦ hFt (frameSig_eq_zero h)⟩
  -- Cut `[0, 1]` into pieces, each inside one rotated chart.
  obtain ⟨τ, hτ0, hτ, ⟨N, hN⟩, hchart⟩ := exists_monotone_forall_isUnit_det γ hX hY hγ
  refine maslovIndex_eq_of_monotone γ hfin hτ0 hτ (hN N le_rfl) fun k hlt ↦ ?_
  obtain ⟨a, b, hab, ha, hunit⟩ := hchart k
  exact maslovIndex_subpath_eq_frameSig γ hX hY hγ hd hreg hlt hab ha hunit

/-- **The crossing form formula for the Maslov index of a path of unitary frames.** Let `γ` be a
path of unitary frames `γ t = X t + i Y t`, with `X t` and `Y t` real matrices, of the Lagrangians
`Λ t = γ t ℝⁿ`. The crossings of `Λ` relative to `ℝⁿ` are the parameters `t ∈ [0, 1]` at which
`Λ t` meets `ℝⁿ`, that is, at which `Y t` is singular. Suppose that at each crossing `X` and `Y`
have entrywise derivatives `X' t` and `Y' t` within `[0, 1]`, and the crossing form
`u ↦ Im ⟪X t u + i Y t u, X' t u + i Y' t u⟫` of Robbin and Salamon, on the vectors `u` that the
frame sends into `ℝⁿ`, is nondegenerate. Then the Maslov index of `γ` is the sum of the signatures
of the crossing forms, the crossings at the endpoints counting one half. Parameters that are not
crossings contribute zero. -/
theorem maslovIndex_eq_lagrangianCrossingForm_add_finsum {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    maslovIndex γ =
      (((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 0) (Y 0)) (complexFrame (X' 0) (Y' 0))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 0) (Y 0)) (complexFrame (X' 0) (Y' 0))) +
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 1) (Y 1)) (complexFrame (X' 1) (Y' 1))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 1) (Y 1)) (complexFrame (X' 1) (Y' 1)))) : ℤ) :
          ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t)))) : ℤ) :
        ℝ) := by
  obtain ⟨hX, hY⟩ := continuousOn_of_coe_eq γ hγ
  simpa only [frameSig] using maslovIndex_eq_frameSig γ hX hY
    (fun t ↦ ⟨1, isUnit_one, by rw [hγ t, map_ofReal_one, Matrix.mul_one]⟩) hd hreg

/-- **The crossing form formula for frames that need not be unitary.** Let `γ` be a path of
unitary frames of the Lagrangians `Λ t = γ t ℝⁿ`, and `X t + i Y t`, with `X t` and `Y t` real
matrices continuous on `[0, 1]`, a second frame of the same Lagrangians: the real-linear map
`u ↦ X t u + i Y t u` is injective with image in `Λ t`, hence onto `Λ t` by dimension. If at each
crossing, where `Y t` is singular, `X` and `Y` have entrywise derivatives `X' t` and `Y' t` within
`[0, 1]` and the crossing form `u ↦ Im ⟪X t u + i Y t u, X' t u + i Y' t u⟫` is nondegenerate, then
the Maslov index of `γ` is the sum of the signatures of these crossing forms, the crossings at the
endpoints counting one half. Unlike
`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`, the frames `X t + i Y t`
need not be unitary, so they can be read off any differentiable frame of the path. -/
theorem maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_range_complexFrame_le
    {U V : unitaryGroup n ℂ} (γ : Path U V) {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hinj : ∀ t : I, Function.Injective (complexFrame (X t) (Y t)))
    (hγ : ∀ t : I, LinearMap.range (complexFrame (X t) (Y t)) ≤ (γ t : Matrix n n ℂ).realImage)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    maslovIndex γ =
      (((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 0) (Y 0)) (complexFrame (X' 0) (Y' 0))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 0) (Y 0)) (complexFrame (X' 0) (Y' 0))) +
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 1) (Y 1)) (complexFrame (X' 1) (Y' 1))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X 1) (Y 1)) (complexFrame (X' 1) (Y' 1)))) : ℤ) :
          ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t)))) : ℤ) :
        ℝ) := by
  simpa only [frameSig] using maslovIndex_eq_frameSig γ hX hY
    (fun t ↦ exists_isUnit_and_map_ofReal_add_I_smul_eq_mul (hinj t) (hγ t)) hd hreg

end UnitaryGroup

end Matrix
