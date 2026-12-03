/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphPair
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.LagrangianCrossing
public import Mathlib.Topology.Subpath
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
  regular crossings are isolated (`Matrix.eventually_det_ne_zero_of_crossingForm_nondegenerate`)
  and hence finite in number.

## Main results

* `Matrix.transpose_mul_eq_transpose_mul_of_mem_unitaryGroup`: the real and imaginary parts of a
  unitary frame `X + i Y` satisfy `Xᵀ Y = Yᵀ X`, so the frame spans a Lagrangian.
* `Matrix.UnitaryGroup.maslovIndex_subpath_eq_add`: the index of a subpath is additive under
  subdivision.
* `Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`: the crossing form
  formula for a path of unitary frames with regular crossings.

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

/-! ### Unitary frames `X + i Y` -/

/-- **A unitary frame spans a Lagrangian.** If `X + i Y` is unitary, with `X` and `Y` real, then
`Xᵀ Y = Yᵀ X`. -/
theorem transpose_mul_eq_transpose_mul_of_mem_unitaryGroup {X Y : Matrix n n ℝ}
    (h : X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ) ∈ unitaryGroup n ℂ) :
    Xᵀ * Y = Yᵀ * X := by
  have h₁ := mem_unitaryGroup_iff'.1 h
  ext i j
  have h₂ := congrArg Complex.im (congrFun (congrFun h₁ i) j)
  rw [Matrix.one_apply] at h₂
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Complex.im_sum] at h₂
  simp only [Matrix.mul_apply, transpose_apply]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa [Complex.mul_im, apply_ite, sub_eq_add_neg] using h₂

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

/-- The rotated frame `(a - i b) (X + i Y)` frames the graph of `rotatedGraph a b X Y`. -/
private theorem souriau_rotation_mul_eq_cayley (hab : a ^ 2 + b ^ 2 = 1) {U : unitaryGroup n ℂ}
    (hU : (U : Matrix n n ℂ) = X.map (↑) + Complex.I • Y.map (↑)) (hXY : Xᵀ * Y = Yᵀ * X)
    (hdet : IsUnit (a • X + b • Y).det) :
    (UnitaryGroup.souriau (rotation hab * U) : Matrix n n ℂ) =
      cayley ((rotatedGraph a b X Y).map (↑)) := by
  refine UnitaryGroup.souriau_eq_cayley_of_coe_eq_mul (M := a • X + b • Y)
    (isHermitian_iff_isSymm.2 (isSymm_rotatedGraph a b hXY)) ?_
  have hmap : (rotatedGraph a b X Y).map ((↑) : ℝ → ℂ) * (a • X + b • Y).map (↑) =
      (a • Y - b • X).map (↑) := by
    rw [← rotatedGraph_mul hdet]
    exact (map_ofReal_mul _ _).symm
  rw [Submonoid.coe_mul, coe_rotation, hU, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul Complex.I, hmap]
  ext i j
  apply Complex.ext
  · simp
  · simp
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
    · simp
      field_simp
  · simp [hij]

/-- For real matrices `X` and `Y` with `X + i Y` invertible, `X + s Y` is invertible for some real
`s`: `det (X + s Y)` is a polynomial in `s` that does not vanish at `s = i`. -/
private theorem exists_det_add_smul_ne_zero
    (h : (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    ∃ s : ℝ, (X + s • Y).det ≠ 0 := by
  let p : Polynomial ℝ :=
    (X.map (Polynomial.C (R := ℝ)) + (Polynomial.X : Polynomial ℝ) • Y.map Polynomial.C).det
  have heval (s : ℝ) : p.eval s = (X + s • Y).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [mul_comm (Y i j)]
  have haeval : Polynomial.aeval Complex.I p =
      (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)).det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [mul_comm _ Complex.I]
  by_contra hcon
  simp only [ne_eq, not_exists, not_not] at hcon
  have hp : p = 0 := Polynomial.funext fun s ↦ by rw [heval, hcon, Polynomial.eval_zero]
  exact h (by rw [← haeval, hp, map_zero])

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

/-- **A uniform family of rotated charts.** There is `δ > 0` such that, around every `t₀ ∈ [0, 1]`,
one rotation `a - i b` makes all the frames `X t + i Y t` with `|t - t₀| < δ` graphs over `ℝⁿ`. -/
private theorem exists_pos_forall_isUnit_det {X Y : ℝ → Matrix n n ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map (↑) ∈
      unitaryGroup n ℂ) :
    ∃ δ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < δ → IsUnit (a • X t + b • Y t).det := by
  -- Extend `X` and `Y` continuously to `ℝ` and cover `[0, 1]` by the open sets where
  -- `X + s Y` is invertible.
  set π : ℝ → ℝ := fun t ↦ projIcc 0 1 zero_le_one t with hπ
  have hπI (t : ℝ) : π t ∈ Icc (0 : ℝ) 1 := Subtype.mem _
  have hπc : Continuous π := continuous_subtypeVal.comp continuous_projIcc
  have hπ₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : π t = t := by simp [hπ, projIcc_of_mem _ ht]
  let O : ℝ → Set ℝ := fun s ↦ {t | (X (π t) + s • Y (π t)).det ≠ 0}
  have hO (s : ℝ) : IsOpen (O s) :=
    isOpen_ne.preimage (continuous_id.matrix_det.comp
      ((hX.comp_continuous hπc hπI).add ((hY.comp_continuous hπc hπI).const_smul s)))
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (c := O) isCompact_Icc hO
    fun t ht ↦ by
      obtain ⟨s, hs⟩ := exists_det_add_smul_ne_zero ((UnitaryGroup.det_isUnit ⟨_, hU t ht⟩).ne_zero)
      exact mem_iUnion.2 ⟨s, by simpa [O, hπ₀ t ht] using hs⟩
  refine ⟨δ, hδ, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hcover t₀ ht₀
  -- Normalize the rotation `1 - i s` to `a - i b` with `a ^ 2 + b ^ 2 = 1`.
  have hpos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(√(1 + s ^ 2))⁻¹, s * (√(1 + s ^ 2))⁻¹, ?_, inv_ne_zero hpos.ne', fun t ht hdt ↦ ?_⟩
  · rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  · have h := hs (Metric.mem_ball.2 hdt)
    simp only [O, mem_ofPred_eq, hπ₀ t ht] at h
    rw [mul_comm, ← smul_smul, ← smul_add, det_smul]
    exact (isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hpos.ne')) h))

namespace UnitaryGroup

/-- The crossings of a path of unitary frames with regular crossings are finite in number. -/
private theorem finite_setOf_det_eq_zero {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑))
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    {t ∈ Icc (0 : ℝ) 1 | (Y t).det = 0}.Finite := by
  have hU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map (↑) ∈ unitaryGroup n ℂ :=
    hγ ⟨t, ht⟩ ▸ (γ ⟨t, ht⟩).property
  have hXY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t)ᵀ * Y t = (Y t)ᵀ * X t :=
    transpose_mul_eq_transpose_mul_of_mem_unitaryGroup (hU t ht)
  obtain ⟨δ, hδ, hchart⟩ := exists_pos_forall_isUnit_det hX hY hU
  -- The crossings form a closed, hence compact, subset of `[0, 1]` without accumulation points.
  have hclosed : IsClosed {t ∈ Icc (0 : ℝ) 1 | (Y t).det = 0} :=
    (continuous_id.matrix_det.comp_continuousOn hY).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  refine (isCompact_Icc.of_isClosed_subset hclosed (sep_subset _ _)).finite
    (isDiscrete_iff_nhdsNE.2 fun t₀ ht₀ ↦ ?_)
  rw [Filter.inf_principal_eq_bot]
  -- In a rotated chart around `t₀` the crossings are those of the path of graphs, which are
  -- isolated since they are regular.
  obtain ⟨a, b, hab, ha, hunit⟩ := hchart t₀ ht₀.1
  have hball : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 → IsUnit (a • X t + b • Y t).det := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht hI using hunit t hI ht
  have hunit₀ := hunit t₀ ht₀.1 (by simpa using hδ)
  have hiso := eventually_det_ne_zero_of_crossingForm_nondegenerate
    (A := fun t ↦ rotatedGraph a b (X t) (Y t) - (-(b / a)) • 1)
    (A' := rotatedGraphVelocity a b (X t₀) (Y t₀) (X' t₀) (Y' t₀)) (a := 0) (b := 1) ?_
    (fun i j ↦ ?_)
    ((rotatedGraphIsometryEquiv (hXY t₀ ht₀.1) hab ha hunit₀).nondegenerate_iff.1
      (hreg t₀ ht₀.1 ht₀.2))
  · filter_upwards [hiso, nhdsWithin_le_nhds hball] with t h₁ h₂ ⟨htI, hYt⟩
    exact h₁ htI ((det_rotatedGraph_sub_eq_zero_iff hab ha (h₂ htI)).2 hYt)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (isSymm_rotatedGraph a b (hXY t ht)).sub (isSymm_one.smul _)
  · simpa using (hasDerivWithinAt_rotatedGraph (fun i j ↦ (hd t₀ ht₀.1 ht₀.2 i j).1)
      (fun i j ↦ (hd t₀ ht₀.1 ht₀.2 i j).2) hunit₀ i j).sub_const
      (((-(b / a)) • 1 : Matrix n n ℝ) i j)

/-- **The crossing form formula in one rotated chart.** If the rotated frames
`(a - i b) (X t + i Y t)` are graphs over `ℝⁿ` for all `t ∈ [0, 1]`, that is `a X t + b Y t` is
invertible, the crossing form formula follows from the formula for pairs of paths of graphs,
applied to the rotated path and the rotated `ℝⁿ`. -/
private theorem maslovIndex_eq_frameSig_of_isUnit_det {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑))
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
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
    transpose_mul_eq_transpose_mul_of_mem_unitaryGroup (hγ ⟨t, ht⟩ ▸ (γ ⟨t, ht⟩).property)
  set A : ℝ → Matrix n n ℝ := fun t ↦ rotatedGraph a b (X t) (Y t)
  set B : Matrix n n ℝ := (-(b / a)) • 1
  set C : ℝ → Matrix n n ℝ := fun t ↦ rotatedGraphVelocity a b (X t) (Y t) (X' t) (Y' t)
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A t).IsHermitian :=
    isHermitian_iff_isSymm.2 (isSymm_rotatedGraph a b (hXY t ht))
  -- The rotated path frames the graphs of `A`, and the rotated `ℝⁿ` the graph of `B`.
  let Ψ := Path.refl (rotation (n := n) hab)
  have hγA (t : I) : (souriau ((Ψ.mul γ) t) : Matrix n n ℂ) = cayley ((A t).map (↑)) := by
    rw [Path.mul_apply, Path.refl_apply]
    exact souriau_rotation_mul_eq_cayley hab (hγ t) (hXY t t.property)
      (hchart t t.property)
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
    simpa using (hasDerivWithinAt_rotatedGraph (fun i j ↦ (hd t ht hY0 i j).1)
      (fun i j ↦ (hd t ht hY0 i j).2) (hchart t ht) i j).sub_const (B i j)
  · have hY0 := (det_rotatedGraph_sub_eq_zero_iff hab ha (hchart t ht)).1 h0
    exact (rotatedGraphIsometryEquiv (hXY t ht) hab ha (hchart t ht)).nondegenerate_iff.1
      (hreg t ht hY0)

/-- **The crossing form formula on a subinterval in one chart.** On a subinterval `[p, q]` of
`[0, 1]` on which `a X + b Y` stays invertible, the subpath of `γ` from `p` to `q` satisfies the
crossing form formula, with the crossings of `γ` in `[p, q]`. -/
private theorem maslovIndex_subpath_eq_frameSig {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑))
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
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
  have hpq' : (p : ℝ) < q := hpq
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
  have key := maslovIndex_eq_frameSig_of_isUnit_det (γ.subpath p q) (X := fun r ↦ X (φ r))
    (Y := fun r ↦ Y (φ r)) (X' := fun r ↦ (q - p : ℝ) • X' (φ r))
    (Y' := fun r ↦ (q - p : ℝ) • Y' (φ r)) (fun r ↦ hγ (Icc.convexComb p q r))
    (hX.comp (by fun_prop) (hφI.mono_right hpqI)) (hY.comp (by fun_prop) (hφI.mono_right hpqI))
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

/-- **Subdivision.** The Maslov index of the subpath of `γ` from `p` to `r` is the sum of the
indices of its subpaths from `p` to `q` and from `q` to `r`. -/
theorem maslovIndex_subpath_eq_add {U V : unitaryGroup n ℂ} (γ : Path U V) (p q r : I) :
    maslovIndex (γ.subpath p r) = maslovIndex (γ.subpath p q) + maslovIndex (γ.subpath q r) := by
  rw [← maslovIndex_trans, maslovIndex_eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ p q r⟩]

/-- **Assembling the pieces.** Let `F` vanish at all but finitely many points of `[0, 1]`. If
`μ(γ|[k / M, (k + 1) / M]) = (F (k / M) + F ((k + 1) / M)) / 2 + ∑ᶠ t ∈ (k / M, (k + 1) / M), F t`
on every piece of the subdivision of `[0, 1]` into `M` intervals, then the same formula holds for
`γ` on `[0, 1]`: both sides are additive under subdivision. -/
private theorem maslovIndex_eq_of_forall_lt {U V : unitaryGroup n ℂ} (γ : Path U V) {F : ℝ → ℤ}
    (hfin : (Icc (0 : ℝ) 1 ∩ Function.support F).Finite) {M : ℕ} (hM : 0 < M)
    (piece : ∀ k < M, maslovIndex (γ.subpath (projIcc 0 1 zero_le_one ((k : ℝ) / M))
        (projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / M))) =
      ((F (k / M) + F ((k + 1 : ℕ) / M) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo ((k : ℝ) / M) ((k + 1 : ℕ) / M), F t : ℤ) : ℝ)) :
    maslovIndex γ = ((F 0 + F 1 : ℤ) : ℝ) / 2 + ((∑ᶠ t ∈ Ioo (0 : ℝ) 1, F t : ℤ) : ℝ) := by
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  let τ : ℕ → I := fun k ↦ projIcc 0 1 zero_le_one ((k : ℝ) / M)
  -- The formula on `[0, τ k]`, by induction on `k`.
  have key (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ M) : maslovIndex (γ.subpath (τ 0) (τ k)) =
      ((F 0 + F (k / M) : ℤ) : ℝ) / 2 + ((∑ᶠ t ∈ Ioo (0 : ℝ) (k / M), F t : ℤ) : ℝ) := by
    induction k, hk₁ using Nat.le_induction with
    | base => simpa [τ] using piece 0 hM
    | succ k hk₁ ih =>
      have hk' : k < M := by omega
      have hk₂ : ((k + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM₀).2 (by exact_mod_cast hk)
      rw [maslovIndex_subpath_eq_add γ (τ 0) (τ k) (τ (k + 1)), ih hk'.le, piece k hk',
        TauCeti.finsum_mem_Ioo_eq_add (q := (k : ℝ) / M) (div_pos (by exact_mod_cast hk₁) hM₀)
          (div_lt_div_of_pos_right (by push_cast; linarith) hM₀)
          (hfin.subset (inter_subset_inter_left _ (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc le_rfl hk₂))))]
      push_cast
      ring
  have h := key M hM le_rfl
  rw [div_self hM₀.ne'] at h
  have h0 : τ 0 = 0 := Subtype.ext (by simp [τ])
  have h1 : τ M = 1 := Subtype.ext (by simp [τ, div_self hM₀.ne'])
  rw [← h, h0, h1, Path.subpath_zero_one]
  exact maslovIndex_eq_of_souriau_eq _ _ fun _ ↦ rfl

/-- **The crossing form formula**, with the signatures written through `frameSig`. The path is cut
into finitely many pieces, each inside one rotated chart, and the formulas on the pieces add up,
since the crossings are finite in number. -/
private theorem maslovIndex_eq_frameSig {U V : unitaryGroup n ℂ} (γ : Path U V)
    {X Y X' Y' : ℝ → Matrix n n ℝ}
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = (X t).map (↑) + Complex.I • (Y t).map (↑))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 → ∀ i j,
      HasDerivWithinAt (fun r ↦ X r i j) (X' t i j) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r ↦ Y r i j) (Y' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (Y t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame (X t) (Y t)) (complexFrame (X' t) (Y' t))).Nondegenerate) :
    maslovIndex γ =
      ((frameSig (X 0) (Y 0) (X' 0) (Y' 0) + frameSig (X 1) (Y 1) (X' 1) (Y' 1) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1, frameSig (X t) (Y t) (X' t) (Y' t) : ℤ) : ℝ) := by
  obtain ⟨hX, hY⟩ := continuousOn_of_coe_eq γ hγ
  have hU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (X t).map ((↑) : ℝ → ℂ) + Complex.I • (Y t).map (↑) ∈ unitaryGroup n ℂ :=
    hγ ⟨t, ht⟩ ▸ (γ ⟨t, ht⟩).property
  obtain ⟨δ, hδ, hchart⟩ := exists_pos_forall_isUnit_det hX hY hU
  set F : ℝ → ℤ := fun t ↦ frameSig (X t) (Y t) (X' t) (Y' t)
  have hfin : (Icc (0 : ℝ) 1 ∩ Function.support F).Finite :=
    (finite_setOf_det_eq_zero γ hγ hX hY hd hreg).subset fun t ⟨ht, hFt⟩ ↦
      ⟨ht, by_contra fun h ↦ hFt (frameSig_eq_zero h)⟩
  -- Cut `[0, 1]` at the points `τ k = k / M`, with `1 / M < δ`.
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set M : ℕ := N + 1 with hM
  have hM₀ : (0 : ℝ) < M := by positivity
  have hmem (k : ℕ) (hk : k ≤ M) : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hM₀).2 (by exact_mod_cast hk)⟩
  let τ : ℕ → I := fun k ↦ projIcc 0 1 zero_le_one ((k : ℝ) / M)
  have hτ (k : ℕ) (hk : k ≤ M) : (τ k : ℝ) = k / M := by simp [τ, projIcc_of_mem _ (hmem k hk)]
  -- On each piece `[τ k, τ (k + 1)]` one chart applies.
  have piece (k : ℕ) (hk : k < M) : maslovIndex (γ.subpath (τ k) (τ (k + 1))) =
      ((F (k / M) + F ((k + 1 : ℕ) / M) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo ((k : ℝ) / M) ((k + 1 : ℕ) / M), F t : ℤ) : ℝ) := by
    obtain ⟨a, b, hab, ha, hunit⟩ := hchart _ (hmem k hk.le)
    have hlt : τ k < τ (k + 1) := by
      rw [← Subtype.coe_lt_coe, hτ k hk.le, hτ (k + 1) hk]
      gcongr
      exact_mod_cast k.lt_succ_self
    have h := maslovIndex_subpath_eq_frameSig γ hγ hX hY hd hreg hlt hab ha fun t ht ↦ by
      rw [hτ k hk.le, hτ (k + 1) hk] at ht
      refine hunit t ⟨(hmem k hk.le).1.trans ht.1, ht.2.trans (hmem (k + 1) hk).2⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      refine lt_of_le_of_lt ?_ (by rw [hM]; push_cast; exact hN : 1 / ((M : ℕ) : ℝ) < δ)
      calc t - k / M ≤ (k + 1 : ℕ) / M - k / M := by linarith [ht.2]
        _ = 1 / M := by push_cast; ring
    rwa [hτ k hk.le, hτ (k + 1) hk] at h
  exact maslovIndex_eq_of_forall_lt γ hfin (by omega) piece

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
  simpa only [frameSig] using maslovIndex_eq_frameSig γ hγ hd hreg

end UnitaryGroup

end Matrix
