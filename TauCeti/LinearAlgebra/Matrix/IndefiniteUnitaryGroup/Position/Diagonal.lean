/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.UnitaryExtension
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Positions for diagonal forms

Let `(v, i₀)` be a position of `U(J')` in `U(J)` with `J` and `J'` diagonal, and suppose that
`i₀` maps some basis vectors `e_{ι' x}` to basis vectors `e_{ι x}`. On these common coordinates the
two forms have the same entries, and in a stationary position so do the two weight matrices. If the
signs of `J'` are constant on the common coordinates, every unitary matrix `u` on them comes from
one element `g` of the position group: `g` acts by `u` on the common coordinates of `J` and
trivially on the others, and so does its image `i₀† * g * i₀` for `J'`.

## Main results

* `TauCeti.IsUnitaryPosition.diagonal_apply_eq`: the forms agree on the common coordinates.
* `TauCeti.IsStationaryPosition.weight_apply_eq`: the weights agree on the common coordinates.
* `TauCeti.IsUnitaryPosition.exists_sub_one_eq_and_inducedHom_sub_one_eq`: the element of the
  position group given by a unitary matrix on the common coordinates.

## Provenance

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from steps of the proof of
  `New.DiscreteSeries.IsStationary.isLaplaceDatum`
  (`src/New/Appendix/DiscreteSeries/PositionGroup.lean`).
-/

public section

open Matrix

namespace TauCeti

variable {K n m X : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {d : ℕ} {v : Matrix n (Fin (d + 1)) K} {i₀ : Matrix n m K}

/-- If `i₀` maps the basis vector `e_y` to `e_i`, the diagonal forms `diagonal a` and `diagonal b`
of a position have the same entry there: `b y = a i`. -/
theorem IsUnitaryPosition.diagonal_apply_eq {a : n → K} {b : m → K}
    (hP : IsUnitaryPosition (diagonal a) (diagonal b) d v i₀) {i : n} {y : m}
    (hcol : i₀.col y = Pi.single i 1) : b y = a i := by
  have h_entry (j : n) : i₀ j y = if j = i then 1 else 0 := by
    simpa [Matrix.col_apply, Pi.single_apply] using congrFun hcol j
  simpa [Matrix.mul_apply, diagonal_apply, h_entry] using (congrFun₂ hP.isometry y y).symm

/-- In a stationary position for diagonal forms and diagonal weights, the weights agree on the
common coordinates: `w' (ι' x) = w (ι x)`. -/
theorem IsStationaryPosition.weight_apply_eq {a w : n → K} {b w' : m → K} {ι : X → n} {ι' : X → m}
    (hP : IsStationaryPosition (diagonal a) (diagonal b) (diagonal w) (diagonal w') ι ι' d v i₀)
    (hb : IsUnit (diagonal b).det) (x : X) : w' (ι' x) = w (ι x) := by
  have h_entry (j : n) : i₀ j (ι' x) = if j = ι x then 1 else 0 := by
    simpa [Matrix.col_apply, Pi.single_apply] using congrFun (hP.col_eq_single x) j
  have hb_ne : b (ι' x) ≠ 0 := by
    rw [det_diagonal] at hb
    exact Finset.prod_ne_zero_iff.1 hb.ne_zero _ (Finset.mem_univ _)
  have h_mul : i₀ᴴ * diagonal a * diagonal w * i₀ = diagonal b * diagonal w' := by
    rw [← mul_formAdjoint hb, Matrix.mul_assoc _ _ (diagonal w), Matrix.mul_assoc,
      hP.formAdjoint_mul_mul]
  have h : a (ι x) * w (ι x) = b (ι' x) * w' (ι' x) := by
    simpa [Matrix.mul_apply, diagonal_apply, h_entry] using congrFun₂ h_mul (ι' x) (ι' x)
  rw [← hP.toIsUnitaryPosition.diagonal_apply_eq (hP.col_eq_single x)] at h
  exact (mul_left_cancel₀ hb_ne h).symm

/-- **Unitary matrices on the common coordinates lift to the position group.** Let `i₀` map
`e_{ι' x}` to `e_{ι x}`, and let the signs `η` be constant along the injective map `ι'`. For every
unitary `u` on `K^X` there is `g` in the position group such that `g - 1` is `u - 1` on the
coordinates `ι x` and `0` elsewhere, and `inducedHom g - 1` is `u - 1` on the coordinates `ι' x`
and `0` elsewhere. -/
theorem IsUnitaryPosition.exists_sub_one_eq_and_inducedHom_sub_one_eq [Fintype X] [DecidableEq X]
    {ε : n → ℤˣ} {η : m → ℤˣ} {ι : X → n} {ι' : X → m}
    (hP : IsUnitaryPosition (diagonal fun i ↦ ((ε i : ℤ) : K))
      (diagonal fun i ↦ ((η i : ℤ) : K)) d v i₀)
    (hJ : (diagonal fun i ↦ ((ε i : ℤ) : K)).IsHermitian)
    (hJu : IsUnit (diagonal fun i ↦ ((ε i : ℤ) : K)).det)
    (hJ' : (diagonal fun i ↦ ((η i : ℤ) : K)).IsHermitian)
    (hJ'u : IsUnit (diagonal fun i ↦ ((η i : ℤ) : K)).det)
    (hcol : ∀ x, i₀.col (ι' x) = Pi.single (ι x) 1) (hι' : Function.Injective ι') {c : ℤˣ}
    (hη : ∀ x, η (ι' x) = c) {u : Matrix X X K} (hu : u ∈ unitaryGroup X K) :
    ∃ g : positionGroup (diagonal fun i ↦ ((ε i : ℤ) : K)) v,
      ((g.val : GL n K) : Matrix n n K) - 1 =
          (1 : Matrix n n K).submatrix id ι * (u - 1) * ((1 : Matrix n n K).submatrix id ι)ᴴ ∧
        ((hP.inducedHom hJ hJu hJ' hJ'u g : GL m K) : Matrix m m K) - 1 =
          (1 : Matrix m m K).submatrix id ι' * (u - 1) *
            ((1 : Matrix m m K).submatrix id ι')ᴴ := by
  set P : Matrix m X K := (1 : Matrix m m K).submatrix id ι'
  set Q : Matrix n X K := (1 : Matrix n n K).submatrix id ι
  -- The extension of `u` by the identity is unitary for `η`; lift it to the position group.
  set y := unitaryGroupOf.ofMatrix (isUnit_diagonal_intCast_units η) (1 + P * (u - 1) * Pᴴ) <| by
    simpa [P, star_eq_conjTranspose] using
      conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul hι' hη
        (mem_unitaryGroup_iff'.1 hu)
  have hy : ((y : GL m K) : Matrix m m K) - 1 = P * (u - 1) * Pᴴ := by
    simp [y, unitaryGroupOf.val_ofMatrix]
  obtain ⟨g, hgy, hg⟩ := hP.exists_inducedHom_eq hJ hJu hJ' hJ'u y
  -- It remains to see that `i₀ * P = Q` and `Pᴴ * i₀† = Qᴴ`.
  have hi₀P : i₀ * P = Q := by
    ext i x
    simpa [P, Q, Matrix.mul_apply, Matrix.one_apply, Matrix.col_apply, Pi.single_apply] using
      congrFun (hcol x) i
  have hcc : ((c : ℤ) : K) * ((c : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hPJ' : Pᴴ * diagonal (fun i ↦ ((η i : ℤ) : K)) = ((c : ℤ) : K) • Pᴴ := by
    simpa [P, conjTranspose_submatrix] using
      submatrix_one_mul_diagonal (σ := ι') (d := fun i ↦ ((η i : ℤ) : K)) fun x ↦ by rw [hη x]
  have hQJ : Qᴴ * diagonal (fun i ↦ ((ε i : ℤ) : K)) = ((c : ℤ) : K) • Qᴴ := by
    simpa [Q, conjTranspose_submatrix] using
      submatrix_one_mul_diagonal (σ := ι) (d := fun i ↦ ((ε i : ℤ) : K)) fun x ↦ by
        rw [← hP.diagonal_apply_eq (hcol x), hη x]
  have hJ'_inv : (diagonal fun i ↦ ((η i : ℤ) : K))⁻¹ = diagonal fun i ↦ ((η i : ℤ) : K) :=
    inv_eq_right_inv (diagonal_intCast_units_mul_self η)
  have hP_adj : Pᴴ * formAdjoint (diagonal fun i ↦ ((η i : ℤ) : K))
      (diagonal fun i ↦ ((ε i : ℤ) : K)) i₀ = Qᴴ := by
    rw [formAdjoint_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ'_inv, hPJ', Matrix.smul_mul,
      ← conjTranspose_mul, hi₀P, Matrix.smul_mul, hQJ, smul_smul, hcc, one_smul]
  refine ⟨g, ?_, by rw [hgy, hy]⟩
  rw [hg, hy]
  simp only [Matrix.mul_assoc, hP_adj]
  simp only [← Matrix.mul_assoc, hi₀P]

end TauCeti
