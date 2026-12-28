/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.UnitaryExtension
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Positions for diagonal forms

Let `(v, i₀)` be a position of `U(J')` in `U(J)`, and suppose that `i₀` maps some basis vectors
`e_{ι' x}` to basis vectors `e_{ι x}`. If `J` and `J'` are diagonal, they have the same entries on
these common coordinates. In a stationary position with `J'` invertible and diagonal weight
matrices, so do the two weight matrices, for arbitrary forms `J` and `J'`. If `J` and `J'` are
diagonal with entries `±1`, and the entries of `J'` on the common coordinates are all equal, every
unitary matrix `u` on these coordinates comes from one element `g` of the position group: `g` acts
by `u` on the common coordinates of `J` and trivially on the others, and so does its image
`i₀† * g * i₀` for `J'`.

## Main results

* `TauCeti.IsUnitaryPosition.diagonal_apply_eq`: diagonal forms agree on the common coordinates.
* `TauCeti.IsStationaryPosition.weight_apply_eq`: if `J'` is invertible, diagonal weights agree on
  the common coordinates.
* `TauCeti.IsUnitaryPosition.exists_sub_one_eq_and_inducedHom_sub_one_eq`: for diagonal
  forms with entries `±1`, those of `J'` being equal on the common coordinates, the element of the
  position group given by a unitary matrix on these coordinates.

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

/-- In a stationary position with diagonal weights and `J'` invertible, the weights agree on the
common coordinates: `w' (ι' x) = w (ι x)`. The forms `J` and `J'` need not be diagonal. -/
theorem IsStationaryPosition.weight_apply_eq {J : Matrix n n K} {J' : Matrix m m K} {w : n → K}
    {w' : m → K} {ι : X → n} {ι' : X → m}
    (hP : IsStationaryPosition J J' (diagonal w) (diagonal w') ι ι' d v i₀)
    (hJ'u : IsUnit J'.det) (x : X) : w' (ι' x) = w (ι x) := by
  have h_entry (j : n) : i₀ j (ι' x) = if j = ι x then 1 else 0 := by
    simpa [Matrix.col_apply, Pi.single_apply] using congrFun (hP.col_eq_single x) j
  -- Since `i₀† * i₀ = 1` and `i₀ e_{ι' x} = e_{ι x}`, the entry of `i₀†` at `(ι' x, ι x)` is `1`.
  have h_adj : formAdjoint J' J i₀ (ι' x) (ι x) = 1 := by
    simpa [Matrix.mul_apply, h_entry] using
      congrFun₂ (hP.toIsUnitaryPosition.formAdjoint_mul_self hJ'u) (ι' x) (ι' x)
  simpa [Matrix.mul_apply, diagonal_apply, h_entry, h_adj] using
    (congrFun₂ hP.formAdjoint_mul_mul (ι' x) (ι' x)).symm

/-- **Unitary matrices on the common coordinates lift to the position group.** Let `i₀` map
`e_{ι' x}` to `e_{ι x}`, and let the signs `η` be constant along the injective map `ι'`. For every
unitary `u` on `K^X` there is `g` in the position group such that `g - 1` is `u - 1` on the
coordinates `ι x` and `0` elsewhere, and `inducedHom g - 1` is `u - 1` on the coordinates `ι' x`
and `0` elsewhere. -/
theorem IsUnitaryPosition.exists_sub_one_eq_and_inducedHom_sub_one_eq [Fintype X] [DecidableEq X]
    {ε : n → ℤˣ} {η : m → ℤˣ} {ι : X → n} {ι' : X → m}
    (hP : IsUnitaryPosition (diagonal fun i ↦ ((ε i : ℤ) : K))
      (diagonal fun i ↦ ((η i : ℤ) : K)) d v i₀)
    (hcol : ∀ x, i₀.col (ι' x) = Pi.single (ι x) 1) (hι' : Function.Injective ι') {c : ℤˣ}
    (hη : ∀ x, η (ι' x) = c) {u : Matrix X X K} (hu : u ∈ unitaryGroup X K) :
    ∃ g : positionGroup (diagonal fun i ↦ ((ε i : ℤ) : K)) v,
      ((g.val : GL n K) : Matrix n n K) - 1 =
          (1 : Matrix n n K).submatrix id ι * (u - 1) * ((1 : Matrix n n K).submatrix id ι)ᴴ ∧
        ((hP.inducedHom (isHermitian_diagonal_intCast fun i ↦ (ε i : ℤ))
            ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units ε))
            (isHermitian_diagonal_intCast fun i ↦ (η i : ℤ))
            ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units η)) g : GL m K) :
              Matrix m m K) - 1 =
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
  obtain ⟨g, hgy, hg⟩ := hP.exists_inducedHom_eq
    (isHermitian_diagonal_intCast fun i ↦ (ε i : ℤ))
    ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units ε))
    (isHermitian_diagonal_intCast fun i ↦ (η i : ℤ))
    ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units η)) y
  -- It remains to see that `i₀ * P = Q` and `Pᴴ * i₀† = Qᴴ`.
  have hi₀P : i₀ * P = Q := by
    ext i x
    simpa [P, Q, Matrix.mul_apply, Matrix.one_apply, Matrix.col_apply, Pi.single_apply] using
      congrFun (hcol x) i
  have hPi₀ : Pᴴ * i₀ᴴ = Qᴴ := by rw [← conjTranspose_mul, hi₀P]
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
    simp only [formAdjoint_def, hJ'_inv, ← Matrix.mul_assoc, hPJ', Matrix.smul_mul, hPi₀, hQJ,
      smul_smul, Int.cast_units_mul_self, one_smul]
  refine ⟨g, ?_, by rw [hgy, hy]⟩
  rw [hg, hy]
  simp only [Matrix.mul_assoc, hP_adj]
  simp only [← Matrix.mul_assoc, hi₀P]

end TauCeti
