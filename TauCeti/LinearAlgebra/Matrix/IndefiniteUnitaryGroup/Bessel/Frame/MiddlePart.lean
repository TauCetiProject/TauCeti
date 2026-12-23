/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates
public import TauCeti.LinearAlgebra.Matrix.RowPad

/-!
# The part in `X₀` of a Bessel frame, and Eichler moves

Let `γ f` be the image of the frame `f = (e₀, …, e_{ϱ-1}, z)` of the split form under a matrix
`γ`. The part in `X₀` of `γ f` is the `κ × (ϱ + 1)` matrix of its coordinates at the basis vectors
`x_i` of the definite summand `X₀`, and `P` is the `ϱ × (ϱ + 1)` matrix of its coordinates at
`e*₀, …, e*_{ϱ-1}`: for every form `T` these are the first `ϱ` rows of the matrix
`frameGram T γ` of the products of `f` with `γ f` (`Matrix.submatrix_castSucc_frameGram`).

The Eichler matrix `E(ω, μ)` sends `e*_b` to `e*_b - Σ_i ω_{ib} x_i - Σ_a μ_{ab} e_a`, so it
subtracts `ω P` from the part in `X₀` of every frame (`Matrix.besselEichler_mul_apply_x`). With
`ω = M η` for a level `M` and a row `η` of vectors of `X₀`, this is the move that changes the part
in `X₀` by `-M η P`. If `τ + star τ = 1`, every `ω` is the first coordinate of an element
`E(ω, τ ωᴴ ω)` of `U⁰` (`TauCeti.smul_conjTranspose_mul_self_mem_besselEichlerParams`).

## Main results

* `Matrix.besselEichler_mul_submatrix_x_besselFrame`: `E(ω, μ)` subtracts `ω P` from the part in
  `X₀` of the frame of `γ`.
* `Matrix.besselEichler_mul_submatrix_x_besselFrame_eq_of_sub_eq`: if two frames have the same
  `e*`-coordinates `P` and their parts in `X₀` differ by `ω P`, then `E(ω, μ)` makes these parts
  equal.
* `Matrix.sub_submatrix_x_besselFrame_eq_smul_mul`: if the parts in `X₀` of two frames differ
  by `(c det Y) X`, where `Y` is the first `j` rows of the products of the frame of `γ` completed by
  rows of `1` and the last column and the columns `k ≥ j` of `X adj Y` vanish, then they differ by
  `(c η) P` for `η` the first `ϱ` columns of `X adj Y`.
* `Matrix.besselEichler_smul_mul_submatrix_x_besselFrame_eq`: under the same hypotheses, and if the
  two frames have the same `P`, the Eichler matrix `E(c η, μ)` makes these parts equal.

## References

Adapted from `New.Filling.exists_framePartX₀_mul_eq_sub_smul`,
`New.Filling.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` and
`New.Filling.HasCellRank.exists_framePartX₀_sub_eq` in
`src/New/Spanning/RemainingTerms/FrameParts.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the move is an
element of the group of level `M` of a class, built from a row `η` of vectors of the lattice of the
class; here it is the Eichler matrix `E(ω, μ)` for any `ω`, acting on the frame of any matrix.
-/

public section

open Matrix TauCeti

namespace Matrix

section Ring

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Ring R] [StarAddMonoid R]

/-- **`E(ω, μ)` subtracts `ω P` from the part in `X₀` of a frame.** Let `P` be the coordinates of
`γ f` at `e*₀, …, e*_{ϱ-1}`, the first `ϱ` rows of `frameGram T γ` for every `T`. The coordinates
in `X₀` of the frame of `E(ω, μ) γ` are those of the frame of `γ` minus `ω P`. -/
theorem besselEichler_mul_submatrix_x_besselFrame (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    (besselEichler ω μ * γ).submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
        ω * γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame := by
  ext i a
  rw [submatrix_apply, besselEichler_mul_apply_x]
  simp [Matrix.mul_apply]

/-- **Frames whose parts in `X₀` differ by `ω P` are made equal by `E(ω, μ)`.** Let `γ` and `γ'`
have the same coordinates `P` at `e*₀, …, e*_{ϱ-1}`, as when `frameGram T γ' = frameGram T γ`. If
the parts in `X₀` of their frames differ by `ω P`, then the frame of `E(ω, μ) γ'` has the same part
in `X₀` as that of `γ`. -/
theorem besselEichler_mul_submatrix_x_besselFrame_eq_of_sub_eq
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hP : γ'.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame =
      γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame) {ω : Matrix κ (Fin ϱ) R}
    (h_diff : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
        ω * γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    (besselEichler ω μ * γ').submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame := by
  rw [besselEichler_mul_submatrix_x_besselFrame, hP, ← h_diff, sub_sub_cancel]

end Ring

section CommRing

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
  [StarAddMonoid R]

omit [DecidableEq κ] [StarAddMonoid R] in
/-- **Parts in `X₀` with vanishing shared columns differ by `η P`.** Let `Z = frameGram T γ`, let
`Y` be the first `j` rows of `Z` completed by rows of `1`, and `P` the first `ϱ` rows of `Z`. If the
parts in `X₀` of the frames of `γ'` and `γ` differ by `(c * det Y) • X`, where the last column and
the columns `k ≥ j` of `X adj Y` vanish, then they differ by `(c • η) P` for `η` the first `ϱ`
columns of `X adj Y`. -/
theorem sub_submatrix_x_besselFrame_eq_smul_mul (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {j : ℕ} {c : R}
    {X : Matrix κ (Fin (ϱ + 1)) R}
    (h_diff : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
        (c * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det) • X)
    (h_shared : ∀ i k, (j ≤ k.val ∨ k = Fin.last ϱ) →
      (X * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) i k = 0) :
    γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
        γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      (c • (X * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
        (frameGram T γ)).adjugate).submatrix id Fin.castSucc) *
          γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame := by
  rw [← submatrix_castSucc_frameGram T γ]
  have h := mul_submatrix_adjugate_rowPad_mul_submatrix_eq_det_smul (frameGram T γ)
    (Fin.castSucc_injective ϱ) (X := X) (p := fun i : Fin (ϱ + 1) ↦ i.val < j) fun i k hk ↦ by
      refine h_shared i k ?_
      rcases hk with hk | hk
      · exact .inl (not_lt.1 hk)
      · have hk' : ϱ ≤ k.val := by simpa [Fin.range_castSucc] using hk
        exact .inr (Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega))
  rw [h_diff, mul_smul, ← h, Matrix.smul_mul,
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, submatrix_id_id]

/-- **Parts in `X₀` with vanishing shared columns differ by an Eichler move.** Let `γ` and `γ'` have
the same coordinates `P` at `e*₀, …, e*_{ϱ-1}`, the first `ϱ` rows of `Z = frameGram T γ`, and let
`Y` be the first `j` rows of `Z` completed by rows of `1`. If the parts in `X₀` of the frames of
`γ'` and `γ` differ by `(c * det Y) • X`, where the last column and the columns `k ≥ j` of
`X adj Y` vanish, then the Eichler matrix `E(c • η, μ)`, for `η` the first `ϱ` columns of
`X adj Y`, makes the part in `X₀` of the frame of `γ'` equal to that of `γ`, for every `μ`. -/
theorem besselEichler_smul_mul_submatrix_x_besselFrame_eq (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hP : γ'.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame =
      γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame) {j : ℕ} {c : R}
    {X : Matrix κ (Fin (ϱ + 1)) R}
    (h_diff : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
        (c * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det) • X)
    (h_shared : ∀ i k, (j ≤ k.val ∨ k = Fin.last ϱ) →
      (X * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) i k = 0)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    (besselEichler (c • (X * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
        (frameGram T γ)).adjugate).submatrix id Fin.castSucc) μ * γ').submatrix
          (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame :=
  besselEichler_mul_submatrix_x_besselFrame_eq_of_sub_eq hP
    (sub_submatrix_x_besselFrame_eq_smul_mul T h_diff h_shared) μ

end CommRing

end Matrix
