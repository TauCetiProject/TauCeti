/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates

/-!
# The part in `X₀` of a Bessel frame, and Eichler moves

Let `γ f` be the image of the frame `f = (e₀, …, e_{ϱ-1}, z)` of the split form under a matrix
`γ`, and let `Z = frameGram T γ` be the matrix of the products of `f` with `γ f`. The part in `X₀`
of `γ f` is the `κ × (ϱ + 1)` matrix of its coordinates at the basis vectors `x_i` of the definite
summand `X₀`. The first `ϱ` rows of `Z` are the coordinates of `γ f` at `e*₀, …, e*_{ϱ-1}`.

The Eichler matrix `E(ω, μ)` sends `e*_b` to `e*_b - Σ_i ω_{ib} x_i - Σ_a μ_{ab} e_a`, so it
subtracts `ω` times the first `ϱ` rows of `Z` from the part in `X₀` of every frame. With `ω = M η`
for a level `M` and a row `η` of vectors of `X₀`, this is the move that changes the part in `X₀`
by `-M η P`, `P` the first `ϱ` rows of `Z`. If `τ + star τ = 1`, every `ω` is the first coordinate
of an element `E(ω, τ ωᴴ ω)` of `U⁰`. Two frames with the same products and the same part in `X₀`
agree off the isotropic block `e₀, …, e_{ϱ-1}`, for the split form of `diag(1_κ, -N)` with `N` not
a zero divisor.

## Main results

* `Matrix.besselEichler_mul_apply_x`: the `x`-rows of `E(ω, μ) g`.
* `Matrix.besselEichler_mul_submatrix_x_besselFrame`: `E(ω, μ)` subtracts `ω P` from the part in
  `X₀` of the frame of `γ`, for `P` the first `ϱ` rows of `frameGram T γ`.
* `Matrix.besselEichler_mul_submatrix_x_besselFrame_eq_of_sub_eq`: if the parts in `X₀` of two
  frames with the same products differ by `ω P`, then `E(ω, μ)` makes them equal.
* `TauCeti.smul_conjTranspose_mul_self_mem_besselEichlerParams`: for `τ + star τ = 1`, the pair
  `(ω, τ ωᴴ ω)` gives an element of `U⁰`.
* `Matrix.apply_inr_besselFrame_eq_of_frameGram_eq`: two frames with the same products and the same
  part in `X₀` agree off the isotropic block.

## References

Adapted from `New.Filling.exists_framePartX₀_mul_eq_sub_smul`,
`New.Filling.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` and
`New.Filling.apply_inr_besselFrame_eq` in `src/New/Spanning/RemainingTerms/FrameParts.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the move is an element
of the group of level `M` of a class, built from a row `η` of vectors of the lattice of the class;
here it is the Eichler matrix `E(ω, μ)` for any `ω`, acting on the frame of any matrix.
-/

public section

open Matrix TauCeti

namespace Matrix

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Ring

variable [Ring R] [StarAddMonoid R]

/-- **The `x`-rows of `E(ω, μ) g`.** The Eichler matrix subtracts from the coordinate of each
column of `g` at `x_i` the combination `Σ_c ω_{ic}` of its coordinates at `e*_c`. -/
@[simp] theorem besselEichler_mul_apply_x (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) {ν : Type*} (g : Matrix (BesselIndex ϱ κ) ν R) (i : κ)
    (b : ν) :
    (besselEichler ω μ * g) (.inr (.inl (.inl i))) b =
      g (.inr (.inl (.inl i))) b - ∑ c, ω i c * g (.inr (.inr c)) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, besselEichler_def, Matrix.one_apply,
    sub_eq_add_neg]

/-- **`E(ω, μ)` subtracts `ω P` from the part in `X₀` of a frame.** Let `P` be the first `ϱ`
rows of `frameGram T γ`, the coordinates of `γ f` at `e*₀, …, e*_{ϱ-1}`. The coordinates in `X₀`
of the frame of `E(ω, μ) γ` are those of the frame of `γ` minus `ω P`. -/
theorem besselEichler_mul_submatrix_x_besselFrame (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    (besselEichler ω μ * γ).submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
        ω * (frameGram T γ).submatrix Fin.castSucc id := by
  ext i a
  rw [submatrix_apply, besselEichler_mul_apply_x]
  simp [Matrix.mul_apply]

/-- **Frames whose parts in `X₀` differ by `ω P` are made equal by `E(ω, μ)`.** Let `γ` and `γ'`
have the same products `Z = frameGram T γ`, and let `P` be the first `ϱ` rows of `Z`. If the parts
in `X₀` of their frames differ by `ω P`, then the frame of `E(ω, μ) γ'` has the same part in `X₀`
as that of `γ`. -/
theorem besselEichler_mul_submatrix_x_besselFrame_eq_of_sub_eq
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hZ : frameGram T γ' = frameGram T γ) {ω : Matrix κ (Fin ϱ) R}
    (h_diff : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame -
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
        ω * (frameGram T γ).submatrix Fin.castSucc id)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    (besselEichler ω μ * γ').submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame := by
  rw [besselEichler_mul_submatrix_x_besselFrame T, hZ, ← h_diff, sub_sub_cancel]

end Ring

/-- **Frames with the same products and the same part in `X₀` agree off the isotropic block.**
For the split form of `diag(1_κ, -N)` with `N` not a zero divisor, let `γ` and `γ'` have the same
products of the frame with its image, and the same coordinates in `X₀`. Then the frames `γ f` and
`γ' f` have the same coordinates at `z` and at `e*₀, …, e*_{ϱ-1}`, read off the last row and the
first `ϱ` rows of the products. -/
theorem apply_inr_besselFrame_eq_of_frameGram_eq [Ring R] {N : R} (hN : IsLeftRegular N)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hZ : frameGram (middleGram N) γ' = frameGram (middleGram N) γ)
    (h_part : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame)
    (i : (κ ⊕ Unit) ⊕ Fin ϱ) (a : Fin (ϱ + 1)) :
    γ' (.inr i) (besselFrame a) = γ (.inr i) (besselFrame a) := by
  rcases i with (i | ⟨⟩) | i
  · exact congrFun₂ h_part i a
  · have h := congrFun₂ hZ (Fin.last ϱ) a
    simp only [frameGram_apply_last, Fintype.sum_sum_type, middleGram_inr_inl, zero_mul,
      Finset.sum_const_zero, middleGram_inr_inr, zero_add, Finset.univ_unique,
      Finset.sum_singleton, neg_mul, neg_inj] at h
    exact hN h
  · simpa only [frameGram_apply_castSucc] using congrFun₂ hZ i.castSucc a

end Matrix

namespace TauCeti

/-- **The elements `E(ω, τ ωᴴ ω)` of `U⁰`.** If `τ + star τ = 1`, then `μ = τ ωᴴ ω` satisfies
`μ + μᴴ = ωᴴ ω`, so every `ω` is the first coordinate of an element of `U⁰`
(`TauCeti.besselEichlerU0`). Its entries lie in every subring closed under `star` that contains
`τ` and the entries of `ω`. -/
theorem smul_conjTranspose_mul_self_mem_besselEichlerParams {R : Type*} [CommRing R] [StarRing R]
    {ϱ : ℕ} {κ : Type*} [Fintype κ] {τ : R} (hτ : τ + star τ = 1) (ω : Matrix κ (Fin ϱ) R) :
    (ω, τ • (ωᴴ * ω)) ∈ besselEichlerParams R ϱ κ := by
  rw [mem_besselEichlerParams, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← add_smul, hτ, one_smul]

end TauCeti
