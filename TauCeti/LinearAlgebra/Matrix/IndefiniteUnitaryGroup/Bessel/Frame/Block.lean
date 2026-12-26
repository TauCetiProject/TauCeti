/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# The frame block of an element of the Bessel subgroup

Let `J` be the split form of `T` and `E = (e_0, …, e_{ϱ-1}, z)` the Bessel frame. The Bessel
subgroup `S` (`TauCeti.besselS`), which contains the unipotent Bessel group `U`
(`TauCeti.besselU`), preserves the span of the frame: `s E = E B(s)`, where `B(s)` is the block of
`s` on the frame. The frame Gram matrices `Z(γ) = Eᴴ J γ E` (`Matrix.frameGram`) of a matrix `γ`
and of `s γ` are therefore related by `B(s)ᴴ Z(s γ) = Z(γ)`. For `s` fixing the frame, `B(s) = 1`
and this is `TauCeti.frameGram_mul_of_mem_frameFixingSubgroup_left`.

## Main results

* `TauCeti.mul_frameColumns_of_mem_besselS`: `s E = E B(s)` for `s ∈ S`.
* `TauCeti.conjTranspose_submatrix_mul_frameGram_mul`: `B(s)ᴴ Z(s γ) = Z(γ)` for `s ∈ S`.
-/

public section

open Matrix Matrix.unitaryGroupOf TauCeti.Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) _)

variable {R : Type*} [CommRing R] [StarRing R] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))

/-- An element `s` of the Bessel subgroup maps the frame `E` into its span: `s E = E B`, for `B` the
block of `s` on the frame. -/
theorem mul_frameColumns_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) :
    mat(s) * E = E * mat(s).submatrix besselFrame besselFrame := by
  have h := submatrix_mul_of_apply_eq_one_apply (1 : Matrix (BesselIndex ϱ κ) _ R) mat(s) id
    besselFrame_injective fun _ b hk ↦
      apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hs b.isLt hk
  rw [Matrix.one_mul] at h
  rwa [Matrix.mul_submatrix_one]

/-- For `s` in the Bessel subgroup with frame block `B`, the frame Gram matrices of a matrix `γ`
and of `s γ` satisfy `Bᴴ Z(s γ) = Z(γ)`. -/
theorem conjTranspose_submatrix_mul_frameGram_mul {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    (mat(s).submatrix besselFrame besselFrame)ᴴ * frameGram T (mat(s) * γ) = frameGram T γ := by
  rw [← frameColumns_gram, ← frameColumns_gram]
  calc
    _ = (E * mat(s).submatrix besselFrame besselFrame)ᴴ * splitGram ϱ T * (mat(s) * γ * E) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Eᴴ * (star mat(s) * splitGram ϱ T * mat(s)) * (γ * E) := by
      rw [← mul_frameColumns_of_mem_besselS hs]
      simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [mem_unitaryGroupOf_iff.1 s.property]

end TauCeti
