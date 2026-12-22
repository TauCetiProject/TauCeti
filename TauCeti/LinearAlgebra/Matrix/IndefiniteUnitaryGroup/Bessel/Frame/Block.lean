/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# The frame block of an element of the unipotent Bessel group

Let `J` be the split form of `T` and `E = (e_0, …, e_{ϱ-1}, z)` the Bessel frame. The unipotent
Bessel group `U` (`TauCeti.besselU`) preserves the span of the frame: `u E = E B(u)`, where `B(u)`
is the block of `u` on the frame. The frame Gram matrices `Z(g) = Eᴴ J g E` (`Matrix.frameGram`)
of `g` and of `u g` are therefore related by `B(u)ᴴ Z(u g) = Z(g)`. For `u` fixing the frame,
`B(u) = 1` and this is `TauCeti.frameGram_mul_of_mem_frameFixingSubgroup`.

## Main results

* `TauCeti.mul_frameColumns_of_mem_besselU`: `u E = E B(u)` for `u ∈ U`.
* `TauCeti.conjTranspose_submatrix_mul_frameGram_mul`: `B(u)ᴴ Z(u g) = Z(g)` for `u ∈ U`.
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

/-- An element `u` of the unipotent Bessel group maps the frame `E` into its span: `u E = E B`, for
`B` the block of `u` on the frame. -/
theorem mul_frameColumns_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) :
    mat(u) * E = E * mat(u).submatrix besselFrame besselFrame := by
  have h := (mem_besselU_iff_forall_le ϱ T).1 hu
  ext i b
  by_cases hi : ∃ a, besselFrame a = i
  · obtain ⟨a, rfl⟩ := hi
    simp [Matrix.mul_apply, Matrix.one_apply, besselFrame_injective.eq_iff]
  · have hi' (a : Fin (ϱ + 1)) : i ≠ besselFrame a := fun h ↦ hi ⟨a, h.symm⟩
    have hle : splitLevel (besselFrame b : BesselIndex ϱ κ) ≤ splitLevel i :=
      (splitLevel_le_of_mem_range_besselFrame ⟨b, rfl⟩).trans
        (le_splitLevel_of_notMem_range_besselFrame fun ⟨a, ha⟩ ↦ hi ⟨a, ha⟩)
    simp [Matrix.mul_apply, Matrix.one_apply, h i _ hle, hi']

/-- For `u` in the unipotent Bessel group with frame block `B`, the frame Gram matrices of `g` and
`u g` satisfy `Bᴴ Z(u g) = Z(g)`. -/
theorem conjTranspose_submatrix_mul_frameGram_mul {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (g : unitaryGroupOf (splitGram ϱ T)) :
    (mat(u).submatrix besselFrame besselFrame)ᴴ * frameGram T mat(u * g) = frameGram T mat(g) := by
  rw [← frameColumns_gram, ← frameColumns_gram]
  calc
    _ = (E * mat(u).submatrix besselFrame besselFrame)ᴴ * splitGram ϱ T * (mat(u * g) * E) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Eᴴ * (star mat(u) * splitGram ϱ T * mat(u)) * (mat(g) * E) := by
      rw [← mul_frameColumns_of_mem_besselU hu]
      simp only [conjTranspose_mul, star_eq_conjTranspose, Subgroup.coe_mul, Units.val_mul,
        Matrix.mul_assoc]
    _ = _ := by rw [mem_unitaryGroupOf_iff.1 u.property]

end TauCeti
