/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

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
  have h := submatrix_mul_of_apply_eq_one_apply (1 : Matrix (BesselIndex ϱ κ) _ R) mat(u) id
    besselFrame_injective fun k b hk ↦
      apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall
        (besselU_le_partialUnitriangularSubgroup (ϱ + 2) hu) (by have := b.isLt; omega) hk
  rw [Matrix.one_mul] at h
  rwa [Matrix.mul_submatrix_one]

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

omit [StarRing R] in
/-- Let `A` and `P` fix the frame vectors. If the columns `f_b` of `M` agree with those of the
identity off the earlier frame rows, then `A M P` has the same columns `f_b` as `M`. -/
theorem mul_mul_apply_besselFrame {A M P : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hA : ∀ c i, A i (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (besselFrame c))
    (hP : ∀ c i, P i (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (besselFrame c))
    (hM : ∀ (b : Fin (ϱ + 1)) (i : BesselIndex ϱ κ), (∀ c : Fin ϱ, i = .inl c → (b : ℕ) ≤ c) →
      M i (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame b))
    (b : Fin (ϱ + 1)) (i : BesselIndex ϱ κ) :
    (A * M * P) i (besselFrame b) = M i (besselFrame b) := by
  -- The columns `f` of a product are computed through the frame block of its right factor.
  have hM' (k : BesselIndex ϱ κ) (c : Fin (ϱ + 1)) (hk : ∀ a, besselFrame a = k → c ≤ a) :
      M k (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame c) :=
    hM c k fun d hd ↦ Fin.le_def.1 (hk d.castSucc (by rw [besselFrame_castSucc, hd]))
  have hA' : A.submatrix id besselFrame =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame :=
    Matrix.ext fun j c ↦ hA c j
  have hP' : P.submatrix besselFrame besselFrame = 1 := by
    ext a c
    simp [hP, Matrix.one_apply, besselFrame_injective.eq_iff]
  have h : (A * M * P).submatrix id besselFrame = M.submatrix id besselFrame := by
    rw [submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective fun k c _ ↦ hP c k, hP',
      Matrix.mul_one, submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective hM', hA',
      ← submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective hM', Matrix.one_mul]
  exact congrFun (congrFun h i) b

end TauCeti
