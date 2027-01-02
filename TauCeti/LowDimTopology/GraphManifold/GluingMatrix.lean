/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LowDimTopology.DehnSurgery.Distance
public import TauCeti.LowDimTopology.SeifertFibration.SeifertPair

/-!
# Gluing matrices of edges of graph manifolds

Two Seifert fibred pieces of a graph manifold are glued along boundary tori `T₁`, `T₂` by a
homeomorphism `φ : T₁ → T₂`. On each torus choose the fibre class `hᵢ` and a section class `sᵢ`,
a class with `sᵢ · hᵢ = 1`. Writing `φ(s₁) = a s₂ + b h₂` and `φ(h₁) = c s₂ + d h₂`, the
**gluing matrix** of the edge is `!![a, b; c, d]`, following Neumann's plumbing calculus. When the
tori carry their boundary orientations as boundaries of the pieces, `φ` reverses orientation and
`a d - b c = -1`. The integer `|c| = |φ(h₁) · h₂|` is the **fibre intersection number** of the
edge: it is the distance between the image of the fibre slope of `T₁` and the fibre slope of `T₂`.

Everything here is linear algebra on the first homology lattices. For an oriented free `ℤ`-module
`N` of rank two, `Orientation.gluingMatrix o φ s₁ h₁ s₂ h₂` is the matrix whose rows are the
Seifert pairs (`Orientation.seifertPair`) of `φ s₁` and `φ h₁` relative to `s₂`; it is the
transpose of the matrix of `φ` in the bases `(s₁, h₁)` and `(s₂, h₂)`
(`Orientation.gluingMatrix_eq_transpose_toMatrix`).

Changing the section classes by `n₁` and `n₂` fibres multiplies the gluing matrix on the left and
on the right by unipotent matrices, so the fibre intersection number does not depend on the
sections. The gluing matrix of a composite is the product, that of the inverse map (the same edge
read from the other side) is the inverse matrix, and the determinant is `-1` exactly when `φ`
reverses orientation. When the gluing matrix is invertible and the fibre intersection number
vanishes, `φ` carries the fibre class of `T₁` to `± h₂`, and the two fibrations match across the
torus. Finally, a plumbing edge of sign
`ε = ±1` glues by `φ(s₁) = -ε h₂` and `φ(h₁) = -ε s₂` (`Orientation.plumbingEquiv`): its gluing
matrix is `!![0, -ε; -ε, 0]` and it reverses orientation.

## Main definitions

* `Orientation.gluingMatrix o φ s₁ h₁ s₂ h₂`: the gluing matrix of `φ` relative to the section
  and fibre classes `(s₁, h₁)` and `(s₂, h₂)`.
* `Orientation.plumbingEquiv`: the homology gluing of a plumbing edge of sign `ε`.

## Main results

* `Orientation.gluingMatrix_eq_iff`: if `s₂ · h₂ = 1`, the gluing matrix is `!![a, b; c, d]`
  exactly when `φ s₁ = a s₂ + b h₂` and `φ h₁ = c s₂ + d h₂`.
* `Orientation.gluingMatrix_add_smul_left`, `Orientation.gluingMatrix_add_smul_right`: change of
  section classes.
* `Orientation.gluingMatrix_map`, `Orientation.gluingMatrix_comp_symm`: naturality under linear
  equivalences of the target and of the source.
* `Orientation.gluingMatrix_comp`, `Orientation.gluingMatrix_symm`: composites and inverses.
* `Orientation.det_gluingMatrix_eq_neg_one_iff`: if `s₁ · h₁ = 1` and `s₂ · h₂ = 1`, the
  determinant is `-1` exactly when the linear equivalence `φ` reverses orientation.
* `Orientation.natAbs_gluingMatrix_one_zero`: the fibre intersection number is the distance of the
  fibre slopes.
* `Orientation.gluingMatrix_one_zero_eq_zero_iff`: if the gluing matrix is invertible, the fibre
  intersection number vanishes exactly when `φ` carries the fibre class to plus or minus the fibre
  class.
* `Orientation.gluingMatrix_plumbingEquiv`: the gluing matrix of a plumbing edge.

## References

* W. D. Neumann, *A calculus for plumbing applied to the topology of complex surface
  singularities and degenerating complex curves*, Trans. Amer. Math. Soc. 268 (1981), 299–344,
  Section 5.
* F. Waldhausen, *Eine Klasse von 3-dimensionalen Mannigfaltigkeiten II*, Invent. Math. 4 (1967),
  87–117.
-/

public section

noncomputable section

namespace Orientation

open TauCeti

variable {M N P : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  [AddCommGroup P] [Module ℤ P]

section GluingMatrix

variable (o : Orientation ℤ N (Fin 2))

/-- The **gluing matrix** `!![a, b; c, d]` of a linear map `φ : M → N` relative to classes
`s₁, h₁` of `M` and `s₂, h₂` of `N`, for the intersection form of `o`. Its rows are the Seifert
pairs `(a, b)` of `φ s₁` and `(c, d)` of `φ h₁` relative to `s₂`, so that, when `s₂ · h₂ = 1`,
`φ s₁ = a s₂ + b h₂` and `φ h₁ = c s₂ + d h₂` (`Orientation.gluingMatrix_eq_iff`). For the
homology gluing of two boundary tori of Seifert fibred pieces, with section classes `sᵢ` and fibre
classes `hᵢ`, it is the gluing matrix of the edge, and `|c|` is its fibre intersection number. -/
def gluingMatrix (φ : M →ₗ[ℤ] N) (s₁ h₁ : M) (s₂ h₂ : N) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![o.intersectionForm (φ s₁) h₂, o.intersectionForm s₂ (φ s₁);
    o.intersectionForm (φ h₁) h₂, o.intersectionForm s₂ (φ h₁)]

variable (φ : M →ₗ[ℤ] N) (s₁ h₁ : M) (s₂ h₂ : N)

/-- The gluing matrix is the matrix of intersection numbers
`!![φ s₁ · h₂, s₂ · φ s₁; φ h₁ · h₂, s₂ · φ h₁]`. -/
theorem gluingMatrix_def :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ =
      !![o.intersectionForm (φ s₁) h₂, o.intersectionForm s₂ (φ s₁);
        o.intersectionForm (φ h₁) h₂, o.intersectionForm s₂ (φ h₁)] :=
  (rfl)

/-- The upper left entry of the gluing matrix is `φ s₁ · h₂`. -/
@[simp]
theorem gluingMatrix_zero_zero :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ 0 0 = o.intersectionForm (φ s₁) h₂ :=
  (rfl)

/-- The upper right entry of the gluing matrix is `s₂ · φ s₁`. -/
@[simp]
theorem gluingMatrix_zero_one :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ 0 1 = o.intersectionForm s₂ (φ s₁) :=
  (rfl)

/-- The lower left entry of the gluing matrix is `φ h₁ · h₂`. -/
@[simp]
theorem gluingMatrix_one_zero :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ 1 0 = o.intersectionForm (φ h₁) h₂ :=
  (rfl)

/-- The lower right entry of the gluing matrix is `s₂ · φ h₁`. -/
@[simp]
theorem gluingMatrix_one_one :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ 1 1 = o.intersectionForm s₂ (φ h₁) :=
  (rfl)

variable {o φ s₁ h₁ s₂ h₂}

/-- **Characterization of the gluing matrix.** If `s₂ · h₂ = 1`, the gluing matrix is
`!![a, b; c, d]` exactly when `φ s₁ = a s₂ + b h₂` and `φ h₁ = c s₂ + d h₂`. -/
theorem gluingMatrix_eq_iff (hs₂ : o.intersectionForm s₂ h₂ = 1) {a b c d : ℤ} :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ = !![a, b; c, d] ↔
      φ s₁ = a • s₂ + b • h₂ ∧ φ h₁ = c • s₂ + d • h₂ := by
  rw [← o.seifertPair_eq_iff hs₂, ← o.seifertPair_eq_iff hs₂, ← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Prod.ext_iff, and_assoc]

variable (o φ s₁ h₁ s₂ h₂)

/-- **Changing the section class of the source.** Replacing `s₁` by `s₁ + n h₁` multiplies the
gluing matrix on the left by `!![1, n; 0, 1]`. -/
theorem gluingMatrix_add_smul_left (n : ℤ) :
    o.gluingMatrix φ (s₁ + n • h₁) h₁ s₂ h₂ = !![1, n; 0, 1] * o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Changing the section class of the target.** Replacing `s₂` by `s₂ + n h₂` multiplies the
gluing matrix on the right by `!![1, -n; 0, 1]`. -/
theorem gluingMatrix_add_smul_right (n : ℤ) :
    o.gluingMatrix φ s₁ h₁ (s₂ + n • h₂) h₂ = o.gluingMatrix φ s₁ h₁ s₂ h₂ * !![1, -n; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, o.intersectionForm_swap h₂] <;> ring

/-- **Reversing the fibre of the source.** Replacing `h₁` by `-h₁`, and with it the section class
`s₁` by `-s₁`, negates the gluing matrix. -/
@[simp]
theorem gluingMatrix_neg_neg_left :
    o.gluingMatrix φ (-s₁) (-h₁) s₂ h₂ = -o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Reversing the fibre of the target.** Replacing `h₂` by `-h₂`, and with it the section class
`s₂` by `-s₂`, negates the gluing matrix. -/
@[simp]
theorem gluingMatrix_neg_neg_right :
    o.gluingMatrix φ s₁ h₁ (-s₂) (-h₂) = -o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Reversing the orientation of the target negates the gluing matrix. -/
@[simp]
theorem gluingMatrix_neg_orientation :
    (-o).gluingMatrix φ s₁ h₁ s₂ h₂ = -o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Naturality in the target.** Transporting the target lattice, its orientation and the classes
`s₂`, `h₂` along a linear equivalence `f` does not change the gluing matrix. -/
@[simp]
theorem gluingMatrix_map (f : N ≃ₗ[ℤ] P) :
    (o.map (Fin 2) f).gluingMatrix (f.toLinearMap ∘ₗ φ) s₁ h₁ (f s₂) (f h₂) =
      o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Naturality in the source.** Transporting the source lattice and the classes `s₁`, `h₁` along a
linear equivalence `e` does not change the gluing matrix. -/
@[simp]
theorem gluingMatrix_comp_symm (e : M ≃ₗ[ℤ] P) :
    o.gluingMatrix (φ ∘ₗ e.symm.toLinearMap) (e s₁) (e h₁) s₂ h₂ =
      o.gluingMatrix φ s₁ h₁ s₂ h₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {o φ s₁ h₁ s₂ h₂}

/-- **The gluing matrix is the transposed matrix of the map** in the bases `(s₁, h₁)` and
`(s₂, h₂)` of section and fibre classes. -/
theorem gluingMatrix_eq_transpose_toMatrix {o₁ : Orientation ℤ M (Fin 2)}
    (hs₁ : o₁.intersectionForm s₁ h₁ = 1) (hs₂ : o.intersectionForm s₂ h₂ = 1) :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ =
      (LinearMap.toMatrix (sectionBasis hs₁) (sectionBasis hs₂) φ).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

/-- **The identity** has the identity gluing matrix relative to a section class `s` of `h`. -/
theorem gluingMatrix_id {s h : N} (hsh : o.intersectionForm s h = 1) :
    o.gluingMatrix LinearMap.id s h s h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hsh]

/-- **Composition.** If `s₂ · h₂ = 1`, the gluing matrix of `ψ ∘ φ` is the product of the gluing
matrices of `φ` and of `ψ`. -/
theorem gluingMatrix_comp (o₂ : Orientation ℤ N (Fin 2)) (o₃ : Orientation ℤ P (Fin 2))
    (ψ : N →ₗ[ℤ] P) (φ : M →ₗ[ℤ] N) (s₁ h₁ : M) {s₂ h₂ : N}
    (hs₂ : o₂.intersectionForm s₂ h₂ = 1) (s₃ h₃ : P) :
    o₃.gluingMatrix (ψ ∘ₗ φ) s₁ h₁ s₃ h₃ =
      o₂.gluingMatrix φ s₁ h₁ s₂ h₂ * o₃.gluingMatrix ψ s₂ h₂ s₃ h₃ := by
  have e₁ := o₂.eq_seifertPair_smul_add_smul hs₂ (φ s₁)
  have e₂ := o₂.eq_seifertPair_smul_add_smul hs₂ (φ h₁)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [LinearMap.comp_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, gluingMatrix_zero_zero, gluingMatrix_zero_one, gluingMatrix_one_zero,
      gluingMatrix_one_one] <;>
    first
    | rw [e₁]; simp [hs₂, mul_comm]
    | rw [e₂]; simp [hs₂, mul_comm]

/-- **The inverse.** If `s₁ · h₁ = 1` and `s₂ · h₂ = 1`, the gluing matrix of `φ⁻¹` relative to
`(s₂, h₂)` and `(s₁, h₁)`, which describes the same gluing seen from the other torus, is the
inverse of the gluing matrix of `φ`. -/
theorem gluingMatrix_symm (o₁ : Orientation ℤ M (Fin 2)) (φ : M ≃ₗ[ℤ] N)
    (hs₁ : o₁.intersectionForm s₁ h₁ = 1) (hs₂ : o.intersectionForm s₂ h₂ = 1) :
    o₁.gluingMatrix φ.symm s₂ h₂ s₁ h₁ = (o.gluingMatrix φ s₁ h₁ s₂ h₂)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← gluingMatrix_comp o o₁ _ _ _ _ hs₂, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, gluingMatrix_id hs₁]

/-- **The determinant** of the gluing matrix is `(s₂ · h₂) (φ s₁ · φ h₁)`; in particular it is the
intersection number `φ s₁ · φ h₁` when `s₂ · h₂ = 1`. -/
theorem det_gluingMatrix :
    (o.gluingMatrix φ s₁ h₁ s₂ h₂).det =
      o.intersectionForm s₂ h₂ * o.intersectionForm (φ s₁) (φ h₁) := by
  -- Pair the rank-two Cramer identity `(s₂ · h₂) φ s₁ = (φ s₁ · h₂) s₂ - (φ s₁ · s₂) h₂` with
  -- `φ h₁`.
  have := congrArg (fun x ↦ o.intersectionForm x (φ h₁))
    (o.intersectionForm_smul_eq_sub s₂ h₂ (φ s₁))
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [o.intersectionForm_swap s₂ (φ s₁), o.intersectionForm_swap (φ h₁) h₂] at this
  rw [Matrix.det_fin_two]
  simp only [gluingMatrix_zero_zero, gluingMatrix_zero_one, gluingMatrix_one_zero,
    gluingMatrix_one_one]
  linear_combination -this

/-- **Orientation reversal.** If `s₁ · h₁ = 1` and `s₂ · h₂ = 1`, the gluing matrix of a linear
equivalence `φ` has determinant `-1` exactly when `φ` carries the orientation `o₁` to `-o`. -/
theorem det_gluingMatrix_eq_neg_one_iff (o₁ : Orientation ℤ M (Fin 2)) (φ : M ≃ₗ[ℤ] N)
    (hs₁ : o₁.intersectionForm s₁ h₁ = 1) (hs₂ : o.intersectionForm s₂ h₂ = 1) :
    (o.gluingMatrix φ s₁ h₁ s₂ h₂).det = -1 ↔ o₁.map (Fin 2) φ = -o := by
  rw [det_gluingMatrix, hs₂, one_mul, o₁.map_eq_iff_intersectionForm_eq_one φ hs₁,
    intersectionForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
    LinearEquiv.coe_toLinearMap, neg_eq_iff_eq_neg]

/-- **The fibre intersection number is a distance of slopes.** For a linear equivalence `φ` and
primitive fibre classes `h₁`, `h₂`, the absolute value of the lower left entry of the gluing matrix
is the distance between the image of the slope of `h₁` and the slope of `h₂`. In particular it
depends neither on the section classes nor on the orientation. -/
theorem natAbs_gluingMatrix_one_zero (φ : M ≃ₗ[ℤ] N) (s₁ : M) (s₂ : N) (hh₁ : IsPrimitive h₁)
    (hh₂ : IsPrimitive h₂) :
    (o.gluingMatrix φ s₁ h₁ s₂ h₂ 1 0).natAbs =
      (Slope.congr φ (Slope.mk h₁ hh₁)).distance (Slope.mk h₂ hh₂) := by
  rw [Slope.congr_mk, o.slope_distance_mk_mk, gluingMatrix_one_zero, LinearEquiv.coe_toLinearMap]

/-- **Vanishing fibre intersection number.** If the gluing matrix is invertible, its lower left
entry vanishes exactly when `φ` carries `h₁` to `h₂` or to `-h₂`, that is, when `φ` matches the
fibre classes up to sign. -/
theorem gluingMatrix_one_zero_eq_zero_iff (hdet : IsUnit (o.gluingMatrix φ s₁ h₁ s₂ h₂).det) :
    o.gluingMatrix φ s₁ h₁ s₂ h₂ 1 0 = 0 ↔ φ h₁ = h₂ ∨ φ h₁ = -h₂ := by
  -- Work with the canonical `ℤ`-module structure, that of the Cramer identity below.
  obtain rfl : ‹Module ℤ N› = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  refine ⟨fun hc ↦ ?_, ?_⟩
  · -- Both `s₂ · h₂` and `s₂ · φ h₁` are units, and the rank-two Cramer identity for
    -- `(s₂, φ h₁, h₂)` reads `(s₂ · φ h₁) h₂ = (s₂ · h₂) φ h₁`.
    have hu : IsUnit (o.intersectionForm s₂ h₂) := by
      rw [det_gluingMatrix] at hdet
      exact isUnit_of_mul_isUnit_left hdet
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd := isUnit_of_mul_isUnit_right hdet
    rw [gluingMatrix_one_zero] at hc
    rw [gluingMatrix_one_one] at hd
    have e := o.intersectionForm_smul_eq_sub s₂ (φ h₁) h₂
    rw [o.intersectionForm_swap (φ h₁) h₂, hc, neg_zero, zero_smul, zero_sub,
      o.intersectionForm_swap s₂ h₂, neg_smul, neg_neg] at e
    rcases Int.isUnit_iff.1 hu with hu | hu <;> rcases Int.isUnit_iff.1 hd with hd | hd <;>
      rw [hu, hd] at e <;> simp only [one_smul, neg_one_smul, neg_inj] at e
    exacts [Or.inl e.symm, Or.inr e.symm, Or.inr (by rw [e, neg_neg]), Or.inl e.symm]
  · rintro (h | h) <;> simp [h]

end GluingMatrix

section Plumbing

variable (o₁ : Orientation ℤ M (Fin 2)) (o₂ : Orientation ℤ N (Fin 2)) {s₁ h₁ : M} {s₂ h₂ : N}
  (hs₁ : o₁.intersectionForm s₁ h₁ = 1) (hs₂ : o₂.intersectionForm s₂ h₂ = 1) (ε : ℤˣ)

/-- The homology gluing of a **plumbing edge** of sign `ε = ±1`: the linear equivalence with
`s₁ ↦ -ε h₂` and `h₁ ↦ -ε s₂`, exchanging the roles of section and fibre classes. Let `D² × S¹`
be product coordinates on the fibred solid torus removed from each circle bundle, with
`μ = ∂D² × {1}` and `λ = {1} × S¹`. The glued torus is oriented as the boundary of the piece, that
is opposite to `∂(D² × S¹)`, so `μ · λ = -1`, and `s = -μ`, `h = λ` satisfy `s · h = 1`. In these
coordinates the gluing is induced by Neumann's map `(x, y) ↦ (y, x)` for `ε = 1` and by
`(x, y) ↦ (conj y, conj x)` for `ε = -1`. -/
def plumbingEquiv : M ≃ₗ[ℤ] N :=
  (sectionBasis hs₁).equiv ((sectionBasis hs₂).unitsSMul fun _ ↦ -ε) (Equiv.swap 0 1)

/-- The plumbing gluing sends the section class `s₁` to `-ε h₂`. -/
@[simp]
theorem plumbingEquiv_apply_section : o₁.plumbingEquiv o₂ hs₁ hs₂ ε s₁ = -(ε : ℤ) • h₂ := by
  -- The statement uses the canonical `ℤ`-module structure of `N`.
  obtain rfl : ‹Module ℤ N› = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  refine (congrArg _ (sectionBasis_zero hs₁)).symm.trans ?_
  rw [plumbingEquiv, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp [Units.smul_def]

/-- The plumbing gluing sends the fibre class `h₁` to `-ε s₂`. -/
@[simp]
theorem plumbingEquiv_apply_fiber : o₁.plumbingEquiv o₂ hs₁ hs₂ ε h₁ = -(ε : ℤ) • s₂ := by
  -- The statement uses the canonical `ℤ`-module structure of `N`.
  obtain rfl : ‹Module ℤ N› = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  refine (congrArg _ (sectionBasis_one hs₁)).symm.trans ?_
  rw [plumbingEquiv, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp [Units.smul_def]

/-- **The gluing matrix of a plumbing edge** of sign `ε` is `!![0, -ε; -ε, 0]`: its fibre
intersection number is one. -/
@[simp]
theorem gluingMatrix_plumbingEquiv :
    o₂.gluingMatrix (o₁.plumbingEquiv o₂ hs₁ hs₂ ε) s₁ h₁ s₂ h₂ = !![0, -(ε : ℤ); -(ε : ℤ), 0] :=
  (gluingMatrix_eq_iff hs₂).2 ⟨by simp, by simp⟩

/-- **A plumbing gluing reverses orientation.** -/
@[simp]
theorem map_plumbingEquiv : o₁.map (Fin 2) (o₁.plumbingEquiv o₂ hs₁ hs₂ ε) = -o₂ := by
  rw [← det_gluingMatrix_eq_neg_one_iff o₁ _ hs₁ hs₂, gluingMatrix_plumbingEquiv,
    Matrix.det_fin_two_of]
  simp [← Units.val_mul]

/-- **The reversed plumbing edge.** The inverse of the plumbing gluing of sign `ε` is the
plumbing gluing of the same sign from the other torus. -/
@[simp]
theorem plumbingEquiv_symm :
    (o₁.plumbingEquiv o₂ hs₁ hs₂ ε).symm = o₂.plumbingEquiv o₁ hs₂ hs₁ ε := by
  refine (sectionBasis hs₂).ext' fun i ↦ ?_
  rw [LinearEquiv.symm_apply_eq]
  fin_cases i <;> simp [smul_smul, ← Units.val_mul]

end Plumbing

end Orientation
