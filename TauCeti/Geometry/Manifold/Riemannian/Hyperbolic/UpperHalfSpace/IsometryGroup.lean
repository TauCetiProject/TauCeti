/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The full isometry group of hyperbolic three-space

This file identifies the full isometry group of `ℍ³ = UpperHalfSpace ℂ` with the semidirect
product `PSL(2, ℂ) ⋊ ℤˣ`, where the factor `ℤˣ = {±1}` is `ℤ/2` and acts on `PSL(2, ℂ)` by
entrywise complex conjugation of matrices.

Complex conjugation `C(w, t) = (conj w, t)` of the horizontal coordinate is an isometry of the
upper half-space model which is not a Möbius transformation. It conjugates the Möbius isometry of
`A ∈ SL(2, ℂ)` to the Möbius isometry of the entrywise conjugate matrix `conjSL A`
(`conjIsom_conj`), and every isometry of `ℍ³` is either a Möbius transformation or a Möbius
transformation composed with `C`. Hence the map
`(g, u) ↦ pslToIsom g * C ^ u` is an isomorphism `PSL(2, ℂ) ⋊ ℤˣ ≃* Isom(ℍ³)`.

The proof assembles the classification of isometries of the upper half-space model from
`TauCeti.UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity` with the
following two facts:

* every similarity is in the image of `PSL(2, ℂ)` or of `PSL(2, ℂ)` composed with `C`: the
  linear part of a similarity is a rotation or a rotated conjugation
  (`linear_isometry_complex`), rotations are realized by upper triangular matrices
  (`slToIsom_eq_similarity`), and conjugations by `C`;
* every inversion is in the image, because the unit inversion is the image of
  `S = (0, -1; 1, 0)` times a similarity (`slToIsom_eq_similarity_mul_inversion`) and an arbitrary
  inversion is a product of similarities and the unit inversion
  (`inversion_eq_similarity_mul_inversion_mul_similarity`).

Injectivity uses that the centralizer of `C` in `PSL(2, ℂ)` is the image of the real Möbius
group and that `C` itself is not a Möbius transformation (`conjIsom_not_mem_pslToIsom_range`).

## Main definitions

* `TauCeti.UpperHalfSpace.conjIsom`: the isometry `C(w, t) = (conj w, t)`.
* `TauCeti.UpperHalfSpace.conjSL`, `TauCeti.UpperHalfSpace.conjPSL`: entrywise complex conjugation
  on `SL(2, ℂ)` and on `PSL(2, ℂ)`.
* `TauCeti.UpperHalfSpace.conjAction`: the action of `ℤˣ` on `PSL(2, ℂ)` by conjugation through
  `conjPSL`.
* `TauCeti.UpperHalfSpace.isomEquivSemidirect`: the isomorphism
  `PSL(2, ℂ) ⋊[conjAction] ℤˣ ≃* Isom(ℍ³)`.

## Main results

* `TauCeti.UpperHalfSpace.conjIsom_conj`: `C * pslToIsom g * C = pslToIsom (conjPSL g)`.
* `TauCeti.UpperHalfSpace.similarity_mem_range`, `inversion_mem_range`: every similarity and every
  inversion is in the image of `PSL(2, ℂ) ⋊ ℤˣ`.
* `TauCeti.UpperHalfSpace.conjIsom_not_mem_pslToIsom_range`: `C` is not a Möbius isometry.
* `TauCeti.UpperHalfSpace.isomEquivSemidirect`: `PSL(2, ℂ) ⋊ ℤˣ ≃* Isom(ℍ³)`.
* `TauCeti.UpperHalfSpace.isom_eq_pslToIsom_or_mul_conjIsom`: every isometry is Möbius or
  anti-Möbius (`pslToIsom g` or `pslToIsom g * C`).
* `TauCeti.UpperHalfSpace.index_pslToIsom_range`: the Möbius isometries have index two in
  `Isom(ℍ³)`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019),
  §4.6 (the upper half-space model and its isometries).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 3 (isometries of the upper half-space model).
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), 401–487, §4
  (the full isometry group of `ℍ³` is `PSL(2, ℂ) ⋊ ℤ/2`).
-/

public section

noncomputable section

open Matrix ComplexConjugate
open Bundle Manifold
open scoped MatrixGroups ContDiff Manifold

namespace TauCeti.UpperHalfSpace

/-! ### Complex conjugation of the horizontal coordinate -/

/-- The isometry `C(w, t) = (conj w, t)` of the upper half-space model: complex conjugation of
the horizontal coordinate and the identity on the height. It is a similarity with linear part
`Complex.conjLIE`. -/
def conjIsom : Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ) :=
  similarity 1 one_pos Complex.conjLIE 0

/-- The coercion of `conjIsom`: it sends `(w, t)` to `(conj w, t)`. -/
@[simp]
theorem coe_conjIsom_apply (p : UpperHalfSpace ℂ) :
    (conjIsom p : WithLp 2 (ℂ × ℝ)) =
      WithLp.toLp 2 (conj (p : WithLp 2 (ℂ × ℝ)).fst, height p) := by
  rw [conjIsom, coe_similarity_apply]
  simp [Complex.conjLIE_apply]

/-- The horizontal coordinate of `conjIsom p` is the complex conjugate of that of `p`. -/
theorem fst_conjIsom (p : UpperHalfSpace ℂ) :
    (conjIsom p : WithLp 2 (ℂ × ℝ)).fst = conj (p : WithLp 2 (ℂ × ℝ)).fst := by
  rw [coe_conjIsom_apply, WithLp.toLp_fst]

/-- `conjIsom` preserves heights. -/
@[simp]
theorem height_conjIsom (p : UpperHalfSpace ℂ) : height (conjIsom p) = height p := by
  rw [conjIsom, height_similarity_apply, one_mul]

/-- Complex conjugation of the horizontal coordinate is an involution. -/
@[simp]
theorem conjIsom_mul_self : conjIsom * conjIsom = 1 := by
  ext p
  rw [RiemannianIsometry.mul_apply, RiemannianIsometry.one_apply]
  exact congrArg (fun q : UpperHalfSpace ℂ => (q : WithLp 2 (ℂ × ℝ)))
    (ext_fst_height (by rw [coe_conjIsom_apply, WithLp.toLp_fst, fst_conjIsom, Complex.conj_conj])
      (by rw [height_conjIsom, height_conjIsom]))

/-- The inverse of `conjIsom` is itself. -/
@[simp]
theorem conjIsom_inv : conjIsom⁻¹ = conjIsom :=
  inv_eq_of_mul_eq_one_right conjIsom_mul_self

/-! ### Entrywise complex conjugation on `SL(2, ℂ)` and `PSL(2, ℂ)` -/

/-- Entrywise complex conjugation on `SL(2, ℂ)`: apply `starRingEnd ℂ` to every matrix entry.
The determinant is sent to its complex conjugate, which is again `1`. -/
def conjSL : SL(2, ℂ) →* SL(2, ℂ) :=
  SpecialLinearGroup.map (starRingEnd ℂ)

/-- The underlying matrix of `conjSL A` is the entrywise complex conjugate of that of `A`. -/
@[simp]
theorem coe_conjSL (A : SL(2, ℂ)) :
    (conjSL A : Matrix (Fin 2) (Fin 2) ℂ) = A.map (starRingEnd ℂ) :=
  (rfl)

/-- The entries of `conjSL A` are the complex conjugates of the entries of `A`. -/
@[simp]
theorem conjSL_apply_apply (A : SL(2, ℂ)) (i j : Fin 2) :
    (conjSL A : Matrix (Fin 2) (Fin 2) ℂ) i j = conj ((A : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  rw [coe_conjSL]
  simp [Matrix.map_apply]

/-- `conjSL` is an involution. -/
@[simp]
theorem conjSL_mul_self (A : SL(2, ℂ)) : conjSL (conjSL A) = A := by
  ext i j
  simp

/-- Entrywise complex conjugation descends to `PSL(2, ℂ)`: the central element `-1` is fixed. -/
def conjPSL : PSL(2, ℂ) →* PSL(2, ℂ) :=
  QuotientGroup.map (Subgroup.center SL(2, ℂ)) (Subgroup.center SL(2, ℂ)) conjSL (by
    intro A hA
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hA with rfl | rfl
    · simp
    · have hconj : conjSL (-1) = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [conjSL]
      simp [hconj])

/-- On the class of `A ∈ SL(2, ℂ)`, `conjPSL` is the class of `conjSL A`. -/
@[simp]
theorem conjPSL_mk (A : SL(2, ℂ)) :
    conjPSL (A : PSL(2, ℂ)) = (conjSL A : PSL(2, ℂ)) :=
  by simp [conjPSL]

/-- `conjPSL` is an involution. -/
@[simp]
theorem conjPSL_mul_self (g : PSL(2, ℂ)) : conjPSL (conjPSL g) = g := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  simp only [conjPSL_mk, conjSL_mul_self]

/-- The involution `conjPSL` as an automorphism of `PSL(2, ℂ)`. -/
def conjAut : MulAut (PSL(2, ℂ)) where
  toFun := conjPSL
  invFun := conjPSL
  left_inv := conjPSL_mul_self
  right_inv := conjPSL_mul_self
  map_mul' := conjPSL.map_mul

/-- The underlying map of `conjAut` is `conjPSL`. -/
@[simp]
theorem conjAut_apply (g : PSL(2, ℂ)) : conjAut g = conjPSL g :=
  (rfl)

/-- `conjAut` is an involution. -/
@[simp]
theorem conjAut_mul_self : conjAut * conjAut = 1 := by
  ext g
  simp

/-- The action of `ℤˣ = {±1}` on `PSL(2, ℂ)` by entrywise complex conjugation: the identity
unit acts trivially and `-1` acts by `conjAut`. -/
def conjAction : ℤˣ →* MulAut (PSL(2, ℂ)) where
  toFun u := if u = 1 then 1 else conjAut
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [conjAut_mul_self]

/-- The identity unit of `ℤˣ` acts trivially on `PSL(2, ℂ)`. -/
@[simp]
theorem conjAction_one : conjAction 1 = 1 := by
  simp [conjAction]

/-- The nontrivial unit `-1` of `ℤˣ` acts by `conjAut`. -/
@[simp]
theorem conjAction_neg_one : conjAction (-1) = conjAut := by
  simp [conjAction]

/-- The sign homomorphism `ℤˣ →* Isom(ℍ³)` sending `1` to the identity and `-1` to `conjIsom`. -/
def conjSignHom : ℤˣ →* Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ) where
  toFun u := if u = 1 then 1 else conjIsom
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [conjIsom_mul_self]

/-- The sign homomorphism sends `1` to the identity isometry. -/
@[simp]
theorem conjSignHom_one : conjSignHom 1 = 1 := by
  simp [conjSignHom]

/-- The sign homomorphism sends `-1` to `conjIsom`. -/
@[simp]
theorem conjSignHom_neg_one : conjSignHom (-1) = conjIsom := by
  simp [conjSignHom]

/-! ### Conjugation of Möbius isometries by `C` -/

/-- The denominator of the Möbius action is invariant under simultaneous entrywise conjugation and
conjugation of the horizontal coordinate. -/
private theorem denom_conjSL (A : SL(2, ℂ)) (p : UpperHalfSpace ℂ) :
    denom A (conjIsom p) = denom (conjSL A) p := by
  rw [denom_def, denom_def]
  have h1 : A 1 0 * (conjIsom p : WithLp 2 (ℂ × ℝ)).fst + A 1 1 =
      conj ((conjSL A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (p : WithLp 2 (ℂ × ℝ)).fst
        + (conjSL A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
    simp only [fst_conjIsom, conjSL_apply_apply, map_add, map_mul, Complex.conj_conj]
  have h2 : A 1 0 = conj ((conjSL A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    simp only [conjSL_apply_apply, Complex.conj_conj]
  rw [h1, h2, Complex.normSq_conj, Complex.normSq_conj, height_conjIsom]

/-- Conjugating the Möbius action of `A` by `C` is the Möbius action of the entrywise conjugate
matrix `conjSL A`. -/
private theorem conjIsom_smul_conjIsom (A : SL(2, ℂ)) (p : UpperHalfSpace ℂ) :
    conjIsom (A • conjIsom p) = conjSL A • p := by
  apply ext_fst_height
  · rw [coe_conjIsom_apply, WithLp.toLp_fst, fst_smul, fst_smul, denom_conjSL]
    simp only [fst_conjIsom, height_conjIsom, conjSL_apply_apply, map_div₀, map_add, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
  · rw [height_conjIsom, height_smul, height_smul, height_conjIsom, denom_conjSL]

/-- **Conjugating a Möbius isometry by `C` conjugates its matrix entrywise.** -/
theorem slToIsom_conj (A : SL(2, ℂ)) :
    conjIsom * slToIsom A * conjIsom = slToIsom (conjSL A) := by
  ext p
  rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply, slToIsom_apply,
    slToIsom_apply]
  exact congrArg (fun q : UpperHalfSpace ℂ => (q : WithLp 2 (ℂ × ℝ)))
    (conjIsom_smul_conjIsom A p)

/-- **Conjugation by `C` on `Isom(ℍ³)` restricts to entrywise complex conjugation on
`PSL(2, ℂ)`.** -/
theorem conjIsom_conj (g : PSL(2, ℂ)) :
    conjIsom * pslToIsom g * conjIsom = pslToIsom (conjPSL g) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [conjPSL_mk, pslToIsom_mk, pslToIsom_mk]
  exact slToIsom_conj A

/-! ### The homomorphism `PSL(2, ℂ) ⋊ ℤˣ →* Isom(ℍ³)` -/

/-- The compatibility of the two maps `PSL(2, ℂ) →* Isom(ℍ³)` and `ℤˣ →* Isom(ℍ³)` with the
conjugation action of `ℤˣ` on `PSL(2, ℂ)`. -/
private theorem isomHom_compat :
    ∀ u : ℤˣ, pslToIsom.comp (conjAction u).toMonoidHom =
      (MulAut.conj (conjSignHom u)).toMonoidHom.comp pslToIsom := by
  intro u
  apply MonoidHom.ext
  intro g
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [MonoidHom.comp_apply, conjAction_neg_one, conjSignHom_neg_one]
    change pslToIsom (conjAut g) = (MulAut.conj conjIsom) (pslToIsom g)
    rw [conjAut_apply, MulAut.conj_apply, conjIsom_inv, conjIsom_conj]

/-- The homomorphism `PSL(2, ℂ) ⋊ ℤˣ →* Isom(ℍ³)`, `(g, u) ↦ pslToIsom g * C ^ u`. -/
private def isomHom :
    PSL(2, ℂ) ⋊[conjAction] ℤˣ →* Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ) :=
  SemidirectProduct.lift pslToIsom conjSignHom isomHom_compat

@[simp]
private theorem isomHom_inl (g : PSL(2, ℂ)) :
    isomHom (SemidirectProduct.inl g) = pslToIsom g := by
  simp [isomHom]

@[simp]
private theorem isomHom_inr (u : ℤˣ) : isomHom (SemidirectProduct.inr u) = conjSignHom u := by
  simp [isomHom]

private theorem isomHom_apply (x : PSL(2, ℂ) ⋊[conjAction] ℤˣ) :
    isomHom x = pslToIsom x.left * conjSignHom x.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, isomHom_inl, isomHom_inr]

/-! ### Similarities and inversions in the image -/

/-- There is a unit complex number `v` with `v / conj v = u` for every unit complex number `u`:
take `v = exp (θ / 2)` for `u = exp θ`. -/
private theorem exists_unit_conjDivSelf (u : Circle) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v / conj v = (u : ℂ) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
  refine ⟨(Circle.exp (θ / 2) : ℂ), Circle.norm_coe _, ?_⟩
  have hv : ‖(Circle.exp (θ / 2) : ℂ)‖ = 1 := Circle.norm_coe _
  have hconj : conj (Circle.exp (θ / 2) : ℂ) = ((Circle.exp (θ / 2) : ℂ))⁻¹ :=
    (Complex.inv_eq_conj hv).symm
  rw [hconj, div_inv_eq_mul, ← Circle.coe_mul, ← Circle.exp_add]
  have hhalf : θ / 2 + θ / 2 = θ := by ring
  rw [hhalf, hθ]

/-- An upper triangular matrix `!![α, β; 0, α⁻¹]` acts as the similarity with scale
`normSq α`, rotation `Circle.ofConjDivSelf (conj α)` and translation `α * β`. -/
private theorem slToIsom_upperTriangular (α β : ℂ) (hα : α ≠ 0) :
    slToIsom ⟨!![α, β; 0, α⁻¹], by
        rw [Matrix.det_fin_two]
        simp [mul_inv_cancel₀ hα]⟩ =
      similarity (Complex.normSq α) (Complex.normSq_pos.mpr hα)
        (rotation (Circle.ofConjDivSelf (conj α) (by
          simpa using (map_ne_zero (starRingEnd ℂ)).mpr hα)))
        (α * β) := by
  let M : SL(2, ℂ) := ⟨!![α, β; 0, α⁻¹], by
    rw [Matrix.det_fin_two]
    simp [mul_inv_cancel₀ hα]⟩
  have hM10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp [M]
  have hM11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = α⁻¹ := by simp [M]
  have hM00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = α := by simp [M]
  have hM01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = β := by simp [M]
  have hconjα_ne : conj α ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr hα
  have hden (p : UpperHalfSpace ℂ) : denom M p = (Complex.normSq α)⁻¹ := by
    rw [denom_def]
    simp [M]
  have hdenC (p : UpperHalfSpace ℂ) : (denom M p : ℂ) = (Complex.normSq α : ℂ)⁻¹ := by
    rw [hden p]
    simp
  change slToIsom M = similarity (Complex.normSq α) (Complex.normSq_pos.mpr hα)
    (rotation (Circle.ofConjDivSelf (conj α) hconjα_ne)) (α * β)
  ext p
  refine congrArg (fun q : UpperHalfSpace ℂ => (q : WithLp 2 (ℂ × ℝ)))
    (ext_fst_height ?_ ?_)
  · rw [slToIsom_apply, fst_smul, hdenC p, div_inv_eq_mul, coe_similarity_apply,
      WithLp.toLp_fst, rotation_apply, Complex.real_smul]
    rw [hM00, hM01, hM10, hM11]
    rw [zero_mul, zero_add, map_zero, mul_zero, zero_mul, add_zero, map_inv₀,
      Circle.ofConjDivSelf_coe, Complex.conj_conj, ← Complex.mul_conj α]
    field_simp [hα, hconjα_ne]
    rw [WithLp.toLp_fst]
  · rw [slToIsom_apply, height_smul, hden p, height_similarity_apply]
    field_simp [(Complex.normSq_pos.mpr hα).ne']

/-- A similarity whose linear part is a rotation is the Möbius isometry of an upper triangular
matrix: for `c > 0`, a rotation `u` and a translation `b`, there is `A ∈ SL(2, ℂ)` with
`slToIsom A = similarity c hc (rotation u) b`. -/
private theorem exists_slToIsom_eq_similarity_rotation (c : ℝ) (hc : 0 < c) (u : Circle) (b : ℂ) :
    ∃ A : SL(2, ℂ), slToIsom A = similarity c hc (rotation u) b := by
  obtain ⟨v, hvnorm, hvratio⟩ := exists_unit_conjDivSelf u
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  set α : ℂ := (Real.sqrt c : ℂ) * v with hα_def
  have hαnorm : ‖α‖ = Real.sqrt c := by
    rw [hα_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt.le,
      hvnorm, mul_one]
  have hαne : α ≠ 0 := by
    intro h
    have h0 := hαnorm
    rw [h] at h0
    simp at h0
    linarith
  have hnormSqα : Complex.normSq α = c := by
    rw [Complex.normSq_eq_norm_sq, hαnorm, Real.sq_sqrt hc.le]
  have hconjα_ne : conj α ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr hαne
  have hαratio : α / conj α = (u : ℂ) := by
    have hr : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast hsqrt.ne'
    have hconj : conj α = (Real.sqrt c : ℂ) * conj v := by
      rw [hα_def, map_mul, Complex.conj_ofReal]
    rw [hα_def, hconj]
    rw [mul_div_mul_left _ _ hr]
    exact hvratio
  have hrot : Circle.ofConjDivSelf (conj α) hconjα_ne = u := by
    apply Subtype.ext
    rw [Circle.ofConjDivSelf_coe]
    simpa [Complex.conj_conj] using hαratio
  have htrans : α * (b / α) = b := by field_simp [hαne]
  refine ⟨⟨!![α, b / α; 0, α⁻¹], by
    rw [Matrix.det_fin_two]
    simp [mul_inv_cancel₀ hαne]⟩, ?_⟩
  rw [slToIsom_upperTriangular α (b / α) hαne]
  simp only [hnormSqα, htrans, hrot]

/-- A similarity with a complex-linear linear part is in the image of `PSL(2, ℂ)`; one with an
anti-linear linear part is in the image computed with `conjIsom`. -/
private theorem similarity_mem_range (c : ℝ) (hc : 0 < c) (A : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) :
    similarity c hc A b ∈ isomHom.range := by
  obtain ⟨u, hA | hA⟩ := linear_isometry_complex A
  · obtain ⟨M, hM⟩ := exists_slToIsom_eq_similarity_rotation c hc u b
    refine ⟨SemidirectProduct.inl (M : PSL(2, ℂ)), ?_⟩
    rw [isomHom_inl, pslToIsom_mk, hM, hA]
  · have hcomp : similarity c hc A b = similarity c hc (rotation u) b * conjIsom := by
      rw [hA]
      ext p
      refine congrArg (fun q : UpperHalfSpace ℂ => (q : WithLp 2 (ℂ × ℝ)))
        (ext_fst_height ?_ ?_)
      · simp only [RiemannianIsometry.mul_apply, coe_similarity_apply, fst_conjIsom,
          height_conjIsom, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply,
          WithLp.toLp_fst, Complex.real_smul]
      · simp only [RiemannianIsometry.mul_apply, height_conjIsom, height_similarity_apply]
    rw [hcomp]
    obtain ⟨M, hM⟩ := exists_slToIsom_eq_similarity_rotation c hc u b
    refine ⟨SemidirectProduct.inl (M : PSL(2, ℂ)) * SemidirectProduct.inr (-1), ?_⟩
    rw [map_mul, isomHom_inl, isomHom_inr, conjSignHom_neg_one, pslToIsom_mk, hM]

/-- The unit inversion about the origin is in the image of `PSL(2, ℂ) ⋊ ℤˣ`. -/
private theorem inversion_zero_one_mem_range :
    inversion (0 : ℂ) 1 one_ne_zero ∈ isomHom.range := by
  let S : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hS : (S : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := rfl
  have h := slToIsom_eq_similarity_mul_inversion (A := S) hS
  have hsim : similarity 1 one_pos (Complex.conjLIE.trans (.neg ℝ)) 0 ∈ isomHom.range :=
    similarity_mem_range 1 one_pos (Complex.conjLIE.trans (.neg ℝ)) 0
  have hpsl : pslToIsom (S : PSL(2, ℂ)) ∈ isomHom.range :=
    ⟨SemidirectProduct.inl (S : PSL(2, ℂ)), by rw [isomHom_inl]⟩
  have hinv : inversion (0 : ℂ) 1 one_ne_zero =
      (similarity 1 one_pos (Complex.conjLIE.trans (.neg ℝ)) 0)⁻¹ *
        pslToIsom (S : PSL(2, ℂ)) := by
    rw [pslToIsom_mk, h, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hinv]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hsim) hpsl

/-- Every inversion in a sphere centred on the boundary is in the image of `PSL(2, ℂ) ⋊ ℤˣ`. -/
private theorem inversion_mem_range (a : ℂ) (R : ℝ) (hR : R ≠ 0) :
    inversion a R hR ∈ isomHom.range := by
  rw [inversion_eq_similarity_mul_inversion_mul_similarity a R hR]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _
    (similarity_mem_range (R ^ 2) (sq_pos_of_ne_zero hR) (.refl ℝ ℂ) a)
    inversion_zero_one_mem_range) (similarity_mem_range 1 one_pos (.refl ℝ ℂ) (-a))

/-! ### The image is all of `Isom(ℍ³)` -/

private theorem isomHom_surjective : Function.Surjective isomHom := by
  intro Φ
  rcases exists_eq_similarity_or_exists_eq_inversion_mul_similarity Φ with
    ⟨c, hc, A, b, rfl⟩ | ⟨a, R, hR, c, hc, A, b, rfl⟩
  · exact similarity_mem_range c hc A b
  · obtain ⟨x, hx⟩ := similarity_mem_range c hc A b
    obtain ⟨y, hy⟩ := inversion_mem_range a R hR
    exact ⟨y * x, by rw [map_mul, hy, hx]⟩

/-! ### `C` is not a Möbius isometry -/

/-- A point of `ℍ³` with horizontal coordinate `w` and height `t`. -/
private def pt (w : ℂ) (t : ℝ) (ht : 0 < t) : UpperHalfSpace ℂ :=
  mk (WithLp.toLp 2 (w, t)) ht

@[simp]
private theorem fst_pt (w : ℂ) (t : ℝ) (ht : 0 < t) :
    (pt w t ht : WithLp 2 (ℂ × ℝ)).fst = w := by
  rw [pt, coe_mk (WithLp.toLp 2 (w, t)) (by simpa using ht), WithLp.toLp_fst]

@[simp]
private theorem height_pt (w : ℂ) (t : ℝ) (ht : 0 < t) : height (pt w t ht) = t := by
  rw [pt, height_mk (WithLp.toLp 2 (w, t)) (by simpa using ht), WithLp.toLp_snd]

/-- An element of `SL(2, ℂ)` fixing all points with real horizontal coordinate has second column
`(0, d)` with `|d| = 1`: heights at `(0, 1)` and `(0, 2)` force the lower-left entry to vanish. -/
private theorem fixes_real_points_second_column {A : SL(2, ℂ)}
    (hfix : ∀ (r : ℝ) (t : ℝ) (ht : 0 < t), A • pt (r : ℂ) t ht = pt (r : ℂ) t ht) :
    A 1 0 = 0 ∧ Complex.normSq (A 1 1) = 1 := by
  have hd0 (r : ℝ) (t : ℝ) (ht : 0 < t) : denom A (pt (r : ℂ) t ht) = 1 :=
    denom_eq_one_of_smul_eq (hfix r t ht)
  have hd1 := hd0 0 1 one_pos
  have hd2 := hd0 0 2 (by norm_num)
  rw [denom_def] at hd1 hd2
  simp only [fst_pt, height_pt, Complex.ofReal_zero, mul_zero, zero_add, one_pow, mul_one] at hd1
  simp only [fst_pt, height_pt, Complex.ofReal_zero, mul_zero, zero_add] at hd2
  norm_num at hd2
  have hc_norm : Complex.normSq (A 1 0) = 0 := by
    nlinarith [Complex.normSq_nonneg (A 1 0)]
  refine ⟨?_, ?_⟩
  · rw [← Complex.normSq_eq_zero]
    exact hc_norm
  · simpa [hc_norm] using hd1

/-- An element of `SL(2, ℂ)` fixing all points with real horizontal coordinate has first column
`(a, 0)` with `a * conj d = 1`: the fixed points `(0, 1)` and `(1, 1)` determine `b = 0` and
`a * conj d = 1`. -/
private theorem fixes_real_points_first_column {A : SL(2, ℂ)}
    (hfix : ∀ (r : ℝ) (t : ℝ) (ht : 0 < t), A • pt (r : ℂ) t ht = pt (r : ℂ) t ht)
    (hA10 : A 1 0 = 0) (hd_norm : Complex.normSq (A 1 1) = 1) :
    A 0 1 = 0 ∧ A 0 0 * conj (A 1 1) = 1 := by
  have hd0 (r : ℝ) (t : ℝ) (ht : 0 < t) : denom A (pt (r : ℂ) t ht) = 1 :=
    denom_eq_one_of_smul_eq (hfix r t ht)
  have hf (r : ℝ) (t : ℝ) (ht : 0 < t) :
      (A 0 0 * (r : ℂ) + A 0 1) * conj (A 1 0 * (r : ℂ) + A 1 1)
        + A 0 0 * conj (A 1 0) * ((t ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
    have h := congrArg (fun x : UpperHalfSpace ℂ => (x : WithLp 2 (ℂ × ℝ)).fst) (hfix r t ht)
    rw [fst_smul] at h
    rw [hd0 r t ht, Complex.ofReal_one, div_one] at h
    simpa [fst_pt, height_pt] using h
  have h0 := hf 0 1 one_pos
  have h1 := hf 1 1 one_pos
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_add, one_pow, mul_one] at h0 h1
  have hb : A 0 1 * conj (A 1 1) = 0 := by
    simpa [hA10, map_zero] using h0
  have hb0 : A 0 1 = 0 := by
    have hcd : conj (A 1 1) ≠ 0 := by
      intro hzero
      have h11 : A 1 1 = 0 := by
        have := congrArg conj hzero
        simpa using this
      rw [h11] at hd_norm
      simp at hd_norm
    exact (mul_eq_zero.mp hb).resolve_right hcd
  exact ⟨hb0, by simpa [hA10, hb0, map_zero, add_zero] using h1⟩

/-- **Complex conjugation is not a Möbius transformation.** No `g ∈ PSL(2, ℂ)` acts on `ℍ³` by
`(w, t) ↦ (conj w, t)`. -/
theorem conjIsom_not_mem_pslToIsom_range : conjIsom ∉ pslToIsom.range := by
  intro h
  obtain ⟨g, hg⟩ := h
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [pslToIsom_mk] at hg
  have hpt (w : ℂ) (t : ℝ) (ht : 0 < t) : A • pt w t ht = conjIsom (pt w t ht) := by
    rw [← hg, slToIsom_apply]
  have hfix (r : ℝ) (t : ℝ) (ht : 0 < t) : A • pt (r : ℂ) t ht = pt (r : ℂ) t ht := by
    rw [hpt]
    apply ext_fst_height
    · simp [Complex.conj_ofReal]
    · simp
  obtain ⟨hA10, hd_norm⟩ := fixes_real_points_second_column hfix
  obtain ⟨hb0, ha⟩ := fixes_real_points_first_column hfix hA10 hd_norm
  -- At `(I, 1)`, `C` sends `I` to `-I`, while `A` sends `I` to `I`.
  have hI_fst : ((A • pt Complex.I 1 one_pos : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst =
      -Complex.I := by
    have h := congrArg (fun x : UpperHalfSpace ℂ => (x : WithLp 2 (ℂ × ℝ)).fst)
      (hpt Complex.I 1 one_pos)
    simpa [fst_pt, Complex.conj_I] using h
  have hdenI : denom A (pt Complex.I 1 one_pos) = 1 := by
    rw [denom_def]
    simp [fst_pt, height_pt, hA10, hd_norm]
  have hI : (A 0 0 * Complex.I + A 0 1) * conj (A 1 0 * Complex.I + A 1 1)
      + A 0 0 * conj (A 1 0) * ((1 ^ 2 : ℝ) : ℂ) = -Complex.I := by
    have h := hI_fst
    rw [fst_smul, hdenI, Complex.ofReal_one, div_one] at h
    simpa [fst_pt, height_pt] using h
  have hI' : (A 0 0 * Complex.I) * conj (A 1 1) = -Complex.I := by
    simpa [hA10, hb0, map_zero, add_zero, mul_zero, zero_add, one_pow,
      Complex.ofReal_one, mul_one] using hI
  have hcontra : Complex.I = -Complex.I := by
    calc Complex.I = (A 0 0 * conj (A 1 1)) * Complex.I := by rw [ha, one_mul]
      _ = (A 0 0 * Complex.I) * conj (A 1 1) := by ring
      _ = -Complex.I := hI'
  have him := congrArg Complex.im hcontra
  norm_num at him

/-! ### Injectivity and the isomorphism -/

private theorem isomHom_injective : Function.Injective isomHom := by
  intro x y hxy
  rw [isomHom_apply, isomHom_apply] at hxy
  rcases Int.units_eq_one_or x.right with hxr | hxr <;>
    rcases Int.units_eq_one_or y.right with hyr | hyr
  · rw [hxr, hyr, conjSignHom_one, mul_one, mul_one] at hxy
    have hleft := pslToIsom_injective hxy
    exact SemidirectProduct.ext hleft (by rw [hxr, hyr])
  · rw [hxr, hyr, conjSignHom_one, conjSignHom_neg_one, mul_one] at hxy
    have hmem : conjIsom ∈ pslToIsom.range := by
      refine ⟨y.left⁻¹ * x.left, ?_⟩
      rw [map_mul, map_inv, hxy, ← mul_assoc, inv_mul_cancel, one_mul]
    exact (conjIsom_not_mem_pslToIsom_range hmem).elim
  · rw [hxr, hyr, conjSignHom_neg_one, conjSignHom_one, mul_one] at hxy
    have hmem : conjIsom ∈ pslToIsom.range := by
      refine ⟨x.left⁻¹ * y.left, ?_⟩
      rw [map_mul, map_inv, ← hxy, ← mul_assoc, inv_mul_cancel, one_mul]
    exact (conjIsom_not_mem_pslToIsom_range hmem).elim
  · rw [hxr, hyr, conjSignHom_neg_one] at hxy
    have hcancel : pslToIsom x.left = pslToIsom y.left := by
      simpa using mul_right_cancel hxy
    have hleft := pslToIsom_injective hcancel
    exact SemidirectProduct.ext hleft (by rw [hxr, hyr])

/-- **The full isometry group of hyperbolic three-space** is the semidirect product
`PSL(2, ℂ) ⋊ ℤˣ`: the map `(g, u) ↦ pslToIsom g * C ^ u` is an isomorphism of groups. -/
noncomputable def isomEquivSemidirect :
    PSL(2, ℂ) ⋊[conjAction] ℤˣ ≃* Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ) :=
  MulEquiv.ofBijective isomHom ⟨isomHom_injective, isomHom_surjective⟩

/-- The isomorphism sends `inl g` to the Möbius isometry of `g`. -/
@[simp]
theorem isomEquivSemidirect_apply_inl (g : PSL(2, ℂ)) :
    isomEquivSemidirect (SemidirectProduct.inl g) = pslToIsom g := by
  change isomHom (SemidirectProduct.inl g) = pslToIsom g
  rw [isomHom_inl]

/-- The isomorphism sends `inr u` to `conjSignHom u`. -/
@[simp]
theorem isomEquivSemidirect_apply_inr (u : ℤˣ) :
    isomEquivSemidirect (SemidirectProduct.inr u) = conjSignHom u := by
  change isomHom (SemidirectProduct.inr u) = conjSignHom u
  rw [isomHom_inr]

/-- The isomorphism sends `inr (-1)` to `conjIsom`. -/
theorem isomEquivSemidirect_apply_inr_neg_one :
    isomEquivSemidirect (SemidirectProduct.inr (-1)) = conjIsom := by
  change isomHom (SemidirectProduct.inr (-1)) = conjIsom
  rw [isomHom_inr, conjSignHom_neg_one]

/-! ### Consequences: Möbius and anti-Möbius isometries -/

/-- **Every isometry of `ℍ³` is Möbius or anti-Möbius**: it is `pslToIsom g` for some
`g ∈ PSL(2, ℂ)`, or `pslToIsom g * C` for some `g ∈ PSL(2, ℂ)`. -/
theorem isom_eq_pslToIsom_or_mul_conjIsom (Φ : Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ)) :
    (∃ g : PSL(2, ℂ), Φ = pslToIsom g) ∨
      ∃ g : PSL(2, ℂ), Φ = pslToIsom g * conjIsom := by
  obtain ⟨x, rfl⟩ := isomHom_surjective Φ
  rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, isomHom_inl, isomHom_inr]
  rcases Int.units_eq_one_or x.right with h | h
  · left
    exact ⟨x.left, by rw [h, conjSignHom_one, mul_one]⟩
  · right
    exact ⟨x.left, by rw [h, conjSignHom_neg_one]⟩

/-- **The Möbius isometries have index two in `Isom(ℍ³)`.** The image of `PSL(2, ℂ)` is a normal
subgroup of index two, with the other coset consisting of the anti-Möbius isometries. -/
theorem index_pslToIsom_range : (pslToIsom.range).index = 2 := by
  rw [Subgroup.index_eq_two_iff']
  refine ⟨conjIsom, fun b => ?_⟩
  by_cases hb : b ∈ pslToIsom.range
  · refine Or.inr ⟨hb, ?_⟩
    intro hcb
    have hmem : conjIsom ∈ pslToIsom.range := by
      have hb' : b⁻¹ ∈ pslToIsom.range := Subgroup.inv_mem _ hb
      simpa using Subgroup.mul_mem _ hcb hb'
    exact conjIsom_not_mem_pslToIsom_range hmem
  · rcases isom_eq_pslToIsom_or_mul_conjIsom b with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact (hb ⟨g, rfl⟩).elim
    · have hmem : conjIsom * (pslToIsom g * conjIsom) = pslToIsom (conjPSL g) := by
        rw [← mul_assoc, conjIsom_conj]
      refine Or.inl ⟨?_, hb⟩
      rw [hmem]
      exact ⟨conjPSL g, rfl⟩

end TauCeti.UpperHalfSpace
