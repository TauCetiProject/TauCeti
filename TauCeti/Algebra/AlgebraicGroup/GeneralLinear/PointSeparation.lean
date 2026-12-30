/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Coordinate functions on `GLₙ` and their values at points

Evaluating at the points of `GL n R` turns an element of the coordinate Hopf algebra `O(GLₙ)`
over a commutative ring `R` into a function `GL n R → R`. This file compares the two descriptions
of regular functions on `GLₙ`. The naturality of the values, the vanishing on products of points and
the clearing of denominators hold over each commutative ring `R`, and the other results are over a
field `k`.

* For a commutative `R`-algebra `A`, the value of an element of `A ⊗ O(GLₙ)` at the points of
  `GL n R` is a polynomial in the matrix entries with coefficients in `A`, up to a power of the
  determinant.
* Over a field `k`, the functions `GL n k → k` that come from `O(GLₙ)` are exactly the
  rational functions `TauCeti.Matrix.GeneralLinearGroup.rationalFunctions k n`, those of the form
  `g ↦ P(g) / det(g)ᵐ` for a polynomial `P` in the matrix entries.
* Over an infinite field the evaluation is injective: the points of `GL n k` separate the
  elements of `O(GLₙ)`, and pairs of points separate the elements of `O(GLₙ) ⊗ O(GLₙ)`. This is
  the Zariski density of the invertible matrices, `MvPolynomial.eq_of_eval_eq_on_gl`, read
  through the determinant localization.

Together these let identities between coordinate functions, such as the comultiplication of the
matrix coefficients of a representation, be checked on matrices.

## Main results

* `TauCeti.GeneralLinear.generalLinearToPoint_map_apply`: values are natural in the value algebra.
* `TauCeti.GeneralLinear.map_genericMatrix_eq_coe_iff`: an algebra map out of `O(GLₙ)` is evaluation
  at the image of the generic matrix.
* `TauCeti.GeneralLinear.generalLinearToPoint_map_mul_map_apply_eq_zero`: vanishing on a product of
  two independent points is detected after an injective extension.
* `TauCeti.GeneralLinear.mem_rationalFunctions_iff_exists_generalLinearToPoint_apply_eq`: the
  rational functions on `GL n k` are the evaluations of coordinate functions.
* `TauCeti.GeneralLinear.exists_eval_eq_det_pow_mul_lift`: a power of the determinant clears the
  denominators of an element of `A ⊗ O(GLₙ)`, over each commutative ring.
* `TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`: over an infinite field,
  points of `GL n k` separate coordinate functions.
* `TauCeti.GeneralLinear.tensor_eq_of_forall_lift_generalLinearToPoint_eq`: over an infinite
  field, pairs of points of `GL n k` separate the tensor square of `O(GLₙ)`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace GeneralLinear

section Values

variable {k : Type*} [CommRing k] {n : ℕ}

/-- **The value at the image of a matrix is the image of the value.** -/
theorem generalLinearToPoint_map_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (f : A →ₐ[k] B) (g : GL (Fin n) A) (x : coordinateHopfAlgebra k n) :
    (generalLinearToPoint n (Matrix.GeneralLinearGroup.map (f : A →+* B) g)).ofConv x =
      f ((generalLinearToPoint n g).ofConv x) := by
  rw [← toConv_comp_generalLinearToPoint_ofConv, ofConv_toConv, AlgHom.comp_apply]

/-- An algebra map out of `O(GLₙ)` sends the generic matrix to `g` exactly when it is evaluation
at `g`. -/
theorem map_genericMatrix_eq_coe_iff {A : Type*} [CommRing A] [Algebra k A]
    {φ : coordinateHopfAlgebra k n →ₐ[k] A} {g : GL (Fin n) A} :
    (genericMatrix k n).map φ = (g : Matrix (Fin n) (Fin n) A) ↔
      φ = (generalLinearToPoint n g).ofConv := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_genericMatrix_generalLinearToPoint]⟩
  rw [map_genericMatrix_eq_coe_pointToGeneralLinear, Units.val_inj] at h
  rw [← h, generalLinearToPoint_pointToGeneralLinear, ofConv_toConv]

/-- **Vanishing on a product of two independent points is detected after an injective extension.**
Let `φ : O → O'` be injective and `Λ` flat. If a regular function on `GLₙ` vanishes at the product
of the points `φ c` and `h` over `O' ⊗ Λ`, then it vanishes at every product of a specialization of
`c` and a specialization of `h`. -/
theorem generalLinearToPoint_map_mul_map_apply_eq_zero {O O' Λ A : Type*} [CommRing O]
    [CommRing O'] [CommRing Λ] [CommRing A] [Algebra k O] [Algebra k O'] [Algebra k Λ] [Algebra k A]
    [Module.Flat k Λ] {φ : O →ₐ[k] O'} (hφ : Function.Injective φ) {c : GL (Fin n) O}
    {h : GL (Fin n) Λ} {x : coordinateHopfAlgebra k n}
    (hx : (generalLinearToPoint n
      (Matrix.GeneralLinearGroup.map
          ((Algebra.TensorProduct.includeLeft : O' →ₐ[k] O' ⊗[k] Λ) : O' →+* O' ⊗[k] Λ)
          (Matrix.GeneralLinearGroup.map (φ : O →+* O') c) *
        Matrix.GeneralLinearGroup.map
          ((Algebra.TensorProduct.includeRight : Λ →ₐ[k] O' ⊗[k] Λ) : Λ →+* O' ⊗[k] Λ)
            h)).ofConv x = 0)
    (f : O →ₐ[k] A) (g : Λ →ₐ[k] A) :
    (generalLinearToPoint n (Matrix.GeneralLinearGroup.map (f : O →+* A) c *
      Matrix.GeneralLinearGroup.map (g : Λ →+* A) h)).ofConv x = 0 := by
  let w : GL (Fin n) (O ⊗[k] Λ) :=
    Matrix.GeneralLinearGroup.map
        ((Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] Λ) : O →+* O ⊗[k] Λ) c *
      Matrix.GeneralLinearGroup.map
        ((Algebra.TensorProduct.includeRight : Λ →ₐ[k] O ⊗[k] Λ) : Λ →+* O ⊗[k] Λ) h
  have hw : (generalLinearToPoint n w).ofConv x = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := Λ) φ.toLinearMap hφ ?_
    have h := generalLinearToPoint_map_apply (Algebra.TensorProduct.map φ (AlgHom.id k Λ)) w x
    simp only [w, map_mul, ← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp,
      ← AlgHom.comp_toRingHom, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] at h hx
    exact (h.symm.trans hx).trans (map_zero _).symm
  have h := generalLinearToPoint_map_apply
    (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _) w x
  rw [hw, map_zero] at h
  simpa only [w, map_mul, ← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp,
    ← AlgHom.comp_toRingHom, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight'] using h

end Values

/-- **Clearing denominators in `A ⊗ O(GLₙ)`**: the value of a tensor at the points of `GL n R` is a
polynomial in the matrix entries with coefficients in `A`, up to a power of the determinant. The
base `R` is an arbitrary commutative ring. -/
theorem exists_eval_eq_det_pow_mul_lift {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (z : A ⊗[R] coordinateHopfAlgebra R n) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin n × Fin n) A), ∀ g : GL (Fin n) R,
      MvPolynomial.eval (fun i ↦ algebraMap R A (g.val i.1 i.2)) P =
        algebraMap R A (g.val.det ^ d) * Algebra.TensorProduct.lift (AlgHom.id R A)
          ((Algebra.ofId R A).comp (generalLinearToPoint n g).ofConv) (fun _ _ ↦ .all ..) z := by
  induction z with
  | tmul a h =>
    obtain ⟨d, P, hP⟩ := exists_mul_det_genericMatrix_pow_eq R n h
    refine ⟨d, MvPolynomial.C a * MvPolynomial.map (algebraMap R A) P, fun g ↦ ?_⟩
    have hg := congr((generalLinearToPoint (R := R) n g).ofConv $hP)
    simp only [map_mul, map_pow, generalLinearToPoint_det,
      generalLinearToPoint_coordinateRingMap] at hg
    have hmap : MvPolynomial.eval (fun i ↦ algebraMap R A (g.val i.1 i.2))
        (MvPolynomial.map (algebraMap R A) P) =
          algebraMap R A (MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2) P) := by
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact MvPolynomial.aeval_algebraMap_apply A _ P
    rw [map_mul, hmap, ← hg]
    simp only [MvPolynomial.eval_C, map_mul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      AlgHom.comp_apply, Algebra.ofId_apply]
    ring
  | add x y hx hy =>
    obtain ⟨d, P, hP⟩ := hx
    obtain ⟨e, Q, hQ⟩ := hy
    refine ⟨d + e, (Matrix.mvPolynomialX (Fin n) (Fin n) A).det ^ e * P
      + (Matrix.mvPolynomialX (Fin n) (Fin n) A).det ^ d * Q, fun g ↦ ?_⟩
    simp only [map_add, map_mul, Matrix.eval_map_det_mvPolynomialX_pow, hP, hQ, pow_add]
    ring

variable {k : Type*} [Field k] {n : ℕ}

/-- **The rational functions on `GL n k` are the coordinate functions**: a function
`f : GL n k → k` is a polynomial in the matrix entries divided by a power of the determinant
exactly when it is evaluation at the points of `GL n k` of an element of `O(GLₙ)`. -/
theorem mem_rationalFunctions_iff_exists_generalLinearToPoint_apply_eq
    {f : GL (Fin n) k → k} :
    f ∈ Matrix.GeneralLinearGroup.rationalFunctions k n ↔
      ∃ x : coordinateHopfAlgebra k n, ∀ g : GL (Fin n) k,
        (generalLinearToPoint n g).ofConv x = f g := by
  constructor
  · intro hf
    obtain ⟨P, m, hP⟩ := Matrix.GeneralLinearGroup.mem_rationalFunctions_iff_inv.mp hf
    obtain ⟨u, hu⟩ := isUnit_det_genericMatrix k n
    refine ⟨(↑u⁻¹ : coordinateHopfAlgebra k n) ^ m *
      coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n P), fun g ↦ ?_⟩
    have hmul : (generalLinearToPoint (R := k) n g).ofConv (↑u⁻¹ : coordinateHopfAlgebra k n) *
        (g : Matrix (Fin n) (Fin n) k).det = 1 := by
      rw [← generalLinearToPoint_det (R := k), ← hu, ← map_mul, Units.inv_mul, map_one]
    have hinv := eq_inv_of_mul_eq_one_left hmul
    rw [hP g, map_mul, map_pow, hinv, inv_pow, generalLinearToPoint_coordinateRingMap,
      MvPolynomial.aeval_eq_eval]
  · rintro ⟨x, hx⟩
    obtain ⟨m, P, hP⟩ := exists_mul_det_genericMatrix_pow_eq k n x
    refine Matrix.GeneralLinearGroup.mem_rationalFunctions.mpr ⟨P, m, fun g ↦ ?_⟩
    have h := congr((generalLinearToPoint (R := k) n g).ofConv $hP)
    rw [map_mul, map_pow, hx, generalLinearToPoint_det, generalLinearToPoint_coordinateRingMap,
      MvPolynomial.aeval_eq_eval] at h
    rw [mul_comm, h]

/-- **Points of `GL n k` separate coordinate functions** over an infinite field: two elements of
`O(GLₙ)` with the same value at every invertible matrix are equal. This is the Zariski density of
`GL n k` in `GLₙ`. -/
theorem eq_of_forall_generalLinearToPoint_apply_eq [Infinite k]
    {x y : coordinateHopfAlgebra k n}
    (h : ∀ g : GL (Fin n) k,
      (generalLinearToPoint n g).ofConv x = (generalLinearToPoint n g).ofConv y) :
    x = y := by
  rw [← sub_eq_zero]
  obtain ⟨m, P, hP⟩ := exists_mul_det_genericMatrix_pow_eq k n (x - y)
  have hP0 : P = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g ↦ by
    have hg := congr((generalLinearToPoint (R := k) n g).ofConv $hP)
    rw [map_mul, map_sub, h g, sub_self, zero_mul, generalLinearToPoint_coordinateRingMap,
      MvPolynomial.aeval_eq_eval] at hg
    rw [map_zero]
    exact hg.symm
  rwa [hP0, map_zero, map_zero, ((isUnit_det_genericMatrix k n).pow m).mul_left_eq_zero] at hP

/-- **Pairs of points of `GL n k` separate the tensor square of `O(GLₙ)`** over an infinite
field: two tensors are equal when the pair `(g, g')` of invertible matrices, sending
`x ⊗ y` to `x(g) y(g')`, takes the same value on both, for every such pair. -/
theorem tensor_eq_of_forall_lift_generalLinearToPoint_eq [Infinite k]
    {s t : coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n}
    (h : ∀ g g' : GL (Fin n) k,
      Algebra.TensorProduct.lift (generalLinearToPoint n g).ofConv
          (generalLinearToPoint n g').ofConv (fun _ _ ↦ .all ..) s =
        Algebra.TensorProduct.lift (generalLinearToPoint n g).ofConv
          (generalLinearToPoint n g').ofConv (fun _ _ ↦ .all ..) t) :
    s = t := by
  rw [← sub_eq_zero]
  let ev : GL (Fin n) k → coordinateHopfAlgebra k n →ₗ[k] k :=
    fun g ↦ (generalLinearToPoint (R := k) n g).ofConv.toLinearMap
  have hev : ∀ x, (∀ g, ev g x = 0) → x = 0 := fun x hx ↦
    eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by simpa [ev] using hx g
  refine tensor_eq_zero_of_forall_lid_map_eq_zero ev ev hev hev _ fun g g' ↦ ?_
  have hlift : ∀ u : coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n,
      TensorProduct.lid k k (TensorProduct.map (ev g) (ev g') u) =
        Algebra.TensorProduct.lift (generalLinearToPoint n g).ofConv
          (generalLinearToPoint n g').ofConv (fun _ _ ↦ .all ..) u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y => simp [ev]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [hlift, map_sub, h g g', sub_self]

end GeneralLinear

end TauCeti
