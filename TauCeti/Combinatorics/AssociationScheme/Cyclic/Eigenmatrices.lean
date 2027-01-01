/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Combinatorics.AssociationScheme.Cyclic.Basic
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.Cometric
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Combinatorics.AssociationScheme.Metric

/-!
# The spectrum of the cyclic schemes

The primitive idempotents of the cyclic scheme on `ZMod m` are the cosine kernels
`E_j (x, y) = m⁻¹ v_j cos (2π j (x - y) / m)` for `j ≤ m / 2`, where `v_j` is the valency of class
`j` (`TauCeti.isPrimitiveIdempotents_cyclicIdempotent`): `E_j` is the orthogonal projection onto
the span of the characters `x ↦ exp (± 2π i j x / m)`. Both eigenmatrices of the scheme have the
entries `v_j cos (2π i j / m)` (`TauCeti.eigenmatrix_cyclicRel`,
`TauCeti.dualEigenmatrix_cyclicRel`). So the Krein parameters are the intersection numbers
(`TauCeti.kreinParam_cyclicRel`), and the scheme, being metric, is also cometric
(`TauCeti.isCometric_cyclicRel`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §1.4.3 (the eigenvalues of
  the cycle) and §11.2 (the eigenmatrices of a scheme).
-/

public section

noncomputable section

namespace TauCeti

open Finset Matrix Real

variable {m : ℕ} [NeZero m]

variable (m) in
/-- The cosine kernel of index `j` on `ZMod m`, with entries `m⁻¹ v_j cos (2π j (x - y) / m)`, where
`v_j` is the valency of class `j` of the cyclic scheme. It depends on `x - y` only through the
cyclic class of `(x, y)`. -/
def cyclicIdempotent (j : Fin (m / 2 + 1)) : Matrix (ZMod m) (ZMod m) ℝ :=
  Matrix.of fun x y ↦
    (m : ℝ)⁻¹ * (valency (cyclicRel m) j * cos (2 * π * cyclicRel m x y * j / m))

/-- The entries of the cosine kernel of index `j`. -/
@[simp]
theorem cyclicIdempotent_apply (j : Fin (m / 2 + 1)) (x y : ZMod m) :
    cyclicIdempotent m j x y =
      (m : ℝ)⁻¹ * (valency (cyclicRel m) j * cos (2 * π * cyclicRel m x y * j / m)) :=
  (rfl)

/-- The real part of the standard character at a product of residues depends only on the cyclic
classes of the factors. -/
private theorem re_stdAddChar_mul (a b : ZMod m) :
    (ZMod.stdAddChar (a * b)).re = cos (2 * π * cyclicRel m b 0 * cyclicRel m a 0 / m) := by
  have hab : a * b = ((a.valMinAbs * b.valMinAbs : ℤ) : ZMod m) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have he : 2 * π * Complex.I * ((a.valMinAbs * b.valMinAbs : ℤ) : ℂ) / m =
      ((2 * π * b.valMinAbs * a.valMinAbs / m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hab, ZMod.stdAddChar_coe, he, Complex.exp_ofReal_mul_I_re, ← cos_abs]
  simp only [cyclicRel_val, sub_zero, abs_div, abs_mul, Nat.abs_cast, Nat.abs_ofNat,
    abs_of_pos pi_pos, Nat.cast_natAbs, Int.cast_abs]

/-- The sum over `a` in class `j` of the characters `b ↦ exp (2π i a b / m)`. -/
private theorem sum_stdAddChar_mul (j : Fin (m / 2 + 1)) (b : ZMod m) :
    ∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * b) =
      ((valency (cyclicRel m) j * cos (2 * π * cyclicRel m b 0 * j / m) : ℝ) : ℂ) := by
  -- The class is closed under negation, so the sum equals its conjugate.
  have hneg : ∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * b) =
      ∑ a with cyclicRel m a 0 = j, (starRingEnd ℂ) (ZMod.stdAddChar (a * b)) := by
    refine sum_equiv (Equiv.neg _) (fun a ↦ ?_) fun a _ ↦ ?_
    · rw [mem_filter_univ, mem_filter_univ, Equiv.neg_apply,
        (cyclicRel_eq_cyclicRel_iff (-a) 0 a 0).2 (Or.inr (by ring))]
    · rw [Equiv.neg_apply, neg_mul, AddChar.map_neg_eq_conj, Complex.conj_conj]
  have hre : ∀ a ∈ ({a | cyclicRel m a 0 = j} : Finset (ZMod m)),
      (ZMod.stdAddChar (a * b) + (starRingEnd ℂ) (ZMod.stdAddChar (a * b))) / 2 =
        ((cos (2 * π * cyclicRel m b 0 * j / m) : ℝ) : ℂ) := by
    intro a ha
    rw [mem_filter_univ] at ha
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_div_cancel_left₀ _ (two_ne_zero' ℂ), re_stdAddChar_mul, ha]
  calc
    _ = (∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * b) +
          ∑ a with cyclicRel m a 0 = j, (starRingEnd ℂ) (ZMod.stdAddChar (a * b))) / 2 := by
      rw [← hneg, add_self_div_two]
    _ = ∑ a with cyclicRel m a 0 = j, ((cos (2 * π * cyclicRel m b 0 * j / m) : ℝ) : ℂ) := by
      rw [← sum_add_distrib, sum_div, sum_congr rfl hre]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, isAssocScheme_cyclicRel.valency_eq_card j 0]
      simp only [cyclicRel_comm 0, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The cosine kernel of index `j` is the average of the characters in class `j`. -/
private theorem ofReal_cyclicIdempotent_apply (j : Fin (m / 2 + 1)) (x y : ZMod m) :
    (cyclicIdempotent m j x y : ℂ) =
      (m : ℂ)⁻¹ * ∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * (x - y)) := by
  rw [sum_stdAddChar_mul, cyclicIdempotent_apply,
    (cyclicRel_eq_cyclicRel_iff (x - y) 0 x y).2 (Or.inl (sub_zero _)), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The cosine kernels resolve the identity. -/
theorem sum_cyclicIdempotent : ∑ j, cyclicIdempotent m j = 1 := by
  ext x y
  apply Complex.ofReal_injective
  rw [Matrix.sum_apply, Complex.ofReal_sum]
  simp only [ofReal_cyclicIdempotent_apply, ← mul_sum]
  rw [sum_fiberwise univ (fun a ↦ cyclicRel m a 0) fun a ↦ ZMod.stdAddChar (a * (x - y)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card, Matrix.one_apply]
  simp only [sub_eq_zero]
  split_ifs <;> simp [NeZero.ne m]

private theorem cyclicIdempotent_mul_eq_zero {i j : Fin (m / 2 + 1)} (hij : i ≠ j) :
    cyclicIdempotent m i * cyclicIdempotent m j = 0 := by
  ext x z
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, ofReal_cyclicIdempotent_apply, mul_mul_mul_comm (m : ℂ)⁻¹,
    ← mul_sum, sum_mul_sum]
  -- Sum over the middle index first: distinct characters are orthogonal.
  rw [sum_comm, sum_eq_zero, mul_zero, Matrix.zero_apply, Complex.ofReal_zero]
  intro a ha
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun b hb ↦ ?_
  rw [mem_filter_univ] at ha hb
  have hab : b - a ≠ 0 := fun h ↦ hij (by rw [← ha, ← hb, sub_eq_zero.1 h])
  have hy (y : ZMod m) : ZMod.stdAddChar (a * (x - y)) * ZMod.stdAddChar (b * (y - z)) =
      ZMod.stdAddChar (a * x - b * z) * ZMod.stdAddChar (y * (b - a)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  simp only [hy, ← mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ite_eq_right hab, Nat.cast_zero,
    mul_zero]

/-- The cosine kernels form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_cyclicIdempotent :
    CompleteOrthogonalIdempotents (cyclicIdempotent m) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.2
    ⟨fun _ _ ↦ cyclicIdempotent_mul_eq_zero, sum_cyclicIdempotent⟩

/-- The cosine kernels are the primitive idempotents of the cyclic scheme. -/
theorem isPrimitiveIdempotents_cyclicIdempotent :
    IsPrimitiveIdempotents (cyclicRel m) (cyclicIdempotent m) where
  complete := completeOrthogonalIdempotents_cyclicIdempotent
  ne_zero j h0 := by
    have h := congrFun (congrFun h0 0) 0
    simp [cyclicIdempotent_apply, NeZero.ne m, isAssocScheme_cyclicRel.valency_ne_zero] at h
  mem_bmAlgebra j := (mem_bmAlgebra_iff _).2 fun x y x' y' h ↦ by
    rw [cyclicIdempotent_apply, cyclicIdempotent_apply, h]
  apply_zero := by
    ext x y
    simp [cyclicIdempotent_apply, isAssocScheme_cyclicRel.valency_zero]

/-- **The first eigenmatrix of the cyclic scheme** has the entries `v_j cos (2π i j / m)`: these are
`2 cos (2π i j / m)`, except in column `0` and, for even `m`, in column `m / 2`. -/
theorem eigenmatrix_cyclicRel (i j : Fin (m / 2 + 1)) :
    eigenmatrix (cyclicRel m) (cyclicIdempotent m) i j =
      valency (cyclicRel m) j * cos (2 * π * i * j / m) := by
  refine eigenmatrix_eq_of_adjMat_mul_eq_smul isPrimitiveIdempotents_cyclicIdempotent ?_
  ext x z
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [adjMat_apply, ite_mul, one_mul, zero_mul, ofReal_cyclicIdempotent_apply, apply_ite
    Complex.ofReal, Complex.ofReal_zero]
  rw [← sum_filter, ← mul_sum, sum_comm, mul_left_comm, mul_sum _ _ (Complex.ofReal _)]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mem_filter_univ] at ha
  -- Substitute `u = x - y` in the sum over the neighbours `y` of `x` in class `j`.
  have hu : ∑ y with cyclicRel m x y = j, ZMod.stdAddChar (a * (y - z)) =
      ∑ u with cyclicRel m u 0 = j,
        ZMod.stdAddChar (u * -a) * ZMod.stdAddChar (a * (x - z)) := by
    refine sum_equiv (Equiv.subLeft x) (fun y ↦ ?_) fun y _ ↦ ?_
    · rw [mem_filter_univ, mem_filter_univ, Equiv.subLeft_apply,
        (cyclicRel_eq_cyclicRel_iff (x - y) 0 x y).2 (Or.inl (sub_zero _))]
    · rw [Equiv.subLeft_apply, ← AddChar.map_add_eq_mul]
      ring_nf
  rw [hu, ← sum_mul, sum_stdAddChar_mul,
    (cyclicRel_eq_cyclicRel_iff (-a) 0 a 0).2 (Or.inr (by ring)), ha]

/-- **The second eigenmatrix of the cyclic scheme** is equal to the first. -/
theorem dualEigenmatrix_cyclicRel (i j : Fin (m / 2 + 1)) :
    dualEigenmatrix (cyclicRel m) (cyclicIdempotent m) i j =
      valency (cyclicRel m) j * cos (2 * π * i * j / m) := by
  obtain ⟨x, y, rfl⟩ := isAssocScheme_cyclicRel.exists_rel_eq i
  have he := isPrimitiveIdempotents_cyclicIdempotent.apply_eq_dualEigenmatrix j x y
  rw [cyclicIdempotent_apply, ZMod.card] at he
  exact (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))) he).symm

/-- The Krein parameters of the cyclic scheme are its intersection numbers. -/
theorem kreinParam_cyclicRel (i j k : Fin (m / 2 + 1)) :
    kreinParam (cyclicRel m) (cyclicIdempotent m) i j k =
      intersectionNumber (cyclicRel m) i j k :=
  kreinParam_eq_intersectionNumber isAssocScheme_cyclicRel isPrimitiveIdempotents_cyclicIdempotent
    (by ext i j; rw [eigenmatrix_cyclicRel, dualEigenmatrix_cyclicRel]) i j k

/-- **The cyclic scheme is cometric** for the order `TauCeti.cyclicIdempotent` of its primitive
idempotents. -/
theorem isCometric_cyclicRel : IsCometric (cyclicRel m) (cyclicIdempotent m) := by
  simp_rw [isCometric_iff, kreinParam_cyclicRel]
  exact isAssocScheme_cyclicRel.metric_iff_intersectionNumber.1 dist_classGraph_cyclicRel

end TauCeti
