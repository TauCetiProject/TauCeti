/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.RangeOpposite
public import TauCeti.GroupTheory.LeftMultipliers
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReflectedTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# The reflected transpose of a standard form

Let `A` be a commutative ring, `I` an ideal of `A`, `n ≥ 1`, and `κ : GL_n(A, I) → C` a monoid
homomorphism, where `GL_n(A, I)` is the group of invertible matrices congruent to the identity
modulo `I`. The reflected transpose `τ` of `GL (n + 1) A`
(`Matrix.GeneralLinearGroup.reflectedTranspose`) reverses products, exchanges left and right
corner matrices and fixes `e_{n,0}(t)`. So it carries a standard form
`g = L(a, y) e_{n,0}(t) R(b, p)` to the standard form `τ g = τ R(b, p) e_{n,0}(t) τ L(a, y)`, whose
blocks are the transposes of `b` and `a` with their indices rotated by one
(`Ideal.StandardForm.reflectedTranspose`).

Suppose that `κ` satisfies the hypotheses of `Ideal.StandardForm.value_eq_value`, is invariant
under conjugation by the permutation matrix of the rotation `finRotate n`, which absorbs the
rotation of the blocks, and has a kernel stable under transposition, with `C` a group. Then the
value function `f = Ideal.standardFormValue I κ` satisfies the **reflected formula**
`f(τ g) = f(g)ᵀ`, the right side computed by the anti-automorphism `κ x ↦ κ xᵀ` of the range of
`κ` (`MonoidHom.rangeOpMulEquiv` for the transpose
`Matrix.GeneralLinearGroup.transposeMulEquivKerMap` of `GL_n(A, I)`;
`Ideal.standardFormValue_reflectedTranspose`). Consequently the conjugation stabilizer of `f`, the
elements `g` with `f(g x g⁻¹) = f(x)` for all `x`, is stable under `τ`
(`Ideal.unop_reflectedTranspose_mem_conjStabilizer`).

## Main definitions

* `Ideal.StandardForm.reflectedTranspose s`: the reflected transpose of a standard form.

## Main results

* `Ideal.StandardForm.coe_reflectedTranspose_a`, `Ideal.StandardForm.coe_reflectedTranspose_b`,
  `Ideal.StandardForm.reflectedTranspose_y`, `Ideal.StandardForm.reflectedTranspose_p`,
  `Ideal.StandardForm.reflectedTranspose_t`: the data of the reflected transpose of a standard
  form.
* `Ideal.StandardForm.value_reflectedTranspose`: the value of the reflected transpose of a
  standard form `s` is `κ(bᵀ) κ(aᵀ)`.
* `Ideal.standardFormValue_reflectedTranspose`: the reflected formula `f(τ g) = f(g)ᵀ`.
* `Ideal.unop_reflectedTranspose_mem_conjStabilizer`: the conjugation stabilizer of `f` is stable
  under the reflected transpose.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.

## Provenance

Adapted from
[TauCetiProject/TauCeti#59515](https://github.com/TauCetiProject/TauCeti/pull/59515) (CBirkbeck).
-/

public section

open Matrix MulOpposite TauCeti

variable {A : Type*} [CommRing A]

namespace Ideal

variable {n : ℕ} [NeZero n] {I : Ideal A} {g : GL (Fin (n + 1)) A}

/-- The **reflected transpose of a standard form** `g = L(a, y) e_{n,0}(t) R(b, p)`. Since the
reflected transpose `τ` reverses products, exchanges left and right corner matrices and fixes
`e_{n,0}(t)`, the product `τ R(b, p) e_{n,0}(t) τ L(a, y)` is a standard form of `τ g`. Its left
block is the transpose of `b` with its indices rotated back by one, and its right block is the
transpose of `a` with its indices rotated forward by one
(`Matrix.GeneralLinearGroup.unop_reflectedTranspose_rightCornerGL`,
`Matrix.GeneralLinearGroup.unop_reflectedTranspose_leftCornerGL`). -/
def StandardForm.reflectedTranspose (s : I.StandardForm g) :
    I.StandardForm (GeneralLinearGroup.reflectedTranspose n g).unop where
  a := ⟨(permutationGL (finRotate n).symm)⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.b : GL (Fin n) A)).unop *
        permutationGL (finRotate n).symm,
    (MonoidHom.normal_ker _).conj_mem' _
      ((GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff _ _).2 s.b.property) _⟩
  y := s.p ∘ (finRotate n).symm
  t := s.t
  b := ⟨(permutationGL (finRotate n))⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.a : GL (Fin n) A)).unop *
        permutationGL (finRotate n),
    (MonoidHom.normal_ker _).conj_mem' _
      ((GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff _ _).2 s.a.property) _⟩
  p := s.y ∘ finRotate n
  y_mem _ := s.p_mem _
  t_mem := s.t_mem
  p_mem _ := s.y_mem _
  mul_eq := by
    have h := congr_arg (fun x ↦ (GeneralLinearGroup.reflectedTranspose n x).unop) s.mul_eq
    simp only [map_mul, unop_mul, GeneralLinearGroup.unop_reflectedTranspose_rightCornerGL,
      GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit_last_zero,
      GeneralLinearGroup.unop_reflectedTranspose_leftCornerGL] at h
    rw [← h, mul_assoc]

/-- The left block of the reflected transpose of `s` is the transpose of the right block of `s`,
with its indices rotated back by one. -/
@[simp]
theorem StandardForm.coe_reflectedTranspose_a (s : I.StandardForm g) :
    (s.reflectedTranspose.a : GL (Fin n) A) = (permutationGL (finRotate n).symm)⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.b : GL (Fin n) A)).unop *
        permutationGL (finRotate n).symm :=
  (rfl)

/-- The column of the reflected transpose of `s` is the row of `s`, rotated back by one. -/
@[simp]
theorem StandardForm.reflectedTranspose_y (s : I.StandardForm g) :
    s.reflectedTranspose.y = s.p ∘ (finRotate n).symm :=
  (rfl)

/-- The reflected transpose of `s` has the same lower left entry `t` as `s`. -/
@[simp]
theorem StandardForm.reflectedTranspose_t (s : I.StandardForm g) :
    s.reflectedTranspose.t = s.t :=
  (rfl)

/-- The right block of the reflected transpose of `s` is the transpose of the left block of `s`,
with its indices rotated forward by one. -/
@[simp]
theorem StandardForm.coe_reflectedTranspose_b (s : I.StandardForm g) :
    (s.reflectedTranspose.b : GL (Fin n) A) = (permutationGL (finRotate n))⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.a : GL (Fin n) A)).unop *
        permutationGL (finRotate n) :=
  (rfl)

/-- The row of the reflected transpose of `s` is the column of `s`, rotated forward by one. -/
@[simp]
theorem StandardForm.reflectedTranspose_p (s : I.StandardForm g) :
    s.reflectedTranspose.p = s.y ∘ finRotate n :=
  (rfl)

section MulOneClass

variable {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

/-- If `κ` is invariant under conjugation by the permutation matrix of the rotation `finRotate n`,
the value of the reflected transpose of a standard form `s` is `κ(bᵀ) κ(aᵀ)`, for `a` and `b` the
blocks of `s`. -/
theorem StandardForm.value_reflectedTranspose
    (hrot : ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) =
        permutationGL (finRotate n) * (x : GL (Fin n) A) * (permutationGL (finRotate n))⁻¹ →
          κ x' = κ x)
    (s : I.StandardForm g) :
    s.reflectedTranspose.value κ =
      κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I) s.b).unop *
        κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I) s.a).unop := by
  rw [StandardForm.value_def]
  congr 1
  · refine hrot _ _ ?_
    rw [coe_reflectedTranspose_a, GeneralLinearGroup.coe_unop_transposeMulEquivKerMap,
      ← Equiv.Perm.inv_def, map_inv, inv_inv]
  · refine (hrot _ _ ?_).symm
    rw [coe_reflectedTranspose_b, GeneralLinearGroup.coe_unop_transposeMulEquivKerMap, mul_assoc,
      mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

end MulOneClass

section Group

variable {C : Type*} [Group C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
  (hrot : ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    (x' : GL (Fin n) A) =
      permutationGL (finRotate n) * (x : GL (Fin n) A) * (permutationGL (finRotate n))⁻¹ →
        κ x' = κ x)
  (htr : ∀ x, κ x = 1 →
    κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I) x).unop = 1)

include hrel hconj hrot in
/-- **The reflected formula**: under the hypotheses of `Ideal.StandardForm.value_eq_value`,
invariance under conjugation by the permutation matrix of the rotation `finRotate n` and
transpose-stability of the kernel of `κ`, the value function at the reflected transpose of `g` is
the image of its value at `g` under the anti-automorphism `κ x ↦ κ xᵀ` of the range of `κ`. Both
sides are `1` when `g` has no standard form. -/
theorem standardFormValue_reflectedTranspose (g : GL (Fin (n + 1)) A) :
    I.standardFormValue κ (GeneralLinearGroup.reflectedTranspose n g).unop =
      ((κ.rangeOpMulEquiv
        (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I))
        (GeneralLinearGroup.unop_transposeMulEquivKerMap_unop_transposeMulEquivKerMap _) htr
          ⟨_, standardFormValue_mem_range κ g⟩).unop : C) := by
  rcases isEmpty_or_nonempty (I.StandardForm g) with h | ⟨⟨s⟩⟩
  · have h' : IsEmpty (I.StandardForm (GeneralLinearGroup.reflectedTranspose n g).unop) :=
      ⟨fun s' ↦ h.false <|
        GeneralLinearGroup.unop_reflectedTranspose_unop_reflectedTranspose g ▸
          s'.reflectedTranspose⟩
    have h₁ : (⟨_, standardFormValue_mem_range κ g⟩ : κ.range) = 1 :=
      Subtype.ext (standardFormValue_of_isEmpty κ h)
    rw [standardFormValue_of_isEmpty κ h', h₁, map_one, unop_one, OneMemClass.coe_one]
  · have h₁ : (⟨_, standardFormValue_mem_range κ g⟩ : κ.range) = κ.rangeRestrict (s.a * s.b) :=
      Subtype.ext ((standardFormValue_eq_value κ hrel hconj s).trans
        ((StandardForm.value_def κ s).trans (map_mul κ _ _).symm))
    rw [standardFormValue_eq_value κ hrel hconj s.reflectedTranspose,
      StandardForm.value_reflectedTranspose κ hrot, h₁, MonoidHom.rangeOpMulEquiv_rangeRestrict,
      unop_op, MonoidHom.coe_rangeRestrict, map_mul, unop_mul, map_mul]

include hrel hconj hrot htr in
/-- **The conjugation stabilizer of the value function is stable under the reflected transpose**:
if conjugation by `g` preserves every value of `f`, so does conjugation by the reflected
transpose of `g`. -/
theorem unop_reflectedTranspose_mem_conjStabilizer
    (hg : g ∈ Function.conjStabilizer (I.standardFormValue κ)) :
    (GeneralLinearGroup.reflectedTranspose n g).unop ∈
      Function.conjStabilizer (I.standardFormValue κ) := by
  refine Function.mem_conjStabilizer_iff.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x', (GeneralLinearGroup.reflectedTranspose n x').unop = x :=
    ⟨_, GeneralLinearGroup.unop_reflectedTranspose_unop_reflectedTranspose x⟩
  have h : (GeneralLinearGroup.reflectedTranspose n g).unop *
      (GeneralLinearGroup.reflectedTranspose n x).unop *
        ((GeneralLinearGroup.reflectedTranspose n g).unop)⁻¹ =
      (GeneralLinearGroup.reflectedTranspose n (g⁻¹ * x * g)).unop := by
    simp only [map_mul, map_inv, unop_mul, unop_inv, mul_assoc]
  have hfx : I.standardFormValue κ (g⁻¹ * x * g) = I.standardFormValue κ x := by
    simpa using Function.map_conj_of_mem_conjStabilizer (inv_mem hg) x
  rw [h, standardFormValue_reflectedTranspose κ hrel hconj hrot htr,
    standardFormValue_reflectedTranspose κ hrel hconj hrot htr]
  simp only [hfx]

end Group

end Ideal
