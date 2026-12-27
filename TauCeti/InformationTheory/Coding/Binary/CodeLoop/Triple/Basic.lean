/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The triple maps of a code loop and triality

Let `θ` be a factor set of a binary linear code `C`, with code loop `P = CodeLoop θ`. Conway
obtains the subgroup `2 ^ {2 + 11 + 22} . (M₂₄ × S₃)` of the Monster as a quotient of a group of
permutations of the set `P × P × P` of triples of elements of the Parker loop, the code loop of
the extended binary Golay code. This file defines the generating permutations for an arbitrary
code loop and proves the relations among them. For `d` in the loop and an automorphism `f` of
the loop, they send a triple `(a, b, c)` to

* `tripleX d`: `(d * a * d⁻¹, d * b, c * d⁻¹)`,
* `tripleY d`: `(a * d⁻¹, d * b * d⁻¹, d * c)`,
* `tripleZ d`: `(d * a, b * d⁻¹, d * c * d⁻¹)`,
* `tripleAut f`: `(f a, f b, f c)`,
* `triality`: `(b, c, a)`,
* `tripleSwap`: `(a⁻¹, c⁻¹, b⁻¹)`.

Conjugation by `triality` permutes the three families `tripleX`, `tripleY` and `tripleZ`
cyclically, which is the triality symmetry of Conway's construction; `triality` has order three,
and `tripleSwap` has order two and inverts it. The loop is in general not associative, so
`d ↦ tripleX d` is a homomorphism only up to a diagonal automorphism: writing `A(d, e)` for the
associator form of the codewords below `d` and `e`, and `ν` for `tripleAut` of a diagonal
automorphism,

* `tripleX d * tripleX e = tripleX (d * e) * ν_{A(d, e)}`,
* `tripleAut f * tripleX d = tripleX (f d) * tripleAut f`,
* `tripleX d * tripleY e = tripleY e * tripleX d * (ν_{A(d, e)} * tripleZ (±1))`, with the sign
  `(-1) ^ (|d ∩ e| / 2)`,
* `tripleX d * tripleY d * tripleZ d = 1`,

together with the relations obtained from these by triality. By the first two relations the
diagonal extension of the code loop, Conway's group `Q_x` for the Parker loop, acts on the
triples, the element `(d, δ)` acting as `tripleX d * ν_δ`; this action is faithful
(`DiagonalExtension.tripleHom`, `DiagonalExtension.tripleHom_injective`).

The cited sources let maps act on the right and compose them accordingly. Here permutations
compose as functions, and `tripleX d`, `tripleY d`, `tripleZ d` and `triality` are the inverses of
the maps `x_d`, `y_d`, `z_d` and `τ` there: for instance `x_d` sends `(a, b, c)` to
`(d⁻¹ * a * d, d⁻¹ * b, c * d)` in Seysen's paper. The map `tripleSwap` is the involution `x_τ`,
and an automorphism acting on the right corresponds to its inverse acting on the left. Passing to
inverses turns the product of right operators into the composition of functions in the same
order, so the relations proved here are those of Theorem 3.1 of Seysen, in the same form.

## Main definitions

The following are in the namespace `TauCeti.BinaryCode.CodeLoop`.

* `tripleX`, `tripleY`, `tripleZ`: the permutations `x_d`, `y_d` and `z_d` of the triples.
* `tripleAut`: the action of the automorphisms of the loop on the triples, as a homomorphism.
* `triality`, `tripleSwap`: the permutations `τ` and `x_τ` of the triples.
* `DiagonalExtension.tripleHom`: the action of the diagonal extension of the code loop on the
  triples.

## Main results

The following are in the namespace `TauCeti.BinaryCode.CodeLoop`.

* `tripleX_mul_tripleX`, `tripleAut_mul_tripleX`: the relations among the maps `x_d` and the
  automorphisms.
* `tripleX_mul_tripleY`: the commutator of `x_d` and `y_e`.
* `tripleY_mul_tripleX`: the same relation solved for `y_e * x_d`, which brings a product of
  maps `x_d` and `y_e` into the order `x`, `y`, automorphism.
* `tripleX_mul_tripleY_mul_tripleZ`: the relation `x_d * y_d * z_d = 1`.
* `orderOf_triality`, `orderOf_tripleSwap`, `tripleSwap_mul_triality`: the relations between
  `τ` and `x_τ`.
* `tripleX_mul_triality`, `tripleY_mul_triality`, `tripleZ_mul_triality`: triality permutes the
  three families cyclically.
* `commute_tripleX_tripleSwap`, `tripleSwap_mul_tripleY`, `tripleSwap_mul_tripleZ`: the map `x_τ`
  commutes with the maps `x_d` and exchanges the maps `y_d` and `z_d`.
* `commute_tripleAut_triality`, `commute_tripleAut_tripleSwap`: the automorphisms of the loop
  commute with `τ` and `x_τ`.
* `DiagonalExtension.tripleHom_injective`: the diagonal extension acts faithfully on the triples.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540, for the maps `x_d`, `y_d`, `z_d` on triples of elements of the Parker loop and
  the triality symmetry.
* M. Seysen, *A computer-friendly construction of the monster*, arXiv:2002.10921, Section 3, for
  the maps in the normalization used here, which differs from Conway's by signs, and for the
  relations among them (Theorem 3.1).
-/

public section

namespace TauCeti.BinaryCode

open Finset

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

namespace CodeLoop

variable {θ : LoopFactorSet C}

/-! ### The permutations of the triples -/

/-- The permutation `x_d` of the triples of elements of a code loop, for `d` in the loop: it
sends `(a, b, c)` to `(d * a * d⁻¹, d * b, c * d⁻¹)`. The map `d ↦ x_d` is multiplicative only up
to a diagonal automorphism: `x_d * x_e` is `x_{d * e}` times the diagonal automorphism of the
associator form. -/
def tripleX (d : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) where
  toFun t := (d * t.1 * d⁻¹, d * t.2.1, t.2.2 * d⁻¹)
  invFun t := (d⁻¹ * t.1 * d, d⁻¹ * t.2.1, t.2.2 * d)
  left_inv t := by
    simp [mul_mul_inv_eq_ofSign_mul, inv_mul_mul_eq_ofSign_mul, ofSign_mul_ofSign_mul,
      CharTwo.add_self_eq_zero]
  right_inv t := by
    simp [mul_mul_inv_eq_ofSign_mul, inv_mul_mul_eq_ofSign_mul, ofSign_mul_ofSign_mul,
      CharTwo.add_self_eq_zero]

@[simp]
theorem tripleX_apply (d a b c : CodeLoop θ) :
    tripleX d (a, b, c) = (d * a * d⁻¹, d * b, c * d⁻¹) := (rfl)

/-- The **triality** permutation `τ` of the triples of elements of a code loop: it sends
`(a, b, c)` to `(b, c, a)`. -/
def triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)

@[simp]
theorem triality_apply (a b c : CodeLoop θ) : triality (a, b, c) = (b, c, a) := (rfl)

@[simp]
theorem triality_inv_apply (a b c : CodeLoop θ) : triality⁻¹ (a, b, c) = (c, a, b) := (rfl)

/-- The permutation `y_d` of the triples of elements of a code loop, for `d` in the loop: it
sends `(a, b, c)` to `(a * d⁻¹, d * b * d⁻¹, d * c)`. It is the conjugate of `x_d` by the inverse
of the triality. -/
def tripleY (d : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  triality⁻¹ * tripleX d * triality

@[simp]
theorem tripleY_apply (d a b c : CodeLoop θ) :
    tripleY d (a, b, c) = (a * d⁻¹, d * b * d⁻¹, d * c) := (rfl)

/-- The permutation `z_d` of the triples of elements of a code loop, for `d` in the loop: it
sends `(a, b, c)` to `(d * a, b * d⁻¹, d * c * d⁻¹)`. It is the conjugate of `x_d` by the
triality. -/
def tripleZ (d : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  triality * tripleX d * triality⁻¹

@[simp]
theorem tripleZ_apply (d a b c : CodeLoop θ) :
    tripleZ d (a, b, c) = (d * a, b * d⁻¹, d * c * d⁻¹) := (rfl)

/-- The action of the automorphisms of a code loop on the triples of its elements: the
automorphism `f` sends `(a, b, c)` to `(f a, f b, f c)`. -/
def tripleAut : MulAut (CodeLoop θ) →* Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) where
  toFun f := (MulAut.toPerm _ f).prodCongr ((MulAut.toPerm _ f).prodCongr (MulAut.toPerm _ f))
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem tripleAut_apply (f : MulAut (CodeLoop θ)) (a b c : CodeLoop θ) :
    tripleAut f (a, b, c) = (f a, f b, f c) := (rfl)

/-- The permutation `x_τ` of the triples of elements of a code loop: it sends `(a, b, c)` to
`(a⁻¹, c⁻¹, b⁻¹)`. -/
def tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  (Equiv.inv _).prodCongr ((Equiv.prodComm _ _).trans ((Equiv.inv _).prodCongr (Equiv.inv _)))

@[simp]
theorem tripleSwap_apply (a b c : CodeLoop θ) : tripleSwap (a, b, c) = (a⁻¹, c⁻¹, b⁻¹) := (rfl)

/-! ### Triality -/

/-- The triality has order dividing three. -/
theorem triality_pow_three :
    (triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) ^ 3 = 1 :=
  Equiv.ext fun _ ↦ rfl

/-- The triality is not the identity: it moves the triple `(1, 1, -1)`. -/
theorem triality_ne_one : (triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) ≠ 1 :=
  fun h ↦ by simpa using congrArg (fun t ↦ t.2.2.sign) (Equiv.congr_fun h (1, 1, ofSign 1))

/-- **The triality has order three.** -/
theorem orderOf_triality :
    orderOf (triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) = 3 :=
  orderOf_eq_prime triality_pow_three triality_ne_one

/-- The inverse of the triality is its square. -/
theorem triality_inv :
    (triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))⁻¹ = triality ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', triality_pow_three])

/-- The permutation `x_τ` of the triples is an involution. -/
@[simp]
theorem tripleSwap_mul_tripleSwap :
    (tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) * tripleSwap = 1 := by
  ext ⟨a, b, c⟩ : 1
  simp

/-- The permutation `x_τ` of the triples is its own inverse. -/
@[simp]
theorem tripleSwap_inv :
    (tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))⁻¹ = tripleSwap :=
  inv_eq_of_mul_eq_one_right tripleSwap_mul_tripleSwap

/-- The permutation `x_τ` is not the identity: it moves the triple `(1, -1, 1)`. -/
theorem tripleSwap_ne_one :
    (tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) ≠ 1 :=
  fun h ↦ by simpa using congrArg (fun t ↦ t.2.2.sign) (Equiv.congr_fun h (1, ofSign 1, 1))

/-- The permutation `x_τ` of the triples has order two. -/
theorem orderOf_tripleSwap :
    orderOf (tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) = 2 :=
  orderOf_eq_prime (by rw [sq, tripleSwap_mul_tripleSwap]) tripleSwap_ne_one

/-- **The relation `x_τ * τ = τ⁻¹ * x_τ`**: the permutation `x_τ` of the triples inverts the
triality. -/
theorem tripleSwap_mul_triality :
    (tripleSwap : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) * triality =
      triality⁻¹ * tripleSwap :=
  Equiv.ext fun _ ↦ rfl

/-- **The relation `τ⁻¹ * x_τ * τ⁻¹ = x_τ`** on the triples of a code loop. -/
theorem triality_inv_mul_tripleSwap_mul_triality_inv :
    (triality : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))⁻¹ * tripleSwap * triality⁻¹ =
      tripleSwap := by
  rw [← tripleSwap_mul_triality, mul_inv_cancel_right]

/-- The automorphisms of a code loop commute with the triality. -/
theorem commute_tripleAut_triality (f : MulAut (CodeLoop θ)) : Commute (tripleAut f) triality :=
  Equiv.ext fun _ ↦ rfl

/-- The automorphisms of a code loop commute with the permutation `x_τ` of the triples. -/
theorem commute_tripleAut_tripleSwap (f : MulAut (CodeLoop θ)) :
    Commute (tripleAut f) tripleSwap :=
  Equiv.ext fun ⟨a, b, c⟩ ↦ by simp

/-- **Triality**, the relation `x_d * τ = τ * y_d`. -/
theorem tripleX_mul_triality (d : CodeLoop θ) : tripleX d * triality = triality * tripleY d :=
  Equiv.ext fun _ ↦ rfl

/-- **Triality**, the relation `y_d * τ = τ * z_d`. -/
theorem tripleY_mul_triality (d : CodeLoop θ) : tripleY d * triality = triality * tripleZ d :=
  Equiv.ext fun _ ↦ rfl

/-- **Triality**, the relation `z_d * τ = τ * x_d`. -/
theorem tripleZ_mul_triality (d : CodeLoop θ) : tripleZ d * triality = triality * tripleX d :=
  Equiv.ext fun _ ↦ rfl

/-- Conjugation by the inverse of the triality carries `x_d` to `y_d`. -/
theorem conj_triality_inv_tripleX (d : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleX d) = tripleY d :=
  Equiv.ext fun _ ↦ rfl

/-- Conjugation by the inverse of the triality carries `y_d` to `z_d`. -/
theorem conj_triality_inv_tripleY (d : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleY d) = tripleZ d :=
  Equiv.ext fun _ ↦ rfl

/-- Conjugation by the inverse of the triality carries `z_d` to `x_d`. -/
theorem conj_triality_inv_tripleZ (d : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleZ d) = tripleX d :=
  Equiv.ext fun _ ↦ rfl

/-- Conjugation by the inverse of the triality fixes the automorphisms of the code loop. -/
theorem conj_triality_inv_tripleAut (f : MulAut (CodeLoop θ)) :
    MulAut.conj triality⁻¹ (tripleAut f) = tripleAut f :=
  Equiv.ext fun _ ↦ rfl

/-! ### The signs -/

/-- The permutation `x_{±1}` of a sign of the code loop multiplies the second and the third
component of a triple by that sign. -/
theorem tripleX_ofSign_apply (s : ZMod 2) (a b c : CodeLoop θ) :
    tripleX (ofSign s) (a, b, c) = (a, ofSign s * b, ofSign s * c) := by
  simp only [tripleX_apply, inv_ofSign, ← ofSign_mul_comm, ofSign_mul_ofSign_mul,
    CharTwo.add_self_eq_zero, ofSign_zero, one_mul]

/-- The permutation `y_{±1}` of a sign of the code loop multiplies the first and the third
component of a triple by that sign. -/
theorem tripleY_ofSign_apply (s : ZMod 2) (a b c : CodeLoop θ) :
    tripleY (ofSign s) (a, b, c) = (ofSign s * a, b, ofSign s * c) := by
  simp only [tripleY, Equiv.Perm.mul_apply, triality_apply, tripleX_ofSign_apply,
    triality_inv_apply]

/-- The permutation `z_{±1}` of a sign of the code loop multiplies the first and the second
component of a triple by that sign. -/
theorem tripleZ_ofSign_apply (s : ZMod 2) (a b c : CodeLoop θ) :
    tripleZ (ofSign s) (a, b, c) = (ofSign s * a, ofSign s * b, c) := by
  simp only [tripleZ, Equiv.Perm.mul_apply, triality_apply, tripleX_ofSign_apply,
    triality_inv_apply]

/-- The permutation `z_{±1}` of a sign of the code loop is the product of the permutations
`x_{±1}` and `y_{±1}` of that sign. -/
theorem tripleZ_ofSign (s : ZMod 2) :
    tripleZ (ofSign s : CodeLoop θ) = tripleX (ofSign s) * tripleY (ofSign s) := by
  ext ⟨a, b, c⟩ : 1
  simp only [tripleZ_ofSign_apply, Equiv.Perm.mul_apply, tripleY_ofSign_apply,
    tripleX_ofSign_apply, ofSign_mul_ofSign_mul, CharTwo.add_self_eq_zero, ofSign_zero, one_mul]

/-- The permutation `x_{±1}` of a sign of the code loop commutes with every permutation `y_e`. -/
theorem commute_tripleY_tripleX_ofSign (e : CodeLoop θ) (s : ZMod 2) :
    Commute (tripleY e) (tripleX (ofSign s)) :=
  Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp only [Equiv.Perm.mul_apply, tripleX_ofSign_apply, tripleY_apply, mul_ofSign_mul,
      ofSign_mul_mul]

/-! ### Products of the maps of one family -/

/-- **Conway's relation `x_d * x_e = x_{d * e} * ν_{A(d, e)}`** on the triples of a code loop:
the permutations `x_d` multiply as in the code loop, up to the diagonal automorphism of the
associator form of the codewords below `d` and `e`. -/
theorem tripleX_mul_tripleX (d e : CodeLoop θ) :
    tripleX d * tripleX e =
      tripleX (d * e) * tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  ext ⟨a, b, c⟩ : 1
  simp only [Equiv.Perm.mul_apply, tripleX_apply, tripleAut_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- Both sides are `a` up to a sign, and the signs agree by polarization of the commutator.
    simp only [mul_mul_inv_eq_ofSign_mul, diagonalAut_apply_eq_ofSign_mul, mul_word, ofSign_word,
      zero_add, toAdd_ofAdd, ofSign_mul_ofSign_mul, ← θ.apply_add_apply_swap]
    rw [θ.apply_add_add_apply_add_swap]
    congr 2
    grind
  · simp only [diagonalAut_apply_eq_ofSign_mul, toAdd_ofAdd, mul_ofSign_mul,
      mul_mul_eq_ofSign_mul d e b, ofSign_mul_ofSign_mul, associatorForm_apply,
      CharTwo.add_self_eq_zero, ofSign_zero, one_mul]
  · simp only [diagonalAut_apply_eq_ofSign_mul, toAdd_ofAdd, ofSign_mul_mul,
      mul_mul_eq_ofSign_mul c, CodeLoop.mul_inv_rev, inv_word]
    rw [← associatorForm_apply, associatorForm_apply_swap]

/-- **The relation `ν_f * x_d = x_{f d} * ν_f`** on the triples of a code loop, for an
automorphism `f` of the loop. -/
theorem tripleAut_mul_tripleX (f : MulAut (CodeLoop θ)) (d : CodeLoop θ) :
    tripleAut f * tripleX d = tripleX (f d) * tripleAut f := by
  ext ⟨a, b, c⟩ : 1
  simp

@[simp]
theorem tripleX_one : tripleX (1 : CodeLoop θ) = 1 := by
  ext ⟨a, b, c⟩ : 1
  simp

@[simp]
theorem tripleY_one : tripleY (1 : CodeLoop θ) = 1 := by
  simpa only [map_one, conj_triality_inv_tripleX] using
    congrArg (MulAut.conj triality⁻¹) (tripleX_one (θ := θ))

@[simp]
theorem tripleZ_one : tripleZ (1 : CodeLoop θ) = 1 := by
  simpa only [map_one, conj_triality_inv_tripleY] using
    congrArg (MulAut.conj triality⁻¹) (tripleY_one (θ := θ))

/-- The inverse of the permutation `x_d` is the permutation of the inverse of `d`. -/
@[simp]
theorem tripleX_inv (d : CodeLoop θ) : (tripleX d)⁻¹ = tripleX d⁻¹ := by
  ext ⟨a, b, c⟩ : 1
  simp [tripleX, Equiv.Perm.inv_def]

/-- The inverse of the permutation `y_d` is the permutation of the inverse of `d`. -/
@[simp]
theorem tripleY_inv (d : CodeLoop θ) : (tripleY d)⁻¹ = tripleY d⁻¹ := by
  simpa only [MulEquiv.map_inv, conj_triality_inv_tripleX] using
    congrArg (MulAut.conj triality⁻¹) (tripleX_inv d)

/-- The inverse of the permutation `z_d` is the permutation of the inverse of `d`. -/
@[simp]
theorem tripleZ_inv (d : CodeLoop θ) : (tripleZ d)⁻¹ = tripleZ d⁻¹ := by
  simpa only [MulEquiv.map_inv, conj_triality_inv_tripleY] using
    congrArg (MulAut.conj triality⁻¹) (tripleY_inv d)

/-- Distinct elements of a code loop give distinct permutations `x_d` of the triples. -/
theorem tripleX_injective :
    Function.Injective (tripleX : CodeLoop θ → Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) :=
  fun d e h ↦ by simpa using congrArg (fun t ↦ t.2.1) (Equiv.congr_fun h (1, 1, 1))

/-- The automorphisms of a code loop act faithfully on the triples of its elements. -/
theorem tripleAut_injective :
    Function.Injective
      (tripleAut : MulAut (CodeLoop θ) → Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) :=
  fun f g h ↦ MulEquiv.ext fun x ↦ by
    simpa using congrArg Prod.fst (Equiv.congr_fun h (x, 1, 1))

/-- The relation `y_d * y_e = y_{d * e} * ν_{A(d, e)}` on the triples of a code loop, obtained
from the relation for the maps `x_d` by triality. -/
theorem tripleY_mul_tripleY (d e : CodeLoop θ) :
    tripleY d * tripleY e =
      tripleY (d * e) * tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  simpa only [map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleX_mul_tripleX d e)

/-- The relation `z_d * z_e = z_{d * e} * ν_{A(d, e)}` on the triples of a code loop, obtained
from the relation for the maps `x_d` by triality. -/
theorem tripleZ_mul_tripleZ (d e : CodeLoop θ) :
    tripleZ d * tripleZ e =
      tripleZ (d * e) * tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  simpa only [map_mul, conj_triality_inv_tripleY, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleY_mul_tripleY d e)

/-- Multiplying `d` by a sign multiplies `x_d` by the permutation `x_{±1}` of that sign. -/
theorem tripleX_mul_ofSign (d : CodeLoop θ) (s : ZMod 2) :
    tripleX (d * ofSign s) = tripleX d * tripleX (ofSign s) := by
  simp [tripleX_mul_tripleX]

/-- Multiplying `d` by a sign multiplies `y_d` by the permutation `y_{±1}` of that sign. -/
theorem tripleY_mul_ofSign (d : CodeLoop θ) (s : ZMod 2) :
    tripleY (d * ofSign s) = tripleY d * tripleY (ofSign s) := by
  simp [tripleY_mul_tripleY]

/-- Multiplying `d` by a sign multiplies `z_d` by the permutation `z_{±1}` of that sign. -/
theorem tripleZ_mul_ofSign (d : CodeLoop θ) (s : ZMod 2) :
    tripleZ (d * ofSign s) = tripleZ d * tripleZ (ofSign s) := by
  simp [tripleZ_mul_tripleZ]

/-- The relation `ν_f * y_d = y_{f d} * ν_f` on the triples of a code loop, for an automorphism
`f` of the loop. -/
theorem tripleAut_mul_tripleY (f : MulAut (CodeLoop θ)) (d : CodeLoop θ) :
    tripleAut f * tripleY d = tripleY (f d) * tripleAut f := by
  simpa only [map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleAut_mul_tripleX f d)

/-- The relation `ν_f * z_d = z_{f d} * ν_f` on the triples of a code loop, for an automorphism
`f` of the loop. -/
theorem tripleAut_mul_tripleZ (f : MulAut (CodeLoop θ)) (d : CodeLoop θ) :
    tripleAut f * tripleZ d = tripleZ (f d) * tripleAut f := by
  simpa only [map_mul, conj_triality_inv_tripleY, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleAut_mul_tripleY f d)

/-! ### Relations between the three families -/

/-- **Conway's relation `x_d * y_d * z_d = 1`** on the triples of a code loop. -/
theorem tripleX_mul_tripleY_mul_tripleZ (d : CodeLoop θ) :
    tripleX d * tripleY d * tripleZ d = 1 := by
  ext ⟨a, b, c⟩ : 1
  simp only [Equiv.Perm.mul_apply, tripleX_apply, tripleY_apply, tripleZ_apply,
    Equiv.Perm.one_apply, ← flexible_inv, mul_mul_inv_eq_ofSign_mul, ofSign_mul_mul,
    mul_ofSign_mul, ofSign_mul_ofSign_mul, CharTwo.add_self_eq_zero, ofSign_zero, one_mul]

/-- The permutation `z_d` in terms of the other two families: `z_d = y_{d⁻¹} * x_{d⁻¹}`, by the
relation `x_d * y_d * z_d = 1`. -/
theorem tripleZ_eq_tripleY_inv_mul_tripleX_inv (d : CodeLoop θ) :
    tripleZ d = tripleY d⁻¹ * tripleX d⁻¹ := by
  rw [eq_inv_of_mul_eq_one_right (tripleX_mul_tripleY_mul_tripleZ d), mul_inv_rev, tripleX_inv,
    tripleY_inv]

/-- **Conway's commutator relation `[x_d, y_e] = ν_{A(d, e)} * z_{±1}`** on the triples of a code
loop, in the form `x_d * y_e = y_e * x_d * (ν_{A(d, e)} * z_{±1})`: here `A` is the associator
form of the codewords below `d` and `e`, and the sign is `(-1) ^ (|d ∩ e| / 2)`. -/
theorem tripleX_mul_tripleY (d e : CodeLoop θ) :
    tripleX d * tripleY e = tripleY e * tripleX d *
      (tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) *
        tripleZ (ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2))) := by
  ext ⟨a, b, c⟩ : 1
  simp only [Equiv.Perm.mul_apply, tripleX_apply, tripleY_apply, tripleZ_ofSign_apply,
    tripleAut_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- Both sides are `a * e⁻¹` up to a sign; the signs agree by polarization of the commutator.
    simp only [mul_mul_inv_eq_ofSign_mul, diagonalAut_apply_eq_ofSign_mul, mul_word, inv_word,
      ofSign_word, zero_add, toAdd_ofAdd, ofSign_mul_ofSign_mul, ofSign_mul_mul,
      ← θ.apply_add_apply_swap]
    have h := θ.apply_add_add_apply_add_swap a.word e.word d.word
    rw [associatorForm_apply_swap] at h
    congr 2
    grind
  · -- Both sides are `d * b` up to a sign.
    simp only [mul_mul_inv_eq_ofSign_mul, diagonalAut_apply_eq_ofSign_mul, mul_word, ofSign_word,
      zero_add, toAdd_ofAdd, ofSign_mul_ofSign_mul, ← θ.apply_add_apply_swap]
    rw [mul_ofSign_mul, mul_ofSign_mul, ofSign_mul_ofSign_mul]
    have h := θ.apply_add_add_apply_add_swap d.word b.word e.word
    rw [associatorForm_apply_right_comm] at h
    congr 2
    grind
  · simp only [diagonalAut_apply_eq_ofSign_mul, toAdd_ofAdd, ofSign_mul_mul, mul_ofSign_mul,
      mul_mul_eq_ofSign_mul e c, inv_word]
    rw [← associatorForm_apply, associatorForm_apply_swap, associatorForm_apply_right_comm]

/-- The commutator relation `[y_d, z_e] = ν_{A(d, e)} * x_{±1}` on the triples of a code loop,
with the sign `(-1) ^ (|d ∩ e| / 2)`, obtained from the relation for `x_d` and `y_e` by
triality. -/
theorem tripleY_mul_tripleZ (d e : CodeLoop θ) :
    tripleY d * tripleZ e = tripleZ e * tripleY d *
      (tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) *
        tripleX (ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2))) := by
  simpa only [map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleY,
    conj_triality_inv_tripleZ, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleX_mul_tripleY d e)

/-- The commutator relation `[z_d, x_e] = ν_{A(d, e)} * y_{±1}` on the triples of a code loop,
with the sign `(-1) ^ (|d ∩ e| / 2)`, obtained from the relation for `x_d` and `y_e` by
triality. -/
theorem tripleZ_mul_tripleX (d e : CodeLoop θ) :
    tripleZ d * tripleX e = tripleX e * tripleZ d *
      (tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) *
        tripleY (ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2))) := by
  simpa only [map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleY,
    conj_triality_inv_tripleZ, conj_triality_inv_tripleAut] using
    congrArg (MulAut.conj triality⁻¹) (tripleY_mul_tripleZ d e)

/-- **The relation `y_e * x_d = x_{±d} * y_{±e} * ν_{A(d, e)}`** on the triples of a code loop,
with the common sign `(-1) ^ (|d ∩ e| / 2)`: Conway's commutator relation for `x_d` and `y_e`,
solved for the product in the other order. It brings a product of maps `x_d` and `y_e` into the
order `x`, `y`, automorphism. -/
theorem tripleY_mul_tripleX (e d : CodeLoop θ) :
    tripleY e * tripleX d =
      tripleX (d * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleY (e * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  have h := eq_mul_inv_of_mul_eq (tripleX_mul_tripleY d e).symm
  -- The inverse of `ν_{A(d, e)} * z_{±1}` is `y_{±1} * x_{±1} * ν_{A(d, e)}`.
  simp only [tripleZ_ofSign, mul_inv_rev, tripleX_inv, tripleY_inv, inv_ofSign, ← map_inv,
    ← ofAdd_neg, ZModModule.neg_eq_self] at h
  rw [h, tripleX_mul_ofSign, tripleY_mul_ofSign]
  simp only [mul_assoc, (commute_tripleY_tripleX_ofSign _ _).left_comm]

/-- The relation `z_e * y_d = y_{±d} * z_{±e} * ν_{A(d, e)}` on the triples of a code loop, with
the common sign `(-1) ^ (|d ∩ e| / 2)`, obtained from the relation for `y_e` and `x_d` by
triality. -/
theorem tripleZ_mul_tripleY (e d : CodeLoop θ) :
    tripleZ e * tripleY d =
      tripleY (d * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleZ (e * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  simpa only [map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleY,
    conj_triality_inv_tripleAut] using congrArg (MulAut.conj triality⁻¹) (tripleY_mul_tripleX e d)

/-- The relation `x_e * z_d = z_{±d} * x_{±e} * ν_{A(d, e)}` on the triples of a code loop, with
the common sign `(-1) ^ (|d ∩ e| / 2)`, obtained from the relation for `y_e` and `x_d` by
triality. -/
theorem tripleX_mul_tripleZ (e d : CodeLoop θ) :
    tripleX e * tripleZ d =
      tripleZ (d * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleX (e * ofSign ((#{i | (d.word : ι → ZMod 2) i ≠ 0 ∧ (e.word : ι → ZMod 2) i ≠ 0} / 2 :
          ℕ) : ZMod 2)) *
        tripleAut (diagonalAut θ (.ofAdd (associatorForm C d.word e.word))) := by
  simpa only [map_mul, conj_triality_inv_tripleY, conj_triality_inv_tripleZ,
    conj_triality_inv_tripleAut] using congrArg (MulAut.conj triality⁻¹) (tripleZ_mul_tripleY e d)

/-! ### The permutation `x_τ` and the three families -/

/-- **The relation `x_d * x_τ = x_τ * x_d`** on the triples of a code loop. -/
theorem commute_tripleX_tripleSwap (d : CodeLoop θ) : Commute (tripleX d) tripleSwap :=
  Equiv.ext fun ⟨a, b, c⟩ ↦ by simp [flexible_inv]

/-- **The relation `x_τ * y_d = z_d * x_τ`** on the triples of a code loop. -/
theorem tripleSwap_mul_tripleY (d : CodeLoop θ) :
    tripleSwap * tripleY d = tripleZ d * tripleSwap := by
  ext ⟨a, b, c⟩ : 1
  simp [flexible_inv]

/-- **The relation `x_τ * z_d = y_d * x_τ`** on the triples of a code loop. -/
theorem tripleSwap_mul_tripleZ (d : CodeLoop θ) :
    tripleSwap * tripleZ d = tripleY d * tripleSwap := by
  ext ⟨a, b, c⟩ : 1
  simp [flexible_inv]

end CodeLoop

namespace CodeLoop.DiagonalExtension

variable {θ : LoopFactorSet C}

/-! ### The diagonal extension acting on the triples -/

/-- The action of the diagonal extension of a code loop on the triples of elements of the loop:
the element `(d, δ)` acts as `x_d * ν_δ`, the permutation `x_d` after the diagonal automorphism of
the linear form `δ`. For the Parker loop this realizes Conway's group `Q_x` as a group of
permutations of the triples. -/
def tripleHom (θ : LoopFactorSet C) :
    DiagonalExtension θ →* Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) where
  toFun q := tripleX q.loop * tripleAut (diagonalAut θ (.ofAdd q.form))
  map_one' := by simp
  map_mul' q r := by
    have h₁ := tripleX_mul_tripleX q.loop (diagonalAut θ (.ofAdd q.form) r.loop)
    have h₂ := tripleAut_mul_tripleX (diagonalAut θ (.ofAdd q.form)) r.loop
    rw [word_diagonalAut_apply] at h₁
    simp only [mul_loop, mul_form, add_comm (q.form + r.form), ofAdd_add, map_mul]
    rw [← mul_assoc, ← h₁, mul_assoc, mul_assoc, ← mul_assoc (tripleX _) (tripleAut _), ← h₂]
    simp only [mul_assoc]

theorem tripleHom_apply (q : DiagonalExtension θ) :
    tripleHom θ q = tripleX q.loop * tripleAut (diagonalAut θ (.ofAdd q.form)) := (rfl)

/-- The element `x_d` of the diagonal extension acts on the triples as the permutation `x_d`. -/
@[simp]
theorem tripleHom_ofLoop (x : CodeLoop θ) : tripleHom θ (ofLoop x) = tripleX x := by
  simp [tripleHom_apply]

/-- The element `x_δ` of the diagonal extension acts on the triples as the diagonal automorphism
of `δ`. -/
@[simp]
theorem tripleHom_ofForm (χ : Multiplicative (Module.Dual (ZMod 2) C)) :
    tripleHom θ (ofForm θ χ) = tripleAut (diagonalAut θ χ) := by
  simp [tripleHom_apply]

/-- **The diagonal extension of a code loop acts faithfully on the triples** of elements of the
loop. -/
theorem tripleHom_injective : Function.Injective (tripleHom θ) := by
  refine (injective_iff_map_eq_one _).mpr fun q hq ↦ ?_
  -- The triple `(1, 1, 1)` is fixed, so the loop component is trivial,
  have h₁ : q.loop = 1 := by
    simpa [tripleHom_apply, -diagonalAut_apply] using
      congrArg (fun t ↦ t.2.1) (Equiv.congr_fun hq (1, 1, 1))
  -- and then the diagonal automorphism fixes the first component of every triple.
  have h₂ : diagonalAut θ (.ofAdd q.form) = 1 := by
    ext x : 1
    simpa [tripleHom_apply, h₁, -diagonalAut_apply] using
      congrArg Prod.fst (Equiv.congr_fun hq (x, 1, 1))
  ext : 1
  · exact h₁
  · exact congrArg Multiplicative.toAdd (diagonalAut_injective (h₂.trans (map_one _).symm))

end CodeLoop.DiagonalExtension

end TauCeti.BinaryCode
