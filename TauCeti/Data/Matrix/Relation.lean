/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Matrices of relations

A relation `r : X → Y → Prop` has the `0`-`1` matrix `Matrix.ofRel R r`, whose entry in row `x`
and column `y` is `1` when `r x y` holds and `0` otherwise. For the graph of a partial injection
this is Mathlib's `PEquiv.toMatrix`, but here several elements may be related to the same one.
The incidence matrix `TauCeti.Design.incMatrix` of design theory is the same matrix for a relation
with a `DecidableRel` instance; `Matrix.ofRel` decides classically instead, so that it applies to
relations defined by pattern matching, which have no such instance, and `Matrix.ofRel_apply`
computes its entries with whatever decidability instance is found once the relation is unfolded.

Matrix operations become operations on relations: the transpose is the converse relation
(`Matrix.ofRel_transpose`), the product is the composite relation when at most one middle element
relates any two given ones (`Matrix.ofRel_mul`), and the sum of the matrices of disjoint relations
is the matrix of their union (`Matrix.ofRel_add`). For a partial injection `r`, the products of the
matrix with its transpose are the projections onto the domain and the range
(`Matrix.ofRel_mul_transpose_self` and `Matrix.ofRel_transpose_mul_self`).

Identities between matrices of relations thus become identities between relations, which is how
the homotopy equivalences of type `D` structures over the torus algebra are checked.
-/

public section

namespace Matrix

variable {R X Y Z : Type*}

section Basic

variable [Zero R] [One R]

open scoped Classical in
variable (R) in
/-- The `0`-`1` matrix of a relation `r`: the entry in row `x` and column `y` is `1` when `r x y`
holds and `0` otherwise. -/
noncomputable def ofRel (r : X → Y → Prop) : Matrix X Y R :=
  of fun x y ↦ if r x y then 1 else 0

@[simp]
theorem ofRel_apply (r : X → Y → Prop) (x : X) (y : Y) [Decidable (r x y)] :
    ofRel R r x y = if r x y then 1 else 0 := by
  by_cases h : r x y <;> simp [ofRel, h]

/-- The transpose of the matrix of a relation is the matrix of the converse relation. -/
@[simp]
theorem ofRel_transpose (r : X → Y → Prop) : (ofRel R r)ᵀ = ofRel R fun y x ↦ r x y :=
  (rfl)

theorem ofRel_congr {r s : X → Y → Prop} (h : ∀ x y, r x y ↔ s x y) : ofRel R r = ofRel R s := by
  rw [show r = s from funext₂ fun x y ↦ propext (h x y)]

theorem ofRel_eq_zero {r : X → Y → Prop} (h : ∀ x y, ¬r x y) : ofRel R r = 0 := by
  ext x y
  classical
  simp [h]

/-- The matrix of a relation equivalent to equality is the identity matrix. -/
theorem ofRel_eq_one [DecidableEq X] {r : X → X → Prop} (h : ∀ x y, r x y ↔ x = y) :
    ofRel R r = 1 := by
  ext x y
  by_cases hxy : x = y <;> simp [ofRel, h, hxy, Matrix.one_apply]

end Basic

section Semiring

variable [NonAssocSemiring R]

/-- The sum of the matrices of disjoint relations is the matrix of their union. -/
theorem ofRel_add {r s : X → Y → Prop} (h : ∀ x y, r x y → ¬s x y) :
    ofRel R r + ofRel R s = ofRel R fun x y ↦ r x y ∨ s x y := by
  ext x y
  classical
  by_cases hr : r x y <;> by_cases hs : s x y <;> simp_all

/-- The product of the matrices of two relations is the matrix of their composite, when at most
one middle element relates any two given ones. -/
theorem ofRel_mul [Fintype Y] {r : X → Y → Prop} {s : Y → Z → Prop}
    (h : ∀ x z y y', r x y → s y z → r x y' → s y' z → y = y') :
    ofRel R r * ofRel R s = ofRel R fun x z ↦ ∃ y, r x y ∧ s y z := by
  classical
  ext x z
  simp only [Matrix.mul_apply, ofRel_apply, ite_mul, one_mul, zero_mul, ← ite_and]
  split_ifs with hex
  · obtain ⟨y, hy⟩ := hex
    rw [Fintype.sum_eq_single y fun y' hy' ↦
        ite_eq_right fun hc ↦ hy' (h x z _ _ hc.1 hc.2 hy.1 hy.2),
      ite_eq_left hy]
  · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦ hex ⟨y, hy⟩

/-- The product of the matrices of two relations vanishes when no middle element relates any two
given ones. -/
theorem ofRel_mul_eq_zero [Fintype Y] {r : X → Y → Prop} {s : Y → Z → Prop}
    (h : ∀ x y z, r x y → ¬s y z) : ofRel R r * ofRel R s = 0 := by
  rw [ofRel_mul fun x z y _ hr hs _ _ ↦ (h x y z hr hs).elim]
  exact ofRel_eq_zero fun x z ⟨y, hr, hs⟩ ↦ h x y z hr hs

/-- The matrix of a partial injection times its transpose is the projection onto the domain. -/
theorem ofRel_mul_transpose_self [Fintype Y] {r : X → Y → Prop}
    (h₁ : ∀ x y y', r x y → r x y' → y = y') (h₂ : ∀ x x' y, r x y → r x' y → x = x') :
    ofRel R r * (ofRel R r)ᵀ = ofRel R fun x x' ↦ x = x' ∧ ∃ y, r x y := by
  rw [ofRel_transpose, ofRel_mul fun x _ y y' h _ h' _ ↦ h₁ x y y' h h']
  exact ofRel_congr fun x x' ↦ ⟨fun ⟨y, h, h'⟩ ↦ ⟨h₂ x x' y h h', y, h⟩,
    fun ⟨h, y, hy⟩ ↦ ⟨y, hy, h ▸ hy⟩⟩

/-- The transpose of the matrix of a partial injection times the matrix is the projection onto the
range. -/
theorem ofRel_transpose_mul_self [Fintype X] {r : X → Y → Prop}
    (h₁ : ∀ x y y', r x y → r x y' → y = y') (h₂ : ∀ x x' y, r x y → r x' y → x = x') :
    (ofRel R r)ᵀ * ofRel R r = ofRel R fun y y' ↦ y = y' ∧ ∃ x, r x y :=
  ofRel_mul_transpose_self (fun y x x' ↦ h₂ x x' y) fun y y' x ↦ h₁ x y y'

/-- The projections onto complementary subsets sum to the identity matrix. -/
theorem ofRel_eq_and_add_ofRel_eq_and_eq_one [DecidableEq X] {p q : X → Prop}
    (h : ∀ x, q x ↔ ¬p x) :
    (ofRel R fun x y ↦ x = y ∧ p x) + ofRel R (fun x y ↦ x = y ∧ q x) = 1 := by
  rw [ofRel_add fun x y hp hq ↦ (h x).1 hq.2 hp.2]
  exact ofRel_eq_one fun x y ↦ by grind

end Semiring

end Matrix
