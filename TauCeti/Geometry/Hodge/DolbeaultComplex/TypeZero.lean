/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra

/-!
# Real Dolbeault complexes concentrated in type `(0, 0)`

A complex vector space `A` with a conjugation is a real Dolbeault complex all of whose vectors have
type `(0, 0)` and whose operators `∂` and `∂bar` vanish. If `A` has a commutative multiplication
which commutes with the conjugation, it is a real Dolbeault algebra. With `A = ℂ` this is the
algebra of differential forms on a point; an algebra without an identity, such as the polynomials
without constant term, gives a Dolbeault algebra without an identity.

Conversely the operators `∂`, `∂bar` and `d` of a real Dolbeault complex vanish as soon as it is
concentrated in type `(0, 0)`, since they raise the type.

## Main definitions

* `TauCeti.Hodge.typeZero`: the bigrading of a complex vector space by the single type `(0, 0)`.
* `TauCeti.Hodge.DolbeaultComplex.ofConjugation`: the real Dolbeault complex of a complex vector
  space with a conjugation.
* `TauCeti.Hodge.DolbeaultAlgebra.ofConjugation`: the real Dolbeault algebra of a commutative
  algebra with a multiplicative conjugation.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.del_eq_zero_of_concentrated`,
  `TauCeti.Hodge.DolbeaultComplex.delBar_eq_zero_of_concentrated` and
  `TauCeti.Hodge.DolbeaultComplex.d_eq_zero_of_concentrated`: the operators of a real Dolbeault
  complex concentrated in type `(0, 0)` vanish.
-/

public section

namespace TauCeti.Hodge

universe u

section TypeZero

variable (A : Type u) [AddCommGroup A] [Module ℂ A]

/-- The bigrading of a complex vector space in which every vector has type `(0, 0)`. -/
def typeZero (i : ℤ × ℤ) : Submodule ℂ A :=
  if i = 0 then ⊤ else ⊥

/-- Every vector has type `(0, 0)`. -/
@[simp]
theorem typeZero_zero : typeZero A 0 = ⊤ := by
  simp [typeZero]

/-- There are no nonzero vectors of type other than `(0, 0)`. -/
@[simp]
theorem typeZero_eq_bot {i : ℤ × ℤ} (hi : i ≠ 0) : typeZero A i = ⊥ := by
  simp [typeZero, hi]

variable {A} in
/-- A vector has type `i` if `i = (0, 0)` or the vector is zero. -/
@[simp]
theorem mem_typeZero_iff {i : ℤ × ℤ} {x : A} : x ∈ typeZero A i ↔ i = 0 ∨ x = 0 := by
  by_cases hi : i = 0 <;> simp [hi]

/-- The bigrading by the single type `(0, 0)` is an internal direct sum decomposition. -/
instance decompositionTypeZero : DirectSum.Decomposition (typeZero A) :=
  TauCeti.DirectSum.decompositionOfConcentrated (typeZero_zero A) fun _ ↦ typeZero_eq_bot A

end TypeZero

/-- Products of vectors of type `(0, 0)` have type `(0, 0)`. -/
instance gradedMulTypeZero (A : Type u) [NonUnitalNonAssocRing A] [Module ℂ A] :
    SetLike.GradedMul (typeZero A) where
  mul_mem {i j x y} hx hy := by
    rw [mem_typeZero_iff] at hx hy ⊢
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp
    · simp

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-- The real Dolbeault complex of a complex vector space with a conjugation: every vector has type
`(0, 0)`, and `∂` and `∂bar` vanish. -/
def ofConjugation (ω : Conjugation A) : DolbeaultComplex (typeZero A) where
  conj := ω
  conj_mem {r s x} hx := by
    rw [mem_typeZero_iff, Prod.mk_eq_zero] at hx ⊢
    exact hx.imp And.symm fun h ↦ by rw [h, map_zero]
  del := 0
  delBar := 0
  del_mem _ := zero_mem _
  delBar_mem _ := zero_mem _
  del_del _ := rfl
  delBar_delBar _ := rfl
  del_delBar_add_delBar_del _ := add_zero 0
  conj_del _ := map_zero _

/-- The conjugation of `TauCeti.Hodge.DolbeaultComplex.ofConjugation ω` is `ω`. -/
@[simp]
theorem ofConjugation_conj (ω : Conjugation A) : (ofConjugation ω).conj = ω :=
  (rfl)

section Concentrated

variable {𝒜 : ℤ × ℤ → Submodule ℂ A} [DirectSum.Decomposition 𝒜] (X : DolbeaultComplex 𝒜)
  (h : ∀ i, i ≠ 0 → 𝒜 i = ⊥)
include h

/-- The operator `∂` of a real Dolbeault complex concentrated in type `(0, 0)` vanishes. -/
theorem del_eq_zero_of_concentrated : X.del = 0 := by
  ext x
  have hx : x ∈ 𝒜 (0, 0) := TauCeti.DirectSum.eq_top_of_concentrated h ▸ Submodule.mem_top
  exact (Submodule.mem_bot ℂ).1 (h (0 + 1, 0) (by simp) ▸ X.del_mem hx)

/-- The operator `∂bar` of a real Dolbeault complex concentrated in type `(0, 0)` vanishes. -/
theorem delBar_eq_zero_of_concentrated : X.delBar = 0 := by
  ext x
  have hx : x ∈ 𝒜 (0, 0) := TauCeti.DirectSum.eq_top_of_concentrated h ▸ Submodule.mem_top
  exact (Submodule.mem_bot ℂ).1 (h (0, 0 + 1) (by simp) ▸ X.delBar_mem hx)

/-- The total differential of a real Dolbeault complex concentrated in type `(0, 0)` vanishes. -/
theorem d_eq_zero_of_concentrated : X.d = 0 := by
  ext x
  rw [d_apply, X.del_eq_zero_of_concentrated h, X.delBar_eq_zero_of_concentrated h]
  simp

end Concentrated

end DolbeaultComplex

namespace DolbeaultAlgebra

variable {A : Type u} [NonUnitalCommRing A] [Module ℂ A]

/-- The real Dolbeault algebra of a commutative algebra with a multiplicative conjugation: every
vector has type `(0, 0)`, and `∂` and `∂bar` vanish. No identity is required. -/
def ofConjugation (ω : Conjugation A)
    (hω : ∀ x y, ω.toEquiv (x * y) = ω.toEquiv x * ω.toEquiv y) :
    DolbeaultAlgebra (typeZero A) where
  toDolbeaultComplex := .ofConjugation ω
  conj_mul := hω
  del_mul _ _ := by simp [DolbeaultComplex.ofConjugation]
  mul_comm_of_mem {i j x y} hx hy := by
    rw [mem_typeZero_iff] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp [mul_comm]
    · simp

/-- The real Dolbeault complex underlying `TauCeti.Hodge.DolbeaultAlgebra.ofConjugation`. -/
@[simp]
theorem ofConjugation_toDolbeaultComplex (ω : Conjugation A)
    (hω : ∀ x y, ω.toEquiv (x * y) = ω.toEquiv x * ω.toEquiv y) :
    (ofConjugation ω hω).toDolbeaultComplex = .ofConjugation ω :=
  (rfl)

end DolbeaultAlgebra

end TauCeti.Hodge
