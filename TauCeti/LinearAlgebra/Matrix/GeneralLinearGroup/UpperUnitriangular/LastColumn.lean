/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter

/-!
# Splitting off the last column of an upper-unitriangular matrix

An upper-unitriangular matrix of size `n + 1` over a ring `R` is a left corner matrix
`L(v, y) = [[v, y], [0, 1]]` for a unique upper-unitriangular matrix `v` of size `n` and a unique
column `y`. This is the decomposition `Uₙ₊₁(R) = Rⁿ ⋊ Uₙ(R)` used for inductions on the size, for
instance to compute an integral over `Uₙ₊₁` as an iterated integral over the last column and `Uₙ`.

## Main definitions

* `TauCeti.UpperUnitriangularGroup.lastColumnEquiv`: the bijection `(v, y) ↦ L(v, y)` from
  `Uₙ(R) × Rⁿ` to `Uₙ₊₁(R)`.

## Main results

* `TauCeti.leftCornerGL_mem_upperUnitriangularGroup_iff`: `L(a, y)` is upper unitriangular exactly
  when `a` is.
* `TauCeti.UpperUnitriangularGroup.coe_lastColumnEquiv_symm_fst_apply`,
  `TauCeti.UpperUnitriangularGroup.lastColumnEquiv_symm_snd_apply`: the entries of `v` and `y` in
  terms of those of `L(v, y)`.
* `TauCeti.UpperUnitriangularGroup.lastColumnEquiv_mul_lastColumnEquiv`: the product formula.
* `TauCeti.UpperUnitriangularGroup.map_lastColumnEquiv`: compatibility with base change.
* `TauCeti.UpperUnitriangularGroup.adjacentChar_lastColumnEquiv`: an adjacent character of `Uₙ₊₂`
  is the product of an adjacent character of `Uₙ₊₁` and a character of the last column.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {n : ℕ}

/-- The left corner matrix `L(a, y)` is upper unitriangular exactly when `a` is. -/
@[simp]
theorem isUpperUnitriangular_leftCornerGL_iff {a : GL (Fin n) R} {y : Fin n → R} :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) R).IsUpperUnitriangular ↔
      (a : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular := by
  simp [isUpperUnitriangular_def, IsUpperTriangular, BlockTriangular, Fin.forall_fin_succ',
    (Fin.castSucc_lt_last _).not_gt]

/-- The left corner matrix `L(a, y)` lies in the upper-unitriangular group exactly when `a` does. -/
theorem leftCornerGL_mem_upperUnitriangularGroup_iff {a : GL (Fin n) R} {y : Fin n → R} :
    leftCornerGL a y ∈ upperUnitriangularGroup (Fin (n + 1)) R ↔
      a ∈ upperUnitriangularGroup (Fin n) R := by
  simp

namespace UpperUnitriangularGroup

/-- **Splitting off the last column**: an upper-unitriangular matrix of size `n + 1` is
`L(v, y) = [[v, y], [0, 1]]` for a unique upper-unitriangular `v` of size `n` and a unique
column `y`. -/
noncomputable def lastColumnEquiv : upperUnitriangularGroup (Fin n) R × (Fin n → R) ≃
    upperUnitriangularGroup (Fin (n + 1)) R :=
  .ofBijective (fun p ↦ ⟨leftCornerGL p.1 p.2,
    leftCornerGL_mem_upperUnitriangularGroup_iff.2 p.1.property⟩) <| by
    refine ⟨fun p q h ↦ ?_, fun u ↦ ?_⟩
    · have := leftCornerGL_inj.1 (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext this.1) this.2
    · obtain ⟨⟨a, y⟩, h⟩ := (mem_range_uncurry_leftCornerGL_iff (g := (u : GL _ R))).2 fun j ↦ by
        induction j using Fin.lastCases with
        | last => rw [one_apply_eq]; exact apply_diag u _
        | cast j =>
          rw [one_apply_ne (Fin.castSucc_ne_last j).symm]
          exact isUpperTriangular u (Fin.castSucc_lt_last j)
      have ha : a ∈ upperUnitriangularGroup (Fin n) R :=
        leftCornerGL_mem_upperUnitriangularGroup_iff.1
          (h ▸ u.property : Function.uncurry leftCornerGL (a, y) ∈ _)
      exact ⟨(⟨a, ha⟩, y), Subtype.ext h⟩

/-- The matrix of `lastColumnEquiv (v, y)` is `L(v, y)`. -/
@[simp]
theorem coe_lastColumnEquiv (p : upperUnitriangularGroup (Fin n) R × (Fin n → R)) :
    (lastColumnEquiv p : GL (Fin (n + 1)) R) = leftCornerGL p.1 p.2 :=
  (rfl)

/-- The block `v` of `u = L(v, y)` consists of the entries of `u` outside the last row and
column. -/
@[simp]
theorem coe_lastColumnEquiv_symm_fst_apply (u : upperUnitriangularGroup (Fin (n + 1)) R)
    (i j : Fin n) :
    (((lastColumnEquiv.symm u).1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
  obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
  simp

/-- The column `y` of `u = L(v, y)` consists of the entries of the last column of `u` above the
diagonal. -/
@[simp]
theorem lastColumnEquiv_symm_snd_apply (u : upperUnitriangularGroup (Fin (n + 1)) R) (i : Fin n) :
    (lastColumnEquiv.symm u).2 i =
      ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc
        (Fin.last n) := by
  obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
  simp

/-- The product of two upper-unitriangular matrices split along the last column:
`L(v, x) L(w, y) = L(v w, v y + x)`. -/
@[simp]
theorem lastColumnEquiv_mul_lastColumnEquiv
    (p q : upperUnitriangularGroup (Fin n) R × (Fin n → R)) :
    lastColumnEquiv p * lastColumnEquiv q =
      lastColumnEquiv (p.1 * q.1, ((p.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ q.2 + p.2) :=
  Subtype.ext (by simp)

/-- The identity matrix, split along the last column, is `L(1, 0)`. -/
@[simp]
theorem lastColumnEquiv_one :
    lastColumnEquiv ((1, 0) : upperUnitriangularGroup (Fin n) R × (Fin n → R)) = 1 :=
  Subtype.ext (by simp)

/-- The inverse of an upper-unitriangular matrix split along the last column:
`L(v, y)⁻¹ = L(v⁻¹, -v⁻¹ y)`. -/
@[simp]
theorem lastColumnEquiv_inv (p : upperUnitriangularGroup (Fin n) R × (Fin n → R)) :
    (lastColumnEquiv p)⁻¹ =
      lastColumnEquiv (p.1⁻¹, -((((p.1⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) *ᵥ p.2)) :=
  Subtype.ext (by simp)

/-- The block `v` of the inverse of `L(v, y)` is the inverse of `v`. -/
@[simp]
theorem lastColumnEquiv_symm_inv_fst (u : upperUnitriangularGroup (Fin (n + 1)) R) :
    (lastColumnEquiv.symm u⁻¹).1 = (lastColumnEquiv.symm u).1⁻¹ := by
  obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
  rw [lastColumnEquiv_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Splitting off the last column is compatible with base change: applying a ring homomorphism `f`
to the entries of `L(v, y)` gives `L(f v, f y)`. -/
@[simp]
theorem map_lastColumnEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : upperUnitriangularGroup (Fin n) R × (Fin n → R)) :
    map f (lastColumnEquiv p) = lastColumnEquiv (map f p.1, f ∘ p.2) :=
  Subtype.ext (by simp)

/-- The strict upper entries of `L(v, y)` are those of `v` and the entries of `y`. -/
theorem forall_upperUnitriangularEntries_lastColumnEquiv_iff {P : R → Prop}
    {p : upperUnitriangularGroup (Fin n) R × (Fin n → R)} :
    (∀ i, P (upperUnitriangularEntries (lastColumnEquiv p) i)) ↔
      (∀ i, P (upperUnitriangularEntries p.1 i)) ∧ ∀ i, P (p.2 i) := by
  simp [Fin.forall_fin_succ', Subtype.forall, Prod.forall, (Fin.castSucc_lt_last _).not_gt,
    Fin.castSucc_lt_last, forall_and, upperUnitriangularEntries_apply]

/-- The adjacent character `ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` at `L(v, y)` is its value at `v`, for the first
coefficients, times `ψ (aₙ yₙ)`, for the last entry `yₙ` of `y`. -/
theorem adjacentChar_lastColumnEquiv {M : Type*} [Monoid M] (ψ : AddChar R M)
    (a : Fin (n + 1) → R) (p : upperUnitriangularGroup (Fin (n + 1)) R × (Fin (n + 1) → R)) :
    adjacentChar ψ a (lastColumnEquiv p) =
      adjacentChar ψ (a ∘ Fin.castSucc) p.1 * ψ (a (Fin.last n) * p.2 (Fin.last n)) := by
  simp [adjacentChar_apply, Fin.sum_univ_castSucc, AddChar.map_add_eq_mul, ← Fin.castSucc_succ]

end UpperUnitriangularGroup

end TauCeti
