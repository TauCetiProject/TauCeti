/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Lattice

/-!
# Lattice families of an algebraic function field

A **lattice family** of `F / k` chooses at every place `P` a free rank-one submodule `Λ_P` of the
completion `F_P` over the completed valuation ring `𝒪̂_P`, equal to `𝒪̂_P` at all but finitely many
places. These are the local data of a line bundle on the regular projective curve of `F` together
with an identification of its generic stalk with `F`.

A free rank-one submodule of `F_P` is a power of the maximal ideal with a unique exponent, so
lattice families are the same thing as divisors: the divisor `D` corresponds to
`Λ_P(D) = 𝔪̂_P^(-D(P))`, the completion of the functions that are zero or of order at least
`-D(P)`.

## Main declarations

* `TauCeti.LatticeFamily k F`: the lattice families of `F / k`.
* `TauCeti.LatticeFamily.ofDivisor` and `TauCeti.LatticeFamily.equivDivisor`: the lattice family
  of a divisor, and the resulting bijection `Div(F) ≃ LatticeFamily k F`.

## References

* A. Weil, *Basic Number Theory*, Chapter VI, §1.
-/

public section
noncomputable section

namespace TauCeti

open AlgebraicGeometry Filter

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- A **lattice family** of `F / k`: a free rank-one `𝒪̂_P`-submodule of the completion `F_P` at
every place `P`, equal to `𝒪̂_P` at all but finitely many places. -/
structure LatticeFamily where
  /-- The lattice at a place. -/
  toFun (P : Place k F) : Submodule P.completionPlace.integers P.Completion
  /-- Each submodule is a full lattice, hence free of rank one over the valuation ring. -/
  isFullLattice' (P : Place k F) : (toFun P).IsFullLattice P.Completion
  /-- The lattice is the completed valuation ring at all but finitely many places. -/
  eventually_eq_one' : ∀ᶠ P in cofinite, toFun P = 1

namespace LatticeFamily

variable {k F}

instance : DFunLike (LatticeFamily k F) (Place k F)
    fun P ↦ Submodule P.completionPlace.integers P.Completion where
  coe := toFun
  coe_injective Λ Λ' h := by cases Λ; congr

@[ext]
theorem ext {Λ Λ' : LatticeFamily k F} (h : ∀ P, Λ P = Λ' P) : Λ = Λ' :=
  DFunLike.ext _ _ h

instance isFullLattice (Λ : LatticeFamily k F) (P : Place k F) :
    (Λ P).IsFullLattice P.Completion :=
  Λ.isFullLattice' P

instance free (Λ : LatticeFamily k F) (P : Place k F) :
    Module.Free P.completionPlace.integers (Λ P) :=
  Submodule.IsLattice.free P.Completion _

@[simp]
theorem finrank_eq_one (Λ : LatticeFamily k F) (P : Place k F) :
    Module.finrank P.completionPlace.integers (Λ P) = 1 := by
  rw [Submodule.IsFullLattice.finrank_eq P.Completion, Module.finrank_self]

theorem eventually_eq_one (Λ : LatticeFamily k F) : ∀ᶠ P in cofinite, Λ P = 1 :=
  Λ.eventually_eq_one'

/-! ### Lattice families and divisors -/

/-- **The lattice family of a divisor** `D`, with `Λ_P(D) = 𝔪̂_P^(-D(P))`: the elements of `F_P`
that are zero or of order at least `-D(P)`. -/
def ofDivisor (D : Divisor k F) : LatticeFamily k F where
  toFun P := P.completionPlace.lattice (-D.coeff P)
  isFullLattice' _ := inferInstance
  eventually_eq_one' := by
    filter_upwards [D.support.eventually_cofinite_notMem] with P hP
    have h : D.coeff P = 0 := Finsupp.notMem_support_iff.mp hP
    rw [h, neg_zero, Place.lattice_zero]

@[simp]
theorem ofDivisor_apply (D : Divisor k F) (P : Place k F) :
    ofDivisor D P = P.completionPlace.lattice (-D.coeff P) :=
  (rfl)

theorem ofDivisor_injective : Function.Injective (ofDivisor : Divisor k F → LatticeFamily k F) :=
  fun D E h ↦ WeilDivisor.ext fun P ↦ by simpa using DFunLike.congr_fun h P

theorem ofDivisor_surjective :
    Function.Surjective (ofDivisor : Divisor k F → LatticeFamily k F) := by
  intro Λ
  choose a ha _ using fun P : Place k F ↦
    P.completionPlace.existsUnique_eq_lattice (Λ P)
  have hfin : (Function.support fun P ↦ -a P).Finite := by
    refine (Filter.eventually_cofinite.mp Λ.eventually_eq_one).subset fun P hP h ↦ hP ?_
    rw [ha P, ← Place.lattice_zero, Place.lattice_inj] at h
    simp [h]
  refine ⟨Finsupp.ofSupportFinite _ hfin, ext fun P ↦ ?_⟩
  rw [ofDivisor_apply, ha P, WeilDivisor.coeff, Finsupp.ofSupportFinite_coe, neg_neg]

variable (k F) in
/-- **Divisors are lattice families**: `D ↦ (𝔪̂_P^(-D(P)))_P` is a bijection. -/
def equivDivisor : Divisor k F ≃ LatticeFamily k F :=
  Equiv.ofBijective ofDivisor ⟨ofDivisor_injective, ofDivisor_surjective⟩

@[simp]
theorem equivDivisor_apply (D : Divisor k F) : equivDivisor k F D = ofDivisor D :=
  (rfl)

@[simp]
theorem ofDivisor_equivDivisor_symm (Λ : LatticeFamily k F) :
    ofDivisor ((equivDivisor k F).symm Λ) = Λ :=
  (equivDivisor k F).apply_symm_apply Λ

@[simp]
theorem equivDivisor_symm_ofDivisor (D : Divisor k F) :
    (equivDivisor k F).symm (ofDivisor D) = D := by
  rw [← equivDivisor_apply, Equiv.symm_apply_apply]

end LatticeFamily

end TauCeti
