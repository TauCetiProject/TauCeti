/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Idele.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Lattice

/-!
# Lattice families of an algebraic function field

A **lattice family** of `F / k` chooses at every place `P` a free rank-one submodule `Λ_P` of the
completion `F_P` over the completed valuation ring `𝒪̂_P`, equal to `𝒪̂_P` at all but finitely many
places. These are the local data of a line bundle on the regular projective curve of `F` together
with an identification of its generic stalk with `F`.

A free rank-one submodule of `F_P` is a power of the maximal ideal with a unique exponent, so
lattice families are the same thing as divisors: the divisor `D` corresponds to
`Λ_P(D) = 𝔪̂_P^(-D(P))`, the completion of the functions with `ord_P f ≥ -D(P)`. An idele `a`
gives the lattice family `(a_P · 𝒪̂_P)_P`, which is `Λ(-div a)`. The sign is the usual one: a pole
of `a` enlarges the lattice. Two ideles give the same lattice family exactly when they differ by a
unit idele, and every lattice family arises, so the ideles modulo the unit ideles are the lattice
families.

## Main declarations

* `TauCeti.LatticeFamily k F`: the lattice families of `F / k`.
* `TauCeti.LatticeFamily.ofDivisor` and `TauCeti.LatticeFamily.equivDivisor`: the lattice family
  of a divisor, and the resulting bijection `Div(F) ≃ LatticeFamily k F`.
* `TauCeti.LatticeFamily.ofIdele`: the lattice family `(a_P · 𝒪̂_P)_P` of an idele, with
  `TauCeti.LatticeFamily.ofIdele_eq_ofDivisor` identifying it as `Λ(-div a)`.
* `TauCeti.IdeleGroup.quotientUnitIdelesEquivLatticeFamily`: `J_F / U_F ≃ LatticeFamily k F`.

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
  /-- The lattice at every place is free over the completed valuation ring. -/
  free' (P : Place k F) : Module.Free P.completionPlace.integers (toFun P)
  /-- The lattice at every place has rank one. -/
  finrank_eq_one' (P : Place k F) : Module.finrank P.completionPlace.integers (toFun P) = 1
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

instance free (Λ : LatticeFamily k F) (P : Place k F) :
    Module.Free P.completionPlace.integers (Λ P) :=
  Λ.free' P

@[simp]
theorem finrank_eq_one (Λ : LatticeFamily k F) (P : Place k F) :
    Module.finrank P.completionPlace.integers (Λ P) = 1 :=
  Λ.finrank_eq_one' P

theorem eventually_eq_one (Λ : LatticeFamily k F) : ∀ᶠ P in cofinite, Λ P = 1 :=
  Λ.eventually_eq_one'

/-! ### Lattice families and divisors -/

/-- **The lattice family of a divisor** `D`, with `Λ_P(D) = 𝔪̂_P^(-D(P))`: the elements of `F_P`
that are zero or of order at least `-D(P)`. -/
def ofDivisor (D : Divisor k F) : LatticeFamily k F where
  toFun P := P.completionPlace.lattice (-D.coeff P)
  free' _ := inferInstance
  finrank_eq_one' _ := Place.finrank_lattice _ _
  eventually_eq_one' := by
    filter_upwards [D.support.finite_toSet.compl_mem_cofinite] with P hP
    have h : D.coeff P = 0 := by_contra fun h ↦ hP (WeilDivisor.mem_support_iff.mpr h)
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
    P.completionPlace.existsUnique_eq_lattice (Λ P) (Λ.finrank_eq_one P)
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

/-! ### Lattice families and ideles -/

/-- The span of a component of an idele, as the lattice of its order. -/
private theorem span_idele_eq_lattice (a : IdeleGroup k F) (P : Place k F) :
    Submodule.span P.completionPlace.integers {(a P : P.Completion)} =
      ofDivisor (-IdeleGroup.divisor a) P := by
  rw [ofDivisor_apply, WeilDivisor.coeff_neg, neg_neg, IdeleGroup.coeff_divisor,
    P.completionPlace.span_singleton_eq_lattice (a P).ne_zero]

/-- **The lattice family of an idele** `a`, with lattice `a_P · 𝒪̂_P` at `P`. -/
def ofIdele (a : IdeleGroup k F) : LatticeFamily k F where
  toFun P := Submodule.span P.completionPlace.integers {(a P : P.Completion)}
  free' P := span_idele_eq_lattice a P ▸ (ofDivisor (-IdeleGroup.divisor a)).free P
  finrank_eq_one' P := span_idele_eq_lattice a P ▸ finrank_eq_one _ P
  eventually_eq_one' := by
    simpa only [span_idele_eq_lattice] using eventually_eq_one _

@[simp]
theorem ofIdele_apply (a : IdeleGroup k F) (P : Place k F) :
    ofIdele a P = Submodule.span P.completionPlace.integers {(a P : P.Completion)} :=
  (rfl)

/-- **The lattice family of an idele is that of minus its divisor**: `a_P · 𝒪̂_P = Λ_P(-div a)`. -/
theorem ofIdele_eq_ofDivisor (a : IdeleGroup k F) :
    ofIdele a = ofDivisor (-IdeleGroup.divisor a) :=
  ext (span_idele_eq_lattice a)

/-- The lattice family of a principal idele is that of minus the principal divisor. -/
theorem ofIdele_unitEmbedding (hF : IsFunctionField k F) (z : Fˣ) :
    ofIdele (IdeleGroup.unitEmbedding hF z) = ofDivisor (-Divisor.principal hF z) := by
  rw [ofIdele_eq_ofDivisor, IdeleGroup.divisor_unitEmbedding]

/-- The idele with component `u` at `P` and `1` elsewhere has the lattice family of the divisor
`-ord_P(u) · P`. In particular the inverse of a prime element at `P` gives the lattice family of
the prime divisor `P`. -/
theorem ofIdele_mulSingle [DecidableEq (Place k F)] (P : Place k F) (u : P.Completionˣ) :
    ofIdele (RestrictedProduct.mulSingle
        (fun Q : Place k F ↦ Q.completionPlace.integers.unitGroup) P u) =
      ofDivisor (-P.completionPlace.ord (u : P.Completion) • WeilDivisor.ofPoint P) := by
  rw [ofIdele_eq_ofDivisor, IdeleGroup.divisor_mulSingle, neg_smul]

end LatticeFamily

namespace IdeleGroup

/-- **The ideles modulo the unit ideles are the lattice families**: the class of an idele `a`
corresponds to the family `(a_P · 𝒪̂_P)_P`. -/
def quotientUnitIdelesEquivLatticeFamily :
    IdeleGroup k F ⧸ unitIdeles k F ≃ LatticeFamily k F :=
  (quotientUnitIdelesEquiv k F).toEquiv.trans <|
    Multiplicative.toAdd.trans <| (Equiv.neg _).trans (LatticeFamily.equivDivisor k F)

variable {k F}

@[simp]
theorem quotientUnitIdelesEquivLatticeFamily_mk (a : IdeleGroup k F) :
    quotientUnitIdelesEquivLatticeFamily k F a = LatticeFamily.ofIdele a := by
  simp [quotientUnitIdelesEquivLatticeFamily, LatticeFamily.ofIdele_eq_ofDivisor]

end IdeleGroup

namespace LatticeFamily

variable {k F}

/-- Every lattice family is the lattice family of an idele. -/
theorem ofIdele_surjective : Function.Surjective (ofIdele : IdeleGroup k F → LatticeFamily k F) :=
  fun Λ ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
      ((IdeleGroup.quotientUnitIdelesEquivLatticeFamily k F).symm Λ)
    exact ⟨a, by rw [← IdeleGroup.quotientUnitIdelesEquivLatticeFamily_mk, ha,
      Equiv.apply_symm_apply]⟩

/-- Two ideles have the same lattice family exactly when they differ by a unit idele. -/
theorem ofIdele_eq_ofIdele_iff {a b : IdeleGroup k F} :
    ofIdele a = ofIdele b ↔ a⁻¹ * b ∈ IdeleGroup.unitIdeles k F := by
  rw [← IdeleGroup.quotientUnitIdelesEquivLatticeFamily_mk,
    ← IdeleGroup.quotientUnitIdelesEquivLatticeFamily_mk, Equiv.apply_eq_iff_eq, QuotientGroup.eq]

end LatticeFamily

end TauCeti
