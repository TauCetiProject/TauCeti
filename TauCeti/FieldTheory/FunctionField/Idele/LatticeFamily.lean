/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.LatticeFamily
public import TauCeti.FieldTheory.FunctionField.Idele.Basic

/-!
# Lattice families of ideles

An idele `a` of `F / k` gives the lattice family `(a_P · 𝒪̂_P)_P`, which is `Λ(-div a)` in the
notation of `TauCeti.LatticeFamily.ofDivisor`. The sign is the usual one: a pole of `a` enlarges the
lattice. Two ideles give the same lattice family exactly when they differ by a unit idele, and every
lattice family arises, so the ideles modulo the unit ideles are the lattice families.

## Main declarations

* `TauCeti.LatticeFamily.ofIdele`: the lattice family `(a_P · 𝒪̂_P)_P` of an idele, with
  `TauCeti.LatticeFamily.ofIdele_eq_ofDivisor` identifying it as `Λ(-div a)`.
* `TauCeti.IdeleGroup.quotientUnitIdelesEquivLatticeFamily`: `J_F / U_F ≃ LatticeFamily k F`.

## References

* A. Weil, *Basic Number Theory*, Chapter VI, §1.
-/

public section
noncomputable section

namespace TauCeti

open AlgebraicGeometry

namespace LatticeFamily

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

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
def quotientUnitIdelesEquivLatticeFamily (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IdeleGroup k F ⧸ unitIdeles k F ≃ LatticeFamily k F :=
  (quotientUnitIdelesEquiv k F).toEquiv.trans <|
    Multiplicative.toAdd.trans <| (Equiv.neg _).trans (LatticeFamily.equivDivisor k F)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

@[simp]
theorem quotientUnitIdelesEquivLatticeFamily_mk (a : IdeleGroup k F) :
    quotientUnitIdelesEquivLatticeFamily k F a = LatticeFamily.ofIdele a := by
  simp [quotientUnitIdelesEquivLatticeFamily, LatticeFamily.ofIdele_eq_ofDivisor]

@[simp]
theorem quotientUnitIdelesEquivLatticeFamily_symm_ofIdele (a : IdeleGroup k F) :
    (quotientUnitIdelesEquivLatticeFamily k F).symm (LatticeFamily.ofIdele a) = a := by
  rw [← quotientUnitIdelesEquivLatticeFamily_mk, Equiv.symm_apply_apply]

end IdeleGroup

namespace LatticeFamily

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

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
