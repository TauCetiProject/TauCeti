/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant
import TauCeti.RepresentationTheory.Irreducible.CyclicRestriction

/-!
# Cyclotomic and quadratic irreducibility tests

For odd `p`, the residual hypothesis in modularity lifting over `ℚ` can be tested over
`ℚ(√p*)` instead of `ℚ(ζₚ)`, where `p* = (-1)^((p-1)/2) p`. The two restrictions of a
rank-two representation are simultaneously absolutely irreducible. This does not require
nonsolvable image, or even a hypothesis on the coefficient characteristic.

The quadratic Gauss sum, through `TauCeti.Multiquadratic.mem_of_sq_eq_of_isFundamentalDiscr`,
puts the square root in the cyclotomic field. This realizes the index-two subgroup in
`Representation.isAbsolutelyIrreducible_comp_subtype_iff_of_isCyclic_quotient`.

## References

* L. V. Dieulefait and A. M. Pacetti, *A simplified proof of Serre's conjectures*,
  arXiv:2108.07577v2, Lemma 1.13 and the proof of Theorem 1.4.
-/

public section

open IntermediateField TauCeti.Multiquadratic

namespace Representation

/-- **Dieulefait–Pacetti, Lemma 1.13.** For an odd prime `p`, a two-dimensional representation
of `Gal(L/ℚ)` is absolutely irreducible over `ℚ(ζₚ)` exactly when it is absolutely irreducible
over `ℚ(√p*)`. Taking `L` to be an algebraic closure gives the absolute Galois group test. -/
theorem isAbsolutelyIrreducible_comp_fixingSubgroup_iff_of_oddPrimeDiscriminant
    {L k V : Type*} [Field L] [CharZero L] [IsGalois ℚ L] [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (L ≃ₐ[ℚ] L) V) (hV : Module.finrank k V = 2)
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {ζ x : L} (hζ : IsPrimitiveRoot ζ p)
    (hx : x ^ 2 = (oddPrimeDiscriminant p : L)) :
    IsAbsolutelyIrreducible (ρ.comp ℚ⟮ζ⟯.fixingSubgroup.subtype) ↔
      IsAbsolutelyIrreducible (ρ.comp ℚ⟮x⟯.fixingSubgroup.subtype) := by
  have hD := isPrimeDiscriminant_oddPrimeDiscriminant Fact.out hp
  have hle : ℚ⟮x⟯ ≤ ℚ⟮ζ⟯ := adjoin_simple_le_iff.mpr <|
    mem_of_sq_eq_of_isFundamentalDiscr (NeZero.pos p) hζ (mem_adjoin_simple_self ℚ ζ)
      hD.isFundamentalDiscr (by rw [oddPrimeDiscriminant_natAbs]) hx
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := (IsCyclotomicExtension.isGalois {p} ℚ ℚ⟮ζ⟯).to_normal
  have := IsCyclotomicExtension.isCyclic_aut (n := p) ℚ ℚ⟮ζ⟯
  let e := TauCeti.quotientFixingSubgroupEquiv ℚ L ℚ⟮ζ⟯
  have := isCyclic_of_injective e.toMulEquiv.toMonoidHom e.injective
  apply isAbsolutelyIrreducible_comp_subtype_iff_of_isCyclic_quotient ρ hV
    (fixingSubgroup_antitone hle)
  rw [← finrank_eq_fixingSubgroup_index]
  have hns := not_isSquare_primeDiscriminantRadicand_rat hD
  rw [primeDiscriminantRadicand_oddPrimeDiscriminant hp] at hns
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
    (by simpa using hx) hns

end Representation
