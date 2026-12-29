/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.RatFunc
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Smooth
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.Residue
import TauCeti.RingTheory.Smooth.Field

/-!
# The differential symbol and the residues of a rational function field

Let `k` be a field of characteristic `p`, let `π ∈ k[t]` be irreducible, and let
`∂_π : K_{n+1}ᴹ(k(t)) → K_nᴹ(k[t]/(π))` be the residue map. The differential symbol
`dlog {u₁, …, uₙ} = u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ` is compatible with residues
(`Valuation.kaehlerDeRhamMap_eq_dlog_milnorResidue`) over a base over which the valuation ring at
`π` is formally smooth, such as a perfect subfield of `k`. We deduce that `dlog (∂_π x) = 0` when
`dlog x = 0`. This allows an induction over the Bass–Tate sequence of `k(t)` in the proof of the
theorem of Bloch, Kato and Gabber.

## Main results

* `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero`: if `dlog x = 0` over `k(t)`, then
  `dlog (∂_π x) = 0` over `k[t]/(π)` for every irreducible polynomial `π`. The base ring `A` of the
  differentials may be any ring whose image in `k` lies in `k ^ p`, such as `ℤ` or a perfect
  subfield.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2, for the
  theorem.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Section III.7, Theorem 7.4 for the Bass–Tate sequence and Theorem 7.7.2
  for the theorem of Bloch, Kato and Gabber.
-/

public section

open KaehlerDifferential Polynomial TauCeti.Place

universe u

namespace TauCeti.MilnorK

variable {p : ℕ} [Fact p.Prime] {A : Type*} {k : Type u} [CommRing A] [Field k] [CharP k p]
  [Algebra A k]

/-- The case of `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero` where `A` is a perfect field. -/
private theorem dlog_perfectField_ratFuncResidue_eq_zero {K : Type*} [Field K] [PerfectField K]
    [Algebra K k] {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog K x = 0) :
    dlog K (ratFuncResidue k hi x) = 0 := by
  obtain ⟨_, _, _, -, he⟩ := exists_algebra_valuationSubring_adicOfIrreducible K hi
  let e : IsLocalRing.ResidueField (adicOfIrreducible hi).valuation.valuationSubring →ₐ[K]
      k[X] ⧸ Ideal.span {π} :=
    { (adicOfIrreducibleResidueFieldEquivQuotient hi).toRingHom with commutes' := he }
  have hv := ord_valuation_adicOfIrreducible_polyUnit_self hi
  rw [ratFuncResidue_eq_map_milnorResidue hi hv,
    show (adicOfIrreducibleResidueFieldEquivQuotient hi).toRingHom = e from
      (AlgHom.toRingHom_mk _ _).symm,
    ← map_dlog, Valuation.dlog_milnorResidue_eq_zero _ _ hv hx, map_zero]

/-- The case of `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero` where `k` contains a perfect
field `K`. -/
private theorem dlog_ratFuncResidue_eq_zero_of_perfectField (K : Type*) [Field K] [PerfectField K]
    [Algebra K k] (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog A x = 0) :
    dlog A (ratFuncResidue k hi x) = 0 := by
  have : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
  let _ : Field (k[X] ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  have : CharP (k[X] ⧸ Ideal.span {π}) p := charP_of_injective_algebraMap' k p
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap' k p
  have : CharP K p := (algebraMap K k).charP (algebraMap K k).injective p
  have hK := algebraMap_mem_fieldRange_frobenius_of_perfectRing p (R := K) (k := k)
  rw [dlog_eq_zero_iff_dlog_eq_zero (p := p) (B := K)
    (fun r ↦ RingHom.mem_range.2 <| RingHom.mem_fieldRange.1 <|
      algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem p _ (hA r))
    (fun r ↦ RingHom.mem_range.2 <| RingHom.mem_fieldRange.1 <|
      algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem p _ (hK r))] at hx ⊢
  exact dlog_perfectField_ratFuncResidue_eq_zero hi hx

/-- **The differential symbol and the residues of `k(t)`**: if the differential symbol of a class
`x` of `K_*ᴹ(k(t))` vanishes, so does that of its residue `∂_π x ∈ K_*ᴹ(k[t]/(π))` at every
irreducible polynomial `π`. The base ring `A` may be any ring whose image lies in `k ^ p`. -/
theorem dlog_ratFuncResidue_eq_zero (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog A x = 0) :
    dlog A (ratFuncResidue k hi x) = 0 :=
  let _ := ZMod.algebra k p
  dlog_ratFuncResidue_eq_zero_of_perfectField (ZMod p) hA hi hx

end TauCeti.MilnorK
