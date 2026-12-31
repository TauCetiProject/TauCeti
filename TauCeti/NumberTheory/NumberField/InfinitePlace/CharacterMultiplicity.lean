/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.RepresentationTheory.OfMulAction.CharEigenspace

/-!
# The multiplicity of a character in the permutation module of infinite places

Let `L/F` be a finite Galois extension of number fields, and let `χ` be a character of `Gal(L/F)`
with values in the units of a domain `k`. Call `χ` odd if, for each infinite place of `L` above a
real place of `F`, it is not trivial on the stabilizer. An odd character exists only if these places
of `L` are complex, so `L` is then totally complex.

The stabilizer of a place above a complex place of `F` is trivial. So the orbits of infinite places
on which `χ` is trivial on stabilizers correspond to the complex places of `F`. By the orbit basis
of its eigenspaces, the multiplicity of an odd character in the permutation module of the
infinite places of `L` is the number `r₂(F)` of complex places of `F`.

Call `χ` even if it is trivial on the stabilizer of every infinite place of `L`; for instance every
character is even when `L` is totally real, since the stabilizer of a real place is trivial. Then
every orbit counts, and the orbits of the infinite places of `L` are the infinite places of `F`, so
the multiplicity of an even character is the number `r₁(F) + r₂(F)` of infinite places of `F`.

## Main results

* `NumberField.InfinitePlace.stabilizer_le_ker_iff_isComplex_comap`: an odd character is trivial on
  the stabilizer of a place exactly when the place of `F` below it is complex.
* `TauCeti.card_charTrivialOrbits_infinitePlace_eq_nrComplexPlaces`: the number
  of these orbits is `r₂(F)`.
* `TauCeti.finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces`: the
  multiplicity of an odd character in the permutation module of infinite places is `r₂(F)`.
* `TauCeti.finrank_charEigenspace_ofMulAction_infinitePlace_eq_card`: the multiplicity of an even
  character in the permutation module of infinite places is the number of infinite places of `F`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, second edition (1997), Chapter 8.
-/

public section

open MulAction Representation

namespace NumberField.InfinitePlace

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- An odd character of `Gal(L/F)` is trivial on the stabilizer of an infinite place of `L` exactly
when the place of `F` below it is complex. -/
theorem stabilizer_le_ker_iff_isComplex_comap {N : Type*} [Monoid N] {χ : Gal(L/F) →* N}
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ stabilizer Gal(L/F) w ≤ χ.ker) (w : InfinitePlace L) :
    stabilizer Gal(L/F) w ≤ χ.ker ↔ (w.comap (algebraMap F L)).IsComplex := by
  refine ⟨fun h ↦ not_isReal_iff_isComplex.1 fun hr ↦ hodd w hr h, fun h ↦ ?_⟩
  rw [IsUnramified.stabilizer_eq_bot (isUnramified_iff.2 (Or.inr h))]
  exact bot_le

/-- **A faithful character is odd at every ramified infinite place.** If `χ` is an injective
character of `Gal(L/F)`, then `χ` is not trivial on the stabilizer of a complex place of `L` above a
real place of `F`. -/
theorem not_stabilizer_le_ker_of_injective [IsGalois F L] {N : Type*} [Monoid N]
    {χ : Gal(L/F) →* N} (hχ : Function.Injective χ) {w : InfinitePlace L} (hwL : w.IsComplex)
    (hw : (w.comap (algebraMap F L)).IsReal) : ¬ stabilizer Gal(L/F) w ≤ χ.ker := by
  rw [(MonoidHom.ker_eq_bot_iff χ).2 hχ, le_bot_iff, ← isUnramified_iff_stabilizer_eq_bot,
    not_isUnramified_iff]
  exact ⟨hwL, hw⟩

end NumberField.InfinitePlace

namespace TauCeti

open NumberField InfinitePlace

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [NumberField F] [IsGalois F L]
variable {k : Type*} [CommRing k] {χ : Gal(L/F) →* kˣ}

/-- The orbits of infinite places of `L` on which an odd character is trivial on stabilizers are as
many as the complex places of `F`. -/
theorem card_charTrivialOrbits_infinitePlace_eq_nrComplexPlaces
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ stabilizer Gal(L/F) w ≤ χ.ker) :
    Nat.card (charTrivialOrbits (InfinitePlace L) χ) = nrComplexPlaces F := by
  classical
  rw [nrComplexPlaces, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((orbitRelEquiv (k := F) (K := L)).subtypeEquiv fun ω ↦ ?_)
  induction ω using Quotient.inductionOn with
  | h w =>
    rw [orbitRelEquiv_apply_mk'', ← stabilizer_le_ker_iff_isComplex_comap hodd]
    exact mk_mem_charTrivialOrbits_iff

/-- **The multiplicity of an odd character in the permutation module of infinite places.** Let
`L/F` be a finite Galois extension of number fields. Let `χ` be a character of `Gal(L/F)` that is
not trivial on the stabilizer of any infinite place of `L` above a real place of `F`. Then the
`χ`-eigenspace of the permutation module of the infinite places of `L` has rank `r₂(F)`. -/
theorem finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces [IsDomain k]
    [NumberField L]
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ stabilizer Gal(L/F) w ≤ χ.ker) :
    Module.finrank k ((ofMulAction k Gal(L/F) (InfinitePlace L)).charEigenspace χ) =
      nrComplexPlaces F :=
  (Module.finrank_eq_nat_card_basis (charEigenspaceOfMulActionBasis k _ _ χ)).trans
    (card_charTrivialOrbits_infinitePlace_eq_nrComplexPlaces hodd)

/-- For an even character, every orbit of infinite places of `L` has stabilizers in the kernel, so
these orbits are as many as the infinite places of `F`. -/
theorem card_charTrivialOrbits_infinitePlace_eq_card
    (heven : ∀ w : InfinitePlace L, stabilizer Gal(L/F) w ≤ χ.ker) :
    Nat.card (charTrivialOrbits (InfinitePlace L) χ) = Fintype.card (InfinitePlace F) := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun ω ↦ ?_).trans orbitRelEquiv)
  induction ω using Quotient.inductionOn with
  | h w => exact mk_mem_charTrivialOrbits_iff.2 (heven w)

/-- **The multiplicity of an even character in the permutation module of infinite places.** Let
`L/F` be a finite Galois extension of number fields. Let `χ` be a character of `Gal(L/F)` that is
trivial on the stabilizer of every infinite place of `L`. Then the `χ`-eigenspace of the
permutation module of the infinite places of `L` has rank the number `r₁(F) + r₂(F)` of infinite
places of `F`. -/
theorem finrank_charEigenspace_ofMulAction_infinitePlace_eq_card [IsDomain k] [NumberField L]
    (heven : ∀ w : InfinitePlace L, stabilizer Gal(L/F) w ≤ χ.ker) :
    Module.finrank k ((ofMulAction k Gal(L/F) (InfinitePlace L)).charEigenspace χ) =
      Fintype.card (InfinitePlace F) :=
  (Module.finrank_eq_nat_card_basis (charEigenspaceOfMulActionBasis k _ _ χ)).trans
    (card_charTrivialOrbits_infinitePlace_eq_card heven)

end TauCeti
