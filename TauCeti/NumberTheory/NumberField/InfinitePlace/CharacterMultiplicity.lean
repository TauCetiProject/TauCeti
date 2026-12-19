/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.RepresentationTheory.OfMulAction.CharEigenspace

/-!
# The multiplicity of an odd character in the permutation module of infinite places

Let `L/F` be a finite Galois extension of number fields, and let `χ` be a character of `Gal(L/F)`
with values in the units of a field `k`. Call `χ` odd if, for each infinite place of `L` above a
real place of `F`, it is not trivial on the stabilizer. An odd character exists only if these places
of `L` are complex, so `L` is then totally complex.

The stabilizer of a place above a complex place of `F` is trivial. So the orbits of infinite places
on which `χ` is trivial on stabilizers correspond to the complex places of `F`. By the orbit basis
of its eigenspaces, the multiplicity of an odd character in the permutation module of the
infinite places of `L` is the number `r₂(F)` of complex places of `F`.

## Main results

* `NumberField.InfinitePlace.stabilizer_le_ker_iff_isComplex_comap`: an odd character is trivial on
  the stabilizer of a place exactly when the place of `F` below it is complex.
* `NumberField.InfinitePlace.card_charTrivialOrbits`: the number of these orbits is `r₂(F)`.
* `NumberField.InfinitePlace.finrank_charEigenspace_ofMulAction`: the multiplicity of an odd
  character in the permutation module of infinite places is `r₂(F)`.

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

variable [NumberField F] [IsGalois F L]
variable {k : Type*} [Field k] {χ : Gal(L/F) →* kˣ}

/-- The orbits of infinite places of `L` on which an odd character is trivial on stabilizers are as
many as the complex places of `F`. -/
theorem card_charTrivialOrbits
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ stabilizer Gal(L/F) w ≤ χ.ker) :
    Nat.card (TauCeti.charTrivialOrbits (InfinitePlace L) χ) = nrComplexPlaces F := by
  classical
  rw [nrComplexPlaces, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((orbitRelEquiv (k := F) (K := L)).subtypeEquiv fun ω ↦ ?_)
  induction ω using Quotient.inductionOn with
  | h w =>
    rw [orbitRelEquiv_apply_mk'', ← stabilizer_le_ker_iff_isComplex_comap hodd]
    exact TauCeti.mk_mem_charTrivialOrbits_iff

/-- **The multiplicity of an odd character in the permutation module of infinite places.** For a
finite Galois extension `L/F` of number fields, the `χ`-eigenspace of the permutation module of the
infinite places of `L` has dimension `r₂(F)`. -/
theorem finrank_charEigenspace_ofMulAction [NumberField L]
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ stabilizer Gal(L/F) w ≤ χ.ker) :
    Module.finrank k ((ofMulAction k Gal(L/F) (InfinitePlace L)).charEigenspace χ) =
      nrComplexPlaces F :=
  (Module.finrank_eq_nat_card_basis (TauCeti.charEigenspaceOfMulActionBasis k _ _ χ)).trans
    (card_charTrivialOrbits hodd)

end NumberField.InfinitePlace
