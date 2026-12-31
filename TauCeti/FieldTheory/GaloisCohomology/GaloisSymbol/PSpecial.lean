/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Descent
import TauCeti.FieldTheory.MilnorK.PSpecial
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.GaloisSymbol

/-!
# The Galois symbol over fields with `K₂ / p = 0`

Let `p` be a prime number and `F` a field in which `p` is invertible, all of whose finite extensions
have degree a power of `p`, such as a prime-to-`p` closure of a field of characteristic not `p`
(`TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`). If `K₂(F)` is
`p`-divisible, then the Brauer group of `F` is trivial
(`TauCeti.MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup`). This file deduces that
the Galois symbol `K₂(F)/n → H²(G_F, μₙ^{⊗2})` is then bijective for every power `n` of `p`, since
both sides vanish. This is the case of the Merkurjev–Suslin theorem to which the general one is
reduced, by passing to a large extension of the field that kills `K₂ / p`.

## Main results

* `TauCeti.galoisSymbolMod_two_bijective_of_surjective_nsmul`: the Galois symbol on `K₂(F)/p^r` is
  bijective if every finite extension of `F` has degree a power of `p` and `K₂(F)` is `p`-divisible.

## References

* A. S. Merkurjev, A. A. Suslin, *K-cohomology of Severi–Brauer varieties and the norm residue
  homomorphism*, Math. USSR Izvestiya 21 (1983), 307–340.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), Chapter 8.
-/

public section

open Module TauCeti.ClassFieldTheory

universe u

namespace TauCeti

/-- **The Merkurjev–Suslin theorem for fields with `K₂ / p = 0`.** Suppose that every finite
extension of `F` has degree a power of `p`, and that `K₂(F)` is `p`-divisible. Then for every power
`p ^ r` invertible in `F`, the Galois symbol `K₂(F)/p^r → H²(G_F, μ_{p^r}^{⊗2})` is bijective: both
sides vanish. -/
theorem galoisSymbolMod_two_bijective_of_surjective_nsmul {F : Type u} [Field F] {p r : ℕ}
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (hr : IsUnit ((p ^ r : ℕ) : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x) :
    Function.Bijective (galoisSymbolMod hr (h := 2) two_ne_zero) := by
  by_cases hp : p.Prime
  swap
  · have := isAlgClosed_of_forall_finrank_eq_pow hF hp
    exact galoisSymbolMod_bijective_of_isSepClosed hr two_ne_zero
  refine galoisSymbolMod_two_bijective_of_forall_prime hr fun q hq hq' hqr ↦ ?_
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hp).1 (hq'.dvd_of_dvd_pow hqr)
  refine ⟨(galoisSymbolMod_injective_iff hq _).2 fun x _ ↦ hK x,
    (galoisSymbolMod_surjective_iff hq _).2 fun y ↦ ⟨0, ?_⟩⟩
  -- `H²(G_F, μ_q^{⊗2})` embeds in the trivial group `Br(F)`
  have : NeZero q := ⟨hq'.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_forall_finrank_eq_pow hF hq
  have := (MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup hF hq).1 hK
  have := (brauerGroupEquivBr F).symm.toEquiv.subsingleton
  exact h2MuTensorToBr_injective ζ hζ (Subsingleton.elim _ _)

end TauCeti
