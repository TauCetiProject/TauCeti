/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.Algebra.CharP.Two
import TauCeti.FieldTheory.Finite.ArtinSchreier

/-!
# Artin–Schreier fibers and the binary additive character

Over a finite field `F` of characteristic two, the fibers of the map `t ↦ t² + t` have size two or
zero according to the absolute trace. A trace character `s ↦ ψ₀(Tr s)`, for a nontrivial
character `ψ₀` of `ZMod 2` with values in a domain, records these sizes as `1 + ψ₀(Tr s)`; so does
the canonical additive character. Summing over the fibers, a sum of `f(t² + t)` over `t ∈ F` is
the sum of `(1 + ψ₀(Tr s)) f(s)` over `s ∈ F`.

## Main results

* `TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_apply_trace`: the fiber of `t ↦ t² + t`
  over `s` has `1 + ψ₀(Tr s)` elements.
* `TauCeti.FiniteField.sum_comp_sq_add_self`:
  `∑_{t ∈ F} f(t² + t) = ∑_{s ∈ F} (1 + ψ₀(Tr s)) f(s)`.
* `TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_stdAddChar`: the same count for the
  canonical additive character.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F] [Finite F]

section TraceCharacter

variable [Algebra (ZMod 2) F] {K : Type*} [CommRing K] [IsDomain K]
  {ψ₀ : AddChar (ZMod 2) K}

/-- **Artin–Schreier fibers.** Over a finite field `F` of characteristic two, for a nontrivial
character `ψ₀` of `ZMod 2` with values in a domain, the equation `t ^ 2 + t = s` has
`1 + ψ₀(Tr s)` solutions in `F`, where `Tr` is the trace to `ZMod 2`: two if `Tr s = 0`, none
otherwise. -/
theorem natCard_sq_add_self_eq_one_add_apply_trace (hψ₀ : ψ₀ ≠ 1) (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : K) = 1 + ψ₀ (Algebra.trace (ZMod 2) F s) := by
  have := charP_two_of_algebra_zmod_two F
  -- the relative Artin–Schreier map over `ZMod 2` is `t ↦ t ^ 2 - t = t ^ 2 + t`, and the sum
  -- over `ZMod 2 = {0, 1}` is `ψ₀ 0 + ψ₀ (Tr s)`
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  simpa [CharTwo.sub_eq_add, ZMod.card, huniv] using
    natCard_pow_card_sub_eq_sum_addChar (E := F) hψ₀ s

/-- **Summation over Artin–Schreier fibers.** Over a finite field `F` of characteristic two, for a
nontrivial character `ψ₀` of `ZMod 2` with values in a domain and any `f : F → K`,
`∑_{t ∈ F} f(t ^ 2 + t) = ∑_{s ∈ F} (1 + ψ₀(Tr s)) f(s)`. -/
theorem sum_comp_sq_add_self [Fintype F] (hψ₀ : ψ₀ ≠ 1) (f : F → K) :
    ∑ t : F, f (t ^ 2 + t) = ∑ s : F, (1 + ψ₀ (Algebra.trace (ZMod 2) F s)) * f s := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun t : F ↦ t ^ 2 + t)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ congrArg f (Finset.mem_filter.1 ht).2, Finset.sum_const,
    nsmul_eq_mul, ← natCard_sq_add_self_eq_one_add_apply_trace hψ₀, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end TraceCharacter

/-- An Artin–Schreier fiber over a binary field has size one plus the canonical character. -/
theorem natCard_sq_add_self_eq_one_add_stdAddChar [CharP F 2] (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : ℂ) = 1 + stdAddChar F s := by
  let := ZMod.algebra F 2
  rw [natCard_sq_add_self_eq_one_add_apply_trace (stdAddChar_zmod 2 ▸ stdAddChar_ne_one _),
    stdAddChar_apply (p := 2)]

end TauCeti.FiniteField
