/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.OneGeneric.Basic
import TauCeti.Computability.OneGeneric.Relative

/-!
# Constructing `1`-generic sets

A `1`-generic set is built by finite extensions. At stage `s` the current string is extended to a
string in the `s`-th c.e. set of strings, if it has an extension there, and is kept otherwise. The
jump of the empty set decides which case holds, so an oracle computing `(∅ : Set ℕ).jump` computes
the construction.

Other finite-extension requirements can be interleaved with this one. If `ext n` is a further step,
sending each string to an extension of it, and `ext` is computable from the same oracle, then the
construction can be arranged to apply `ext n` at stage `n`. In this form
(`Set.exists_isOneGeneric_turingReducible_of_prefix`) the theorem produces `1`-generic sets that
also satisfy the requirements met by the steps `ext n`, such as avoiding a cone of degrees.

If instead stage `s` appends the bit `s ∈ D` for a fixed set `D`, then the construction codes `D`
into the `1`-generic set `G`. From `G` and `∅′` one can run it again, reading each appended bit from
`G`, and so recover `D`.

All three theorems are obtained by specializing the relativized construction in
`TauCeti.Computability.OneGeneric.Relative` at `Z = ∅`.

## Main results

* `Set.exists_isOneGeneric_turingReducible_of_prefix`: an oracle `g` computing `∅′`, and
  computing a sequence of extension steps `ext n`, computes a `1`-generic set `G`
  such that, for each `n`, `G` extends `ext n σ` for some string `σ`.
* `Set.exists_isOneGeneric_turingReducible_jump_empty`: there is a `1`-generic set Turing reducible
  to `∅′`.
* `Set.exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent`: if `D` computes `∅′`, then there
  is a `1`-generic set `G` such that `G ⊕ ∅′` is Turing equivalent to `D`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorem 5.3.1 and
  Proposition 6.2.13.
-/

public section

namespace Set

/-- **Finite-extension construction of a `1`-generic set.** Let `g` be an oracle computing the jump
of the empty set, and let `ext n`, for `n : ℕ`, be steps computable from `g`, each sending every
string to an extension of it. Then `g` computes a `1`-generic set `G` such that every step `ext n`
has been applied to a string `σ` along `G`: the set `G` extends `ext n σ`. -/
theorem exists_isOneGeneric_turingReducible_of_prefix {g : ℕ →. ℕ}
    (hg : TuringReducible (∅ : Set ℕ).jump.oracle g) {ext : ℕ → List Bool → List Bool}
    (hext : ∀ n σ, σ <+: ext n σ) (hcomp : ComputableIn₂ {g} ext) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringReducible G.oracle g ∧
      ∀ n, ∃ σ, G.ExtendsBits (ext n σ) := by
  obtain ⟨G, hG, hGg, hGf⟩ := exists_isOneGenericRelative_turingReducible_of_prefix hg hext hcomp
  exact ⟨G, isOneGenericRelative_empty_iff.1 hG, hGg, hGf⟩

/-- **There is a `1`-generic set computable from the jump of the empty set.** -/
theorem exists_isOneGeneric_turingReducible_jump_empty :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringReducible G.oracle (∅ : Set ℕ).jump.oracle := by
  obtain ⟨G, hG, hGj⟩ := exists_isOneGenericRelative_turingReducible_jump ∅
  exact ⟨G, isOneGenericRelative_empty_iff.1 hG, hGj⟩

/-- **Coding a set into a `1`-generic set.** If `D` computes the jump of the empty set, then there
is a `1`-generic set `G` whose join with the jump of the empty set is Turing equivalent to `D`. -/
theorem exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent {D : Set ℕ}
    (hD : TuringReducible (∅ : Set ℕ).jump.oracle D.oracle) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧
      TuringEquivalent (G.turingJoin (∅ : Set ℕ).jump).oracle D.oracle := by
  obtain ⟨G, hG, hGD⟩ := exists_isOneGenericRelative_turingJoin_jump_turingEquivalent hD
  exact ⟨G, isOneGenericRelative_empty_iff.1 hG, hGD⟩

end Set
