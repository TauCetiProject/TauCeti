/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.OneGeneric.Basic
public import TauCeti.Computability.SetDegree
import TauCeti.Computability.OneGeneric.Existence
import TauCeti.Computability.OneGeneric.Jump

/-!
# Friedberg jump inversion

The jump of every degree lies above `0′`. Friedberg's theorem is the converse: every degree above
`0′` is a jump. More precisely, each `d ≥ 0′` is the jump of a degree `b` with `b ⊔ 0′ = d`, so the
jump of `b` is as low as the join of `b` with `0′` allows. The range of the jump on the degrees is
therefore exactly the cone above `0′`.

The degree `b` can be taken to contain a `1`-generic set `G`. Such a set satisfies `G′ ≡ᵀ G ⊕ ∅′`,
so it suffices to code a set of degree `d` into `G` so that `G ⊕ ∅′` recovers it.

## Main results

* `Set.exists_isOneGeneric_jump_turingEquivalent`: every set computing `∅′` is Turing equivalent to
  the jump of a `1`-generic set.
* `TauCeti.SetDegree.exists_jump_eq_and_sup_zeroJump_eq`: every degree `d ≥ 0′` is the jump of a
  degree `b` with `b ⊔ 0′ = d`.
* `TauCeti.SetDegree.range_jump`: the range of the jump is the cone above `0′`.

## References

* R. M. Friedberg, *A criterion for completeness of degrees of unsolvability*, J. Symbolic Logic 22
  (1957), 159–160.
* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorem 5.3.1.
-/

public section

namespace Set

/-- **Friedberg jump inversion for sets.** Every set `D` that computes the jump of the empty set is
Turing equivalent to the jump of a `1`-generic set. -/
theorem exists_isOneGeneric_jump_turingEquivalent {D : Set ℕ}
    (hD : TuringReducible (∅ : Set ℕ).jump.oracle D.oracle) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringEquivalent G.jump.oracle D.oracle := by
  obtain ⟨G, hG, hGD⟩ := exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent hD
  exact ⟨G, hG, AntisymmRel.trans hG.jump_turingEquivalent hGD⟩

end Set

namespace TauCeti.SetDegree

/-- **Friedberg jump inversion.** Every degree `d ≥ 0′` is the jump of a degree `b` whose join
with `0′` is also `d`. -/
theorem exists_jump_eq_and_sup_zeroJump_eq {d : SetDegree} (hd : zeroJump ≤ d) :
    ∃ b, jump b = d ∧ b ⊔ zeroJump = d := by
  induction d using ind with | h D
  obtain ⟨G, hG, hGD⟩ := Set.exists_isOneGeneric_jump_turingEquivalent
    (of_le_of.1 (of_jump_empty.trans_le hd))
  have hjump : jump (of G) = of D := (jump_of G).trans (of_eq_of.2 hGD)
  exact ⟨of G, hjump, hG.jump_setDegreeOf_eq_sup.symm.trans hjump⟩

/-- The range of the jump is the cone of degrees `d ≥ 0′`. -/
@[simp]
theorem range_jump : Set.range jump = Set.Ici zeroJump := by
  refine Set.Subset.antisymm ?_ fun d hd => ?_
  · rintro _ ⟨b, rfl⟩
    exact jump_bot.symm.trans_le (jump_mono bot_le)
  · obtain ⟨b, hb, -⟩ := exists_jump_eq_and_sup_zeroJump_eq hd
    exact ⟨b, hb⟩

end TauCeti.SetDegree
