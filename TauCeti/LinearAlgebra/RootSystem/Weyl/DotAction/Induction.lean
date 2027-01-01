/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice

/-!
# Induction by simple dot reflections

Let `P` be a finite root pairing over `ℤ` with a base `b`.
Every weight is reached from a dominant weight, or from a weight with
`⟨x, αᵢ^∨⟩ = -1` for a simple root `αᵢ`, by simple dot reflections `sᵢ` applied to weights
with `⟨x, αᵢ^∨⟩ ≥ 0` (`RootPairing.latticeDotAction_induction`).

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1, no. 10.
* M. Demazure, *Une démonstration algébrique d'un théorème de Bott*, Invent. Math. 5 (1968),
  nos. 7–9, where simple dot reflections are used to prove Bott's theorem.
-/

public section

namespace RootPairing

open Set TauCeti

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

variable (P b) in
/-- **Induction by simple dot reflections.** A property holds for every weight if

* it holds for the dominant weights,
* it holds for `x` whenever `⟨x, αᵢ^∨⟩ = -1` for some simple root `αᵢ`, and
* it passes from `x` to `sᵢ ⬝ x` whenever `αᵢ` is a simple root with `⟨x, αᵢ^∨⟩ ≥ 0`. -/
@[elab_as_elim]
theorem latticeDotAction_induction {motive : M → Prop}
    (dominant : ∀ x ∈ dominantChamber P b, motive x)
    (wall : ∀ i ∈ b.support, ∀ x, P.coroot' i x = -1 → motive x)
    (reflection : ∀ i ∈ b.support, ∀ x, 0 ≤ P.coroot' i x → motive x →
      motive (latticeDotAction P b (weylGroup.ofIdx P i) x)) (x : M) : motive x := by
  -- Induct on the number of positive roots `β` with `⟨x, β^∨⟩ + ht(β^∨) < 0`.
  induction hn : {j | b.IsPos j ∧ P.coroot' j x + b.flip.height j < 0}.ncard
    using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ dominantChamber P b
    · exact dominant x hx
    obtain ⟨i, hi, hlt⟩ : ∃ i ∈ b.support, P.coroot' i x < 0 := by
      simpa [mem_dominantChamber] using hx
    by_cases hwall : P.coroot' i x = -1
    · exact wall i hi x hwall
    have hcard :=
      ncard_setOf_isPos_and_coroot'_latticeDotAction_ofIdx_add_height_flip_neg_add_one hi
        (show P.coroot' i x + 1 < 0 by omega)
    simp only [Int.cast_id] at hcard
    have h := reflection i hi (latticeDotAction P b (weylGroup.ofIdx P i) x)
      (by rw [coroot'_latticeDotAction_ofIdx P b hi]; omega) (ih _ (by omega) _ rfl)
    rwa [← latticeDotAction_mul, weylGroup.ofIdx_mul_self, latticeDotAction_one] at h

end RootPairing
