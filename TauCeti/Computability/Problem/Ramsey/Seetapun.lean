/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
import TauCeti.Computability.Problem.Cohesive.ConeAvoidance
import TauCeti.Computability.Problem.Ramsey.StrongConeAvoidance
import TauCeti.Computability.Thinning

/-!
# Seetapun's theorem (cone avoidance for pair colorings)

This file proves **Seetapun's theorem**: given an oracle `A : Set ℕ`, a set `C : Set ℕ` with
`¬ (C ≤_T A)`, and an `A`-computable finite coloring `c : ℕ × ℕ → α` of pairs, there exist a color
`a : α` and an infinite set `H` such that `c (x, y) = a` for all `x < y` in `H` and
`¬ (C ≤_T H ⊕ A)`
(`TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`).

The proof combines three steps:

1. Apply cone avoidance for cohesiveness
   (`TauCeti.ReverseMathematics.exists_isCohesive_not_turingReducible_join`) to the sequence of
   color fibers of `c`, obtaining an infinite cohesive set `G` with `¬ (C ≤_T G ⊕ A)`. By
   `Set.IsCohesive.exists_finite_ne_of_forall_exists_eq`, every `x` has a unique limit color along
   `G`.
2. Apply strong cone avoidance for `RT¹`
   (`Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join`) to the limit
   coloring on `G`, obtaining a color `a` and an infinite set `H₀ ⊆ G` with `¬ (C ≤_T H₀ ⊕ A)`
   such that for each `x ∈ H₀`, `c (x, y) = a` for all sufficiently large `y ∈ H₀`.
3. Greedily thin `H₀` via
   `Set.Infinite.exists_infinite_subset_turingReducible_of_forall_finite_not` into an infinite
   `(H₀ ⊕ A)`-computable subset `H ⊆ H₀` by adding `n ∈ H₀` whenever `c (x, n) = a` for every
   previously chosen `x < n`. Then `H` is monochromatic of color `a` and still avoids `C`.

## Main results

* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`:
  Seetapun's theorem for finite pair colorings whose fibers are `Σ⁰₀(A)` (equivalently
  `A`-computable).
* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn`:
  specialization to `ComputableIn {A.oracle}` colorings into a finite `Primcodable` type.

## References

* D. Seetapun and T. A. Slaman, *On the strength of Ramsey's theorem*, Notre Dame J. Formal Logic
  36 (1995), no. 4, 570–582.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Theorem 8.3.1 and Section 8.5.
-/

public section

open TauCeti.ArithmeticalHierarchy

namespace TauCeti.ReverseMathematics

/-- **Seetapun's theorem** (Seetapun–Slaman; Dzhafarov–Mummert, Theorem 8.3.1): for any sets
`A, C` with `¬ (C ≤_T A)` and any finite pair coloring `c : ℕ × ℕ → α` whose color fibers are
`Σ⁰₀(A)`, there exist a color `a` and an infinite set `H` such that `c (x, y) = a` for all
`x < y` in `H` and `¬ (C ≤_T H ⊕ A)`. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join {α : Type*} [Finite α]
    {A C : Set ℕ} (hCA : ¬ TuringReducible C.oracle A.oracle) (c : ℕ × ℕ → α)
    (hc : ∀ a : α, IsSigma A 0 fun p : ℕ × ℕ => c p = a) :
    ∃ a : α, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let R : ℕ → Set ℕ := fun n =>
    {y | ∃ h : n.unpair.2 < k, c (n.unpair.1, y) = e.symm ⟨n.unpair.2, h⟩}
  have hR : ∀ n, IsSigma A 0 (· ∈ R n) := fun n => by
    by_cases h : n.unpair.2 < k
    · exact ((hc (e.symm ⟨n.unpair.2, h⟩)).preimage
        ((ComputableIn.const n.unpair.1).pair ComputableIn.id)).of_eq fun y => by simp [R, h]
    · exact ((isSigma_zero_iff (p := fun _ : ℕ => False)).2
        ⟨fun _ => false, ComputableIn.const false, fun _ => by simp⟩).of_eq fun y => by simp [R, h]
  obtain ⟨G, hGcoh, hGavoid⟩ := exists_isCohesive_not_turingReducible_join hCA hR
  choose limCol _ hlim using fun x =>
    hGcoh.exists_finite_ne_of_forall_exists_eq (Set.mapsTo_univ (fun y => c (x, y)) G)
      Set.finite_univ fun a _ =>
        ⟨Nat.pair x (e a).val, by ext y; simp [R, Nat.unpair_pair, (e a).isLt]⟩
  obtain ⟨a, -, H₀, hH₀sub, hH₀inf, hH₀hom, hH₀avoid⟩ :=
    hGcoh.infinite.exists_infinite_subset_monochromatic_not_turingReducible_join
      hGavoid (Set.mapsTo_univ limCol G) Set.finite_univ
  have hHlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ c (x, y) = a}.Finite := fun x hx =>
    (hlim x).subset fun y ⟨hyH, hnp⟩ => ⟨hH₀sub hyH, by simpa [hH₀hom x hx] using hnp⟩
  obtain ⟨H, -, hHinf, hHhom, hH_red⟩ :=
    hH₀inf.exists_infinite_subset_turingReducible_of_forall_finite_not
      Set.turingReducible_join_left ((hc a).mono_oracle Set.turingReducible_join_right) hHlim
  exact ⟨a, H, hHinf, hHhom, fun hred =>
    hH₀avoid (hred.trans (Set.join_turingReducible hH_red Set.turingReducible_join_right))⟩

/-- Specialization of Seetapun's theorem to an `A`-computable coloring `c : ℕ × ℕ → α` into a
finite primitive-codable type. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn
    {α : Type*} [Primcodable α] [Finite α] {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) {c : ℕ × ℕ → α}
    (hc : ComputableIn {A.oracle} c) :
    ∃ a : α, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  classical
  exact exists_infinite_pair_monochromatic_not_turingReducible_join hCA c fun a =>
    isSigma_zero_iff.2 ⟨fun p => decide (c p = a),
      Primrec.eq.decide.computableIn.comp (hc.pair (ComputableIn.const a)),
      fun _ => decide_eq_true_iff⟩

end TauCeti.ReverseMathematics
