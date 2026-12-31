/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Computability.Problem.Cohesive.ConeAvoidance
import TauCeti.Computability.Problem.Ramsey.StrongConeAvoidance
import TauCeti.Computability.Thinning
import TauCeti.Data.Set.Infinite

/-!
# Seetapun's theorem (cone avoidance for pair colorings)

This file proves **Seetapun's theorem**: given an oracle `A : Set ℕ`, a set `C : Set ℕ` with
`¬ (C ≤_T A)`, and a pair coloring `c : ℕ × ℕ → α` mapping increasing pairs `{p | p.1 < p.2}` into
a finite set `T : Set α` with `Σ⁰₀(A)` guarded fibers
`∀ a ∈ T, IsSigma A 0 fun p => p.1 < p.2 ∧ c p = a`, there exist a color `a ∈ T` and an infinite
set `H` such that `c (x, y) = a` for all `x < y` in `H` and `¬ (C ≤_T H ⊕ A)`
(`TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`).

The proof combines three steps:

1. Apply cone avoidance for cohesiveness
   (`TauCeti.ReverseMathematics.exists_isCohesive_not_turingReducible_join`) to the sequence of
   guarded color fibers of `c`, obtaining an infinite cohesive set `G` with `¬ (C ≤_T G ⊕ A)`.
   Applying `Set.IsCohesive.exists_finite_ne_of_forall_exists_eq` on `G ∩ Set.Ici (x + 1)` gives
   a limit color `limCol x ∈ T` along `G` for each `x`.
2. Apply strong cone avoidance for `RT¹`
   (`Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join`) to the limit
   coloring on `G`, obtaining a color `a ∈ T` and an infinite set `H₀ ⊆ G` with `¬ (C ≤_T H₀ ⊕ A)`
   such that for each `x ∈ H₀`, `c (x, y) = a` for all sufficiently large `y ∈ H₀`.
3. Greedily thin `H₀` via
   `Set.Infinite.exists_infinite_subset_turingReducible_of_forall_finite_not` into an infinite
   `(H₀ ⊕ A)`-computable subset `H ⊆ H₀` by adding `n ∈ H₀` whenever `c (x, n) = a` for every
   previously chosen `x < n`. Then `H` is monochromatic of color `a` and still avoids `C`.

## Main results

* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`:
  Seetapun's theorem for pair colorings mapping increasing pairs into a finite set `T` whose
  guarded fibers over `T` are `Σ⁰₀(A)`.
* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn`:
  specialization to `ComputableIn {A.oracle}` colorings into a `Primcodable` type mapping
  increasing pairs into a finite set `T`.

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
`A, C` with `¬ (C ≤_T A)` and any pair coloring `c : ℕ × ℕ → α` mapping increasing pairs into a
finite set `T` whose guarded fibers over `T` are `Σ⁰₀(A)`, there exist a color `a ∈ T` and an
infinite set `H` such that `c (x, y) = a` for all `x < y` in `H` and `¬ (C ≤_T H ⊕ A)`. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join {α : Type*} {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) {c : ℕ × ℕ → α} {T : Set α}
    (hc_maps : Set.MapsTo c {p : ℕ × ℕ | p.1 < p.2} T) (hT : T.Finite)
    (hc : ∀ a ∈ T, IsSigma A 0 fun p : ℕ × ℕ => p.1 < p.2 ∧ c p = a) :
    ∃ a ∈ T, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  have : Finite T := hT.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let R : ℕ → Set ℕ := fun n =>
    {y | ∃ h : n.unpair.2 < k, n.unpair.1 < y ∧
      c (n.unpair.1, y) = (e.symm ⟨n.unpair.2, h⟩).val}
  have hR : ∀ n, IsSigma A 0 (· ∈ R n) := fun n => by
    by_cases h : n.unpair.2 < k
    · exact ((hc _ (e.symm ⟨n.unpair.2, h⟩).property).preimage
        ((ComputableIn.const n.unpair.1).pair ComputableIn.id)).of_eq fun y => by simp [R, h]
    · exact ((isSigma_zero_iff (p := fun _ : ℕ => False)).2
        ⟨fun _ => false, ComputableIn.const false, fun _ => by simp⟩).of_eq fun y => by
          simp [R, h]
  obtain ⟨G, hGcoh, hGavoid⟩ := exists_isCohesive_not_turingReducible_join hCA hR
  choose limCol hlimT hlim using fun x =>
    (hGcoh.mono Set.inter_subset_left
      (hGcoh.infinite.inter_Ici (x + 1))).exists_finite_ne_of_forall_exists_eq
        (f := fun y => c (x, y)) (fun _ hy => hc_maps (Nat.lt_of_succ_le hy.2)) hT fun a ha =>
          ⟨Nat.pair x (e ⟨a, ha⟩).val, fun y hy => by
            simp [R, Nat.unpair_pair, (e ⟨a, ha⟩).isLt, Nat.lt_of_succ_le hy.2]⟩
  obtain ⟨a, haT, H₀, hH₀sub, hH₀inf, hH₀hom, hH₀avoid⟩ :=
    hGcoh.infinite.exists_infinite_subset_monochromatic_not_turingReducible_join
      hGavoid (fun x _ => hlimT x) hT
  have hHlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ (x < y ∧ c (x, y) = a)}.Finite := fun x hx =>
    ((Set.finite_Iio (x + 1)).union (hlim x)).subset fun y ⟨hyH, hnp⟩ => by
      by_cases hxy : x < y
      · exact Or.inr ⟨⟨hH₀sub hyH, hxy⟩, fun heq => hnp ⟨hxy, by simpa [hH₀hom x hx] using heq⟩⟩
      · exact Or.inl (Nat.lt_succ_of_le (Nat.le_of_not_lt hxy))
  obtain ⟨H, -, hHinf, hHhom, hH_red⟩ :=
    hH₀inf.exists_infinite_subset_turingReducible_of_forall_finite_not
      Set.turingReducible_join_left ((hc a haT).mono_oracle Set.turingReducible_join_right) hHlim
  exact ⟨a, haT, H, hHinf, fun x hx y hy hxy => (hHhom x hx y hy hxy).2, fun hred =>
    hH₀avoid (hred.trans (Set.join_turingReducible hH_red Set.turingReducible_join_right))⟩

/-- Specialization of Seetapun's theorem to an `A`-computable coloring `c : ℕ × ℕ → α` into a
primitive-codable type that maps increasing pairs into a finite set `T`. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn
    {α : Type*} [Primcodable α] {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) {c : ℕ × ℕ → α} {T : Set α}
    (hc_maps : Set.MapsTo c {p : ℕ × ℕ | p.1 < p.2} T) (hT : T.Finite)
    (hc : ComputableIn {A.oracle} c) :
    ∃ a ∈ T, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  let dlt : ℕ × ℕ → Bool := fun p => decide (p.1 < p.2)
  have hlt : ComputableIn {A.oracle} dlt := Primrec.nat_lt.decide.computableIn
  classical
  exact exists_infinite_pair_monochromatic_not_turingReducible_join hCA hc_maps hT fun a _ =>
    isSigma_zero_iff.2 ⟨fun p => dlt p && decide (c p = a),
      Primrec.and.computableIn.comp
        (hlt.pair (Primrec.eq.decide.computableIn.comp (hc.pair (ComputableIn.const a)))),
      fun p => by simp [dlt]⟩

end TauCeti.ReverseMathematics
