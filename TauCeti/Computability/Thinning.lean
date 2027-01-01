/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.SingleOracle.BitString

/-!
# Greedy computable thinning for asymptotically homogeneous sets

Given an oracle `Z : Set ℕ`, an infinite `Z`-computable set `H₀ : Set ℕ`, and a `Σ⁰₀(Z)` binary
relation `p : ℕ × ℕ → Prop` such that each `x ∈ H₀` fails `p (x, y)` for only finitely many
`y ∈ H₀`, greedy filtering constructs an infinite `Z`-computable subset `H ⊆ H₀` satisfying
`p (x, y)` for all `x < y` in `H`.

## Main results

* `Set.Infinite.exists_infinite_subset_turingReducible_of_forall_finite_not`: greedy
  `Z`-computable thinning of an infinite `Z`-computable set with rowwise finite exceptions for a
  `Σ⁰₀(Z)` binary relation.

## References

* D. Seetapun and T. A. Slaman, *On the strength of Ramsey's theorem*, Notre Dame J. Formal Logic
  36 (1995), no. 4, 570–582.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Section 8.5.
-/

public section

open TauCeti.ArithmeticalHierarchy

private noncomputable def thinPrefix (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let w := thinPrefix H₀ p n
    open Classical in w ++ [decide (n ∈ H₀ ∧ ∀ x < n, w.getD x false = true → p (x, n))]

@[simp]
private theorem length_thinPrefix (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) (n : ℕ) :
    (thinPrefix H₀ p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [thinPrefix, ih]

private theorem thinPrefix_prefix_succ (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) (n : ℕ) :
    thinPrefix H₀ p n <+: thinPrefix H₀ p (n + 1) := by
  simp [thinPrefix]

private theorem mem_bitLimit_thinPrefix_iff {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} {y : ℕ} :
    y ∈ TauCeti.bitLimit (thinPrefix H₀ p) ↔
      y ∈ H₀ ∧ ∀ x < y, x ∈ TauCeti.bitLimit (thinPrefix H₀ p) → p (x, y) := by
  classical
  have hpref := thinPrefix_prefix_succ H₀ p
  rw [TauCeti.mem_bitLimit_iff_getElem?_of_lt hpref (s := y + 1) (by simp)]
  simp only [thinPrefix]
  rw [List.getElem?_append_right (by rw [length_thinPrefix]), length_thinPrefix, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.some.injEq, decide_eq_true_eq]
  refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  have hlt : x < (thinPrefix H₀ p y).length := by simp [hx]
  have hmem := (TauCeti.extendsBits_bitLimit hpref y).mem_iff_getElem hlt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hmem]

private theorem bitLimit_thinPrefix_subset (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) :
    TauCeti.bitLimit (thinPrefix H₀ p) ⊆ H₀ :=
  fun _ h => (mem_bitLimit_thinPrefix_iff.1 h).1

private theorem bitLimit_thinPrefix_rel {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} {x y : ℕ}
    (hx : x ∈ TauCeti.bitLimit (thinPrefix H₀ p))
    (hy : y ∈ TauCeti.bitLimit (thinPrefix H₀ p)) (hxy : x < y) : p (x, y) :=
  (mem_bitLimit_thinPrefix_iff.1 hy).2 x hxy hx

private theorem infinite_bitLimit_thinPrefix {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} (hH₀ : H₀.Infinite)
    (hlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ p (x, y)}.Finite) :
    (TauCeti.bitLimit (thinPrefix H₀ p)).Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  let F := (Finset.range (b + 1)).filter (· ∈ TauCeti.bitLimit (thinPrefix H₀ p))
  let B : Set ℕ := ⋃ x ∈ F, {y ∈ H₀ | ¬ p (x, y)}
  have hBfin : B.Finite :=
    Set.Finite.biUnion F.finite_toSet fun x hx =>
      hlim x (bitLimit_thinPrefix_subset H₀ p (Finset.mem_filter.1 hx).2)
  obtain ⟨y₀, ⟨hy₀H, hy₀B⟩, hby₀⟩ := (hH₀.sdiff hBfin).exists_gt b
  by_cases hmid : ∃ z ∈ TauCeti.bitLimit (thinPrefix H₀ p), b < z ∧ z < y₀
  · obtain ⟨z, hz, hbz, -⟩ := hmid
    exact ⟨z, hz, hbz⟩
  · refine ⟨y₀, mem_bitLimit_thinPrefix_iff.2 ⟨hy₀H, fun x hxy hx => ?_⟩, hby₀⟩
    have hxb : x ≤ b := Nat.le_of_not_lt fun hbx => hmid ⟨x, hx, hbx, hxy⟩
    by_contra hnp
    exact hy₀B (Set.mem_biUnion
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hxb), hx⟩)
      ⟨hy₀H, hnp⟩)

private theorem computableIn_thinPrefix {H₀ Z : Set ℕ} {p : ℕ × ℕ → Prop}
    (hH₀Z : TuringReducible H₀.oracle Z.oracle) (hp : IsSigma Z 0 p) :
    ComputableIn {Z.oracle} (thinPrefix H₀ p) := by
  have hmemH : IsSigma Z 0 fun q : ℕ × List Bool => q.1 ∈ H₀ :=
    (isSigma_zero_mem_iff_turingReducible.2 hH₀Z).preimage ComputableIn.fst
  have hget : IsSigma Z 0 fun r : (ℕ × List Bool) × ℕ =>
      r.1.2.getD r.2 false = true :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.eq.comp
        ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const true)).computablePred).of_empty
  have hrel : IsSigma Z 0 fun r : (ℕ × List Bool) × ℕ => p (r.2, r.1.1) :=
    hp.preimage (ComputableIn.snd.pair (ComputableIn.fst.comp ComputableIn.fst))
  have hcond : IsSigma Z 0 fun q : ℕ × List Bool =>
      q.1 ∈ H₀ ∧ ∀ x < q.1, q.2.getD x false = true → p (x, q.1) :=
    hmemH.and ((IsSigma.imp (isPi_zero_iff.2 hget) hrel).forall_lt ComputableIn.fst)
  obtain ⟨dec, hdec, hdec_iff⟩ := isSigma_zero_iff.1 hcond
  let next : List Bool → Bool := fun w => dec (w.length, w)
  have hnext : ComputableIn {Z.oracle} next :=
    hdec.comp (Primrec.list_length.computableIn.pair ComputableIn.id)
  refine hnext.nat_rec_append_singleton.of_eq fun n => congrArg Part.some ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    classical
    dsimp only
    rw [ih, thinPrefix]
    congr 2
    exact Bool.eq_iff_iff.2
      (by simpa [next, length_thinPrefix] using hdec_iff (n, thinPrefix H₀ p n))

/-- **Computable thinning for asymptotically homogeneous sets:** if `H₀` is infinite and computable
from `Z`, `p : ℕ × ℕ → Prop` is `Σ⁰₀(Z)`, and each `x ∈ H₀` fails `p (x, y)` for only finitely many
`y ∈ H₀`, then `H₀` contains an infinite `Z`-computable subset `H` such that `p (x, y)` holds for
all `x < y` in `H`. -/
theorem Set.Infinite.exists_infinite_subset_turingReducible_of_forall_finite_not
    {H₀ Z : Set ℕ} {p : ℕ × ℕ → Prop} (hH₀ : H₀.Infinite)
    (hH₀Z : TuringReducible H₀.oracle Z.oracle) (hp : IsSigma Z 0 p)
    (hlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ p (x, y)}.Finite) :
    ∃ H ⊆ H₀, H.Infinite ∧ (∀ x ∈ H, ∀ y ∈ H, x < y → p (x, y)) ∧
      TuringReducible H.oracle Z.oracle :=
  ⟨TauCeti.bitLimit (thinPrefix H₀ p),
    bitLimit_thinPrefix_subset H₀ p,
    infinite_bitLimit_thinPrefix hH₀ hlim,
    fun _ hx _ hy hxy => bitLimit_thinPrefix_rel hx hy hxy,
    TauCeti.turingReducible_bitLimit_of_computableIn
      (thinPrefix_prefix_succ H₀ p) (fun x => ⟨x + 1, by simp⟩)
      (computableIn_thinPrefix hH₀Z hp)⟩
