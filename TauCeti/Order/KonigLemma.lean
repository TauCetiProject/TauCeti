/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.KonigLemma

/-!
# König's lemma for prefix-closed sets of lists

An infinite prefix-closed set `U : Set (List α)` with finitely many elements of each length
contains a coherent sequence `g : ℕ → List α` of elements of `U` of lengths `0, 1, 2, …` such that
`(g n).take m = g m` whenever `m ≤ n`. This is proved by applying Mathlib's
`exists_seq_forall_proj_of_forall_finite` to the finite levels `{x ∈ U | x.length = i}` with
truncation as the projections.
-/

public section

namespace TauCeti

/-- A set of lists with finitely many elements of each length `k ≤ n` has finitely many elements
of length at most `n`. -/
theorem finite_length_le_of_finite_length {α : Type*} {U : Set (List α)} {n : ℕ}
    (hfin : ∀ k ≤ n, {x ∈ U | x.length = k}.Finite) : {x ∈ U | x.length ≤ n}.Finite := by
  refine (Set.Finite.biUnion (Set.finite_Iic_nat n) fun k hk => hfin k hk).subset ?_
  rintro x ⟨hx, hlen⟩
  exact Set.mem_biUnion hlen ⟨hx, rfl⟩

/-- An infinite prefix-closed set of lists with finitely many elements of each length `k < n`
contains an element of length `n`. -/
theorem exists_mem_length_eq_of_prefix_closed {α : Type*} {U : Set (List α)}
    (hpre : ∀ ⦃x y : List α⦄, x <+: y → y ∈ U → x ∈ U) {n : ℕ}
    (hfin : ∀ k < n, {x ∈ U | x.length = k}.Finite) (hinf : U.Infinite) :
    ∃ x ∈ U, x.length = n := by
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := hinf.nonempty
    exact ⟨[], hpre y.nil_prefix hy, rfl⟩
  | succ m =>
    have hle : {x ∈ U | x.length ≤ m}.Finite :=
      finite_length_le_of_finite_length fun k hk => hfin k (Nat.lt_succ_of_le hk)
    obtain ⟨y, hy, hym⟩ : ∃ y ∈ U, m + 1 ≤ y.length := by
      by_contra! h
      exact hinf (hle.subset fun y hy => ⟨hy, Nat.lt_succ_iff.mp (h y hy)⟩)
    exact ⟨y.take (m + 1), hpre (List.take_prefix (m + 1) y) hy, List.length_take_of_le hym⟩

/-- **König's lemma for prefix-closed sets of lists.** An infinite prefix-closed set `U` of
finite sequences with finitely many elements of each length contains a sequence `g : ℕ → List α`
of elements of `U` of lengths `0, 1, 2, …` that is coherent under `List.take`. -/
theorem exists_seq_take_eq_of_prefix_closed {α : Type*} {U : Set (List α)}
    (hpre : ∀ ⦃x y : List α⦄, x <+: y → y ∈ U → x ∈ U)
    (hfin : ∀ n : ℕ, {x ∈ U | x.length = n}.Finite) (hinf : U.Infinite) :
    ∃ g : ℕ → List α, (∀ n, g n ∈ U) ∧ (∀ n, (g n).length = n) ∧
      ∀ ⦃m n⦄, m ≤ n → (g n).take m = g m := by
  let L : ℕ → Type _ := fun i => {x : List α // x ∈ U ∧ x.length = i}
  have : ∀ i, Finite (L i) := fun i => (hfin i).to_subtype
  have : ∀ i, Nonempty (L i) := fun i =>
    let ⟨x, hx, hlen⟩ :=
      exists_mem_length_eq_of_prefix_closed (n := i) hpre (fun k _ => hfin k) hinf
    ⟨⟨x, hx, hlen⟩⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := L)
    (fun {i _} hij b => ⟨b.val.take i, hpre (List.take_prefix i _) b.property.1,
      by simp [b.property.2, hij]⟩)
    (fun i a => Subtype.ext (List.take_of_length_le a.property.2.le))
    (fun i j k hij hjk a => Subtype.ext (by simp [List.take_take, min_eq_left hij]))
    (fun _ _ => Set.toFinite _)
  exact ⟨fun n => (f n).val, fun n => (f n).property.1, fun n => (f n).property.2,
    fun _ _ hmn => congrArg Subtype.val (hf hmn)⟩

end TauCeti
