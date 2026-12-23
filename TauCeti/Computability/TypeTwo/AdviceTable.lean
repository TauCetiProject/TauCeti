/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringDegree
public import TauCeti.Computability.TypeTwo.Basic
import TauCeti.Computability.RecursiveIn

/-!
# The advice table of a map on Baire space

The **advice table** of a map `F : (ℕ → ℕ) → ℕ → ℕ` records, for each output coordinate `n` and
each finite prefix of an input, whether that prefix already determines `F · n`. At the address
`Nat.pair n (prefixCode x m)` it stores `F x n + 1` when `F · n` is constant on the cylinder of
streams agreeing with `x` below `m`, and `0` otherwise. Every address has this form, since every
natural number is a prefix code (`TauCeti.TypeTwo.exists_prefixCode_eq`). The entry depends only
on the prefix, not on the stream `x` chosen to represent it, since equal prefix codes have equal
lengths and agreeing streams.

The table is not computable in general: for a constant map at a stream `a`, the entries at the
empty prefix are `a n + 1`, so the table computes `a`. For a continuous map, each output
coordinate is determined by some prefix of each input
(`TauCeti.TypeTwo.continuous_iff_forall_exists_cylinder`), so the entries along the prefixes of any
input eventually become positive.

## Main definitions

* `TauCeti.TypeTwo.adviceTable F`: the advice table of `F`.

## Main results

* `TauCeti.TypeTwo.adviceTable_pair_prefixCode`: the entry at a prefix of `x` is `F x n + 1` when
  `F · n` is constant on the cylinder of that prefix, and `0` otherwise.
* `TauCeti.TypeTwo.adviceTable_pair_prefixCode_pos_iff`: an entry along a prefix is positive
  exactly when the prefix determines the output.
* `TauCeti.TypeTwo.turingReducible_adviceTable_const`: a stream is Turing reducible to the advice
  table of the constant map at it.

-/

public section

namespace TauCeti.TypeTwo

open scoped Classical in
/-- The **advice table** of `F`: at `Nat.pair n (prefixCode x m)` it stores `F x n + 1` when every
stream with the same length-`m` prefix as `x` has the same `n`-th output, and `0` otherwise. Every
address has this form (`exists_prefixCode_eq`). The table extends this entry, a function of
`(x, m, n)`, along the address map `(x, m, n) ↦ Nat.pair n (prefixCode x m)`. -/
noncomputable def adviceTable (F : (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ :=
  Function.extend (fun q : (ℕ → ℕ) × ℕ × ℕ => Nat.pair q.2.2 (prefixCode q.1 q.2.1))
    (fun q => if ∀ y ∈ PiNat.cylinder q.1 q.2.1, F y q.2.2 = F q.1 q.2.2 then F q.1 q.2.2 + 1
      else 0) fun _ => 0

open scoped Classical in
/-- **The entries along a prefix.** The entry of the advice table at a prefix of `x` is `F x n + 1`
when `F · n` is constant on the cylinder of that prefix, and `0` otherwise. -/
@[simp]
theorem adviceTable_pair_prefixCode (F : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ → ℕ) (n m : ℕ) :
    adviceTable F (Nat.pair n (prefixCode x m)) =
      if ∀ y ∈ PiNat.cylinder x m, F y n = F x n then F x n + 1 else 0 := by
  refine Function.FactorsThrough.extend_apply (fun ⟨x₁, m₁, n₁⟩ ⟨x₂, m₂, n₂⟩ h => ?_) _ (x, m, n)
  -- equal addresses come from the same output coordinate and the same cylinder
  obtain ⟨rfl, hc⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨rfl, hx⟩ := eq_and_mem_cylinder_of_prefixCode_eq hc
  have hcyl := PiNat.mem_cylinder_iff_eq.1 hx
  dsimp only
  rw [hcyl]
  by_cases h₂ : ∀ y ∈ PiNat.cylinder x₂ m₁, F y n₁ = F x₂ n₁
  · have h₁ : F x₁ n₁ = F x₂ n₁ := h₂ x₁ (hcyl ▸ PiNat.self_mem_cylinder x₁ m₁)
    rw [h₁, ite_eq_left h₂]
  · have h₁ : ¬∀ y ∈ PiNat.cylinder x₂ m₁, F y n₁ = F x₁ n₁ := fun h' => h₂ fun y hy =>
      (h' y hy).trans (h' x₂ (PiNat.self_mem_cylinder x₂ m₁)).symm
    rw [ite_eq_right h₁, ite_eq_right h₂]

/-- An entry along a prefix is positive exactly when the prefix determines the output. -/
theorem adviceTable_pair_prefixCode_pos_iff (F : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ → ℕ) (n m : ℕ) :
    0 < adviceTable F (Nat.pair n (prefixCode x m)) ↔ ∀ y ∈ PiNat.cylinder x m, F y n = F x n := by
  classical
  rw [adviceTable_pair_prefixCode]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Nat.succ_pos _⟩
  · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h' => absurd h' h⟩

/-- An entry along a prefix vanishes exactly when the prefix does not determine the output. -/
theorem adviceTable_pair_prefixCode_eq_zero_iff (F : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ → ℕ) (n m : ℕ) :
    adviceTable F (Nat.pair n (prefixCode x m)) = 0 ↔ ¬∀ y ∈ PiNat.cylinder x m, F y n = F x n := by
  rw [← adviceTable_pair_prefixCode_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- The advice table of the constant map at `a` computes `a`. -/
theorem turingReducible_adviceTable_const (a : ℕ → ℕ) :
    TuringReducible (a : ℕ →. ℕ) (adviceTable fun _ => a : ℕ →. ℕ) := by
  -- read the entry at the empty prefix and subtract one
  have hg : Nat.Primrec fun n => Nat.pair n (Encodable.encode ([] : List ℕ)) :=
    Nat.Primrec.pair .id (.const _)
  refine RecursiveIn.iff_nat.2 <| (((Nat.RecursiveIn.oracle _
    (Set.mem_singleton _)).comp_primrec hg).map_primrec Nat.Primrec.pred).of_eq fun n => ?_
  have h : adviceTable (fun _ => a) (Nat.pair n (Encodable.encode ([] : List ℕ))) = a n + 1 := by
    have := adviceTable_pair_prefixCode (fun _ => a) 0 n 0
    rwa [prefixCode_def, PiNat.res_zero, ite_eq_left fun _ _ => rfl] at this
  rw [PFun.coe_val, h, Part.map_some, Nat.pred_succ, PFun.coe_val]

end TauCeti.TypeTwo
