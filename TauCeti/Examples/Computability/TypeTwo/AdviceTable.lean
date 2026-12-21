/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RecursiveIn
public import TauCeti.Computability.TypeTwo.AdviceTable
import TauCeti.Computability.RecursiveIn

/-!
# Regression examples: the advice table

For a constant map at a stream `a`, the empty prefix already determines every output coordinate,
so the entry at the empty prefix is `a n + 1`. Hence the table computes `a`, and it is not
computable when `a` is not. For the map
`x ↦ (n ↦ x 0)`, the empty prefix does not determine the output, so the entry there is `0`, while
the prefix of length `1` does, with entry `x 0 + 1`.
-/

public section

open TauCeti.TypeTwo

namespace TauCeti.Examples.TypeTwo

-- For a constant map, the empty prefix determines the output: the entry is `a n + 1`.
example (a x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun _ => a) (Nat.pair n (prefixCode x 0)) = a n + 1 := by
  rw [adviceTable_pair_prefixCode, ite_eq_left fun _ _ => rfl]

/-- The advice table of the constant map at `a` computes `a`. -/
theorem recursiveIn_adviceTable_const (a : ℕ → ℕ) :
    Nat.RecursiveIn {(adviceTable fun _ => a : ℕ →. ℕ)} (a : ℕ →. ℕ) := by
  -- read the entry at the empty prefix and subtract one
  have hg : Nat.Primrec fun n => Nat.pair n (Encodable.encode ([] : List ℕ)) :=
    Nat.Primrec.pair .id (.const _)
  refine (((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp_primrec hg).map_primrec
    Nat.Primrec.pred).of_eq fun n => ?_
  have h : adviceTable (fun _ => a) (Nat.pair n (Encodable.encode ([] : List ℕ))) = a n + 1 := by
    have := adviceTable_pair_prefixCode (fun _ => a) 0 n 0
    rwa [prefixCode_def, PiNat.res_zero, ite_eq_left fun _ _ => rfl] at this
  rw [PFun.coe_val, h, Part.map_some, Nat.pred_succ, PFun.coe_val]

-- So the advice table of the constant map at a noncomputable stream is not computable.
example {a : ℕ → ℕ} (ha : ¬ Computable a) : ¬ Computable (adviceTable fun _ => a) := fun h =>
  ha <| Partrec.nat_iff.2 <| (recursiveIn_adviceTable_const a).partrec_of_oracle fun _ hg =>
    Set.mem_singleton_iff.1 hg ▸ Partrec.nat_iff.1 h

-- For `x ↦ (n ↦ x 0)`, the empty prefix does not determine the output.
example (x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun y _ => y 0) (Nat.pair n (prefixCode x 0)) = 0 := by
  rw [adviceTable_pair_prefixCode, ite_eq_right]
  intro h
  have := h (fun _ => x 0 + 1) (PiNat.mem_cylinder_iff.2 fun i hi => absurd hi (Nat.not_lt_zero i))
  omega

-- The prefix of length `1` does, with entry `x 0 + 1`.
example (x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun y _ => y 0) (Nat.pair n (prefixCode x 1)) = x 0 + 1 := by
  rw [adviceTable_pair_prefixCode,
    ite_eq_left fun y hy => PiNat.mem_cylinder_iff.1 hy 0 Nat.one_pos]

end TauCeti.Examples.TypeTwo
