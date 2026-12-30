/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Jump.Iterate
import TauCeti.Computability.Jump.Compiler.Reduction

/-!
# The `ω`-jump of a set

The **`ω`-jump** `Z⁽ω⁾` of a set `Z ⊆ ℕ` is the uniform join of all its finite iterated jumps:
`Z.omegaJump = {⟨n, x⟩ | x ∈ Z⁽ⁿ⁾}`, using Mathlib's `Nat.pair`/`Nat.unpair`. It sits strictly
above every finite iterated jump `Z⁽ⁿ⁾` in the Turing order.

Monotonicity uses the iterated jump compiler `TauCeti.Oracle.Single.Code.jumpProgram` together
with the uniform one-one reduction `Set.exists_primrec_oneOneReducible_jump_uniform` from any set
`Z` to its jump `Z'`, yielding a one-one reduction `A⁽ω⁾ ≤₁ B⁽ω⁾` whenever `A ≤_T B`.

## Main definitions

* `Set.omegaJump`: the `ω`-jump `Z⁽ω⁾ = {⟨n, x⟩ | x ∈ Z⁽ⁿ⁾}` of a set `Z ⊆ ℕ`.

## Main results

* `Set.mem_omegaJump`, `Set.pair_mem_omegaJump`: membership characterizations.
* `Set.oneOneReducible_iterate_jump_omegaJump`, `Set.turingReducible_iterate_jump_omegaJump`:
  every finite iterated jump `Z⁽ⁿ⁾` reduces one-one and Turing to `Z⁽ω⁾`.
* `Set.not_omegaJump_turingReducible_iterate_jump`: `Z⁽ω⁾` is not Turing reducible to any finite
  iterated jump `Z⁽ⁿ⁾`.
* `Set.oneOneReducible_omegaJump_omegaJump`, `Set.turingReducible_omegaJump_omegaJump`,
  `Set.oneOneEquiv_omegaJump_omegaJump`, `Set.turingEquivalent_omegaJump_omegaJump`: monotonicity
  and Turing-degree invariance of the `ω`-jump.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.6.9.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.
-/

public section

open TauCeti.Oracle.Single

namespace Set

variable (Z : Set ℕ) {A B : Set ℕ}

/-- The **`ω`-jump** `Z⁽ω⁾ = {⟨n, x⟩ | x ∈ Z⁽ⁿ⁾}` of a set `Z ⊆ ℕ`, encoding all finite
iterated jumps uniformly via `Nat.pair` and `Nat.unpair`. -/
def omegaJump (Z : Set ℕ) : Set ℕ :=
  {p | p.unpair.2 ∈ jump^[p.unpair.1] Z}

/-- `p ∈ Z⁽ω⁾` when the second coordinate of `p` belongs to the iterated jump indexed by the
first coordinate. -/
@[simp]
theorem mem_omegaJump {Z : Set ℕ} {p : ℕ} :
    p ∈ Z.omegaJump ↔ p.unpair.2 ∈ jump^[p.unpair.1] Z :=
  Iff.rfl

/-- `Nat.pair n x ∈ Z⁽ω⁾` exactly when `x ∈ Z⁽ⁿ⁾`. -/
theorem pair_mem_omegaJump {Z : Set ℕ} {n x : ℕ} :
    Nat.pair n x ∈ Z.omegaJump ↔ x ∈ jump^[n] Z := by
  simp

/-- Each finite iterated jump `Z⁽ⁿ⁾` reduces one-one to `Z⁽ω⁾`, via `x ↦ Nat.pair n x`. -/
theorem oneOneReducible_iterate_jump_omegaJump (n : ℕ) :
    OneOneReducible (· ∈ jump^[n] Z) (· ∈ Z.omegaJump) :=
  ⟨Nat.pair n, (Primrec₂.natPair.comp (Primrec.const n) Primrec.id).to_comp,
    fun _ _ h => (Nat.pair_eq_pair.1 h).2, fun _ => pair_mem_omegaJump.symm⟩

/-- Each finite iterated jump `Z⁽ⁿ⁾` is Turing reducible to `Z⁽ω⁾`. -/
theorem turingReducible_iterate_jump_omegaJump (n : ℕ) :
    TuringReducible (jump^[n] Z).oracle Z.omegaJump.oracle :=
  (oneOneReducible_iterate_jump_omegaJump Z n).to_many_one.turingReducible_oracle

/-- The `ω`-jump `Z⁽ω⁾` is not Turing reducible to any finite iterated jump `Z⁽ⁿ⁾`. -/
theorem not_omegaJump_turingReducible_iterate_jump (n : ℕ) :
    ¬TuringReducible Z.omegaJump.oracle (jump^[n] Z).oracle := fun h =>
  Z.not_iterate_jump_turingReducible_of_lt n.lt_succ_self
    ((turingReducible_iterate_jump_omegaJump Z (n + 1)).trans h)

/-- **The `ω`-jump is monotone:** if `A ≤_T B`, then `A⁽ω⁾` reduces one-one to `B⁽ω⁾`. -/
theorem oneOneReducible_omegaJump_omegaJump (h : TuringReducible A.oracle B.oracle) :
    OneOneReducible (· ∈ A.omegaJump) (· ∈ B.omegaJump) := by
  obtain ⟨d, hd⟩ := Code.turingReducible_iff_exists_code.1 h
  obtain ⟨f, hf, hfinj, hfj⟩ := exists_primrec_oneOneReducible_jump_uniform
  refine ⟨fun p => Nat.pair (p.unpair.1 + 1) ((Code.jumpProgram^[p.unpair.1] d).jumpIndex
      (f p.unpair.2)), ?_, ?_, ?_⟩
  · exact (Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair))
      (Code.primrec_jumpIndex_iterate_jumpProgram.comp
        ((Primrec.const d).pair
          ((Primrec.fst.comp Primrec.unpair).pair (hf.comp (Primrec.snd.comp Primrec.unpair)))))
      ).to_comp
  · intro p q hpq
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 hpq
    have h1' : p.unpair.1 = q.unpair.1 := Nat.succ.inj h1
    rw [h1'] at h2
    have h2' : p.unpair.2 = q.unpair.2 := hfinj (Code.jumpIndex_injective _ h2)
    rw [← Nat.pair_unpair p, ← Nat.pair_unpair q, h1', h2']
  · intro p
    dsimp only
    rw [mem_omegaJump, pair_mem_omegaJump,
      d.jumpIndex_mem_iterate_jump_iff hd p.unpair.1 (f p.unpair.2),
      Function.iterate_succ_apply', ← hfj]

/-- **The `ω`-jump is monotone:** if `A ≤_T B`, then `A⁽ω⁾ ≤_T B⁽ω⁾`. -/
theorem turingReducible_omegaJump_omegaJump (h : TuringReducible A.oracle B.oracle) :
    TuringReducible A.omegaJump.oracle B.omegaJump.oracle :=
  (oneOneReducible_omegaJump_omegaJump h).to_many_one.turingReducible_oracle

/-- Turing equivalent sets have one-one equivalent `ω`-jumps. -/
theorem oneOneEquiv_omegaJump_omegaJump (h : TuringEquivalent A.oracle B.oracle) :
    OneOneEquiv (· ∈ A.omegaJump) (· ∈ B.omegaJump) :=
  ⟨oneOneReducible_omegaJump_omegaJump h.1, oneOneReducible_omegaJump_omegaJump h.2⟩

/-- Turing equivalent sets have Turing equivalent `ω`-jumps. -/
theorem turingEquivalent_omegaJump_omegaJump (h : TuringEquivalent A.oracle B.oracle) :
    TuringEquivalent A.omegaJump.oracle B.omegaJump.oracle :=
  (oneOneEquiv_omegaJump_omegaJump h).to_many_one.turingEquivalent_oracle

end Set
