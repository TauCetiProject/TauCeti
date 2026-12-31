/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Substitution.Basic

/-!
# Composition with joined advice

One primitive recursive operation `c` on programs composes relative computations: if `eF` computes
`F` relative to `p` and `eG` computes `G` relative to `q`, then `c eF eG` computes `G ∘ F` relative
to `join p q`.

The composite runs on the oracle `join (join p q) x`, which holds the two advice streams and the
input at the following addresses.

| Address  | Value   |
|----------|---------|
| `4 j`     | `p j`   |
| `4 j + 2` | `q j`   |
| `2 j + 1` | `x j`   |

The queries of `eF` are relocated, address `2 j` to `4 j` and address `2 j + 1` unchanged, so
that it reads `join p x` inside that oracle. In `eG`, a query at `2 k` becomes a query at `4 k + 2`,
which reads `q k`, and a query at `2 k + 1` becomes a run of the relocated `eF` on input `k`, which
returns `F x k`. Both replacements are query substitutions (`Code.subst`).

The replacement query program evaluates both branches, the query at `4 ⌊z / 2⌋ + 2` and the run of
the relocated `eF` on `⌊z / 2⌋`, and keeps the one selected by the parity of the address `z`. This
is legitimate because `eF` computes a total map: under `ComputesIn p eF F` it halts on every input,
so the unused branch cannot make the composite diverge. The construction does not carry over to
partial stream maps, where the unused branch may diverge.

## Main results

* `TauCeti.TypeTwo.exists_compose`: the operation on programs, primitive recursive and uniform in
  the advice streams, programs and maps.
* `TauCeti.TypeTwo.Type2ComputableIn.comp`: composites of relatively computable maps are
  computable relative to the joined advice.
* `TauCeti.TypeTwo.Type2Computable.comp`: composites of Type-2 computable maps are Type-2
  computable.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- The relocated queries read `join p x` inside `join (join p q) x`: address `2 j` moves to
`4 j`, and address `2 j + 1` stays. -/
private theorem eval_relocate {r : Code}
    (hr : ∀ O n, Code.eval O r n = Part.some (if n % 2 = 0 then 2 * n else n)) (p q x : ℕ → ℕ) :
    Code.eval (join (join p q) x : ℕ →. ℕ) (.comp .oracle r) = (join p x : ℕ →. ℕ) := by
  funext z
  rw [Code.eval_comp_oracle (hr _ z), PFun.coe_val, PFun.coe_val, Part.some_inj]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · rw [ite_eq_left (Nat.mul_mod_right 2 k), join_two_mul, join_two_mul, join_two_mul]
  · have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hodd, join_two_mul_add_one, join_two_mul_add_one]

/-- The substituted queries of `eG` read `join q (F x)` inside `join (join p q) x`: an even address
`2 k` reads `q k` at `4 k + 2`, and an odd address `2 k + 1` runs the relocated program `R` for `F`
on `k`. Both branches are evaluated; this is legitimate because `R` halts on every input. -/
private theorem eval_query {a R : Code} {J : Code → Code → Code}
    {p q x : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (ha : ∀ O k, Code.eval O a k = Part.some (4 * k + 2))
    (hJ : ∀ {O : ℕ →. ℕ} {c₁ c₂ : Code} (n : ℕ) {u v : ℕ},
      Code.eval O c₁ (n / 2) = Part.some u → Code.eval O c₂ (n / 2) = Part.some v →
        Code.eval O (J c₁ c₂) n = Part.some (if n % 2 = 0 then u else v))
    (hR : ∀ k, Code.eval (join (join p q) x : ℕ →. ℕ) R k = Part.some (F x k)) :
    Code.eval (join (join p q) x : ℕ →. ℕ) (J (.comp .oracle a) R) =
      (join q (F x) : ℕ →. ℕ) := by
  funext z
  -- the query at `4 ⌊z / 2⌋ + 2` returns the value of the total oracle there
  have h0 : Code.eval (join (join p q) x : ℕ →. ℕ) (.comp .oracle a) (z / 2) =
      Part.some (join (join p q) x (4 * (z / 2) + 2)) :=
    (Code.eval_comp_oracle (ha _ (z / 2))).trans (PFun.coe_val _ _)
  rw [hJ z h0 (hR (z / 2)), PFun.coe_val, Part.some_inj]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · -- the even address `2 k` reads `q k` at `4 k + 2`
    have hdiv : 2 * k / 2 = k := by omega
    have haddr : 4 * k + 2 = 2 * (2 * k + 1) := by omega
    rw [ite_eq_left (Nat.mul_mod_right 2 k), hdiv, haddr, join_two_mul, join_two_mul_add_one,
      join_two_mul]
  · -- the odd address `2 k + 1` reads `F x k`
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_right hodd, hdiv, join_two_mul_add_one]

/-- **Composition with joined advice.** One primitive recursive operation on programs composes a
computation relative to `p` and one relative to `q` into a computation of the composite relative
to `join p q`. -/
theorem exists_compose :
    ∃ c : Code → Code → Code, Primrec₂ c ∧
      ∀ (p q : ℕ → ℕ) (eF eG : Code) (F G : (ℕ → ℕ) → ℕ → ℕ),
        ComputesIn p eF F → ComputesIn q eG G → ComputesIn (join p q) (c eF eG) (G ∘ F) := by
  -- programs for relocating addresses, computing `4 k + 2`, and forming the parity join
  obtain ⟨r, hr⟩ := Code.exists_code_of_computable (g := fun a => if a % 2 = 0 then 2 * a else a)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
      (Primrec.nat_mul.comp (.const 2) .id) .id).to_comp
  obtain ⟨a, ha⟩ := Code.exists_code_of_computable (g := fun k => 4 * k + 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .id) (.const 2)).to_comp
  obtain ⟨J, hJ_prim, hJ⟩ := Code.exists_parityJoin
  let Q : Code → Code := fun eF => J (.comp .oracle a) (eF.subst (.comp .oracle r))
  refine ⟨fun eF eG => eG.subst (Q eF), ?_, fun p q eF eG F G hF hG => ?_⟩
  · have hQ : Primrec Q := hJ_prim.comp (.const _) (Code.primrec₂_subst.comp .id (.const _))
    exact Code.primrec₂_subst.comp .snd (hQ.comp .fst)
  refine computesIn_iff.2 fun x n => ?_
  have hQx := eval_query (R := eF.subst (.comp .oracle r)) (q := q) (x := x) ha hJ fun k => by
    rw [Code.eval_subst, eval_relocate hr, computesIn_iff.1 hF]
  rw [Code.eval_subst, hQx, computesIn_iff.1 hG]
  rfl

/-- Composites of relatively computable maps are computable relative to the joined advice. -/
theorem Type2ComputableIn.comp {p q : ℕ → ℕ} {F G : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn p F) (hG : Type2ComputableIn q G) :
    Type2ComputableIn (join p q) (G ∘ F) := by
  obtain ⟨c, -, hc⟩ := exists_compose
  obtain ⟨eF, hF⟩ := type2ComputableIn_iff.1 hF
  obtain ⟨eG, hG⟩ := type2ComputableIn_iff.1 hG
  exact type2ComputableIn_iff.2 ⟨c eF eG, hc p q eF eG F G hF hG⟩

/-- Type-2 computable maps are closed under composition. -/
theorem Type2Computable.comp {F G : (ℕ → ℕ) → ℕ → ℕ}
    (hG : Type2Computable G) (hF : Type2Computable F) :
    Type2Computable (G ∘ F) := by
  obtain ⟨eG, hG⟩ := type2Computable_iff.1 hG
  obtain ⟨eF, hF⟩ := type2Computable_iff.1 hF
  exact type2Computable_iff.2 ⟨eG.subst eF, fun x n => by
    have hx : Code.eval (x : ℕ →. ℕ) eF = (F x : ℕ →. ℕ) :=
      funext fun k => (hF x k).trans (PFun.coe_val _ k).symm
    rw [Code.eval_subst, hx, hG (F x) n]
    rfl⟩

end TauCeti.TypeTwo
