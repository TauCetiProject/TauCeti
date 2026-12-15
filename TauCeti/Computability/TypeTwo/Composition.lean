/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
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
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- A program computing `g`, followed by a query: on input `n` it returns the oracle at `g n`. -/
private theorem eval_comp_oracle {O : ℕ →. ℕ} {c : Code} {g : ℕ → ℕ}
    (hc : ∀ n, Code.eval O c n = Part.some (g n)) (n : ℕ) :
    Code.eval O (.comp .oracle c) n = O (g n) := by
  rw [Code.eval_comp, hc, Code.eval_oracle]
  exact Part.bind_some _ _

/-- The relocated queries read `join p x` inside `join (join p q) x`: address `2 j` moves to
`4 j`, and address `2 j + 1` stays. -/
private theorem eval_relocate {r : Code}
    (hr : ∀ O n, Code.eval O r n = Part.some (if n % 2 = 0 then 2 * n else n)) (p q x : ℕ → ℕ) :
    Code.eval (join (join p q) x : ℕ →. ℕ) (.comp .oracle r) = (join p x : ℕ →. ℕ) := by
  funext z
  rw [eval_comp_oracle (hr _), PFun.coe_val, PFun.coe_val, Part.some_inj]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · rw [ite_eq_left (Nat.mul_mod_right 2 k), ← mul_assoc, show 2 * 2 * k = 2 * (2 * k) by ring,
      join_two_mul, join_two_mul, join_two_mul]
  · rw [ite_eq_right (by omega), join_two_mul_add_one, join_two_mul_add_one]

/-- The substituted queries of `eG` read `join q (F x)` inside `join (join p q) x`: an even address
`2 k` reads `q k` at `4 k + 2`, and an odd address `2 k + 1` runs the relocated program `R` for `F`
on `k`. Both branches are evaluated; this is legitimate because `R` halts on every input. -/
private theorem eval_query {a h s R : Code} {p q x : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (ha : ∀ O n, Code.eval O a n = Part.some (4 * (n / 2) + 2))
    (hh : ∀ O n, Code.eval O h n = Part.some (n / 2))
    (hs : ∀ O n, Code.eval O s n =
      Part.some (if n.unpair.1 % 2 = 0 then n.unpair.2.unpair.1 else n.unpair.2.unpair.2))
    (hR : ∀ k, Code.eval (join (join p q) x : ℕ →. ℕ) R k = Part.some (F x k)) :
    Code.eval (join (join p q) x : ℕ →. ℕ)
        (.comp s (.pair (.pair .left .right) (.pair (.comp .oracle a) (.comp R h)))) =
      (join q (F x) : ℕ →. ℕ) := by
  funext z
  have h1 : Code.eval (join (join p q) x : ℕ →. ℕ) (.comp R h) z = Part.some (F x (z / 2)) := by
    rw [Code.eval_comp, hh]
    exact (Part.bind_some _ _).trans (hR _)
  rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_pair_left_right z),
    Code.eval_pair_of_left_eq_some
      (eval_comp_oracle (O := (join (join p q) x : ℕ →. ℕ)) (ha _) z), PFun.coe_val, h1,
    Part.map_some, Part.map_some]
  refine (Part.bind_some _ _).trans ?_
  rw [hs]
  refine Part.some_inj.2 ?_
  simp only [Nat.unpair_pair]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · rw [ite_eq_left (Nat.mul_mod_right 2 k), Nat.mul_div_cancel_left k two_pos,
      show 4 * k + 2 = 2 * (2 * k + 1) by ring, join_two_mul, join_two_mul_add_one, join_two_mul]
  · rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, join_two_mul_add_one]

/-- **Composition with joined advice.** One primitive recursive operation on programs composes a
computation relative to `p` and one relative to `q` into a computation of the composite relative
to `join p q`. -/
theorem exists_compose :
    ∃ c : Code → Code → Code, Primrec₂ c ∧
      ∀ (p q : ℕ → ℕ) (eF eG : Code) (F G : (ℕ → ℕ) → ℕ → ℕ),
        ComputesIn p eF F → ComputesIn q eG G → ComputesIn (join p q) (c eF eG) (G ∘ F) := by
  -- programs for the relocation of addresses, the address `4 ⌊z / 2⌋ + 2`, halving, and the
  -- selection by the parity of the first component
  obtain ⟨r, hr⟩ := Code.exists_code_of_computable (g := fun a => if a % 2 = 0 then 2 * a else a)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
      (Primrec.nat_mul.comp (.const 2) .id) .id).to_comp
  obtain ⟨a, ha⟩ := Code.exists_code_of_computable (g := fun z => 4 * (z / 2) + 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (Primrec.nat_div.comp .id (.const 2)))
      (.const 2)).to_comp
  obtain ⟨h, hh⟩ := Code.exists_code_of_computable (g := fun z => z / 2)
    (Primrec.nat_div.comp .id (.const 2)).to_comp
  obtain ⟨s, hs⟩ := Code.exists_code_of_computable
    (g := fun w => if w.unpair.1 % 2 = 0 then w.unpair.2.unpair.1 else w.unpair.2.unpair.2)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (.const 2))
        (.const 0))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp
  let Q : Code → Code := fun eF =>
    .comp s (.pair (.pair .left .right)
      (.pair (.comp .oracle a) (.comp (eF.subst (.comp .oracle r)) h)))
  refine ⟨fun eF eG => eG.subst (Q eF), ?_, fun p q eF eG F G hF hG => ?_⟩
  · have hQ : Primrec Q := Code.primrec₂_comp.comp (.const s) <| Code.primrec₂_pair.comp
      (.const _) <| Code.primrec₂_pair.comp (.const _) <| Code.primrec₂_comp.comp
        (Code.primrec₂_subst.comp .id (.const _)) (.const h)
    exact Code.primrec₂_subst.comp .snd (hQ.comp .fst)
  refine computesIn_iff.2 fun x n => ?_
  have hQx := eval_query (R := eF.subst (.comp .oracle r)) (q := q) (x := x) ha hh hs fun k => by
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

end TauCeti.TypeTwo
