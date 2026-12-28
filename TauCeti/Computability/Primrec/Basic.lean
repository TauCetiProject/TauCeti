/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive-recursive maps of products and sums

Applying primitive-recursive maps to the two components of a pair (`Prod.map`) or to the two
summands of a sum (`Sum.map`) is primitive recursive, for the standard encodings of products and
sums. Renaming the letters of words along a primitive-recursive map is an instance. Case analysis
on a sum along maps depending primitive recursively on a parameter (`Sum.elim`) is primitive
recursive, jointly in the parameter and the element of the sum (`Primrec₂.sumElim`). Selecting
one of two paired values by the parity of a first component is primitive recursive
(`Primrec.unpair_parity_select`), and so is `Bool.toNat` (`Primrec.bool_toNat`).
-/

public section

namespace Primrec

variable {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

/-- Applying primitive-recursive maps to the two components of a pair is primitive recursive. -/
theorem prodMap {f : α → γ} {g : β → δ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Prod.map f g) :=
  (hf.comp fst).pair (hg.comp snd)

/-- Applying primitive-recursive maps to the two summands of a sum is primitive recursive. -/
theorem sumMap {f : α → γ} {g : β → δ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.map f g) :=
  sumCasesOn .id (sumInl.comp (hf.comp snd)).to₂ (sumInr.comp (hg.comp snd)).to₂

/-- `Bool.toNat` is primitive recursive. -/
theorem bool_toNat : Primrec Bool.toNat :=
  (cond .id (const 1) (const 0)).of_eq fun b => by cases b <;> rfl

/-- **Selection by parity.** On `Nat.pair n (Nat.pair a b)`, returning `a` for even `n` and `b`
for odd `n` is primitive recursive. -/
theorem unpair_parity_select : Primrec fun p : ℕ =>
    if p.unpair.1 % 2 = 0 then p.unpair.2.unpair.1 else p.unpair.2.unpair.2 :=
  ite (Primrec.eq.comp (nat_mod.comp (fst.comp unpair) (const 2)) (const 0))
    (fst.comp <| unpair.comp <| snd.comp unpair) (snd.comp <| unpair.comp <| snd.comp unpair)

end Primrec

namespace Primrec₂

open Primrec

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-- Case analysis on a sum along maps depending primitive recursively on a parameter is primitive
recursive, jointly in the parameter and the element of the sum. -/
theorem sumElim {f : α → β → σ} {g : α → γ → σ} (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun a (x : β ⊕ γ) => Sum.elim (f a) (g a) x :=
  sumCasesOn snd (hf.comp (fst.comp fst) snd).to₂ (hg.comp (fst.comp fst) snd).to₂

end Primrec₂
