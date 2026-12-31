/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Primrec
public import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.Primrec.List

/-!
# Oracle-relative computability of bounded simulation

Bounded evaluation accepts optional answers uniformly computable in the same oracle family
as the evaluation. The simulator computes a finite initial segment of those answers and then
uses the primitive-recursive evaluator. Only the first `k` answers are needed for fuel `k`,
including to certify failure. Total oracles are the special case in which every answer is present.

This allows a computable approximation of an oracle to be passed to a bounded simulator,
without assuming that its oracle answers are primitive recursive. In particular it supports
approximations to computations in a Turing jump relative to the original oracle. It also records
that the optional answers `setAnswers X` of a set oracle `X` are computable in `{X.oracle}`.

-/

public section

namespace TauCeti.Oracle.Single.Code

/-- The optional oracle answers `setAnswers X` of a set `X` are computable in `{X.oracle}`. -/
theorem computableIn_setAnswers (X : Set ℕ) :
    ComputableIn {X.oracle} (setAnswers X) :=
  (Primrec.option_some.computableIn.comp X.computableIn_indicator).of_eq fun z =>
    congrArg Part.some (setAnswers_apply X z).symm

variable {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}

/-- Bounded evaluation of optional answers uniformly computable in `G` is uniformly computable
in `G`. With fuel `k`, the simulator needs only the first `k` answers. -/
theorem computableIn_evaln_option {σ : α → ℕ → Option ℕ} (hσ : ComputableIn₂ G σ) :
    ComputableIn G fun p : α × ℕ × Code × ℕ =>
      evaln (σ p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  hσ.computableIn_of_primrec_range_map_option
    (F := fun τ k (q : Code × ℕ) => evaln τ k q.1 q.2)
    (primrec_evaln Primrec.list_getElem?_bind_id)
    fun a k q => evaln_range_map_option (σ a) k q.1 q.2

/-- Bounded evaluation against a uniformly oracle-computable family of total oracles is
oracle-computable, uniformly in the family parameter, fuel, program and input. -/
theorem computableIn_evaln {σ : α → ℕ → ℕ} (hσ : ComputableIn₂ G σ) :
    ComputableIn G fun p : α × ℕ × Code × ℕ =>
      evaln (fun z => some (σ p.1 z)) p.2.1 p.2.2.1 p.2.2.2 :=
  computableIn_evaln_option (σ := fun a z => some (σ a z))
    (Primrec.option_some.computableIn.comp hσ)

/-- Bounded evaluation against `setAnswers C` is computable in any oracle family `G` that
computes `C.indicator 1`, uniformly in fuel, program and input. -/
theorem computableIn_evaln_setAnswers {C : Set ℕ}
    (hC : ComputableIn G (C.indicator (1 : ℕ → ℕ))) :
    ComputableIn G fun p : ℕ × Code × ℕ => evaln (setAnswers C) p.1 p.2.1 p.2.2 := by
  have hC₂ : ComputableIn₂ G fun (_ : ℕ) z => C.indicator (1 : ℕ → ℕ) z :=
    hC.comp ComputableIn.snd
  have hargs : Primrec fun p : ℕ × Code × ℕ => (0, p.1, p.2.1, p.2.2) :=
    (Primrec.const 0).pair Primrec.id
  refine ((computableIn_evaln hC₂).comp hargs.computableIn).of_eq fun p => ?_
  rw [← funext (setAnswers_apply C)]

/-- Decoding `h.output` into a primcodable type `β` and binding to an oracle-computable
continuation `k` is binary oracle-computable. -/
theorem computableIn₂_decode_output_bind {β γ : Type*} [Primcodable β] [Primcodable γ]
    {k : α → β → Option γ} (hk : ComputableIn₂ G k) :
    ComputableIn₂ G fun (a : α) (h : Halt) =>
      (Encodable.decode (α := β) h.output).bind (k a) := by
  have hdec : ComputableIn G fun q : α × Halt => Encodable.decode (α := β) q.2.output :=
    ((Primrec.decode (α := β)).comp (Halt.primrec_output.comp Primrec.snd)).computableIn
  have hk' : ComputableIn₂ G fun (q : α × Halt) (b : β) => k q.1 b :=
    hk.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)
  exact hdec.option_bind hk'

end TauCeti.Oracle.Single.Code
