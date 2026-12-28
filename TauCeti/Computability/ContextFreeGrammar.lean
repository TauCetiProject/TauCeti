/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.ContextFreeGrammar
public import TauCeti.Computability.Language

/-!
# Families of languages and context-free grammars

Assign a language `L s` to every symbol `s` of a context-free grammar, and to a string of symbols
the concatenation of the languages of its symbols. This file compares this language with the set of
words of terminals that the string derives. Together, the two inclusions identify the language of a
grammar with a language that is given in another way, without a separate analysis of derivations.

* `ContextFreeGrammar.derives_of_mem_list_prod_map`: if each symbol `s` of a string derives the
  words of `L s`, then the string derives the words of its language.
* `ContextFreeGrammar.Derives.mem_list_prod_map`: suppose that `L a` contains the word `a` for each
  terminal `a`, and that the language of the left side of each rule contains that of its right side.
  Then a string of symbols only derives words of its language.
* `ContextFreeGrammar.language_le`: in this case, the language of the initial nonterminal contains
  the language of the grammar.
-/

public section

namespace ContextFreeGrammar

variable {T : Type*} {g : ContextFreeGrammar T} {L : Symbol T g.NT → Language T}
  {m : List (Symbol T g.NT)} {l : List T}

/-- If each symbol of a string derives the words of its language, then the string derives the words
of the concatenation of these languages. -/
theorem derives_of_mem_list_prod_map (hL : ∀ s ∈ m, ∀ l ∈ L s, g.Derives [s] (l.map .terminal))
    (hl : l ∈ (m.map L).prod) : g.Derives m (l.map .terminal) := by
  induction m generalizing l with
  | nil =>
    obtain rfl : l = [] := by simpa using hl
    rfl
  | cons s m ih =>
    rw [List.map_cons, List.prod_cons] at hl
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hl
    rw [List.map_append]
    rw [List.forall_mem_cons] at hL
    exact ((hL.1 u hu).append_right m).trans ((ih hL.2 hv).append_left _)

/-- Suppose that the language of each terminal contains the terminal, and that the language of the
left side of each rule contains the concatenation of the languages of the symbols on its right side.
Then a string of symbols only derives words in the concatenation of the languages of its symbols. -/
theorem Derives.mem_list_prod_map (h : g.Derives m (l.map .terminal))
    (hT : ∀ a, [a] ∈ L (.terminal a))
    (hL : ∀ ρ ∈ g.rules, (ρ.output.map L).prod ≤ L (.nonterminal ρ.input)) :
    l ∈ (m.map L).prod := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    induction l with
    | nil => simp
    | cons a l ih => exact Language.mem_mul.mpr ⟨[a], hT a, l, ih, rfl⟩
  | head h _ ih =>
    obtain ⟨ρ, hρ, h⟩ := h
    obtain ⟨a, b, rfl, rfl⟩ := h.exists_parts
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at ih ⊢
    refine Language.le_def.mp ?_ l ih
    gcongr
    exact hL ρ hρ

/-- Suppose that the language of each terminal contains the terminal, and that the language of the
left side of each rule contains the concatenation of the languages of the symbols on its right side.
Then the language of the initial nonterminal contains the language of the grammar. -/
theorem language_le (hT : ∀ a, [a] ∈ L (.terminal a))
    (hL : ∀ ρ ∈ g.rules, (ρ.output.map L).prod ≤ L (.nonterminal ρ.input)) :
    g.language ≤ L (.nonterminal g.initial) :=
  Language.le_def.mpr fun l hl => by
    simpa using ((mem_language_iff g l).mp hl).mem_list_prod_map hT hL

end ContextFreeGrammar
