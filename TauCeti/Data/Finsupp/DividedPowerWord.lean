/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Content

/-!
# Words with divided powers

A word with divided powers `i₁^(m₁) ⋯ i_s^(m_s)` is recorded as the list
`[(i₁, m₁), …, (i_s, m_s)] : List (I × ℕ)`. It has length `m₁ + ⋯ + m_s`
(`TauCeti.dividedPowerWordLength`) and content `m₁α_(i₁) + ⋯ + m_sα_(i_s)`
(`TauCeti.dividedPowerWordContent`), an element of `I →₀ ℕ` whose degree is the length
(`TauCeti.degree_dividedPowerWordContent`). The linear combination of a family `v` with coefficients
the content is the weighted sum `m₁ v_(i₁) + ⋯ + m_s v_(i_s)` along the word
(`TauCeti.linearCombination_dividedPowerWordContent`). Expanding each power to a block of
repeated letters yields a word of this content (`TauCeti.content_dividedPowerWordSequence`).

These words index the products of divided powers in the quantized enveloping algebras, and the
divided-power idempotents of the quiver Hecke algebras.
-/

public section

namespace TauCeti

variable {I : Type*}

/-- The length `m₁ + ⋯ + m_s` of the word with divided powers `i₁^(m₁) ⋯ i_s^(m_s)`, recorded as
`[(i₁, m₁), …, (i_s, m_s)]`. -/
-- The body is exposed: the quiver Hecke idempotent of `(i, m) :: w` is a concatenation in the
-- algebra on `m + dividedPowerWordLength w` strands, so this number must reduce definitionally.
@[expose] def dividedPowerWordLength (w : List (I × ℕ)) : ℕ := (w.map Prod.snd).sum

theorem dividedPowerWordLength_def (w : List (I × ℕ)) :
    dividedPowerWordLength w = (w.map Prod.snd).sum := (rfl)

@[simp]
theorem dividedPowerWordLength_nil : dividedPowerWordLength ([] : List (I × ℕ)) = 0 := (rfl)

@[simp]
theorem dividedPowerWordLength_cons (c : I) (m : ℕ) (w : List (I × ℕ)) :
    dividedPowerWordLength ((c, m) :: w) = m + dividedPowerWordLength w := (rfl)

/-- The content `m₁α_(i₁) + ⋯ + m_sα_(i_s)` of the word with divided powers
`i₁^(m₁) ⋯ i_s^(m_s)`. -/
noncomputable def dividedPowerWordContent (w : List (I × ℕ)) : I →₀ ℕ :=
  (w.map fun p => Finsupp.single p.1 p.2).sum

theorem dividedPowerWordContent_def (w : List (I × ℕ)) :
    dividedPowerWordContent w = (w.map fun p => Finsupp.single p.1 p.2).sum := (rfl)

@[simp]
theorem dividedPowerWordContent_nil : dividedPowerWordContent ([] : List (I × ℕ)) = 0 := (rfl)

@[simp]
theorem dividedPowerWordContent_cons (c : I) (m : ℕ) (w : List (I × ℕ)) :
    dividedPowerWordContent ((c, m) :: w) = Finsupp.single c m + dividedPowerWordContent w :=
  (rfl)

/-- The degree of the content of a word with divided powers is the length of the word. -/
@[simp]
theorem degree_dividedPowerWordContent (w : List (I × ℕ)) :
    (dividedPowerWordContent w).degree = dividedPowerWordLength w := by
  simp [dividedPowerWordContent_def, dividedPowerWordLength_def, map_list_sum, Function.comp_def]

/-- The linear combination of a family `v` whose coefficients are the content of a word with
divided powers is the weighted sum `m₁ v_(i₁) + ⋯ + m_s v_(i_s)` along the word. -/
theorem linearCombination_dividedPowerWordContent {M : Type*} [AddCommMonoid M] (v : I → M)
    (w : List (I × ℕ)) :
    Finsupp.linearCombination ℕ v (dividedPowerWordContent w) =
      (w.map fun p => p.2 • v p.1).sum := by
  simp [dividedPowerWordContent_def, map_list_sum, Function.comp_def]

/-- The sequence `i₁ ⋯ i₁ ⋯ i_s ⋯ i_s` underlying the word with divided powers
`i₁^(m₁) ⋯ i_s^(m_s)`, each letter `iₐ` repeated `mₐ` times. -/
def dividedPowerWordSequence : (w : List (I × ℕ)) → Fin (dividedPowerWordLength w) → I
  | [] => Fin.elim0
  | (c, m) :: w => Fin.append (fun _ : Fin m => c) (dividedPowerWordSequence w)

theorem dividedPowerWordSequence_cons (c : I) (m : ℕ) (w : List (I × ℕ)) :
    dividedPowerWordSequence ((c, m) :: w) =
      Fin.append (fun _ : Fin m => c) (dividedPowerWordSequence w) := (rfl)

/-- The underlying sequence of a one-letter word is constant. -/
@[simp]
theorem dividedPowerWordSequence_singleton (c : I) (m : ℕ) :
    dividedPowerWordSequence [(c, m)] = fun _ : Fin m => c := by
  rw [dividedPowerWordSequence_cons,
    Fin.append_right_nil _ _ dividedPowerWordLength_nil]
  rfl

/-- Expanding a word with divided powers preserves its content. -/
@[simp]
theorem content_dividedPowerWordSequence (w : List (I × ℕ)) :
    Sym.content (dividedPowerWordSequence w) = dividedPowerWordContent w := by
  induction w with
  | nil =>
    rw [dividedPowerWordContent_nil, ← Finsupp.degree_eq_zero_iff, Sym.degree_content,
      dividedPowerWordLength_nil]
  | cons p w ih =>
    obtain ⟨c, m⟩ := p
    rw [dividedPowerWordContent_cons, ← ih, ← Sym.content_const]
    exact (congrArg Sym.content (dividedPowerWordSequence_cons c m w)).trans
      (Sym.content_append _ _)

end TauCeti
