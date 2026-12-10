/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Basic
public import TauCeti.ModelTheory.Infinitary.EM.SkolemTower

/-!
# The finite stages of the Skolem tower

A **stage** of the Skolem tower is a language together with a set of its `Lω₁ω` formulas in bound
positions. The **successor stage** of `(L, Γ)` is `(L.sum (skolemLanguage Γ), Γ')`, where `Γ'` is
the successor family `skolemSuccFragment Γ`: the closure under components, negation and
substitution of terms of the images of the formulas of `Γ`, together with the witness axioms of
the new Skolem symbols. The language of a stage embeds into that of its successor by the left
injection `LHom.sumInl`, and the image of each formula of the stage belongs to the successor
family.

Iterating from a stage `s₀` gives the finite stages `skolemStage s₀ k` of the Skolem tower,
`k : ℕ`. Stage zero is `s₀` itself: its formulas need not form a fragment. Each later stage is a
successor family, so it is closed under components, negation and substitution. When the language
of `s₀` has countably many function and relation symbols and its set of formulas is countable,
every stage has countably many symbols and countably many formulas.

The stage languages have the universe signature `Language.{max u v, v}`, and the successor
operation preserves it: the Skolem symbols are indexed by formulas, which live in `max u v`, and no
relation symbols are added. A language whose relation symbols live in a larger universe than its
function symbols does not have this signature. The countable case `Language.{0, 0}` is
`u = v = 0`.

## Main definitions

* `FirstOrder.Language.SkolemStage`: a language with a set of its formulas.
* `FirstOrder.Language.SkolemStage.succ`: the successor stage, which adjoins the Skolem symbols of
  the formulas.
* `FirstOrder.Language.SkolemStage.toSucc`: the inclusion of the language of a stage into that of
  its successor.
* `FirstOrder.Language.skolemStage s₀ k`: the `k`-th finite stage of the Skolem tower over `s₀`.

## Main results

* `FirstOrder.Language.SkolemStage.onBoundedFormulaInf_mem_succ_formulas`: the inclusion carries
  each formula of a stage into the successor stage.
* `FirstOrder.Language.countable_skolemStage`: over a stage zero with countably many function
  symbols and countably many formulas, every finite stage has countably many function symbols and
  countably many formulas.
* `FirstOrder.Language.countable_relations_skolemStage`: no stage adds relation symbols, so every
  finite stage has countably many relation symbols when stage zero does.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge
  University Press, 2016, Exercise 1.24 and the proof of Theorem 5.2.
* The recursion follows `LocalStage.succ` and `localStage` in
  `InfinitaryLogic/Methods/LocalTower.lean` of cameronfreer/infinitary-logic, revision 518a366.
  There the countability of each stage is stored in the stage; here it is proved about the stages.
-/

public section

universe u v

namespace FirstOrder.Language

/-- A **stage** of the Skolem tower: a language with a set of its formulas in bound positions. -/
structure SkolemStage where
  /-- The language of the stage. -/
  language : Language.{max u v, v}
  /-- The formulas of the stage. -/
  formulas : Set (Σ n, language.BoundedFormulaω Empty n)

namespace SkolemStage

variable (s : SkolemStage.{u, v})

/-- The **successor stage**: adjoin the Skolem symbols of the formulas of `s`, and take the
successor family of those formulas. -/
@[expose]
def succ : SkolemStage.{u, v} where
  language := s.language.sum (skolemLanguage s.formulas)
  formulas := (skolemSuccFragment s.formulas : Set _)

/-- The inclusion of the language of a stage into that of its successor. -/
def toSucc : s.language →ᴸ s.succ.language :=
  LHom.sumInl

variable {s}

/-- The inclusion carries each formula of a stage into the successor stage. -/
theorem onBoundedFormulaInf_mem_succ_formulas {n : ℕ} {ψ : s.language.BoundedFormulaω Empty n}
    (hψ : (⟨n, ψ⟩ : Σ n, s.language.BoundedFormulaω Empty n) ∈ s.formulas) :
    (⟨n, s.toSucc.onBoundedFormulaInf ψ⟩ : Σ n, s.succ.language.BoundedFormulaω Empty n) ∈
      s.succ.formulas :=
  onBoundedFormulaInf_mem_skolemSuccFragment hψ

/-- The successor stage has countably many function symbols when the stage has countably many
function symbols and countably many formulas. -/
theorem countable_functions_succ [Countable (Σ n, s.language.Functions n)]
    (hs : s.formulas.Countable) : Countable (Σ n, s.succ.language.Functions n) :=
  have := countable_functions_skolemLanguage hs
  countable_functions_sum

/-- The successor stage has countably many formulas when the stage has countably many function
symbols and countably many formulas. -/
theorem countable_formulas_succ [Countable (Σ n, s.language.Functions n)]
    (hs : s.formulas.Countable) : s.succ.formulas.Countable :=
  countable_skolemSuccFragment hs

/-- The successor stage adds no relation symbols, so it has countably many relation symbols when
the stage does. -/
instance countable_relations_succ [Countable (Σ n, s.language.Relations n)] :
    Countable (Σ n, s.succ.language.Relations n) :=
  have : Countable (Σ n, (skolemLanguage s.formulas).Relations n) :=
    Function.Injective.countable (f := Sigma.fst) fun a _ _ => Empty.elim a.2
  countable_relations_sum

end SkolemStage

/-- The **finite stages of the Skolem tower** over `s₀`: stage zero is `s₀`, and each later stage
is the successor of the previous one. -/
@[expose]
def skolemStage (s₀ : SkolemStage.{u, v}) : ℕ → SkolemStage.{u, v}
  | 0 => s₀
  | k + 1 => (skolemStage s₀ k).succ

variable (s₀ : SkolemStage.{u, v})

/-- Stage zero of the Skolem tower is the supplied stage. -/
@[simp]
theorem skolemStage_zero : skolemStage s₀ 0 = s₀ :=
  (rfl)

/-- Each later stage of the Skolem tower is the successor of the previous one. -/
@[simp]
theorem skolemStage_succ (k : ℕ) : skolemStage s₀ (k + 1) = (skolemStage s₀ k).succ :=
  (rfl)

/-- **Forward transport.** The inclusion of stage `k` into stage `k + 1` carries each formula of
stage `k` into stage `k + 1`. -/
theorem onBoundedFormulaInf_mem_skolemStage_succ {k n : ℕ}
    {ψ : (skolemStage s₀ k).language.BoundedFormulaω Empty n}
    (hψ : (⟨n, ψ⟩ : Σ n, (skolemStage s₀ k).language.BoundedFormulaω Empty n) ∈
      (skolemStage s₀ k).formulas) :
    (⟨n, (skolemStage s₀ k).toSucc.onBoundedFormulaInf ψ⟩ :
      Σ n, (skolemStage s₀ (k + 1)).language.BoundedFormulaω Empty n) ∈
        (skolemStage s₀ (k + 1)).formulas :=
  SkolemStage.onBoundedFormulaInf_mem_succ_formulas hψ

/-- **Countability.** When stage zero has countably many function symbols and countably many
formulas, so does every finite stage of the Skolem tower. -/
theorem countable_skolemStage [Countable (Σ n, s₀.language.Functions n)]
    (h₀ : s₀.formulas.Countable) (k : ℕ) :
    Countable (Σ n, (skolemStage s₀ k).language.Functions n) ∧
      (skolemStage s₀ k).formulas.Countable := by
  induction k with
  | zero => exact ⟨‹_›, h₀⟩
  | succ k ih =>
    have := ih.1
    exact ⟨SkolemStage.countable_functions_succ ih.2, SkolemStage.countable_formulas_succ ih.2⟩

/-- No stage of the Skolem tower adds relation symbols, so every finite stage has countably many
relation symbols when stage zero does. -/
theorem countable_relations_skolemStage [Countable (Σ n, s₀.language.Relations n)] (k : ℕ) :
    Countable (Σ n, (skolemStage s₀ k).language.Relations n) := by
  induction k with
  | zero => exact ‹_›
  | succ k ih => exact SkolemStage.countable_relations_succ

end FirstOrder.Language
