/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.PCSentence

/-!
# Examples of the PC sentence of a tree

The PC sentence of the empty tree has no model, since soundness would produce a branch of it, so
its projective class is empty. For the full tree on `Bool × ℕ`, every code on `ℕ`, expanded by the
standard witness structure of any branch, is a model, so the projective class of its PC sentence
contains every code.

The last examples show that the infinitary numeral axiom `∀ x, ⋁ₖ νₖ(x)` of the PC sentence is what
forces its models to be enumerated by the numerals. On `ℕ ⊕ ℤ`, let `zero` be `{inl 0}`, `succ` the
graph of `x ↦ x + 1` on both summands, and `branch` the graph of the identity. Then `zero` has
exactly one element, `succ` is the graph of an injective total function whose range misses `zero`,
and `branch` is the graph of a total function: these are the other axioms of the first two clauses.
But a chain of `k` successor steps from `zero` ends at `inl k`, so no element of the copy of `ℤ` is
a numeral, and by soundness no `L`-structure on `ℕ ⊕ ℤ` with these witness relations is a model of
the PC sentence of any tree.
-/

public section

open FirstOrder FirstOrder.Language Descriptive Descriptive.Tree TauCeti RelationalConfiguration

-- The PC sentence of the empty tree has no model.
example {L : Language} [∀ n, Countable (L.Relations n)] (M : Type) [L.Structure M]
    [pcWitnessLanguage.Structure M] :
    ¬ SentenceInf.Realize (pcSentence (L := L) (⊥ : tree (Bool × ℕ))) M := fun h => by
  obtain ⟨e, g, -, -, -, hg⟩ := exists_mem_body_of_realize_pcSentence h
  rw [body_bot] at hg
  exact hg

-- For the full tree, every code with the standard witness of the zero branch is a model.
example {L : Language} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (c : RelationalConfiguration L ℕ) :
    @SentenceInf.Realize (L.sum pcWitnessLanguage) ℕ (pcSentence (⊤ : tree (Bool × ℕ))) ℕ
      (@Language.sumStructure L pcWitnessLanguage ℕ c.toStructure (standardWitness fun _ => 0)) :=
  realize_pcSentence_standardWitness (mem_body.2 fun _ => trivial)

-- No structure lies in the projective class of the PC sentence of the empty tree.
example {L : Language} [∀ n, Countable (L.Relations n)] (M : Type) [L.Structure M] :
    ¬ (LHom.sumInl : L →ᴸ L.sum pcWitnessLanguage).PCMem (pcSentence (⊥ : tree (Bool × ℕ))) M :=
  fun h => by
    obtain ⟨e, g, hg⟩ := pcMem_pcSentence_iff.1 h
    rw [body_bot] at hg
    exact hg

namespace TauCeti.Examples.PCSentence

open Structure

/-- The witness relations on `ℕ ⊕ ℤ`: `zero` is `{inl 0}`, `succ` is the graph of `x ↦ x + 1` on
both summands, and `branch` is the graph of the identity. -/
def natSumIntWitnessRel : {n : ℕ} → PCWitnessRel n → (Fin n → ℕ ⊕ ℤ) → Prop
  | _, .zero, v => v 0 = .inl 0
  | _, .succ, v => v 1 = Sum.map (· + 1) (· + 1) (v 0)
  | _, .branch, v => v 1 = v 0

/-- The witness structure on `ℕ ⊕ ℤ` whose relations are `natSumIntWitnessRel`. -/
instance natSumIntWitness : pcWitnessLanguage.Structure (ℕ ⊕ ℤ) where
  funMap f := isEmptyElim f
  RelMap := natSumIntWitnessRel

/-- In the witness structure on `ℕ ⊕ ℤ`, `zero` holds exactly at `inl 0`. -/
@[simp]
theorem relMap_zero_iff (x : ℕ ⊕ ℤ) :
    RelMap (L := pcWitnessLanguage) PCWitnessRel.zero ![x] ↔ x = .inl 0 :=
  (Iff.rfl)

/-- In the witness structure on `ℕ ⊕ ℤ`, `succ` is the graph of `x ↦ x + 1` on both summands. -/
@[simp]
theorem relMap_succ_iff (x y : ℕ ⊕ ℤ) :
    RelMap (L := pcWitnessLanguage) PCWitnessRel.succ ![x, y] ↔
      y = Sum.map (· + 1) (· + 1) x :=
  (Iff.rfl)

/-- In the witness structure on `ℕ ⊕ ℤ`, `branch` is the graph of the identity. -/
@[simp]
theorem relMap_branch_iff (x y : ℕ ⊕ ℤ) :
    RelMap (L := pcWitnessLanguage) PCWitnessRel.branch ![x, y] ↔ y = x :=
  (Iff.rfl)

-- `zero` has exactly one element.
example : ∃! x : ℕ ⊕ ℤ, RelMap (L := pcWitnessLanguage) PCWitnessRel.zero ![x] := by
  simp only [relMap_zero_iff, existsUnique_eq]

-- `succ` is the graph of a total function.
example (x : ℕ ⊕ ℤ) : ∃! y : ℕ ⊕ ℤ, RelMap (L := pcWitnessLanguage) PCWitnessRel.succ ![x, y] := by
  simp only [relMap_succ_iff, existsUnique_eq]

-- That function is injective.
example (x y z : ℕ ⊕ ℤ) (hx : RelMap (L := pcWitnessLanguage) PCWitnessRel.succ ![x, z])
    (hy : RelMap (L := pcWitnessLanguage) PCWitnessRel.succ ![y, z]) : x = y :=
  Sum.map_injective.2 ⟨add_left_injective 1, add_left_injective 1⟩
    (((relMap_succ_iff x z).1 hx).symm.trans ((relMap_succ_iff y z).1 hy))

-- The range of `succ` misses `zero`.
example (x y : ℕ ⊕ ℤ) (hxy : RelMap (L := pcWitnessLanguage) PCWitnessRel.succ ![x, y]) :
    ¬ RelMap (L := pcWitnessLanguage) PCWitnessRel.zero ![y] := by
  rw [relMap_succ_iff] at hxy
  rw [relMap_zero_iff, hxy]
  cases x <;> simp

-- `branch` is the graph of a total function.
example (x : ℕ ⊕ ℤ) :
    ∃! y : ℕ ⊕ ℤ, RelMap (L := pcWitnessLanguage) PCWitnessRel.branch ![x, y] := by
  simp only [relMap_branch_iff, existsUnique_eq]

/-- The numeral axiom fails at the copy of `ℤ`: a chain of `k` successor steps starting in `zero`
ends at `inl k`, so `νₖ` holds only at `inl k`. -/
theorem eq_inl_of_chain : ∀ (k : ℕ) (x : Fin (k + 1) → ℕ ⊕ ℤ),
    RelMap (L := pcWitnessLanguage) PCWitnessRel.zero ![x 0] →
    (∀ j : Fin k, RelMap (L := pcWitnessLanguage) PCWitnessRel.succ
      ![x j.castSucc, x j.succ]) →
    x (Fin.last k) = .inl k
  | 0, x, h0, _ => (relMap_zero_iff _).1 h0
  | k + 1, x, h0, hs => by
    have ih := eq_inl_of_chain k (x ∘ Fin.castSucc) h0 fun j => hs j.castSucc
    have hk := (relMap_succ_iff _ _).1 (hs (Fin.last k))
    rw [Fin.succ_last, ← Function.comp_apply (f := x), ih] at hk
    simp [hk]

-- So no element of the copy of `ℤ` is a numeral.
example (z : ℤ) (k : ℕ) (x : Fin (k + 1) → ℕ ⊕ ℤ)
    (h0 : RelMap (L := pcWitnessLanguage) PCWitnessRel.zero ![x 0])
    (hs : ∀ j : Fin k, RelMap (L := pcWitnessLanguage) PCWitnessRel.succ
      ![x j.castSucc, x j.succ]) :
    x (Fin.last k) ≠ .inr z := by
  rw [eq_inl_of_chain k x h0 hs]
  exact Sum.inl_ne_inr

/-- Hence, whatever the `L`-structure on `ℕ ⊕ ℤ`, these witness relations make it a model of the PC
sentence of no tree: soundness would give a bijection `e : ℕ ⊕ ℤ ≃ ℕ` sending `zero` to `0` and
`succ` to the successor, which then sends each `inl n` to `n`, leaving no value for `inr 0`. -/
theorem not_realize_pcSentence {L : Language} [∀ n, Countable (L.Relations n)]
    [L.Structure (ℕ ⊕ ℤ)] (T : tree (Bool × ℕ)) :
    ¬ SentenceInf.Realize (pcSentence (L := L) T) (ℕ ⊕ ℤ) := by
  intro h
  obtain ⟨e, -, hz, hs, -, -⟩ := exists_mem_body_of_realize_pcSentence h
  have he : ∀ n : ℕ, e (.inl n) = n := by
    intro n
    induction n with
    | zero => exact (hz _).1 ((relMap_zero_iff _).2 rfl)
    | succ n ih => rw [(hs (.inl n) (.inl (n + 1))).1 ((relMap_succ_iff _ _).2 rfl), ih]
  exact Sum.inl_ne_inr (e.injective (he (e (.inr 0))))

end TauCeti.Examples.PCSentence
