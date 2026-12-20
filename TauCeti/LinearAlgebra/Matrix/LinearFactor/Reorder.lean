/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.AdjSwap
import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Reordering linear matrix factors by arbitrary permutations

For a word `ω : List (Fin (d - 1))`, `List.wordSwap ω X` applies `Fin.adjSwap` along `ω`
on `List.CanWordSwap ω X`, represented rationally by `TauCeti.wordSwapPresentation`.

For `σ : Equiv.Perm (Fin d)`, choosing `(permCoxeterSystem d).reducedWord σ` defines
`Equiv.Perm.factorReorder σ X` on the Zariski-open locus `Equiv.Perm.CanReorder σ X`.
The presentation is `TauCeti.factorReorderPresentation`. It normalizes `1` and `transposition i`,
preserves `TauCeti.charmatrixProd`, and permutes characteristic polynomials by `σ`.
Under pairwise coprime
characteristic polynomials it is unique, word-independent, and satisfies composition and inverse
laws. It commutes with conjugation and acts blockwise on block-diagonal tuples. Its domain
contains diagonal tuples with pairwise disjoint spectra, on which it permutes the factors by `σ`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4 and Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup TauCeti Fin

namespace TauCeti

section WordPresentation
variable (d : ℕ) (n R : Type*) [CommRing R] [Fintype n] [DecidableEq n]

/-- Rational-map presentation of `wordSwap ω`, composing `adjSwapPresentation` left to right. -/
noncomputable def wordSwapPresentation (ω : List (Fin (d - 1))) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  ω.foldl (fun p i ↦ (adjSwapPresentation d n R i).comp p) (RationalMapPresentation.id _ _)

@[simp] theorem wordSwapPresentation_nil :
    wordSwapPresentation d n R [] = RationalMapPresentation.id _ _ := (rfl)
@[simp] theorem wordSwapPresentation_singleton (i : Fin (d - 1)) :
    wordSwapPresentation d n R [i] = adjSwapPresentation d n R i := by simp [wordSwapPresentation]
/-- Appending a letter composes with `adjSwapPresentation` on the left. -/
theorem wordSwapPresentation_append_singleton (ω : List (Fin (d - 1))) (i : Fin (d - 1)) :
    wordSwapPresentation d n R (ω ++ [i]) =
      (adjSwapPresentation d n R i).comp (wordSwapPresentation d n R ω) := by
  simp [wordSwapPresentation]

end WordPresentation

end TauCeti

namespace List

section WordSwap
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for applying a sequence `ω` of adjacent swaps to `X`. -/
def CanWordSwap : List (Fin (d - 1)) → (Fin d → Matrix n n K) → Prop
  | [], _ => True
  | i :: ω, X => CanAdjSwap i X ∧ CanWordSwap ω (adjSwap i X)

@[simp] theorem canWordSwap_nil (X : Fin d → Matrix n n K) : CanWordSwap [] X := trivial
@[simp] theorem canWordSwap_cons (i : Fin (d - 1)) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    CanWordSwap (i :: ω) X ↔ CanAdjSwap i X ∧ CanWordSwap ω (adjSwap i X) := Iff.rfl

/-- Apply a sequence `ω` of adjacent swaps from left to right to `X`. -/
noncomputable def wordSwap (ω : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    Fin d → Matrix n n K := ω.foldl (fun Y i ↦ adjSwap i Y) X

@[simp] theorem wordSwap_nil (X : Fin d → Matrix n n K) : wordSwap [] X = X := (rfl)
@[simp] theorem wordSwap_cons (i : Fin (d - 1)) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) : wordSwap (i :: ω) X = wordSwap ω (adjSwap i X) := (rfl)
@[simp] theorem wordSwap_append (ω₁ ω₂ : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    wordSwap (ω₁ ++ ω₂) X = wordSwap ω₂ (wordSwap ω₁ X) := List.foldl_append
@[simp] theorem canWordSwap_append (ω₁ ω₂ : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    CanWordSwap (ω₁ ++ ω₂) X ↔ CanWordSwap ω₁ X ∧ CanWordSwap ω₂ (wordSwap ω₁ X) := by
  induction ω₁ generalizing X with
  | nil => simp
  | cons i ω₁ ih => simp [ih, and_assoc]

private theorem wordSwapPresentation_spec (ω : List (Fin (d - 1))) :
    (∀ X : Fin d → Matrix n n K,
      matrixTupleCoords d n K X ∈ (wordSwapPresentation d n K ω).dom ↔ CanWordSwap ω X) ∧
    (∀ X : Fin d → Matrix n n K, CanWordSwap ω X →
      (wordSwapPresentation d n K ω).eval (matrixTupleCoords d n K X) =
        matrixTupleCoords d n K (wordSwap ω X)) := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    refine ⟨fun X ↦ ?_, fun X hX ↦ ?_⟩
    · simp only [wordSwapPresentation_append_singleton, RationalMapPresentation.mem_dom_comp_iff,
        canWordSwap_append, canWordSwap_cons, canWordSwap_nil, and_true, ih.1 X]
      exact and_congr_right fun hω ↦ by rw [ih.2 X hω, mem_dom_adjSwapPresentation_iff]
    · simp only [canWordSwap_append, canWordSwap_cons, canWordSwap_nil, and_true] at hX
      rw [wordSwapPresentation_append_singleton,
        RationalMapPresentation.eval_comp _ _ ((ih.1 X).2 hX.1), ih.2 X hX.1,
        eval_adjSwapPresentation i hX.2, wordSwap_append, wordSwap_cons, wordSwap_nil]

/-- A tuple `X` lies in the domain of `wordSwapPresentation ω` iff `CanWordSwap ω X`. -/
@[simp] theorem mem_dom_wordSwapPresentation_iff (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords d n K X ∈ (wordSwapPresentation d n K ω).dom ↔ CanWordSwap ω X :=
  (wordSwapPresentation_spec ω).1 X

/-- On `CanWordSwap ω X`, evaluating `wordSwapPresentation ω` agrees with `wordSwap ω X`. -/
theorem eval_wordSwapPresentation (ω : List (Fin (d - 1))) {X : Fin d → Matrix n n K}
    (h : CanWordSwap ω X) :
    (wordSwapPresentation d n K ω).eval (matrixTupleCoords d n K X) =
      matrixTupleCoords d n K (wordSwap ω X) :=
  (wordSwapPresentation_spec ω).2 X h

/-- On `CanWordSwap ω X`, `wordSwap ω` preserves `charmatrixProd`. -/
theorem charmatrixProd_wordSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordSwap ω X) : charmatrixProd (wordSwap ω X) = charmatrixProd X := by
  induction ω generalizing X with
  | nil => rfl
  | cons i ω ih => exact (ih h.2).trans (charmatrixProd_adjSwap h.1)

/-- On `CanWordSwap ω X`, `wordSwap ω` permutes characteristic polynomials by
`(permCoxeterSystem d).wordProd ω`. -/
theorem charpoly_wordSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordSwap ω X) (k : Fin d) :
    (wordSwap ω X k).charpoly = (X ((permCoxeterSystem d).wordProd ω k)).charpoly := by
  induction ω generalizing X k with
  | nil => simp
  | cons i ω ih =>
    rw [wordSwap_cons, ih h.2 k, charpoly_adjSwap h.1]
    simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

/-- Reversing a valid swap sequence applies validly to its output. -/
theorem canWordSwap_reverse {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordSwap ω X) : CanWordSwap ω.reverse (wordSwap ω X) := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    simp only [canWordSwap_append, canWordSwap_cons, canWordSwap_nil, and_true] at h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, canWordSwap_cons,
      wordSwap_append, wordSwap_cons, wordSwap_nil]
    exact ⟨canAdjSwap_adjSwap h.2, by rw [adjSwap_adjSwap h.2]; exact ih h.1⟩

/-- Applying `ω.reverse` after `ω` recovers `X` on `CanWordSwap ω X`. -/
theorem wordSwap_reverse_wordSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordSwap ω X) : wordSwap ω.reverse (wordSwap ω X) = X := by
  induction ω generalizing X with
  | nil => rfl
  | cons i ω ih =>
    rw [List.reverse_cons, wordSwap_append, wordSwap_cons, wordSwap_cons, wordSwap_nil,
      ih h.2, adjSwap_adjSwap h.1]

/-- Simultaneous conjugation preserves and reflects `CanWordSwap ω`. -/
theorem canWordSwap_units_conj_iff (G : (Matrix n n K)ˣ) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    CanWordSwap ω (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) ↔
      CanWordSwap ω X := by
  induction ω generalizing X with
  | nil => simp
  | cons i ω ih =>
    rw [canWordSwap_cons, canWordSwap_cons, canAdjSwap_units_conj_iff, adjSwap_units_conj, ih]

/-- `wordSwap ω` commutes with simultaneous conjugation. -/
theorem wordSwap_units_conj (G : (Matrix n n K)ˣ) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    wordSwap ω (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * wordSwap ω X k * (↑G⁻¹ : Matrix n n K) := by
  unfold wordSwap
  exact List.foldl_hom
    (fun Y : Fin d → Matrix n n K ↦ fun k ↦ (G : Matrix n n K) * Y k * (↑G⁻¹ : Matrix n n K))
    fun Y i ↦ adjSwap_units_conj G i Y

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If a block-diagonal tuple lies in `CanWordSwap ω`, both block tuples do. -/
theorem CanWordSwap.of_fromBlocks {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanWordSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanWordSwap ω X₁ ∧ CanWordSwap ω X₂ := by
  induction ω generalizing X₁ X₂ with
  | nil => simp
  | cons i ω ih =>
    obtain ⟨h₁, h₂⟩ := CanAdjSwap.of_fromBlocks h.1
    have hrest := h.2; rw [adjSwap_fromBlocks h.1] at hrest
    obtain ⟨hr₁, hr₂⟩ := ih hrest
    exact ⟨⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩⟩

/-- On the combined domain, `wordSwap ω` acts blockwise on block-diagonal tuples. -/
theorem wordSwap_fromBlocks {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanWordSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    wordSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (wordSwap ω X₁ k) 0 0 (wordSwap ω X₂ k) := by
  induction ω generalizing X₁ X₂ with
  | nil => rfl
  | cons i ω ih =>
    have hrest := h.2; rw [adjSwap_fromBlocks h.1] at hrest
    rw [wordSwap_cons, wordSwap_cons, wordSwap_cons, adjSwap_fromBlocks h.1, ih hrest]

/-- Under pairwise coprime characteristic polynomials, a block-diagonal tuple lies in
`CanWordSwap ω` iff both block tuples do. -/
theorem canWordSwap_fromBlocks_iff {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (hcop : _root_.Pairwise fun i j ↦
      IsCoprime (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly
        (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly) :
    CanWordSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔
      CanWordSwap ω X₁ ∧ CanWordSwap ω X₂ := by
  induction ω generalizing X₁ X₂ with
  | nil => simp
  | cons i ω ih =>
    have hdet : sylvesterDet (fromBlocks (X₁ (strandSucc i)) 0 0 (X₂ (strandSucc i)))
        (fromBlocks (X₁ (strand i)) 0 0 (X₂ (strand i))) ≠ 0 :=
      (isUnit_sylvesterDet_of_isCoprime (hcop (strand_ne_strandSucc i))).ne_zero
    have hstep := canAdjSwap_fromBlocks_iff hdet
    refine ⟨CanWordSwap.of_fromBlocks, ?_⟩
    rintro ⟨⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩⟩
    have hhead : CanAdjSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) := hstep.2 ⟨h₁, h₂⟩
    refine ⟨hhead, ?_⟩
    rw [adjSwap_fromBlocks hhead]
    refine (ih fun a b hab ↦ ?_).2 ⟨hr₁, hr₂⟩
    have heq (k : Fin d) :
        (fromBlocks (adjSwap i X₁ k) 0 0 (adjSwap i X₂ k)).charpoly =
          (fromBlocks (X₁ (transposition i k)) 0 0 (X₂ (transposition i k))).charpoly := by
      rw [← congrFun (adjSwap_fromBlocks hhead) k, charpoly_adjSwap hhead k]
    dsimp only; rw [heq a, heq b]; exact hcop ((transposition i).injective.ne hab)

end Blocks

/-- Diagonal tuples with pairwise disjoint spectra lie in `CanWordSwap ω`. -/
theorem canWordSwap_diagonal (ω : List (Fin (d - 1))) {a : Fin d → n → K}
    (h : _root_.Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    CanWordSwap ω (fun k ↦ diagonal (a k)) := by
  induction ω generalizing a with
  | nil => simp
  | cons i ω ih =>
    have hhead := h (strand_ne_strandSucc i)
    refine ⟨canAdjSwap_diagonal hhead, ?_⟩
    rw [adjSwap_diagonal hhead]
    exact ih fun j k hjk ↦ h ((transposition i).injective.ne hjk)

/-- On diagonal tuples with pairwise disjoint spectra, `wordSwap ω` permutes entries. -/
theorem wordSwap_diagonal (ω : List (Fin (d - 1))) {a : Fin d → n → K}
    (h : _root_.Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    wordSwap ω (fun k ↦ diagonal (a k)) =
      fun k ↦ diagonal (a ((permCoxeterSystem d).wordProd ω k)) := by
  induction ω generalizing a with
  | nil => simp
  | cons i ω ih =>
    have hhead := h (strand_ne_strandSucc i)
    rw [wordSwap_cons, adjSwap_diagonal hhead,
      ih (fun j k hjk ↦ h ((transposition i).injective.ne hjk))]
    funext k; simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

end WordSwap

end List

open List

namespace TauCeti

section ReorderPresentation
variable (d : ℕ) (n R : Type*) [CommRing R] [Fintype n] [DecidableEq n]

/-- Rational-map presentation of `factorReorder σ` along `(permCoxeterSystem d).reducedWord σ`. -/
noncomputable def factorReorderPresentation (σ : Equiv.Perm (Fin d)) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  wordSwapPresentation d n R ((permCoxeterSystem d).reducedWord σ)

theorem factorReorderPresentation_def (σ : Equiv.Perm (Fin d)) :
    factorReorderPresentation d n R σ =
      wordSwapPresentation d n R ((permCoxeterSystem d).reducedWord σ) := (rfl)

@[simp] theorem factorReorderPresentation_one :
    factorReorderPresentation d n R (1 : Equiv.Perm (Fin d)) = RationalMapPresentation.id _ _ := by
  simp [factorReorderPresentation]

@[simp] theorem factorReorderPresentation_transposition (i : Fin (d - 1)) :
    factorReorderPresentation d n R (transposition i) = adjSwapPresentation d n R i := by
  rw [factorReorderPresentation, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]
  simp

end ReorderPresentation

end TauCeti

namespace Equiv.Perm

section Reorder
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for reordering `X` by `σ` along `(permCoxeterSystem d).reducedWord σ`. -/
def CanReorder (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) : Prop :=
  CanWordSwap ((permCoxeterSystem d).reducedWord σ) X

theorem canReorder_iff (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    CanReorder σ X ↔ CanWordSwap ((permCoxeterSystem d).reducedWord σ) X := Iff.rfl

/-- Reorder `X` along a reduced word for `σ`. On `CanReorder σ X`, this preserves
`charmatrixProd X` and the characteristic polynomial at `k` is that of `X (σ k)`. -/
noncomputable def factorReorder (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    Fin d → Matrix n n K := wordSwap ((permCoxeterSystem d).reducedWord σ) X

theorem factorReorder_def (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    factorReorder σ X = wordSwap ((permCoxeterSystem d).reducedWord σ) X := (rfl)

@[simp] theorem canReorder_one (X : Fin d → Matrix n n K) :
    CanReorder (1 : Equiv.Perm (Fin d)) X := by simp [CanReorder]
@[simp] theorem factorReorder_one (X : Fin d → Matrix n n K) :
    factorReorder (1 : Equiv.Perm (Fin d)) X = X := by simp [factorReorder]
@[simp] theorem canReorder_transposition (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    CanReorder (transposition i) X ↔ CanAdjSwap i X := by
  rw [CanReorder, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]; simp
@[simp] theorem factorReorder_transposition (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    factorReorder (transposition i) X = adjSwap i X := by
  rw [factorReorder, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]; simp

/-- A tuple `X` lies in the domain of `factorReorderPresentation σ` iff `CanReorder σ X`. -/
@[simp] theorem mem_dom_factorReorderPresentation_iff (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords d n K X ∈ (factorReorderPresentation d n K σ).dom ↔ CanReorder σ X :=
  mem_dom_wordSwapPresentation_iff _ X

/-- On `CanReorder σ X`, evaluating `factorReorderPresentation σ` agrees with
`factorReorder σ X`. -/
theorem eval_factorReorderPresentation (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) :
    (factorReorderPresentation d n K σ).eval (matrixTupleCoords d n K X) =
      matrixTupleCoords d n K (factorReorder σ X) :=
  eval_wordSwapPresentation _ h

/-- On `CanReorder σ X`, `factorReorder σ` preserves `charmatrixProd`. -/
theorem charmatrixProd_factorReorder {σ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) : charmatrixProd (factorReorder σ X) = charmatrixProd X :=
  charmatrixProd_wordSwap h

/-- On `CanReorder σ X`, `factorReorder σ` permutes characteristic polynomials by `σ`. -/
theorem charpoly_factorReorder {σ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) (k : Fin d) :
    (factorReorder σ X k).charpoly = (X (σ k)).charpoly := by
  simpa only [factorReorder, CoxeterSystem.wordProd_reducedWord] using charpoly_wordSwap h k

/-- With pairwise coprime characteristic polynomials, `factorReorder σ X` is uniquely determined
by preserving `charmatrixProd` and permuting characteristic polynomials by `σ`. -/
theorem factorReorder_eq_iff {σ : Equiv.Perm (Fin d)} {X Y : Fin d → Matrix n n K}
    (h : CanReorder σ X) (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    factorReorder σ X = Y ↔
      charmatrixProd Y = charmatrixProd X ∧ ∀ k, (Y k).charpoly = (X (σ k)).charpoly := by
  refine ⟨fun heq ↦ heq ▸ ⟨charmatrixProd_factorReorder h, charpoly_factorReorder h⟩, ?_⟩
  rintro ⟨hprod, hchar⟩
  refine eq_of_charmatrixProd_eq ((charmatrixProd_factorReorder h).trans hprod.symm)
    (fun k ↦ (charpoly_factorReorder h k).trans (hchar k).symm) fun i j hij ↦ ?_
  dsimp only
  rw [charpoly_factorReorder h i, charpoly_factorReorder h j]
  exact hcop (σ.injective.ne hij)

/-- Under pairwise coprime characteristic polynomials, the reordered factorization exists
and is unique on `CanReorder σ X`. -/
theorem existsUnique_charmatrixProd_eq_and_charpoly_eq_of_canReorder {σ : Equiv.Perm (Fin d)}
    {X : Fin d → Matrix n n K} (h : CanReorder σ X)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    ∃! Y : Fin d → Matrix n n K,
      charmatrixProd Y = charmatrixProd X ∧ ∀ k, (Y k).charpoly = (X (σ k)).charpoly :=
  ⟨factorReorder σ X, ⟨charmatrixProd_factorReorder h, charpoly_factorReorder h⟩,
    fun _ hY ↦ ((factorReorder_eq_iff h hcop).2 hY).symm⟩

/-- Under pairwise coprime characteristic polynomials, any word representing `σ` produces
 `factorReorder σ X` on the common domain. -/
theorem wordSwap_eq_factorReorder {ω : List (Fin (d - 1))} {σ : Equiv.Perm (Fin d)}
    {X : Fin d → Matrix n n K} (hω : (permCoxeterSystem d).wordProd ω = σ)
    (h₁ : CanWordSwap ω X) (h₂ : CanReorder σ X)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    wordSwap ω X = factorReorder σ X :=
  ((factorReorder_eq_iff h₂ hcop).2
    ⟨charmatrixProd_wordSwap h₁, fun k ↦ by rw [charpoly_wordSwap h₁ k, hω]⟩).symm

/-- Composition law for `factorReorder` under pairwise coprime characteristic polynomials. -/
theorem factorReorder_factorReorder {σ τ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly)
    (h₁ : CanReorder σ X) (h₂ : CanReorder τ (factorReorder σ X))
    (h₁₂ : CanReorder (σ * τ) X) :
    factorReorder τ (factorReorder σ X) = factorReorder (σ * τ) X :=
  ((factorReorder_eq_iff h₁₂ hcop).2
    ⟨(charmatrixProd_factorReorder h₂).trans (charmatrixProd_factorReorder h₁),
      fun k ↦ by
        rw [charpoly_factorReorder h₂ k, charpoly_factorReorder h₁ (τ k),
          Equiv.Perm.mul_apply]⟩).symm

/-- Inverse law for `factorReorder` under pairwise coprime characteristic polynomials. -/
theorem factorReorder_inv_factorReorder {σ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly)
    (h₁ : CanReorder σ X) (h₂ : CanReorder σ⁻¹ (factorReorder σ X)) :
    factorReorder σ⁻¹ (factorReorder σ X) = X := by
  simpa using factorReorder_factorReorder hcop h₁ h₂ (by simp)

/-- Simultaneous conjugation preserves and reflects `CanReorder σ`. -/
theorem canReorder_units_conj_iff (G : (Matrix n n K)ˣ) (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) :
    CanReorder σ (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) ↔
      CanReorder σ X := canWordSwap_units_conj_iff G _ X

/-- `factorReorder σ` commutes with simultaneous conjugation. -/
theorem factorReorder_units_conj (G : (Matrix n n K)ˣ) (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) :
    factorReorder σ (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * factorReorder σ X k * (↑G⁻¹ : Matrix n n K) :=
  wordSwap_units_conj G _ X

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Reorderability of a block diagonal tuple implies reorderability of each block. -/
theorem CanReorder.of_fromBlocks {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanReorder σ X₁ ∧ CanReorder σ X₂ := CanWordSwap.of_fromBlocks h

/-- Under pairwise coprimality of the full characteristic polynomials, a block diagonal
tuple is reorderable exactly when both blocks are reorderable. -/
theorem canReorder_fromBlocks_iff {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (hcop : Pairwise fun i j ↦
      IsCoprime (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly
        (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly) :
    CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔
      CanReorder σ X₁ ∧ CanReorder σ X₂ := canWordSwap_fromBlocks_iff hcop

/-- On the reorderable locus, reordering a block diagonal tuple acts on each block. -/
theorem factorReorder_fromBlocks {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    factorReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (factorReorder σ X₁ k) 0 0 (factorReorder σ X₂ k) :=
  wordSwap_fromBlocks h

end Blocks

/-- Diagonal tuples with pairwise disjoint spectra lie in `CanReorder σ`. -/
theorem canReorder_diagonal (σ : Equiv.Perm (Fin d)) {a : Fin d → n → K}
    (h : Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    CanReorder σ (fun k ↦ diagonal (a k)) := canWordSwap_diagonal _ h

/-- On diagonal tuples with pairwise disjoint spectra, `factorReorder σ` permutes entries. -/
theorem factorReorder_diagonal (σ : Equiv.Perm (Fin d)) {a : Fin d → n → K}
    (h : Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    factorReorder σ (fun k ↦ diagonal (a k)) = fun k ↦ diagonal (a (σ k)) := by
  simpa only [factorReorder, CoxeterSystem.wordProd_reducedWord] using
    wordSwap_diagonal ((permCoxeterSystem d).reducedWord σ) h

/-- If `K` has `d` distinct elements, `(factorReorderPresentation d n K σ).dom` is nonempty. -/
theorem dom_factorReorderPresentation_nonempty_of_injective (σ : Equiv.Perm (Fin d))
    {c : Fin d → K} (hc : Function.Injective c) :
    (factorReorderPresentation d n K σ).dom.Nonempty := by
  refine ⟨matrixTupleCoords d n K (fun i ↦ diagonal fun _ ↦ c i), ?_⟩
  rw [mem_dom_factorReorderPresentation_iff]
  exact canReorder_diagonal σ fun _ _ hij _ _ ↦ hc.ne hij

/-- Over an infinite field `K`, `(factorReorderPresentation d n K σ).dom` is nonempty. -/
theorem dom_factorReorderPresentation_nonempty (d : ℕ) (n K : Type*) [Field K] [Infinite K]
    [Fintype n] [DecidableEq n] (σ : Equiv.Perm (Fin d)) :
    (factorReorderPresentation d n K σ).dom.Nonempty :=
  dom_factorReorderPresentation_nonempty_of_injective σ
    ((Infinite.natEmbedding K).injective.comp Fin.val_injective)

end Reorder

end Equiv.Perm
