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

For a word `ω : List (Fin (d - 1))`, `List.wordFactorSwap ω X` applies `Fin.adjFactorSwap` along `ω`
on `List.CanWordFactorSwap ω X`, represented rationally by `TauCeti.wordFactorSwapPresentation`.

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

/-- Rational-map presentation of `wordFactorSwap ω`, composing `adjFactorSwapPresentation` left
to right. -/
noncomputable def wordFactorSwapPresentation (ω : List (Fin (d - 1))) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  ω.foldl (fun p i ↦ (adjFactorSwapPresentation d n R i).comp p) (RationalMapPresentation.id _ _)

@[simp] theorem wordFactorSwapPresentation_nil :
    wordFactorSwapPresentation d n R [] = RationalMapPresentation.id _ _ := (rfl)
@[simp] theorem wordFactorSwapPresentation_singleton (i : Fin (d - 1)) :
    wordFactorSwapPresentation d n R [i] = adjFactorSwapPresentation d n R i :=
      by simp [wordFactorSwapPresentation]
/-- Appending a letter composes with `adjFactorSwapPresentation` on the left. -/
theorem wordFactorSwapPresentation_append_singleton (ω : List (Fin (d - 1))) (i : Fin (d - 1)) :
    wordFactorSwapPresentation d n R (ω ++ [i]) =
      (adjFactorSwapPresentation d n R i).comp (wordFactorSwapPresentation d n R ω) := by
  simp [wordFactorSwapPresentation]

end WordPresentation

end TauCeti

namespace List

section WordFactorSwap
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for applying a sequence `ω` of adjacent swaps to `X`. -/
def CanWordFactorSwap : List (Fin (d - 1)) → (Fin d → Matrix n n K) → Prop
  | [], _ => True
  | i :: ω, X => CanAdjFactorSwap i X ∧ CanWordFactorSwap ω (adjFactorSwap i X)

@[simp] theorem canWordFactorSwap_nil (X : Fin d → Matrix n n K) : CanWordFactorSwap [] X := trivial
@[simp] theorem canWordFactorSwap_cons (i : Fin (d - 1)) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    CanWordFactorSwap (i :: ω) X ↔
      CanAdjFactorSwap i X ∧ CanWordFactorSwap ω (adjFactorSwap i X) := Iff.rfl

/-- Apply a sequence `ω` of adjacent swaps from left to right to `X`. -/
noncomputable def wordFactorSwap (ω : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    Fin d → Matrix n n K := ω.foldl (fun Y i ↦ adjFactorSwap i Y) X

@[simp] theorem wordFactorSwap_nil (X : Fin d → Matrix n n K) : wordFactorSwap [] X = X := (rfl)
@[simp] theorem wordFactorSwap_cons (i : Fin (d - 1)) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) : wordFactorSwap (i :: ω) X = wordFactorSwap ω (adjFactorSwap i
      X) := (rfl)
@[simp] theorem wordFactorSwap_append (ω₁ ω₂ : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    wordFactorSwap (ω₁ ++ ω₂) X = wordFactorSwap ω₂ (wordFactorSwap ω₁ X) := List.foldl_append
@[simp] theorem canWordFactorSwap_append (ω₁ ω₂ : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    CanWordFactorSwap (ω₁ ++ ω₂) X ↔
      CanWordFactorSwap ω₁ X ∧ CanWordFactorSwap ω₂ (wordFactorSwap ω₁ X) := by
  induction ω₁ generalizing X with
  | nil => simp
  | cons i ω₁ ih => simp [ih, and_assoc]

private theorem wordFactorSwapPresentation_spec (ω : List (Fin (d - 1))) :
    (∀ X : Fin d → Matrix n n K,
      matrixTupleCoords (Fin d) n n K X ∈ (wordFactorSwapPresentation d n K ω).dom ↔
        CanWordFactorSwap ω X) ∧
    (∀ X : Fin d → Matrix n n K, CanWordFactorSwap ω X →
      (wordFactorSwapPresentation d n K ω).eval (matrixTupleCoords (Fin d) n n K X) =
        matrixTupleCoords (Fin d) n n K (wordFactorSwap ω X)) := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    refine ⟨fun X ↦ ?_, fun X hX ↦ ?_⟩
    · simp only [wordFactorSwapPresentation_append_singleton,
      RationalMapPresentation.mem_dom_comp_iff,
        canWordFactorSwap_append, canWordFactorSwap_cons, canWordFactorSwap_nil, and_true, ih.1 X]
      exact and_congr_right fun hω ↦ by rw [ih.2 X hω, mem_dom_adjFactorSwapPresentation_iff]
    · simp only [canWordFactorSwap_append, canWordFactorSwap_cons, canWordFactorSwap_nil,
      and_true] at hX
      rw [wordFactorSwapPresentation_append_singleton,
        RationalMapPresentation.eval_comp _ _ ((ih.1 X).2 hX.1), ih.2 X hX.1,
        eval_adjFactorSwapPresentation i hX.2, wordFactorSwap_append, wordFactorSwap_cons,
          wordFactorSwap_nil]

/-- A tuple `X` lies in the domain of `wordFactorSwapPresentation ω` iff `CanWordFactorSwap ω X`. -/
@[simp] theorem mem_dom_wordFactorSwapPresentation_iff (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (wordFactorSwapPresentation d n K ω).dom ↔
      CanWordFactorSwap ω X :=
  (wordFactorSwapPresentation_spec ω).1 X

/-- On `CanWordFactorSwap ω X`, evaluating `wordFactorSwapPresentation ω` agrees with
`wordFactorSwap ω X`. -/
theorem eval_wordFactorSwapPresentation (ω : List (Fin (d - 1))) {X : Fin d → Matrix n n K}
    (h : CanWordFactorSwap ω X) :
    (wordFactorSwapPresentation d n K ω).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (wordFactorSwap ω X) :=
  (wordFactorSwapPresentation_spec ω).2 X h

/-- On `CanWordFactorSwap ω X`, `wordFactorSwap ω` preserves `charmatrixProd`. -/
theorem charmatrixProd_wordFactorSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordFactorSwap ω X) : charmatrixProd (wordFactorSwap ω X) = charmatrixProd X := by
  induction ω generalizing X with
  | nil => rfl
  | cons i ω ih => exact (ih h.2).trans (charmatrixProd_adjFactorSwap h.1)

/-- On `CanWordFactorSwap ω X`, `wordFactorSwap ω` permutes characteristic polynomials by
`(permCoxeterSystem d).wordProd ω`. -/
theorem charpoly_wordFactorSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordFactorSwap ω X) (k : Fin d) :
    (wordFactorSwap ω X k).charpoly = (X ((permCoxeterSystem d).wordProd ω k)).charpoly := by
  induction ω generalizing X k with
  | nil => simp
  | cons i ω ih =>
    rw [wordFactorSwap_cons, ih h.2 k, charpoly_adjFactorSwap h.1]
    simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

/-- Reversing a valid swap sequence applies validly to its output. -/
theorem canWordFactorSwap_reverse {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordFactorSwap ω X) : CanWordFactorSwap ω.reverse (wordFactorSwap ω X) := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    simp only [canWordFactorSwap_append, canWordFactorSwap_cons, canWordFactorSwap_nil,
      and_true] at h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, canWordFactorSwap_cons,
      wordFactorSwap_append, wordFactorSwap_cons, wordFactorSwap_nil]
    exact ⟨canAdjFactorSwap_adjFactorSwap h.2,
      by rw [adjFactorSwap_adjFactorSwap h.2]; exact ih h.1⟩

/-- Applying `ω.reverse` after `ω` recovers `X` on `CanWordFactorSwap ω X`. -/
theorem wordFactorSwap_reverse_wordFactorSwap {ω : List (Fin (d - 1))} {X : Fin d → Matrix n n K}
    (h : CanWordFactorSwap ω X) : wordFactorSwap ω.reverse (wordFactorSwap ω X) = X := by
  induction ω generalizing X with
  | nil => rfl
  | cons i ω ih =>
    rw [List.reverse_cons, wordFactorSwap_append, wordFactorSwap_cons, wordFactorSwap_cons,
      wordFactorSwap_nil,
      ih h.2, adjFactorSwap_adjFactorSwap h.1]

/-- Simultaneous conjugation preserves and reflects `CanWordFactorSwap ω`. -/
theorem canWordFactorSwap_units_conj_iff (G : (Matrix n n K)ˣ) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    CanWordFactorSwap ω (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) ↔
      CanWordFactorSwap ω X := by
  induction ω generalizing X with
  | nil => simp
  | cons i ω ih =>
    rw [canWordFactorSwap_cons, canWordFactorSwap_cons, canAdjFactorSwap_units_conj_iff,
      adjFactorSwap_units_conj, ih]

/-- `wordFactorSwap ω` commutes with simultaneous conjugation. -/
theorem wordFactorSwap_units_conj (G : (Matrix n n K)ˣ) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    wordFactorSwap ω (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * wordFactorSwap ω X k * (↑G⁻¹ : Matrix n n K) := by
  unfold wordFactorSwap
  exact List.foldl_hom
    (fun Y : Fin d → Matrix n n K ↦ fun k ↦ (G : Matrix n n K) * Y k * (↑G⁻¹ : Matrix n n K))
    fun Y i ↦ adjFactorSwap_units_conj G i Y

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If a block-diagonal tuple lies in `CanWordFactorSwap ω`, both block tuples do. -/
theorem CanWordFactorSwap.of_fromBlocks {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanWordFactorSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanWordFactorSwap ω X₁ ∧ CanWordFactorSwap ω X₂ := by
  induction ω generalizing X₁ X₂ with
  | nil => simp
  | cons i ω ih =>
    obtain ⟨h₁, h₂⟩ := CanAdjFactorSwap.of_fromBlocks h.1
    have hrest := h.2; rw [adjFactorSwap_fromBlocks h.1] at hrest
    obtain ⟨hr₁, hr₂⟩ := ih hrest
    exact ⟨⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩⟩

/-- On the combined domain, `wordFactorSwap ω` acts blockwise on block-diagonal tuples. -/
theorem wordFactorSwap_fromBlocks {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanWordFactorSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    wordFactorSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (wordFactorSwap ω X₁ k) 0 0 (wordFactorSwap ω X₂ k) := by
  induction ω generalizing X₁ X₂ with
  | nil => rfl
  | cons i ω ih =>
    have hrest := h.2; rw [adjFactorSwap_fromBlocks h.1] at hrest
    rw [wordFactorSwap_cons, wordFactorSwap_cons, wordFactorSwap_cons,
      adjFactorSwap_fromBlocks h.1, ih hrest]

/-- Under pairwise coprime characteristic polynomials, a block-diagonal tuple lies in
`CanWordFactorSwap ω` iff both block tuples do. -/
theorem canWordFactorSwap_fromBlocks_iff {ω : List (Fin (d - 1))}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (hcop : _root_.Pairwise fun i j ↦
      IsCoprime (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly
        (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly) :
    CanWordFactorSwap ω (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔
      CanWordFactorSwap ω X₁ ∧ CanWordFactorSwap ω X₂ := by
  induction ω generalizing X₁ X₂ with
  | nil => simp
  | cons i ω ih =>
    have hdet : sylvesterDet (fromBlocks (X₁ (strandSucc i)) 0 0 (X₂ (strandSucc i)))
        (fromBlocks (X₁ (strand i)) 0 0 (X₂ (strand i))) ≠ 0 :=
      (isUnit_sylvesterDet_of_isCoprime (hcop (strand_ne_strandSucc i))).ne_zero
    have hstep := canAdjFactorSwap_fromBlocks_iff hdet
    refine ⟨CanWordFactorSwap.of_fromBlocks, ?_⟩
    rintro ⟨⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩⟩
    have hhead : CanAdjFactorSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) := hstep.2 ⟨h₁, h₂⟩
    refine ⟨hhead, ?_⟩
    rw [adjFactorSwap_fromBlocks hhead]
    refine (ih fun a b hab ↦ ?_).2 ⟨hr₁, hr₂⟩
    have heq (k : Fin d) :
        (fromBlocks (adjFactorSwap i X₁ k) 0 0 (adjFactorSwap i X₂ k)).charpoly =
          (fromBlocks (X₁ (transposition i k)) 0 0 (X₂ (transposition i k))).charpoly := by
      rw [← congrFun (adjFactorSwap_fromBlocks hhead) k, charpoly_adjFactorSwap hhead k]
    dsimp only; rw [heq a, heq b]; exact hcop ((transposition i).injective.ne hab)

end Blocks

/-- Diagonal tuples with pairwise disjoint spectra lie in `CanWordFactorSwap ω`. -/
theorem canWordFactorSwap_diagonal (ω : List (Fin (d - 1))) {a : Fin d → n → K}
    (h : _root_.Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    CanWordFactorSwap ω (fun k ↦ diagonal (a k)) := by
  induction ω generalizing a with
  | nil => simp
  | cons i ω ih =>
    have hhead := h (strand_ne_strandSucc i)
    refine ⟨canAdjFactorSwap_diagonal hhead, ?_⟩
    rw [adjFactorSwap_diagonal hhead]
    exact ih fun j k hjk ↦ h ((transposition i).injective.ne hjk)

/-- On diagonal tuples with pairwise disjoint spectra, `wordFactorSwap ω` permutes entries. -/
theorem wordFactorSwap_diagonal (ω : List (Fin (d - 1))) {a : Fin d → n → K}
    (h : _root_.Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    wordFactorSwap ω (fun k ↦ diagonal (a k)) =
      fun k ↦ diagonal (a ((permCoxeterSystem d).wordProd ω k)) := by
  induction ω generalizing a with
  | nil => simp
  | cons i ω ih =>
    have hhead := h (strand_ne_strandSucc i)
    rw [wordFactorSwap_cons, adjFactorSwap_diagonal hhead,
      ih (fun j k hjk ↦ h ((transposition i).injective.ne hjk))]
    funext k; simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

end WordFactorSwap

end List

open List

namespace TauCeti

section ReorderPresentation
variable (d : ℕ) (n R : Type*) [CommRing R] [Fintype n] [DecidableEq n]

/-- Rational-map presentation of `factorReorder σ` along `(permCoxeterSystem d).reducedWord σ`. -/
noncomputable def factorReorderPresentation (σ : Equiv.Perm (Fin d)) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  wordFactorSwapPresentation d n R ((permCoxeterSystem d).reducedWord σ)

theorem factorReorderPresentation_def (σ : Equiv.Perm (Fin d)) :
    factorReorderPresentation d n R σ =
      wordFactorSwapPresentation d n R ((permCoxeterSystem d).reducedWord σ) := (rfl)

@[simp] theorem factorReorderPresentation_one :
    factorReorderPresentation d n R (1 : Equiv.Perm (Fin d)) = RationalMapPresentation.id _ _ := by
  simp [factorReorderPresentation]

@[simp] theorem factorReorderPresentation_transposition (i : Fin (d - 1)) :
    factorReorderPresentation d n R (transposition i) = adjFactorSwapPresentation d n R i := by
  rw [factorReorderPresentation, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]
  simp

end ReorderPresentation

end TauCeti

namespace Equiv.Perm

section Reorder
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for reordering `X` by `σ` along `(permCoxeterSystem d).reducedWord σ`. -/
def CanReorder (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) : Prop :=
  CanWordFactorSwap ((permCoxeterSystem d).reducedWord σ) X

theorem canReorder_iff (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    CanReorder σ X ↔ CanWordFactorSwap ((permCoxeterSystem d).reducedWord σ) X := Iff.rfl

/-- Reorder `X` along a reduced word for `σ`. On `CanReorder σ X`, this preserves
`charmatrixProd X` and the characteristic polynomial at `k` is that of `X (σ k)`. -/
noncomputable def factorReorder (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    Fin d → Matrix n n K := wordFactorSwap ((permCoxeterSystem d).reducedWord σ) X

theorem factorReorder_def (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    factorReorder σ X = wordFactorSwap ((permCoxeterSystem d).reducedWord σ) X := (rfl)

@[simp] theorem canReorder_one (X : Fin d → Matrix n n K) :
    CanReorder (1 : Equiv.Perm (Fin d)) X := by simp [CanReorder]
@[simp] theorem factorReorder_one (X : Fin d → Matrix n n K) :
    factorReorder (1 : Equiv.Perm (Fin d)) X = X := by simp [factorReorder]
@[simp] theorem canReorder_transposition (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    CanReorder (transposition i) X ↔ CanAdjFactorSwap i X := by
  rw [CanReorder, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]; simp
@[simp] theorem factorReorder_transposition (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    factorReorder (transposition i) X = adjFactorSwap i X := by
  rw [factorReorder, ← permCoxeterSystem_simple i, CoxeterSystem.reducedWord_simple]; simp

/-- A tuple `X` lies in the domain of `factorReorderPresentation σ` iff `CanReorder σ X`. -/
@[simp] theorem mem_dom_factorReorderPresentation_iff (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (factorReorderPresentation d n K σ).dom ↔ CanReorder σ X :=
  mem_dom_wordFactorSwapPresentation_iff _ X

/-- On `CanReorder σ X`, evaluating `factorReorderPresentation σ` agrees with
`factorReorder σ X`. -/
theorem eval_factorReorderPresentation (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) :
    (factorReorderPresentation d n K σ).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (factorReorder σ X) :=
  eval_wordFactorSwapPresentation _ h

/-- On `CanReorder σ X`, `factorReorder σ` preserves `charmatrixProd`. -/
theorem charmatrixProd_factorReorder {σ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) : charmatrixProd (factorReorder σ X) = charmatrixProd X :=
  charmatrixProd_wordFactorSwap h

/-- On `CanReorder σ X`, `factorReorder σ` permutes characteristic polynomials by `σ`. -/
theorem charpoly_factorReorder {σ : Equiv.Perm (Fin d)} {X : Fin d → Matrix n n K}
    (h : CanReorder σ X) (k : Fin d) :
    (factorReorder σ X k).charpoly = (X (σ k)).charpoly := by
  simpa only [factorReorder, CoxeterSystem.wordProd_reducedWord] using charpoly_wordFactorSwap h k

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
theorem wordFactorSwap_eq_factorReorder {ω : List (Fin (d - 1))} {σ : Equiv.Perm (Fin d)}
    {X : Fin d → Matrix n n K} (hω : (permCoxeterSystem d).wordProd ω = σ)
    (h₁ : CanWordFactorSwap ω X) (h₂ : CanReorder σ X)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    wordFactorSwap ω X = factorReorder σ X :=
  ((factorReorder_eq_iff h₂ hcop).2
    ⟨charmatrixProd_wordFactorSwap h₁, fun k ↦ by rw [charpoly_wordFactorSwap h₁ k, hω]⟩).symm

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
      CanReorder σ X := canWordFactorSwap_units_conj_iff G _ X

/-- `factorReorder σ` commutes with simultaneous conjugation. -/
theorem factorReorder_units_conj (G : (Matrix n n K)ˣ) (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) :
    factorReorder σ (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * factorReorder σ X k * (↑G⁻¹ : Matrix n n K) :=
  wordFactorSwap_units_conj G _ X

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Reorderability of a block diagonal tuple implies reorderability of each block. -/
theorem CanReorder.of_fromBlocks {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanReorder σ X₁ ∧ CanReorder σ X₂ := CanWordFactorSwap.of_fromBlocks h

/-- Under pairwise coprimality of the full characteristic polynomials, a block diagonal
tuple is reorderable exactly when both blocks are reorderable. -/
theorem canReorder_fromBlocks_iff {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (hcop : Pairwise fun i j ↦
      IsCoprime (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly
        (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly) :
    CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔
      CanReorder σ X₁ ∧ CanReorder σ X₂ := canWordFactorSwap_fromBlocks_iff hcop

/-- On the reorderable locus, reordering a block diagonal tuple acts on each block. -/
theorem factorReorder_fromBlocks {σ : Equiv.Perm (Fin d)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    factorReorder σ (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (factorReorder σ X₁ k) 0 0 (factorReorder σ X₂ k) :=
  wordFactorSwap_fromBlocks h

end Blocks

/-- Diagonal tuples with pairwise disjoint spectra lie in `CanReorder σ`. -/
theorem canReorder_diagonal (σ : Equiv.Perm (Fin d)) {a : Fin d → n → K}
    (h : Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    CanReorder σ (fun k ↦ diagonal (a k)) := canWordFactorSwap_diagonal _ h

/-- On diagonal tuples with pairwise disjoint spectra, `factorReorder σ` permutes entries. -/
theorem factorReorder_diagonal (σ : Equiv.Perm (Fin d)) {a : Fin d → n → K}
    (h : Pairwise fun i j ↦ ∀ r s, a i r ≠ a j s) :
    factorReorder σ (fun k ↦ diagonal (a k)) = fun k ↦ diagonal (a (σ k)) := by
  simpa only [factorReorder, CoxeterSystem.wordProd_reducedWord] using
    wordFactorSwap_diagonal ((permCoxeterSystem d).reducedWord σ) h

/-- If `K` has `d` distinct elements, `(factorReorderPresentation d n K σ).dom` is nonempty. -/
theorem dom_factorReorderPresentation_nonempty_of_injective (σ : Equiv.Perm (Fin d))
    {c : Fin d → K} (hc : Function.Injective c) :
    (factorReorderPresentation d n K σ).dom.Nonempty := by
  refine ⟨matrixTupleCoords (Fin d) n n K (fun i ↦ diagonal fun _ ↦ c i), ?_⟩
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
