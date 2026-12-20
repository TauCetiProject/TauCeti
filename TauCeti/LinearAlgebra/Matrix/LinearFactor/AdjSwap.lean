/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Product
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Swap
public import TauCeti.RingTheory.MvPolynomial.RationalMap
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Adjacent swaps on tuples of linear matrix factors

For `X : Fin d → Matrix n n K` and `i : Fin (d - 1)`, `Fin.adjSwap i X` applies
`Matrix.factorSwap` to `(X (strand i), X (strandSucc i))` on `Fin.CanAdjSwap i X`, leaving
all other entries fixed. We prove product preservation, characteristic-polynomial permutation,
involutivity, conjugation/block/diagonal compatibility, and construct the polynomial rational-map
presentation `TauCeti.adjSwapPresentation` in coordinates `TauCeti.matrixTupleCoords`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4 and Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup

open TauCeti

namespace Fin

section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for applying the adjacent swap at index `i` to `X`. -/
def CanAdjSwap (i : Fin (d - 1)) (X : Fin d → Matrix n n K) : Prop :=
  CanSwap (X (strand i)) (X (strandSucc i))

/-- Unfolding characterization of `CanAdjSwap i X`. -/
theorem canAdjSwap_iff (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    CanAdjSwap i X ↔ CanSwap (X (strand i)) (X (strandSucc i)) := Iff.rfl

/-- Swap `(strand i, strandSucc i)` of `X` via `Matrix.factorSwap`, fixing other entries. -/
noncomputable def adjSwap (i : Fin (d - 1)) (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  fun k ↦
    if k = strand i then (factorSwap (X (strand i)) (X (strandSucc i))).1
    else if k = strandSucc i then (factorSwap (X (strand i)) (X (strandSucc i))).2
    else X k

@[simp] theorem adjSwap_strand (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    adjSwap i X (strand i) = (factorSwap (X (strand i)) (X (strandSucc i))).1 := by simp [adjSwap]

@[simp] theorem adjSwap_strandSucc (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    adjSwap i X (strandSucc i) = (factorSwap (X (strand i)) (X (strandSucc i))).2 := by
  simp [adjSwap, (strand_ne_strandSucc i).symm]

/-- Away from `strand i` and `strandSucc i`, `adjSwap i X` leaves entries unchanged. -/
theorem adjSwap_of_ne (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    {k : Fin d} (h₁ : k ≠ strand i) (h₂ : k ≠ strandSucc i) : adjSwap i X k = X k := by
  simp [adjSwap, h₁, h₂]

/-- On `CanAdjSwap i X`, `adjSwap i` preserves `charmatrixProd`. -/
theorem charmatrixProd_adjSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) : charmatrixProd (adjSwap i X) = charmatrixProd X := by
  refine charmatrixProd_eq_of_eq_except_adj i (fun k h₁ h₂ ↦ adjSwap_of_ne i X h₁ h₂) ?_
  rw [adjSwap_strand, adjSwap_strandSucc]
  exact (charmatrix_mul_charmatrix_factorSwap h).symm

private theorem strand_cases (i : Fin (d - 1)) (k : Fin d) :
    k = strand i ∨ k = strandSucc i ∨ (k ≠ strand i ∧ k ≠ strandSucc i) := by
  tauto

/-- On `CanAdjSwap i X`, `adjSwap i` permutes characteristic polynomials by `transposition i`. -/
theorem charpoly_adjSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) (k : Fin d) :
    (adjSwap i X k).charpoly = (X (transposition i k)).charpoly := by
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjSwap_strand, transposition_apply_strand, charpoly_factorSwap_fst h]
  · subst h₂; rw [adjSwap_strandSucc, transposition_apply_strandSucc, charpoly_factorSwap_snd h]
  rw [adjSwap_of_ne i X h₁ h₂, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- `CanAdjSwap i` is preserved by `adjSwap i`. -/
theorem canAdjSwap_adjSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) : CanAdjSwap i (adjSwap i X) := by
  rw [canAdjSwap_iff, adjSwap_strand, adjSwap_strandSucc]; exact canSwap_factorSwap h

/-- On `CanAdjSwap i X`, `adjSwap i` is involutive. -/
theorem adjSwap_adjSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) : adjSwap i (adjSwap i X) = X := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjSwap_strand, adjSwap_strand, adjSwap_strandSucc, factorSwap_factorSwap h]
  · subst h₂; rw [adjSwap_strandSucc, adjSwap_strand, adjSwap_strandSucc, factorSwap_factorSwap h]
  rw [adjSwap_of_ne i _ h₁ h₂, adjSwap_of_ne i _ h₁ h₂]

/-- Simultaneous conjugation preserves and reflects `CanAdjSwap i`. -/
theorem canAdjSwap_units_conj_iff (G : (Matrix n n K)ˣ) (i : Fin (d - 1))
    (X : Fin d → Matrix n n K) :
    CanAdjSwap i (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) ↔ CanAdjSwap i X :=
  canSwap_units_conj_iff G (X (strand i)) (X (strandSucc i))

/-- `adjSwap i` commutes with simultaneous conjugation. -/
theorem adjSwap_units_conj (G : (Matrix n n K)ˣ) (i : Fin (d - 1))
    (X : Fin d → Matrix n n K) :
    adjSwap i (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * adjSwap i X k * (↑G⁻¹ : Matrix n n K) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjSwap_strand, adjSwap_strand, factorSwap_units_conj]
  · subst h₂; rw [adjSwap_strandSucc, adjSwap_strandSucc, factorSwap_units_conj]
  rw [adjSwap_of_ne i _ h₁ h₂, adjSwap_of_ne i _ h₁ h₂]

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a nonzero combined Sylvester determinant, a block-diagonal tuple lies in `CanAdjSwap i`
exactly when both block tuples do. -/
theorem canAdjSwap_fromBlocks_iff {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : sylvesterDet (fromBlocks (X₁ (strandSucc i)) 0 0 (X₂ (strandSucc i)))
      (fromBlocks (X₁ (strand i)) 0 0 (X₂ (strand i))) ≠ 0) :
    CanAdjSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔ CanAdjSwap i X₁ ∧ CanAdjSwap i X₂ :=
  canSwap_fromBlocks_iff h

/-- If a block-diagonal tuple lies in `CanAdjSwap i`, then both block tuples do. -/
theorem CanAdjSwap.of_fromBlocks {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanAdjSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanAdjSwap i X₁ ∧ CanAdjSwap i X₂ :=
  (canAdjSwap_fromBlocks_iff h.sylvesterDet_ne_zero).mp h

/-- On the combined swap domain, `adjSwap i` acts blockwise on block-diagonal tuples. -/
theorem adjSwap_fromBlocks {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanAdjSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    adjSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (adjSwap i X₁ k) 0 0 (adjSwap i X₂ k) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjSwap_strand, adjSwap_strand, adjSwap_strand, factorSwap_fromBlocks h]
  · subst h₂
    rw [adjSwap_strandSucc, adjSwap_strandSucc, adjSwap_strandSucc, factorSwap_fromBlocks h]
  rw [adjSwap_of_ne i _ h₁ h₂, adjSwap_of_ne i _ h₁ h₂, adjSwap_of_ne i _ h₁ h₂]

end Blocks

/-- A diagonal tuple with disjoint adjacent spectra lies in `CanAdjSwap i`. -/
theorem canAdjSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    CanAdjSwap i (fun k ↦ diagonal (a k)) := canSwap_diagonal h

/-- On diagonal tuples with disjoint adjacent spectra, `adjSwap i` swaps the two factors. -/
theorem adjSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    adjSwap i (fun k ↦ diagonal (a k)) = fun k ↦ diagonal (a (transposition i k)) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjSwap_strand, transposition_apply_strand, factorSwap_diagonal h]
  · subst h₂; rw [adjSwap_strandSucc, transposition_apply_strandSucc, factorSwap_diagonal h]
  rw [adjSwap_of_ne i _ h₁ h₂, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end Field

end Fin

open Fin

namespace TauCeti

section Presentation

private noncomputable def coordMatrix (d : ℕ) (n R : Type*) [CommSemiring R] (k : Fin d) :
    Matrix n n (MvPolynomial (Fin d × n × n) R) := Matrix.of fun a b ↦ MvPolynomial.X (k, a, b)

private theorem map_eval_coordMatrix {d : ℕ} {n R : Type*} [CommSemiring R]
    (X : Fin d → Matrix n n R) (k : Fin d) :
    (coordMatrix d n R k).map (MvPolynomial.eval (matrixTupleCoords d n R X)) = X k := by
  ext a b; simp [coordMatrix]

/-- Polynomial presentation of `adjSwap i` on flattened coordinates `Fin d × n × n`, with
denominator `sylvesterDet Y X * (sylvesterAdj Y X).det` for the coordinate matrices `X` and `Y`
at `strand i` and `strandSucc i`, respectively. -/
noncomputable def adjSwapPresentation (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  let X := coordMatrix d n R (strand i)
  let Y := coordMatrix d n R (strandSucc i)
  let Δ := sylvesterDet Y X
  let A := sylvesterAdj Y X
  let denom := Δ * A.det
  let corr := (Δ * Δ) • A.adjugate
  { denom := denom
    num := fun p ↦
      if p.1 = strand i then (denom • X + corr) p.2.1 p.2.2
      else if p.1 = strandSucc i then (denom • Y - corr) p.2.1 p.2.2
      else denom * MvPolynomial.X p }

theorem adjSwapPresentation_denom (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) :
    (adjSwapPresentation d n R i).denom =
      let X : Matrix n n (MvPolynomial (Fin d × n × n) R) :=
        Matrix.of fun a b ↦ MvPolynomial.X (strand i, a, b)
      let Y : Matrix n n (MvPolynomial (Fin d × n × n) R) :=
        Matrix.of fun a b ↦ MvPolynomial.X (strandSucc i, a, b)
      sylvesterDet Y X * (sylvesterAdj Y X).det := (rfl)

theorem adjSwapPresentation_num (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) (p : Fin d × n × n) :
    (adjSwapPresentation d n R i).num p =
      let X : Matrix n n (MvPolynomial (Fin d × n × n) R) :=
        Matrix.of fun a b ↦ MvPolynomial.X (strand i, a, b)
      let Y : Matrix n n (MvPolynomial (Fin d × n × n) R) :=
        Matrix.of fun a b ↦ MvPolynomial.X (strandSucc i, a, b)
      let Δ := sylvesterDet Y X
      let corr := (Δ * Δ) • (sylvesterAdj Y X).adjugate
      let denom := (adjSwapPresentation d n R i).denom
      if p.1 = strand i then (denom • X + corr) p.2.1 p.2.2
      else if p.1 = strandSucc i then (denom • Y - corr) p.2.1 p.2.2
      else denom * MvPolynomial.X p := (rfl)

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

private theorem eval_sylvesterDet_coordMatrix (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    : MvPolynomial.eval (matrixTupleCoords d n K X)
      (sylvesterDet (coordMatrix d n K (strandSucc i)) (coordMatrix d n K (strand i))) =
      sylvesterDet (X (strandSucc i)) (X (strand i)) := by
  rw [RingHom.map_sylvesterDet, map_eval_coordMatrix, map_eval_coordMatrix]

private theorem eval_det_sylvesterAdj_coordMatrix (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    : MvPolynomial.eval (matrixTupleCoords d n K X)
      (sylvesterAdj (coordMatrix d n K (strandSucc i)) (coordMatrix d n K (strand i))).det =
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_sylvesterAdj, map_eval_coordMatrix,
      map_eval_coordMatrix]

omit [Fintype n] [DecidableEq n] in
private theorem eval_coordMatrix_apply (X : Fin d → Matrix n n K)
    (k : Fin d) (a b : n) :
      MvPolynomial.eval (matrixTupleCoords d n K X) (coordMatrix d n K k a b) = X k a b := by
  simp [coordMatrix]

/-- Evaluating the denominator of `adjSwapPresentation` at `X`. -/
theorem eval_adjSwapPresentation_denom (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    MvPolynomial.eval (matrixTupleCoords d n K X) (adjSwapPresentation d n K i).denom =
      sylvesterDet (X (strandSucc i)) (X (strand i)) *
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).det := by
  simp only [adjSwapPresentation, map_mul, eval_sylvesterDet_coordMatrix,
    eval_det_sylvesterAdj_coordMatrix]

/-- A tuple `X` lies in the domain of `adjSwapPresentation i` iff `CanAdjSwap i X`. -/
@[simp] theorem mem_dom_adjSwapPresentation_iff (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    matrixTupleCoords d n K X ∈ (adjSwapPresentation d n K i).dom ↔ CanAdjSwap i X := by
  rw [RationalMapPresentation.mem_dom_iff, eval_adjSwapPresentation_denom, mul_ne_zero_iff,
    canAdjSwap_iff, canSwap_iff]

private theorem eval_adjSwapPresentation_adjugate (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    (a b : n) :
    MvPolynomial.eval (matrixTupleCoords d n K X)
      ((sylvesterAdj (coordMatrix d n K (strandSucc i))
        (coordMatrix d n K (strand i))).adjugate a b) =
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate a b := by
  have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval (matrixTupleCoords d n K X))
    (sylvesterAdj (coordMatrix d n K (strandSucc i)) (coordMatrix d n K (strand i)))) a) b
  simpa [RingHom.mapMatrix_apply, RingHom.map_sylvesterAdj, map_eval_coordMatrix] using this

private theorem adjSwapPresentation_corr_matrix (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) :
      (sylvesterDet (X (strandSucc i)) (X (strand i)) *
          sylvesterDet (X (strandSucc i)) (X (strand i))) •
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate =
      (sylvesterDet (X (strandSucc i)) (X (strand i)) *
          (sylvesterAdj (X (strandSucc i)) (X (strand i))).det) •
        (sylvesterSol (X (strandSucc i)) (X (strand i)))⁻¹ := by
  rw [inv_sylvesterSol, smul_smul]
  congr 1
  field_simp [h.det_sylvesterAdj_ne_zero]

private theorem eval_adjSwapPresentation_corr (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) (a b : n) :
    sylvesterDet (X (strandSucc i)) (X (strand i)) *
        sylvesterDet (X (strandSucc i)) (X (strand i)) *
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate a b =
    (sylvesterDet (X (strandSucc i)) (X (strand i)) *
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).det) *
      (sylvesterSol (X (strandSucc i)) (X (strand i)))⁻¹ a b :=
  congrFun (congrFun (adjSwapPresentation_corr_matrix i h) a) b

/-- On `CanAdjSwap i X`, evaluating `adjSwapPresentation i` agrees with `adjSwap i X`. -/
theorem eval_adjSwapPresentation (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjSwap i X) :
    (adjSwapPresentation d n K i).eval (matrixTupleCoords d n K X) =
      matrixTupleCoords d n K (adjSwap i X) := by
  have hden_ne : sylvesterDet (X (strandSucc i)) (X (strand i)) *
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).det ≠ 0 :=
    mul_ne_zero h.sylvesterDet_ne_zero h.det_sylvesterAdj_ne_zero
  ext ⟨k, a, b⟩
  rw [RationalMapPresentation.eval_apply, matrixTupleCoords_apply,
    eval_adjSwapPresentation_denom i X]
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁
    simp [adjSwapPresentation, map_eval_coordMatrix, eval_det_sylvesterAdj_coordMatrix,
      eval_coordMatrix_apply, eval_adjSwapPresentation_adjugate, eval_adjSwapPresentation_corr i h,
      ← mul_add, mul_div_cancel_left₀ _ hden_ne, adjSwap_strand, factorSwap_fst]
  · subst h₂
    simp [adjSwapPresentation, (strand_ne_strandSucc i).symm, map_eval_coordMatrix,
      eval_det_sylvesterAdj_coordMatrix, eval_coordMatrix_apply, eval_adjSwapPresentation_adjugate,
      eval_adjSwapPresentation_corr i h, ← mul_sub, mul_div_cancel_left₀ _ hden_ne,
      adjSwap_strandSucc, factorSwap_snd]
  · simp [adjSwapPresentation, h₁, h₂, map_eval_coordMatrix,
      eval_det_sylvesterAdj_coordMatrix, matrixTupleCoords_apply, mul_div_cancel_left₀ _ hden_ne,
      adjSwap_of_ne i X h₁ h₂]

end Presentation

end TauCeti
