/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Tuple
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Product
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Swap
public import TauCeti.RingTheory.MvPolynomial.RationalMap
import TauCeti.Data.List.ProdOfFn

/-!
# Adjacent swaps on tuples of linear matrix factors

For `X : Fin d → Matrix n n K` and `i : Fin (d - 1)`, `Fin.adjFactorSwap i X` applies
`Matrix.factorSwap` to `(X (strand i), X (strandSucc i))` on `Fin.CanAdjFactorSwap i X`, leaving
all other entries fixed. We prove product preservation, characteristic-polynomial permutation,
involutivity, conjugation/block/diagonal compatibility, and construct the polynomial rational-map
presentation `TauCeti.adjFactorSwapPresentation` in coordinates `TauCeti.matrixTupleCoords`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4 and Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup

open TauCeti

namespace Fin

/-- Replacing an adjacent pair with one having the same product preserves `charmatrixProd`. -/
theorem charmatrixProd_eq_of_eq_except_adj {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {d : ℕ} {X Y : Fin d → Matrix n n R}
    (i : Fin (d - 1)) (hrest : ∀ k, k ≠ strand i → k ≠ strandSucc i → X k = Y k)
    (hadj : (X (strand i)).charmatrix * (X (strandSucc i)).charmatrix =
      (Y (strand i)).charmatrix * (Y (strandSucc i)).charmatrix) :
    charmatrixProd X = charmatrixProd Y := by
  have hi : (strand i : ℕ) + 1 = strandSucc i := by simp
  rw [charmatrixProd_def, charmatrixProd_def]
  exact List.prod_ofFn_eq_of_eq_except_adj hi (s := fun k ↦ (X k).charmatrix)
    (t := fun k ↦ (Y k).charmatrix) (fun k h₁ h₂ ↦ by rw [hrest k h₁ h₂]) hadj

section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Domain condition for applying the adjacent swap at index `i` to `X`. -/
def CanAdjFactorSwap (i : Fin (d - 1)) (X : Fin d → Matrix n n K) : Prop :=
  CanSwap (X (strand i)) (X (strandSucc i))

/-- Unfolding characterization of `CanAdjFactorSwap i X`. -/
theorem canAdjFactorSwap_iff (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    CanAdjFactorSwap i X ↔ CanSwap (X (strand i)) (X (strandSucc i)) := Iff.rfl

/-- Swap `(strand i, strandSucc i)` of `X` via `Matrix.factorSwap`, fixing other entries. -/
noncomputable def adjFactorSwap (i : Fin (d - 1)) (X : Fin d → Matrix n n K) : Fin d →
  Matrix n n K :=
  fun k ↦
    if k = strand i then (factorSwap (X (strand i)) (X (strandSucc i))).1
    else if k = strandSucc i then (factorSwap (X (strand i)) (X (strandSucc i))).2
    else X k

@[simp] theorem adjFactorSwap_strand (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    adjFactorSwap i X (strand i) = (factorSwap (X (strand i)) (X (strandSucc i))).1 :=
      by simp [adjFactorSwap]

@[simp] theorem adjFactorSwap_strandSucc (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    adjFactorSwap i X (strandSucc i) = (factorSwap (X (strand i)) (X (strandSucc i))).2 := by
  simp [adjFactorSwap, (strand_ne_strandSucc i).symm]

/-- Away from `strand i` and `strandSucc i`, `adjFactorSwap i X` leaves entries unchanged. -/
theorem adjFactorSwap_of_ne (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    {k : Fin d} (h₁ : k ≠ strand i) (h₂ : k ≠ strandSucc i) : adjFactorSwap i X k = X k := by
  simp [adjFactorSwap, h₁, h₂]

/-- On `CanAdjFactorSwap i X`, `adjFactorSwap i` preserves `charmatrixProd`. -/
theorem charmatrixProd_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) : charmatrixProd (adjFactorSwap i X) = charmatrixProd X := by
  refine charmatrixProd_eq_of_eq_except_adj i (fun k h₁ h₂ ↦ adjFactorSwap_of_ne i X h₁ h₂) ?_
  rw [adjFactorSwap_strand, adjFactorSwap_strandSucc]
  exact (charmatrix_mul_charmatrix_factorSwap h).symm

private theorem strand_cases (i : Fin (d - 1)) (k : Fin d) :
    k = strand i ∨ k = strandSucc i ∨ (k ≠ strand i ∧ k ≠ strandSucc i) := by
  tauto

/-- On `CanAdjFactorSwap i X`, `adjFactorSwap i` permutes characteristic polynomials by
`transposition i`. -/
theorem charpoly_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) (k : Fin d) :
    (adjFactorSwap i X k).charpoly = (X (transposition i k)).charpoly := by
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjFactorSwap_strand, transposition_apply_strand, charpoly_factorSwap_fst h]
  · subst h₂; rw [adjFactorSwap_strandSucc, transposition_apply_strandSucc,
    charpoly_factorSwap_snd h]
  rw [adjFactorSwap_of_ne i X h₁ h₂, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- `CanAdjFactorSwap i` is preserved by `adjFactorSwap i`. -/
theorem canAdjFactorSwap_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) : CanAdjFactorSwap i (adjFactorSwap i X) := by
  rw [canAdjFactorSwap_iff, adjFactorSwap_strand,
    adjFactorSwap_strandSucc]; exact canSwap_factorSwap h

/-- On `CanAdjFactorSwap i X`, `adjFactorSwap i` is involutive. -/
theorem adjFactorSwap_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) : adjFactorSwap i (adjFactorSwap i X) = X := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjFactorSwap_strand, adjFactorSwap_strand, adjFactorSwap_strandSucc,
    factorSwap_factorSwap h]
  · subst h₂; rw [adjFactorSwap_strandSucc, adjFactorSwap_strand, adjFactorSwap_strandSucc,
    factorSwap_factorSwap h]
  rw [adjFactorSwap_of_ne i _ h₁ h₂, adjFactorSwap_of_ne i _ h₁ h₂]

/-- Simultaneous conjugation preserves and reflects `CanAdjFactorSwap i`. -/
theorem canAdjFactorSwap_units_conj_iff (G : (Matrix n n K)ˣ) (i : Fin (d - 1))
    (X : Fin d → Matrix n n K) :
    CanAdjFactorSwap i (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) ↔
      CanAdjFactorSwap i X :=
  canSwap_units_conj_iff G (X (strand i)) (X (strandSucc i))

/-- `adjFactorSwap i` commutes with simultaneous conjugation. -/
theorem adjFactorSwap_units_conj (G : (Matrix n n K)ˣ) (i : Fin (d - 1))
    (X : Fin d → Matrix n n K) :
    adjFactorSwap i (fun k ↦ (G : Matrix n n K) * X k * (↑G⁻¹ : Matrix n n K)) =
      fun k ↦ (G : Matrix n n K) * adjFactorSwap i X k * (↑G⁻¹ : Matrix n n K) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjFactorSwap_strand, adjFactorSwap_strand, factorSwap_units_conj]
  · subst h₂; rw [adjFactorSwap_strandSucc, adjFactorSwap_strandSucc, factorSwap_units_conj]
  rw [adjFactorSwap_of_ne i _ h₁ h₂, adjFactorSwap_of_ne i _ h₁ h₂]

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a nonzero combined Sylvester determinant, a block-diagonal tuple lies in
`CanAdjFactorSwap i`
exactly when both block tuples do. -/
theorem canAdjFactorSwap_fromBlocks_iff {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : sylvesterDet (fromBlocks (X₁ (strandSucc i)) 0 0 (X₂ (strandSucc i)))
      (fromBlocks (X₁ (strand i)) 0 0 (X₂ (strand i))) ≠ 0) :
    CanAdjFactorSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) ↔
      CanAdjFactorSwap i X₁ ∧ CanAdjFactorSwap i X₂ :=
  canSwap_fromBlocks_iff h

/-- If a block-diagonal tuple lies in `CanAdjFactorSwap i`, then both block tuples do. -/
theorem CanAdjFactorSwap.of_fromBlocks {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanAdjFactorSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    CanAdjFactorSwap i X₁ ∧ CanAdjFactorSwap i X₂ :=
  (canAdjFactorSwap_fromBlocks_iff h.sylvesterDet_ne_zero).mp h

/-- On the combined swap domain, `adjFactorSwap i` acts blockwise on block-diagonal tuples. -/
theorem adjFactorSwap_fromBlocks {i : Fin (d - 1)}
    {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix m m K}
    (h : CanAdjFactorSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k))) :
    adjFactorSwap i (fun k ↦ fromBlocks (X₁ k) 0 0 (X₂ k)) =
      fun k ↦ fromBlocks (adjFactorSwap i X₁ k) 0 0 (adjFactorSwap i X₂ k) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjFactorSwap_strand, adjFactorSwap_strand, adjFactorSwap_strand,
    factorSwap_fromBlocks h]
  · subst h₂
    rw [adjFactorSwap_strandSucc, adjFactorSwap_strandSucc, adjFactorSwap_strandSucc,
      factorSwap_fromBlocks h]
  rw [adjFactorSwap_of_ne i _ h₁ h₂, adjFactorSwap_of_ne i _ h₁ h₂, adjFactorSwap_of_ne i _ h₁ h₂]

end Blocks

/-- A diagonal tuple with disjoint adjacent spectra lies in `CanAdjFactorSwap i`. -/
theorem canAdjFactorSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    CanAdjFactorSwap i (fun k ↦ diagonal (a k)) := canSwap_diagonal h

/-- On diagonal tuples with disjoint adjacent spectra, `adjFactorSwap i` swaps the two factors. -/
theorem adjFactorSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    adjFactorSwap i (fun k ↦ diagonal (a k)) = fun k ↦ diagonal (a (transposition i k)) := by
  funext k
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁; rw [adjFactorSwap_strand, transposition_apply_strand, factorSwap_diagonal h]
  · subst h₂; rw [adjFactorSwap_strandSucc, transposition_apply_strandSucc, factorSwap_diagonal h]
  rw [adjFactorSwap_of_ne i _ h₁ h₂, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end Field

end Fin

open Fin

namespace TauCeti

section Presentation

/-- Polynomial presentation of `adjFactorSwap i` on flattened coordinates `Fin d × n × n`, with
denominator `sylvesterDet Y X * (sylvesterAdj Y X).det` for the coordinate matrices `X` and `Y`
at `strand i` and `strandSucc i`, respectively. -/
noncomputable def adjFactorSwapPresentation (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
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

theorem adjFactorSwapPresentation_denom (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) :
    (adjFactorSwapPresentation d n R i).denom =
      let X := coordMatrix d n R (strand i)
      let Y := coordMatrix d n R (strandSucc i)
      sylvesterDet Y X * (sylvesterAdj Y X).det := (rfl)

theorem adjFactorSwapPresentation_num (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) (p : Fin d × n × n) :
    (adjFactorSwapPresentation d n R i).num p =
      let X := coordMatrix d n R (strand i)
      let Y := coordMatrix d n R (strandSucc i)
      let Δ := sylvesterDet Y X
      let corr := (Δ * Δ) • (sylvesterAdj Y X).adjugate
      let denom := (adjFactorSwapPresentation d n R i).denom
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

end Presentation

end TauCeti

namespace Fin

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Evaluating the denominator of `adjFactorSwapPresentation` at `X`. -/
theorem eval_adjFactorSwapPresentation_denom (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    MvPolynomial.eval (matrixTupleCoords d n K X) (adjFactorSwapPresentation d n K i).denom =
      sylvesterDet (X (strandSucc i)) (X (strand i)) *
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).det := by
  simp only [adjFactorSwapPresentation, map_mul, eval_sylvesterDet_coordMatrix,
    eval_det_sylvesterAdj_coordMatrix]

/-- A tuple `X` lies in the domain of `adjFactorSwapPresentation i` iff `CanAdjFactorSwap i X`. -/
@[simp] theorem mem_dom_adjFactorSwapPresentation_iff (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    matrixTupleCoords d n K X ∈ (adjFactorSwapPresentation d n K i).dom ↔ CanAdjFactorSwap i X := by
  rw [RationalMapPresentation.mem_dom_iff, eval_adjFactorSwapPresentation_denom, mul_ne_zero_iff,
    canAdjFactorSwap_iff, canSwap_iff]

private theorem eval_adjFactorSwapPresentation_adjugate (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    (a b : n) :
    MvPolynomial.eval (matrixTupleCoords d n K X)
      ((sylvesterAdj (coordMatrix d n K (strandSucc i))
        (coordMatrix d n K (strand i))).adjugate a b) =
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate a b := by
  have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval (matrixTupleCoords d n K X))
    (sylvesterAdj (coordMatrix d n K (strandSucc i)) (coordMatrix d n K (strand i)))) a) b
  simpa [RingHom.mapMatrix_apply, RingHom.map_sylvesterAdj, map_eval_coordMatrix] using this

private theorem adjFactorSwapPresentation_corr_matrix (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) :
      (sylvesterDet (X (strandSucc i)) (X (strand i)) *
          sylvesterDet (X (strandSucc i)) (X (strand i))) •
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate =
      (sylvesterDet (X (strandSucc i)) (X (strand i)) *
          (sylvesterAdj (X (strandSucc i)) (X (strand i))).det) •
        (sylvesterSol (X (strandSucc i)) (X (strand i)))⁻¹ := by
  rw [inv_sylvesterSol, smul_smul]
  congr 1
  field_simp [h.det_sylvesterAdj_ne_zero]

private theorem eval_adjFactorSwapPresentation_corr (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) (a b : n) :
    sylvesterDet (X (strandSucc i)) (X (strand i)) *
        sylvesterDet (X (strandSucc i)) (X (strand i)) *
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate a b =
    (sylvesterDet (X (strandSucc i)) (X (strand i)) *
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).det) *
      (sylvesterSol (X (strandSucc i)) (X (strand i)))⁻¹ a b :=
  congrFun (congrFun (adjFactorSwapPresentation_corr_matrix i h) a) b

/-- On `CanAdjFactorSwap i X`, evaluating `adjFactorSwapPresentation i` agrees with
`adjFactorSwap i X`. -/
theorem eval_adjFactorSwapPresentation (i : Fin (d - 1)) {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) :
    (adjFactorSwapPresentation d n K i).eval (matrixTupleCoords d n K X) =
      matrixTupleCoords d n K (adjFactorSwap i X) := by
  have hden_ne : sylvesterDet (X (strandSucc i)) (X (strand i)) *
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).det ≠ 0 :=
    mul_ne_zero h.sylvesterDet_ne_zero h.det_sylvesterAdj_ne_zero
  ext ⟨k, a, b⟩
  rw [RationalMapPresentation.eval_apply, matrixTupleCoords_apply,
    eval_adjFactorSwapPresentation_denom i X]
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁
    simp [adjFactorSwapPresentation, map_eval_coordMatrix, eval_det_sylvesterAdj_coordMatrix,
      eval_adjFactorSwapPresentation_adjugate,
        eval_adjFactorSwapPresentation_corr i h,
      ← mul_add, mul_div_cancel_left₀ _ hden_ne, adjFactorSwap_strand, factorSwap_fst]
  · subst h₂
    simp [adjFactorSwapPresentation, (strand_ne_strandSucc i).symm, map_eval_coordMatrix,
      eval_det_sylvesterAdj_coordMatrix,
        eval_adjFactorSwapPresentation_adjugate,
      eval_adjFactorSwapPresentation_corr i h, ← mul_sub, mul_div_cancel_left₀ _ hden_ne,
      adjFactorSwap_strandSucc, factorSwap_snd]
  · simp [adjFactorSwapPresentation, h₁, h₂, map_eval_coordMatrix,
      eval_det_sylvesterAdj_coordMatrix, matrixTupleCoords_apply, mul_div_cancel_left₀ _ hden_ne,
      adjFactorSwap_of_ne i X h₁ h₂]

end Fin
