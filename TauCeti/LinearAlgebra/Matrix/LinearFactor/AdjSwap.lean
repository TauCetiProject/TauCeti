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
  let pair := factorSwap (X (strand i)) (X (strandSucc i))
  Function.update (Function.update X (strandSucc i) pair.2) (strand i) pair.1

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
  -- Expose both compositions to distribute charpoly over updates and expand the swap.
  change (Matrix.charpoly ∘ adjFactorSwap i X) k = ((Matrix.charpoly ∘ X) ∘ transposition i) k
  rw [transposition_eq_swap, Equiv.comp_swap_eq_update, adjFactorSwap, Function.comp_update,
    Function.comp_update, charpoly_factorSwap_fst h, charpoly_factorSwap_snd h]
  rfl

/-- `CanAdjFactorSwap i` is preserved by `adjFactorSwap i`. -/
theorem canAdjFactorSwap_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) : CanAdjFactorSwap i (adjFactorSwap i X) := by
  rw [canAdjFactorSwap_iff, adjFactorSwap_strand,
    adjFactorSwap_strandSucc]; exact canSwap_factorSwap h

/-- On `CanAdjFactorSwap i X`, `adjFactorSwap i` is involutive. -/
theorem adjFactorSwap_adjFactorSwap {i : Fin (d - 1)} {X : Fin d → Matrix n n K}
    (h : CanAdjFactorSwap i X) : adjFactorSwap i (adjFactorSwap i X) = X := by
  rw [adjFactorSwap, adjFactorSwap_strand, adjFactorSwap_strandSucc, factorSwap_factorSwap h,
    adjFactorSwap]
  dsimp only
  rw [Function.update_comm (strand_ne_strandSucc i), Function.update_idem]
  simp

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
  let f (A : Matrix n n K) := (G : Matrix n n K) * A * (↑G⁻¹ : Matrix n n K)
  -- Write conjugation as postcomposition so comp_update applies to both entries.
  change adjFactorSwap i (fun k ↦ f (X k)) = f ∘ adjFactorSwap i X
  unfold adjFactorSwap f
  rw [Function.comp_update, Function.comp_update, factorSwap_units_conj]
  rfl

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
  unfold adjFactorSwap
  rw [factorSwap_fromBlocks h]
  rcases strand_cases i k with rfl | rfl | ⟨h₁, h₂⟩
  · simp
  · simp [(strand_ne_strandSucc i).symm]
  · simp [h₁, h₂]

end Blocks

/-- A diagonal tuple with disjoint adjacent spectra lies in `CanAdjFactorSwap i`. -/
theorem canAdjFactorSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    CanAdjFactorSwap i (fun k ↦ diagonal (a k)) := canSwap_diagonal h

/-- On diagonal tuples with disjoint adjacent spectra, `adjFactorSwap i` swaps the two factors. -/
theorem adjFactorSwap_diagonal {i : Fin (d - 1)} {a : Fin d → n → K}
    (h : ∀ r s, a (strand i) r ≠ a (strandSucc i) s) :
    adjFactorSwap i (fun k ↦ diagonal (a k)) = fun k ↦ diagonal (a (transposition i k)) := by
  -- Expose precomposition by the transposition for Equiv.comp_swap_eq_update.
  change adjFactorSwap i (fun k ↦ diagonal (a k)) = (fun k ↦ diagonal (a k)) ∘ transposition i
  rw [transposition_eq_swap, Equiv.comp_swap_eq_update, adjFactorSwap, factorSwap_diagonal h]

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
  let X := coordMatrix (Fin d) n n R (strand i)
  let Y := coordMatrix (Fin d) n n R (strandSucc i)
  let Δ := sylvesterDet Y X
  let A := sylvesterAdj Y X
  let denom := Δ * A.det
  let corr := (Δ * Δ) • A.adjugate
  { denom := denom
    num := fun p ↦
      Function.update
        (Function.update (fun k ↦ denom • coordMatrix (Fin d) n n R k)
          (strandSucc i) (denom • Y - corr))
        (strand i) (denom • X + corr) p.1 p.2.1 p.2.2 }

theorem adjFactorSwapPresentation_denom (d : ℕ) (n R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] (i : Fin (d - 1)) :
    (adjFactorSwapPresentation d n R i).denom =
      let X := coordMatrix (Fin d) n n R (strand i)
      let Y := coordMatrix (Fin d) n n R (strandSucc i)
      sylvesterDet Y X * (sylvesterAdj Y X).det := (rfl)

section Entries

variable {d : ℕ} {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n] (i : Fin (d - 1))

local notation "X₀" => coordMatrix (Fin d) n n R (strand i)
local notation "Y₀" => coordMatrix (Fin d) n n R (strandSucc i)
local notation "Δ₀" => sylvesterDet Y₀ X₀
local notation "A₀" => sylvesterAdj Y₀ X₀

theorem adjFactorSwapPresentation_num_strand (a b : n) :
    (adjFactorSwapPresentation d n R i).num (strand i, a, b) =
      ((adjFactorSwapPresentation d n R i).denom • X₀ + (Δ₀ * Δ₀) • (A₀).adjugate) a b := by
  simp [adjFactorSwapPresentation]

theorem adjFactorSwapPresentation_num_strandSucc (a b : n) :
    (adjFactorSwapPresentation d n R i).num (strandSucc i, a, b) =
      ((adjFactorSwapPresentation d n R i).denom • Y₀ - (Δ₀ * Δ₀) • (A₀).adjugate) a b := by
  simp [adjFactorSwapPresentation, (strand_ne_strandSucc i).symm]

theorem adjFactorSwapPresentation_num_of_ne
    {k : Fin d} (h₁ : k ≠ strand i) (h₂ : k ≠ strandSucc i) (a b : n) :
    (adjFactorSwapPresentation d n R i).num (k, a, b) =
      ((adjFactorSwapPresentation d n R i).denom • coordMatrix (Fin d) n n R k) a b := by
  simp [adjFactorSwapPresentation, h₁, h₂]

end Entries

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n] {d : ℕ}

private theorem eval_det_sylvesterAdj_coordMatrix (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    : MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X)
      (sylvesterAdj (coordMatrix (Fin d) n n K (strandSucc i))
        (coordMatrix (Fin d) n n K (strand i))).det =
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_sylvesterAdj, map_eval_coordMatrix,
      map_eval_coordMatrix]

end Presentation

end TauCeti

namespace Fin

section Evaluation

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Evaluating the denominator of `adjFactorSwapPresentation` at `X`. -/
theorem eval_adjFactorSwapPresentation_denom (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X)
      (adjFactorSwapPresentation d n K i).denom =
      sylvesterDet (X (strandSucc i)) (X (strand i)) *
        (sylvesterAdj (X (strandSucc i)) (X (strand i))).det := by
  simp only [adjFactorSwapPresentation_denom, map_mul, RingHom.map_sylvesterDet,
    map_eval_coordMatrix, eval_det_sylvesterAdj_coordMatrix]

private theorem eval_adjFactorSwapPresentation_adjugate (i : Fin (d - 1)) (X : Fin d → Matrix n n K)
    (a b : n) :
    MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X)
      ((sylvesterAdj (coordMatrix (Fin d) n n K (strandSucc i))
        (coordMatrix (Fin d) n n K (strand i))).adjugate a b) =
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).adjugate a b := by
  have := congrFun (congrFun (RingHom.map_adjugate
    (MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X))
    (sylvesterAdj (coordMatrix (Fin d) n n K (strandSucc i))
      (coordMatrix (Fin d) n n K (strand i)))) a) b
  simpa [RingHom.mapMatrix_apply, RingHom.map_sylvesterAdj, map_eval_coordMatrix] using this

end Evaluation

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ}

/-- A tuple `X` lies in the domain of `adjFactorSwapPresentation i` iff `CanAdjFactorSwap i X`. -/
@[simp] theorem mem_dom_adjFactorSwapPresentation_iff (i : Fin (d - 1)) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (adjFactorSwapPresentation d n K i).dom ↔
      CanAdjFactorSwap i X := by
  rw [RationalMapPresentation.mem_dom_iff, eval_adjFactorSwapPresentation_denom, mul_ne_zero_iff,
    canAdjFactorSwap_iff, canSwap_iff]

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
    (adjFactorSwapPresentation d n K i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (adjFactorSwap i X) := by
  have hden_ne : sylvesterDet (X (strandSucc i)) (X (strand i)) *
      (sylvesterAdj (X (strandSucc i)) (X (strand i))).det ≠ 0 :=
    mul_ne_zero h.sylvesterDet_ne_zero h.det_sylvesterAdj_ne_zero
  ext ⟨k, a, b⟩
  rw [RationalMapPresentation.eval_apply, matrixTupleCoords_apply,
    eval_adjFactorSwapPresentation_denom i X]
  rcases strand_cases i k with h₁ | h₂ | ⟨h₁, h₂⟩
  · subst h₁
    rw [adjFactorSwapPresentation_num_strand]
    simp [eval_adjFactorSwapPresentation_denom, map_eval_coordMatrix,
      eval_adjFactorSwapPresentation_adjugate, eval_adjFactorSwapPresentation_corr i h,
      ← mul_add, mul_div_cancel_left₀ _ hden_ne, adjFactorSwap_strand, factorSwap_fst]
  · subst h₂
    rw [adjFactorSwapPresentation_num_strandSucc]
    simp [eval_adjFactorSwapPresentation_denom, map_eval_coordMatrix,
      eval_adjFactorSwapPresentation_adjugate, eval_adjFactorSwapPresentation_corr i h,
      ← mul_sub, mul_div_cancel_left₀ _ hden_ne, adjFactorSwap_strandSucc, factorSwap_snd]
  · rw [adjFactorSwapPresentation_num_of_ne i h₁ h₂]
    simp [eval_adjFactorSwapPresentation_denom, matrixTupleCoords_apply,
      mul_div_cancel_left₀ _ hden_ne, adjFactorSwap_of_ne i X h₁ h₂]

end Fin
