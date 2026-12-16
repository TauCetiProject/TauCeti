/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Swap
public import TauCeti.RingTheory.MvPolynomial.RationalMap
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# Multi-factor reordering of linear matrix polynomials

If two tuples `A` and `B` have the same ordered product of monic linear factors and
`(A i).charpoly` and `(B j).charpoly` are coprime for `i < j`, then the tuples agree
(`TauCeti.eq_of_linearFactorProd_eq`). In particular, the product determines the factors when
their ordered characteristic polynomials are prescribed and pairwise coprime
(`TauCeti.eq_of_linearFactorProd_eq_of_charpoly_eq`).
Over a field `K`, `List.swapWord l` applies successive adjacent swaps along a word
`l : List (Fin m)` on the domain of `l.swapWordPresentation n K`. Outside that domain
it returns the zero tuple. Choosing a word for `σ` gives `Equiv.Perm.permRefactorPresentation σ n K`
and `Equiv.Perm.permRefactor σ`. The chosen word determines the Zariski-open domain of
`permRefactorPresentation`, which contains diagonal tuples with pairwise disjoint spectra, and
`permRefactor_eq_swapWord` identifies `σ.permRefactor X` with `swapWord l X` for any word `l`
representing `σ` when `X` lies in both presentation domains and its characteristic polynomials
are pairwise coprime. The uniqueness, composition, and inversion laws require pairwise coprime
input characteristic polynomials in addition to their respective domain hypotheses. The
refactorization also satisfies conjugation and block-diagonal compatibility.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial Matrix

namespace TauCeti

section Prod
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The ordered product of monic linear matrix factors `(z I - A₀) ⋯ (z I - A_{d-1})`. -/
noncomputable def linearFactorProd {d : ℕ} (A : Fin d → Matrix n n R) : Matrix n n R[X] :=
  (List.ofFn fun i ↦ (A i).charmatrix).prod

/-- The ordered product of an empty tuple of linear matrix factors is `1`. -/
@[simp] theorem linearFactorProd_zero (A : Fin 0 → Matrix n n R) : linearFactorProd A = 1 := by
  simp [linearFactorProd]

/-- Unfolding `linearFactorProd` at the first factor `0` and the tail `A ∘ Fin.succ`. -/
theorem linearFactorProd_succ {m : ℕ} (A : Fin (m + 1) → Matrix n n R) :
    linearFactorProd A = (A 0).charmatrix * linearFactorProd (A ∘ Fin.succ) := by
  simp [linearFactorProd, List.ofFn_succ]

/-- Splitting `linearFactorProd` at the initial prefix `A ∘ Fin.castSucc` and the last factor
`A (Fin.last m)`. -/
theorem linearFactorProd_castSucc {m : ℕ} (A : Fin (m + 1) → Matrix n n R) :
    linearFactorProd A = linearFactorProd (A ∘ Fin.castSucc) * (A (Fin.last m)).charmatrix := by
  simp only [linearFactorProd, List.ofFn_succ', List.prod_concat, Function.comp_def]

/-- The determinant of `linearFactorProd A` is the product of the characteristic polynomials
`(A i).charpoly`. -/
@[simp] theorem det_linearFactorProd {d : ℕ} (A : Fin d → Matrix n n R) :
    (linearFactorProd A).det = ∏ i : Fin d, (A i).charpoly := by
  rw [← Matrix.coe_detMonoidHom, linearFactorProd, map_list_prod, ← List.ofFn_comp', Fin.prod_ofFn]
  simp only [Matrix.coe_detMonoidHom, Matrix.charpoly]

/-- **Multi-factor uniqueness.** Two linear factorizations with the same product and
`IsCoprime (A i).charpoly (B j).charpoly` (`i < j`) agree factor by factor. -/
theorem eq_of_linearFactorProd_eq {d : ℕ} {A B : Fin d → Matrix n n R}
    (hprod : linearFactorProd A = linearFactorProd B)
    (hcop : ∀ i j : Fin d, i < j → IsCoprime (A i).charpoly (B j).charpoly) : A = B := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    rw [linearFactorProd_castSucc, linearFactorProd_castSucc] at hprod
    have hc : IsCoprime (linearFactorProd (A ∘ Fin.castSucc)).det (B (Fin.last m)).charpoly := by
      rw [det_linearFactorProd]
      exact IsCoprime.prod_left fun i _ ↦ hcop i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
    obtain ⟨hlast, hinit⟩ := Matrix.eq_and_eq_of_mul_charmatrix_eq hprod hc
    have hrest := ih hinit fun i j hij ↦
      hcop i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij)
    funext i; exact Fin.lastCases hlast (fun j ↦ congrFun hrest j) i

/-- **Multi-factor uniqueness with prescribed characteristic polynomials.** Two linear
factorizations with the same `linearFactorProd`, the same ordered characteristic polynomials, and
pairwise coprime characteristic polynomials are equal factor by factor. -/
theorem eq_of_linearFactorProd_eq_of_charpoly_eq {d : ℕ} {A B : Fin d → Matrix n n R}
    (hprod : linearFactorProd A = linearFactorProd B)
    (hchar : ∀ i, (A i).charpoly = (B i).charpoly)
    (hcop : Pairwise fun i j : Fin d ↦ IsCoprime (A i).charpoly (A j).charpoly) : A = B :=
  eq_of_linearFactorProd_eq hprod fun i j hij ↦ by rw [← hchar j]; exact hcop hij.ne

private theorem eq_of_linearFactorProd_eq_of_charpoly_eq_perm {d : ℕ}
    {A B X : Fin d → Matrix n n R} (σ : Equiv.Perm (Fin d))
    (hprod : linearFactorProd A = linearFactorProd B)
    (hA : ∀ i, (A i).charpoly = (X (σ i)).charpoly)
    (hB : ∀ i, (B i).charpoly = (X (σ i)).charpoly)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) : A = B := by
  refine eq_of_linearFactorProd_eq_of_charpoly_eq hprod (fun i ↦ (hA i).trans (hB i).symm) ?_
  intro i j hij
  rw [hA i, hA j]
  exact hcop (σ.injective.ne hij)

end Prod

section Coordinates

/-- Equivalence between `d`-tuples of `n × n` matrices and affine coordinate points
`Fin d × n × n → R`. -/
def tuplePointEquiv {d : ℕ} {n R : Type*} :
    (Fin d → Matrix n n R) ≃ (Fin d × n × n → R) :=
  ((Equiv.curry (Fin d) (n × n) R).trans
    (Equiv.piCongrRight fun _ ↦ (Equiv.curry n n R).trans Matrix.of)).symm

/-- Coordinate evaluation of `tuplePointEquiv X` at `(i, r, s)`. -/
@[simp] theorem tuplePointEquiv_apply {d : ℕ} {n R : Type*} (X : Fin d → Matrix n n R)
    (p : Fin d × n × n) : tuplePointEquiv X p = X p.1 p.2.1 p.2.2 := (rfl)

/-- Coordinate evaluation of `tuplePointEquiv.symm x` at index `i` and matrix entry `(r, s)`. -/
@[simp] theorem tuplePointEquiv_symm_apply {d : ℕ} {n R : Type*} (x : Fin d × n × n → R)
    (i : Fin d) (r s : n) : tuplePointEquiv.symm x i r s = x (i, r, s) := (rfl)

end Coordinates

end TauCeti

namespace Fin

open TauCeti

private noncomputable def univMat {m : ℕ} {n K : Type*} [Field K] (j : Fin (m + 1)) :
    Matrix n n (MvPolynomial (Fin (m + 1) × n × n) K) :=
  (Matrix.mvPolynomialX n n K).map (MvPolynomial.rename (Prod.mk j))

private theorem eval_univMat {m : ℕ} {n K : Type*} [Field K]
    (X : Fin (m + 1) → Matrix n n K) (j : Fin (m + 1)) :
    (univMat j).map (MvPolynomial.eval (tuplePointEquiv X)) = X j := by
  rw [univMat, show tuplePointEquiv X = _ from funext (tuplePointEquiv_apply X)]
  exact Matrix.mvPolynomialX_map_rename_eval X j

section AdjacentSwap
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Update positions `k.castSucc` and `k.succ` using `Matrix.factorSwap`. This reorders the
adjacent factors when the selected pair satisfies `CanSwap`. -/
noncomputable def adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    Fin (m + 1) → Matrix n n K :=
  Function.update (Function.update X k.succ (factorSwap (X k.castSucc) (X k.succ)).2)
    k.castSucc (factorSwap (X k.castSucc) (X k.succ)).1

/-- Entry `k.castSucc` of `adjacentSwap k X` is the first output of `factorSwap`. -/
@[simp] theorem adjacentSwap_castSucc {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    adjacentSwap k X k.castSucc = (factorSwap (X k.castSucc) (X k.succ)).1 := by simp [adjacentSwap]

/-- Entry `k.succ` of `adjacentSwap k X` is the second output of `factorSwap`. -/
@[simp] theorem adjacentSwap_succ {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    adjacentSwap k X k.succ = (factorSwap (X k.castSucc) (X k.succ)).2 := by
  simp [adjacentSwap, Function.update_of_ne Fin.castSucc_lt_succ.ne.symm]

/-- Entries of `adjacentSwap k X` away from `k.castSucc` and `k.succ` are unchanged. -/
@[simp]
theorem adjacentSwap_of_ne {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    {i : Fin (m + 1)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ) :
    adjacentSwap k X i = X i := by simp [adjacentSwap, hi1, hi2]

/-- Swapping an adjacent pair on its swap domain preserves the ordered product of linear factors. -/
theorem linearFactorProd_adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    linearFactorProd (adjacentSwap k X) = linearFactorProd X := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    revert X h; refine Fin.cases (fun X h ↦ ?_) (fun j X h ↦ ?_) k
    · rw [linearFactorProd_succ (adjacentSwap 0 X), linearFactorProd_succ (adjacentSwap 0 X ∘ _),
        linearFactorProd_succ X, linearFactorProd_succ (X ∘ Fin.succ)]
      simp only [Function.comp_apply]
      have h01 : (adjacentSwap 0 X 0).charmatrix * (adjacentSwap 0 X (Fin.succ 0)).charmatrix =
          (X 0).charmatrix * (X (Fin.succ 0)).charmatrix := by
        rw [← Fin.castSucc_zero (n := m + 1), adjacentSwap_castSucc, adjacentSwap_succ]
        exact (charmatrix_mul_charmatrix_factorSwap h).symm
      have htail : ∀ i : Fin m, adjacentSwap 0 X i.succ.succ = X i.succ.succ := fun i ↦
        adjacentSwap_of_ne 0 X (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h01]; simp [Function.comp_def, htail]
    · rw [linearFactorProd_succ (adjacentSwap j.succ X), linearFactorProd_succ X]
      have h0 : adjacentSwap j.succ X 0 = X 0 := adjacentSwap_of_ne j.succ X
        (Fin.castSucc_succ _ ▸ (Fin.succ_ne_zero _).symm) (Fin.succ_ne_zero _).symm
      have hrec : adjacentSwap j.succ X ∘ Fin.succ = adjacentSwap j (X ∘ Fin.succ) := by
        simp only [adjacentSwap, Fin.castSucc_succ,
          Function.update_comp_eq_of_injective _ (Fin.succ_injective _), Function.comp_apply]
      rw [h0, hrec, ih j (X ∘ Fin.succ) h]

/-- On the swap domain, the adjacent transposition permutes the characteristic polynomials. -/
theorem charpoly_adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    (h : CanSwap (X k.castSucc) (X k.succ)) (i : Fin (m + 1)) :
    (adjacentSwap k X i).charpoly = (X (Equiv.swap k.castSucc k.succ i)).charpoly := by
  have hfun : Matrix.charpoly ∘ adjacentSwap k X =
      (Matrix.charpoly ∘ X) ∘ Equiv.swap k.castSucc k.succ := by
    simp only [adjacentSwap, Function.comp_update, charpoly_factorSwap_fst h,
      charpoly_factorSwap_snd h, Equiv.comp_swap_eq_update, Function.comp_apply]
  exact congrFun hfun i

/-- If the selected pair has nonzero Sylvester determinant, the adjacent swap commutes with
simultaneous conjugation of the tuple. -/
theorem adjacentSwap_conj {m : ℕ} (k : Fin m) (G : (Matrix n n K)ˣ)
    (X : Fin (m + 1) → Matrix n n K) (h : sylvesterDet (X k.succ) (X k.castSucc) ≠ 0) :
    adjacentSwap k (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * adjacentSwap k X i * (↑G⁻¹ : Matrix n n K) := by
  -- Express pointwise conjugation as composition so `Function.comp_update` rewrites it.
  change adjacentSwap k ((fun M ↦ (G : Matrix n n K) * M * (↑G⁻¹ : Matrix n n K)) ∘ X) =
    (fun M ↦ (G : Matrix n n K) * M * (↑G⁻¹ : Matrix n n K)) ∘ adjacentSwap k X
  simp only [adjacentSwap, Function.comp_update, Function.comp_apply, factorSwap_conj G h]

/-- An adjacent swap acts blockwise when the selected block-diagonal pair satisfies `CanSwap`. -/
theorem adjacentSwap_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ} (k : Fin m)
    (X₁ : Fin (m + 1) → Matrix n n K) (X₂ : Fin (m + 1) → Matrix p p K)
    (h : CanSwap (fromBlocks (X₁ k.castSucc) 0 0 (X₂ k.castSucc))
      (fromBlocks (X₁ k.succ) 0 0 (X₂ k.succ))) :
    adjacentSwap k (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
      fun i ↦ fromBlocks (adjacentSwap k X₁ i) 0 0 (adjacentSwap k X₂ i) := by
  funext i
  by_cases hcs : i = k.castSucc
  · subst i
    simp only [adjacentSwap_castSucc, factorSwap_fromBlocks h]
  by_cases hs : i = k.succ
  · subst i
    simp only [adjacentSwap_succ, factorSwap_fromBlocks h]
  simp only [adjacentSwap_of_ne _ _ hcs hs]

/-- Repeating an adjacent swap on its domain returns the original tuple. -/
theorem adjacentSwap_adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    adjacentSwap k (adjacentSwap k X) = X := by
  funext i
  by_cases hcs : i = k.castSucc
  · subst i
    simp only [adjacentSwap_castSucc, adjacentSwap_succ, factorSwap_factorSwap h]
  by_cases hs : i = k.succ
  · subst i
    simp only [adjacentSwap_succ, adjacentSwap_castSucc, factorSwap_factorSwap h]
  simp only [adjacentSwap_of_ne _ _ hcs hs]

/-- On a diagonal tuple, the adjacent swap exchanges the selected factors if their spectra
are disjoint. -/
theorem adjacentSwap_diagonal {m : ℕ} (k : Fin m) (a : Fin (m + 1) → n → K)
    (h : ∀ r s, a k.castSucc r ≠ a k.succ s) :
    adjacentSwap k (fun i ↦ diagonal (a i)) =
      fun i ↦ diagonal (a (Equiv.swap k.castSucc k.succ i)) := by
  -- Express the diagonal tuple as a composition to use `Equiv.comp_swap_eq_update`.
  change adjacentSwap k (diagonal ∘ a) = diagonal ∘ (a ∘ Equiv.swap k.castSucc k.succ)
  rw [Equiv.comp_swap_eq_update, adjacentSwap, Function.comp_update, Function.comp_update,
    Function.comp_apply, Function.comp_apply, factorSwap_diagonal h]

private theorem eval_sylvesterDet_univMat {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    MvPolynomial.eval (tuplePointEquiv X) (sylvesterDet (univMat k.succ) (univMat k.castSucc)) =
      sylvesterDet (X k.succ) (X k.castSucc) := by
  simp only [RingHom.map_sylvesterDet, eval_univMat]

private theorem map_sylvesterAdj_univMat {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    (sylvesterAdj (univMat k.succ) (univMat k.castSucc)).map
        (MvPolynomial.eval (tuplePointEquiv X)) =
      sylvesterAdj (X k.succ) (X k.castSucc) := by
  simp only [RingHom.map_sylvesterAdj, eval_univMat]

private theorem eval_det_sylvesterAdj_univMat {m : ℕ} (k : Fin m)
    (X : Fin (m + 1) → Matrix n n K) :
    MvPolynomial.eval (tuplePointEquiv X)
        (sylvesterAdj (univMat k.succ) (univMat k.castSucc)).det =
      (sylvesterAdj (X k.succ) (X k.castSucc)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_sylvesterAdj_univMat]

private theorem eval_adjugate_sylvesterAdj_univMat {m : ℕ} (k : Fin m)
    (X : Fin (m + 1) → Matrix n n K) (r s : n) :
    MvPolynomial.eval (tuplePointEquiv X)
        ((sylvesterAdj (univMat k.succ) (univMat k.castSucc)).adjugate r s) =
      (sylvesterAdj (X k.succ) (X k.castSucc)).adjugate r s := by
  have hadj : (sylvesterAdj (univMat k.succ) (univMat k.castSucc)).adjugate.map
      (MvPolynomial.eval (tuplePointEquiv X)) =
        (sylvesterAdj (X k.succ) (X k.castSucc)).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
      map_sylvesterAdj_univMat]
  simpa only [Matrix.map_apply] using congrArg (fun M ↦ M r s) hadj

/-- Rational presentation of `adjacentSwap k` on `Fin (m + 1) × n × n`. -/
noncomputable def adjacentSwapPresentation {m : ℕ} (k : Fin m) (n K : Type*) [Fintype n]
    [DecidableEq n] [Field K] :
    RationalMapPresentation (Fin (m + 1) × n × n) (Fin (m + 1) × n × n) K :=
  let Δ := sylvesterDet (univMat (n := n) (K := K) k.succ) (univMat k.castSucc)
  let A := sylvesterAdj (univMat (n := n) (K := K) k.succ) (univMat k.castSucc)
  { denom := Δ * A.det
    num := fun ⟨j, r, s⟩ ↦
      if j = k.castSucc then Δ * A.det * MvPolynomial.X (k.castSucc, r, s) + Δ ^ 2 * A.adjugate r s
      else if j = k.succ then Δ * A.det * MvPolynomial.X (k.succ, r, s) - Δ ^ 2 * A.adjugate r s
      else Δ * A.det * MvPolynomial.X (j, r, s) }

/-- The adjacent-swap denominator is the product of the generic Sylvester determinant
and the determinant of the generic Sylvester adjugate solution. -/
theorem adjacentSwapPresentation_denom {m : ℕ} (k : Fin m) :
    let M := fun j : Fin (m + 1) ↦ (mvPolynomialX n n K).map (MvPolynomial.rename (Prod.mk j))
    (k.adjacentSwapPresentation n K).denom =
      sylvesterDet (M k.succ) (M k.castSucc) * (sylvesterAdj (M k.succ) (M k.castSucc)).det := (rfl)

/-- The adjacent-swap numerator scales the original coordinate by the common denominator and
adds or subtracts the corresponding adjugate correction at the two swapped positions. -/
theorem adjacentSwapPresentation_num {m : ℕ} (k : Fin m) (j : Fin (m + 1)) (r s : n) :
    let M := fun i : Fin (m + 1) ↦ (mvPolynomialX n n K).map (MvPolynomial.rename (Prod.mk i))
    let Δ := sylvesterDet (M k.succ) (M k.castSucc)
    let A := sylvesterAdj (M k.succ) (M k.castSucc)
    (k.adjacentSwapPresentation n K).num (j, r, s) =
      if j = k.castSucc then Δ * A.det * MvPolynomial.X (k.castSucc, r, s) + Δ ^ 2 * A.adjugate r s
      else if j = k.succ then Δ * A.det * MvPolynomial.X (k.succ, r, s) - Δ ^ 2 * A.adjugate r s
      else Δ * A.det * MvPolynomial.X (j, r, s) := (rfl)

/-- The rational adjacent swap is defined exactly where the selected pair satisfies `CanSwap`. -/
@[simp] theorem mem_dom_adjacentSwapPresentation_iff {m : ℕ} (k : Fin m)
    (X : Fin (m + 1) → Matrix n n K) :
    tuplePointEquiv X ∈ (k.adjacentSwapPresentation n K).dom ↔
      CanSwap (X k.castSucc) (X k.succ) := by
  rw [RationalMapPresentation.mem_dom_iff]
  dsimp only [adjacentSwapPresentation]
  rw [map_mul, eval_sylvesterDet_univMat, eval_det_sylvesterAdj_univMat,
    mul_ne_zero_iff, canSwap_iff]

/-- On its domain, the rational adjacent swap evaluates to `adjacentSwap` in tuple coordinates. -/
theorem eval_adjacentSwapPresentation {m : ℕ} (k : Fin m) {X : Fin (m + 1) → Matrix n n K}
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    tuplePointEquiv.symm ((k.adjacentSwapPresentation n K).eval (tuplePointEquiv X)) =
      adjacentSwap k X := by
  ext j r s
  rw [tuplePointEquiv_symm_apply, RationalMapPresentation.eval_apply]
  dsimp only [adjacentSwapPresentation]
  split_ifs with hcs hs
  all_goals
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, tuplePointEquiv_apply,
      eval_sylvesterDet_univMat, eval_det_sylvesterAdj_univMat, eval_adjugate_sylvesterAdj_univMat]
  · subst j
    simp only [adjacentSwap_castSucc, factorSwap_def, Matrix.add_apply, inv_sylvesterSol,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [h.sylvesterDet_ne_zero, h.det_sylvesterAdj_ne_zero]
  · subst j
    simp only [adjacentSwap_succ, factorSwap_def, Matrix.sub_apply, inv_sylvesterSol,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [h.sylvesterDet_ne_zero, h.det_sylvesterAdj_ne_zero]
  · rw [adjacentSwap_of_ne _ _ hcs hs]
    field_simp [h.sylvesterDet_ne_zero, h.det_sylvesterAdj_ne_zero]

end AdjacentSwap

end Fin

namespace List

open TauCeti Fin

section SwapWord
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Polynomial presentation obtained by composing `adjacentSwapPresentation` along a word
`l : List (Fin m)`. -/
noncomputable def swapWordPresentation {m : ℕ} (l : List (Fin m)) (n K : Type*) [Fintype n]
    [DecidableEq n] [Field K] :
    RationalMapPresentation (Fin (m + 1) × n × n) (Fin (m + 1) × n × n) K :=
  l.foldl (fun acc k ↦ (k.adjacentSwapPresentation n K).comp acc)
    (RationalMapPresentation.id _ K)

/-- Totalized evaluation of the swap-word presentation. On its domain this applies the
successive adjacent swaps in `l`. Outside its domain the result is the zero tuple. -/
noncomputable def swapWord {m : ℕ} (l : List (Fin m)) (X : Fin (m + 1) → Matrix n n K) :
    Fin (m + 1) → Matrix n n K :=
  tuplePointEquiv.symm ((l.swapWordPresentation n K).eval (tuplePointEquiv X))

/-- Unfolding lemma for `swapWord`. -/
theorem swapWord_def {m : ℕ} (l : List (Fin m)) (X : Fin (m + 1) → Matrix n n K) :
    swapWord l X = tuplePointEquiv.symm ((l.swapWordPresentation n K).eval (tuplePointEquiv X)) :=
  by rfl

/-- The empty word produces the identity rational presentation. -/
@[simp] theorem swapWordPresentation_nil (m : ℕ) (n K : Type*) [Fintype n] [DecidableEq n]
    [Field K] : ([] : List (Fin m)).swapWordPresentation n K = RationalMapPresentation.id _ K := by
  simp [swapWordPresentation]

/-- A word with one letter has the presentation of that adjacent swap. -/
@[simp] theorem swapWordPresentation_singleton {m : ℕ} (k : Fin m) :
    [k].swapWordPresentation n K = k.adjacentSwapPresentation n K := by
  simp [swapWordPresentation]

/-- Appending an adjacent swap composes `swapWordPresentation` on the left with
`adjacentSwapPresentation`. -/
theorem swapWordPresentation_append {m : ℕ} (l : List (Fin m)) (k : Fin m) :
    (l ++ [k]).swapWordPresentation n K =
      (k.adjacentSwapPresentation n K).comp (l.swapWordPresentation n K) := by
  simp only [swapWordPresentation, List.foldl_concat]

/-- A tuple lies in the domain of `(l ++ [k]).swapWordPresentation n K` if and only if it lies
in the domain of `l` and the resulting adjacent pair at `k` satisfies `CanSwap`. -/
theorem mem_dom_swapWordPresentation_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K} :
    tuplePointEquiv X ∈ ((l ++ [k]).swapWordPresentation n K).dom ↔
      tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom ∧
        CanSwap (swapWord l X k.castSucc) (swapWord l X k.succ) := by
  rw [swapWordPresentation_append, RationalMapPresentation.mem_dom_comp_iff,
    ← mem_dom_adjacentSwapPresentation_iff, swapWord_def, Equiv.apply_symm_apply]

/-- The empty word fixes every matrix tuple. -/
@[simp] theorem swapWord_nil {m : ℕ} (X : Fin (m + 1) → Matrix n n K) :
    swapWord ([] : List (Fin m)) X = X := by
  simp [swapWord_def]

/-- On the domain of `l ++ [k]`, `swapWord (l ++ [k]) X` applies `adjacentSwap k` to
`swapWord l X`. -/
theorem swapWord_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ ((l ++ [k]).swapWordPresentation n K).dom) :
    swapWord (l ++ [k]) X = adjacentSwap k (swapWord l X) := by
  obtain ⟨_, hcan⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
  have hcomp : tuplePointEquiv X ∈
      ((k.adjacentSwapPresentation n K).comp (l.swapWordPresentation n K)).dom := by
    simpa only [swapWordPresentation_append] using hx
  rw [swapWord_def, swapWordPresentation_append, RationalMapPresentation.eval_comp _ _ hcomp,
    ← eval_adjacentSwapPresentation k hcan, swapWord_def, Equiv.apply_symm_apply]

/-- On the selected pair's swap domain, evaluating a word of length one applies the
corresponding adjacent swap. -/
theorem swapWord_singleton {m : ℕ} (k : Fin m) {X : Fin (m + 1) → Matrix n n K}
    (h : CanSwap (X k.castSucc) (X k.succ)) : swapWord [k] X = adjacentSwap k X := by
  rw [swapWord_def, swapWordPresentation_singleton, eval_adjacentSwapPresentation k h]

private theorem swapWord_append_aux {m : ℕ} (l r : List (Fin m))
    (X : Fin (m + 1) → Matrix n n K) :
    (tuplePointEquiv X ∈ ((l ++ r).swapWordPresentation n K).dom ↔
      tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom ∧
      tuplePointEquiv (swapWord l X) ∈ (r.swapWordPresentation n K).dom) ∧
    (tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom →
      tuplePointEquiv (swapWord l X) ∈ (r.swapWordPresentation n K).dom →
      swapWord (l ++ r) X = swapWord r (swapWord l X)) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r k ih =>
    have hiff : tuplePointEquiv X ∈ ((l ++ (r ++ [k])).swapWordPresentation n K).dom ↔
        tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom ∧
        tuplePointEquiv (swapWord l X) ∈ ((r ++ [k]).swapWordPresentation n K).dom := by
      rw [← List.append_assoc, mem_dom_swapWordPresentation_append,
        mem_dom_swapWordPresentation_append, ih.1]
      constructor
      · rintro ⟨⟨hl, hr⟩, hk⟩
        exact ⟨hl, hr, by rwa [ih.2 hl hr] at hk⟩
      · rintro ⟨hl, hr, hk⟩
        exact ⟨⟨hl, hr⟩, by rwa [ih.2 hl hr]⟩
    refine ⟨hiff, fun hl hr ↦ ?_⟩
    have happ := hiff.2 ⟨hl, hr⟩
    rw [← List.append_assoc] at happ ⊢
    rw [swapWord_append _ _ happ, swapWord_append _ _ hr,
      ih.2 hl ((mem_dom_swapWordPresentation_append r k).1 hr).1]

/-- A concatenated word is defined precisely when its first word is defined and its second
word is defined at the resulting tuple. -/
theorem mem_dom_swapWordPresentation_append_iff {m : ℕ} (l r : List (Fin m))
    {X : Fin (m + 1) → Matrix n n K} :
    tuplePointEquiv X ∈ ((l ++ r).swapWordPresentation n K).dom ↔
      tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom ∧
      tuplePointEquiv (swapWord l X) ∈ (r.swapWordPresentation n K).dom :=
  (swapWord_append_aux l r X).1

/-- On its domain, a concatenated word acts by applying its first word and then its second. -/
theorem swapWord_append_of_mem_dom {m : ℕ} (l r : List (Fin m))
    {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ ((l ++ r).swapWordPresentation n K).dom) :
    swapWord (l ++ r) X = swapWord r (swapWord l X) := by
  obtain ⟨hl, hr⟩ := (mem_dom_swapWordPresentation_append_iff l r).1 hx
  exact (swapWord_append_aux l r X).2 hl hr

private theorem swapWord_reverse_aux {m : ℕ} (l : List (Fin m)) {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) :
    tuplePointEquiv (swapWord l X) ∈ (l.reverse.swapWordPresentation n K).dom ∧
      swapWord l.reverse (swapWord l X) = X := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l k ih =>
    obtain ⟨hl, hk⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
    have hev := swapWord_append l k hx
    have hk' : CanSwap (adjacentSwap k (swapWord l X) k.castSucc)
        (adjacentSwap k (swapWord l X) k.succ) := by
      simpa only [adjacentSwap_castSucc, adjacentSwap_succ] using canSwap_factorSwap hk
    have hsingle : tuplePointEquiv (swapWord (l ++ [k]) X) ∈
        ([k].swapWordPresentation n K).dom := by
      rwa [hev, swapWordPresentation_singleton, mem_dom_adjacentSwapPresentation_iff]
    have hsingle_eval : swapWord [k] (swapWord (l ++ [k]) X) = swapWord l X := by
      rw [hev, swapWord_singleton k hk', adjacentSwap_adjacentSwap k _ hk]
    obtain ⟨hrev, hcancel⟩ := ih hl
    rw [List.reverse_append, List.reverse_singleton]
    have hdom := (mem_dom_swapWordPresentation_append_iff [k] l.reverse).2
      ⟨hsingle, by rwa [hsingle_eval]⟩
    exact ⟨hdom, by rw [swapWord_append_of_mem_dom _ _ hdom, hsingle_eval, hcancel]⟩

/-- For an input in a swap word's domain, the result lies in the domain of the reversed word. -/
theorem mem_dom_swapWordPresentation_reverse {m : ℕ} (l : List (Fin m))
    {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) :
    tuplePointEquiv (swapWord l X) ∈ (l.reverse.swapWordPresentation n K).dom :=
  (swapWord_reverse_aux l hx).1

/-- Evaluating the reverse word undoes the original word on its domain. -/
theorem swapWord_reverse_swapWord {m : ℕ} (l : List (Fin m)) {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) :
    swapWord l.reverse (swapWord l X) = X :=
  (swapWord_reverse_aux l hx).2

/-- Whenever `tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom`, `swapWord l X` preserves the
ordered linear-factor product `linearFactorProd X`. -/
theorem linearFactorProd_swapWord {m : ℕ} (l : List (Fin m)) {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) :
    linearFactorProd (swapWord l X) = linearFactorProd X := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord_nil]
  | append_singleton l k ih =>
    obtain ⟨hl, hcan⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
    rw [swapWord_append l k hx]
    exact (linearFactorProd_adjacentSwap k _ hcan).trans (ih hl)

/-- Whenever `tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom`, `swapWord l X` permutes
the characteristic polynomials of `X` by the word's permutation product. -/
theorem charpoly_swapWord {m : ℕ} (l : List (Fin m)) {X : Fin (m + 1) → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) (i : Fin (m + 1)) :
    (swapWord l X i).charpoly =
      (X ((l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod i)).charpoly := by
  induction l using List.reverseRecOn generalizing i with
  | nil => simp [swapWord_nil]
  | append_singleton l k ih =>
    obtain ⟨hl, hcan⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
    rw [swapWord_append l k hx]
    simp [charpoly_adjacentSwap k _ hcan i, ih hl]

/-- Two words representing the same permutation produce the same matrix tuple on the intersection
of their domains whenever the characteristic polynomials of `X` are pairwise coprime. -/
theorem swapWord_eq_of_prod_eq {m : ℕ} {l₁ l₂ : List (Fin m)}
    (hl : (l₁.map fun k ↦ Equiv.swap k.castSucc k.succ).prod =
      (l₂.map fun k ↦ Equiv.swap k.castSucc k.succ).prod)
    {X : Fin (m + 1) → Matrix n n K}
    (h1 : tuplePointEquiv X ∈ (l₁.swapWordPresentation n K).dom)
    (h2 : tuplePointEquiv X ∈ (l₂.swapWordPresentation n K).dom)
    (hcop : _root_.Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    swapWord l₁ X = swapWord l₂ X := by
  let σ := (l₂.map fun k ↦ Equiv.swap k.castSucc k.succ).prod
  have hchar (i : Fin (m + 1)) : (swapWord l₁ X i).charpoly = (X (σ i)).charpoly :=
    (charpoly_swapWord l₁ h1 i).trans (congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦
      (X (π i)).charpoly) hl)
  exact eq_of_linearFactorProd_eq_of_charpoly_eq_perm (X := X) σ
    ((linearFactorProd_swapWord l₁ h1).trans (linearFactorProd_swapWord l₂ h2).symm)
    hchar (charpoly_swapWord l₂ h2) hcop

private theorem swapWordPresentation_conj_aux {m : ℕ} (l : List (Fin m)) (G : (Matrix n n K)ˣ)
    {X : Fin (m + 1) → Matrix n n K} :
    (tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        (l.swapWordPresentation n K).dom ↔
          tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) ∧
      (tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom →
        swapWord l (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
          fun i ↦ (G : Matrix n n K) * swapWord l X i * (↑G⁻¹ : Matrix n n K)) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord_nil]
  | append_singleton l k ih =>
    have hiff : tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
          ((l ++ [k]).swapWordPresentation n K).dom ↔
        tuplePointEquiv X ∈ ((l ++ [k]).swapWordPresentation n K).dom := by
      rw [mem_dom_swapWordPresentation_append, mem_dom_swapWordPresentation_append, ih.1]
      exact and_congr_right fun hx ↦ by rw [ih.2 hx]; exact canSwap_conj_iff G _ _
    refine ⟨hiff, fun hx ↦ ?_⟩
    have hx' : tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        ((l ++ [k]).swapWordPresentation n K).dom := hiff.2 hx
    obtain ⟨hx0, hcan⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
    rw [swapWord_append l k hx', swapWord_append l k hx, ih.2 hx0,
      adjacentSwap_conj k G _ hcan.sylvesterDet_ne_zero]

/-- Simultaneous conjugation preserves the domain of a swap word's presentation. -/
theorem mem_dom_swapWordPresentation_conj_iff {m : ℕ} (l : List (Fin m))
    (G : (Matrix n n K)ˣ) {X : Fin (m + 1) → Matrix n n K} :
    tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        (l.swapWordPresentation n K).dom ↔
      tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom :=
  (swapWordPresentation_conj_aux l G).1

/-- A swap word commutes with simultaneous conjugation on its presentation's domain. -/
theorem swapWord_conj {m : ℕ} (l : List (Fin m)) (G : (Matrix n n K)ˣ)
    {X : Fin (m + 1) → Matrix n n K} (hx : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom) :
    swapWord l (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * swapWord l X i * (↑G⁻¹ : Matrix n n K) :=
  (swapWordPresentation_conj_aux l G).2 hx

/-- If both block tuples lie in the domain of a swap word and the combined matrices have pairwise
coprime characteristic polynomials, the block-diagonal tuple lies in the domain and the word acts
blockwise. -/
theorem swapWord_fromBlocks {p : Type*} [Fintype p] [DecidableEq p]
    {m : ℕ} (l : List (Fin m)) {X₁ : Fin (m + 1) → Matrix n n K} {X₂ : Fin (m + 1) → Matrix p p K}
    (hcop : _root_.Pairwise fun i j ↦ IsCoprime
      (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly)
    (h1 : tuplePointEquiv X₁ ∈ (l.swapWordPresentation n K).dom)
    (h2 : tuplePointEquiv X₂ ∈ (l.swapWordPresentation p K).dom) :
    tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈
        (l.swapWordPresentation (n ⊕ p) K).dom ∧
      swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
        fun i ↦ fromBlocks (swapWord l X₁ i) 0 0 (swapWord l X₂ i) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord_nil]
  | append_singleton l k ih =>
    obtain ⟨hl1, hc1⟩ := (mem_dom_swapWordPresentation_append l k).1 h1
    obtain ⟨hl2, hc2⟩ := (mem_dom_swapWordPresentation_append l k).1 h2
    obtain ⟨hl, hev⟩ := ih hl1 hl2
    have hcopk : IsCoprime (swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) k.castSucc).charpoly
        (swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) k.succ).charpoly := by
      have hchar := charpoly_swapWord l hl
      rw [hchar, hchar]; exact hcop ((Equiv.injective _).ne Fin.castSucc_lt_succ.ne)
    rw [hev] at hcopk
    have hsyl := isUnit_iff_ne_zero.1 (isUnit_sylvesterDet_of_isCoprime hcopk)
    have hcan := (canSwap_fromBlocks_iff hsyl).2 ⟨hc1, hc2⟩
    have hdom := (mem_dom_swapWordPresentation_append l k).2
      ⟨hl, by rw [hev]; exact hcan⟩
    exact ⟨hdom, by rw [swapWord_append l k hdom, hev,
      adjacentSwap_fromBlocks k _ _ hcan, swapWord_append l k h1, swapWord_append l k h2]⟩

/-- If a block-diagonal tuple lies in the domain of a swap word, each block tuple lies
in the domain and the word acts blockwise. -/
theorem swapWord_fromBlocks_of_mem_dom {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ}
    (l : List (Fin m)) {X₁ : Fin (m + 1) → Matrix n n K} {X₂ : Fin (m + 1) → Matrix p p K}
    (hx : tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈
      (l.swapWordPresentation (n ⊕ p) K).dom) :
    (tuplePointEquiv X₁ ∈ (l.swapWordPresentation n K).dom ∧
      tuplePointEquiv X₂ ∈ (l.swapWordPresentation p K).dom) ∧
    swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
      fun i ↦ fromBlocks (swapWord l X₁ i) 0 0 (swapWord l X₂ i) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l k ih =>
    obtain ⟨hl, hcan⟩ := (mem_dom_swapWordPresentation_append l k).1 hx
    obtain ⟨⟨hl₁, hl₂⟩, hev⟩ := ih hl
    rw [hev] at hcan
    obtain ⟨hc₁, hc₂⟩ := (canSwap_fromBlocks_iff hcan.sylvesterDet_ne_zero).1 hcan
    have h₁ := (mem_dom_swapWordPresentation_append l k).2 ⟨hl₁, hc₁⟩
    have h₂ := (mem_dom_swapWordPresentation_append l k).2 ⟨hl₂, hc₂⟩
    exact ⟨⟨h₁, h₂⟩, by rw [swapWord_append l k hx, hev,
      adjacentSwap_fromBlocks k _ _ hcan, swapWord_append l k h₁, swapWord_append l k h₂]⟩

/-- Diagonal tuples with pairwise disjoint spectra lie in the domain of every swap word, which
acts on such a tuple by permuting its factors. -/
theorem swapWord_diagonal {m : ℕ} (l : List (Fin m))
    (a : Fin (m + 1) → n → K) (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    tuplePointEquiv (fun i ↦ diagonal (a i)) ∈ (l.swapWordPresentation n K).dom ∧
      swapWord l (fun i ↦ diagonal (a i)) =
        fun i ↦ diagonal (a ((l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod i)) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord_nil]
  | append_singleton l k ih =>
    obtain ⟨hl, hev⟩ := ih
    let σ := (l.map fun j ↦ Equiv.swap j.castSucc j.succ).prod
    have hne : ∀ r s, a (σ k.castSucc) r ≠ a (σ k.succ) s :=
      ha _ _ (σ.injective.ne Fin.castSucc_lt_succ.ne)
    have hdom := (mem_dom_swapWordPresentation_append l k).2
      ⟨hl, by rw [hev]; exact canSwap_diagonal hne⟩
    refine ⟨hdom, ?_⟩
    rw [swapWord_append l k hdom, hev, adjacentSwap_diagonal k _ hne]; simp [Equiv.Perm.mul_apply]

end SwapWord

end List

namespace Equiv.Perm

open TauCeti

section PermRefactor
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The adjacent-swap word used by `permRefactorPresentation` for `σ`. The identity uses the empty
word and an adjacent transposition uses a one-letter word. -/
noncomputable def permRefactorWord {m : ℕ} (σ : Perm (Fin (m + 1))) : List (Fin m) := by
  classical
  exact if σ = 1 then []
    else if h : ∃ k : Fin m, σ = Equiv.swap k.castSucc k.succ then [Classical.choose h]
    else (Classical.choose (exists_freeMonoid_lift_swap_castSucc_succ_eq σ)).toList

/-- The word chosen for the identity permutation is empty. -/
@[simp] theorem permRefactorWord_one (m : ℕ) :
    (1 : Perm (Fin (m + 1))).permRefactorWord = [] := by
  simp [permRefactorWord]

/-- The word chosen for an adjacent transposition consists of its single swap index. -/
@[simp] theorem permRefactorWord_swap {m : ℕ} (k : Fin m) :
    (Equiv.swap k.castSucc k.succ).permRefactorWord = [k] := by
  classical
  have hne : Equiv.swap k.castSucc k.succ ≠ 1 :=
    fun h ↦ Fin.castSucc_lt_succ.ne (Equiv.swap_eq_refl_iff.mp h)
  have h : ∃ i : Fin m, Equiv.swap k.castSucc k.succ = Equiv.swap i.castSucc i.succ := ⟨k, rfl⟩
  have hk : Classical.choose h = k := swap_castSucc_succ_injective (Classical.choose_spec h).symm
  simp [permRefactorWord, hne, h, hk]

/-- The product of the adjacent transpositions in `σ.permRefactorWord` is `σ`. -/
theorem permRefactorWord_prod {m : ℕ} (σ : Perm (Fin (m + 1))) :
    (σ.permRefactorWord.map fun k ↦ Equiv.swap k.castSucc k.succ).prod = σ := by
  classical
  unfold permRefactorWord
  split_ifs with h₁ h₂
  · simpa using h₁.symm
  · simpa using (Classical.choose_spec h₂).symm
  · rw [← FreeMonoid.lift_apply]
    exact Classical.choose_spec (exists_freeMonoid_lift_swap_castSucc_succ_eq σ)

/-- The rational map presentation for `σ` composes adjacent swaps along a chosen word, which
determines its domain. The identity uses the empty word, and an adjacent transposition uses a single
swap. -/
noncomputable def permRefactorPresentation {d : ℕ} (σ : Equiv.Perm (Fin d))
    (n K : Type*) [Fintype n] [DecidableEq n] [Field K] :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  match d with
  | 0 => RationalMapPresentation.id _ K
  | _ + 1 => σ.permRefactorWord.swapWordPresentation n K

/-- For a nonempty tuple, the permutation presentation is the presentation of its chosen word.
Use `List.mem_dom_swapWordPresentation_append` to check its domain one swap at a time. -/
theorem permRefactorPresentation_succ {m : ℕ} (σ : Perm (Fin (m + 1)))
    (n K : Type*) [Fintype n] [DecidableEq n] [Field K] :
    σ.permRefactorPresentation n K = σ.permRefactorWord.swapWordPresentation n K := (rfl)

/-- The identity permutation has the identity rational presentation, with domain all tuples. -/
@[simp] theorem permRefactorPresentation_one (d : ℕ) (n K : Type*) [Fintype n] [DecidableEq n]
    [Field K] :
    (1 : Perm (Fin d)).permRefactorPresentation n K = RationalMapPresentation.id _ K := by
  cases d <;> simp [permRefactorPresentation]

/-- An adjacent transposition uses the single-swap rational presentation, whose domain is
characterized by `Fin.mem_dom_adjacentSwapPresentation_iff`. -/
@[simp] theorem permRefactorPresentation_swap {m : ℕ} (k : Fin m)
    (n K : Type*) [Fintype n] [DecidableEq n] [Field K] :
    (Equiv.swap k.castSucc k.succ).permRefactorPresentation n K =
      k.adjacentSwapPresentation n K := by
  rw [permRefactorPresentation_succ, permRefactorWord_swap, List.swapWordPresentation_singleton]

/-- Totalized evaluation of `σ.permRefactorPresentation`. On its domain this refactors the
tuple with characteristic polynomials ordered by `σ`. Outside its domain the result is the
zero tuple. -/
noncomputable def permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  tuplePointEquiv.symm ((σ.permRefactorPresentation n K).eval (tuplePointEquiv X))

/-- Unfolding lemma for `Equiv.Perm.permRefactor`. -/
theorem permRefactor_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    σ.permRefactor X =
      tuplePointEquiv.symm ((σ.permRefactorPresentation n K).eval (tuplePointEquiv X)) :=
  by rfl

/-- The identity permutation fixes every tuple. -/
@[simp] theorem permRefactor_one {d : ℕ} (X : Fin d → Matrix n n K) :
    (1 : Perm (Fin d)).permRefactor X = X := by
  simp [permRefactor_def]

/-- On the selected pair's swap domain, an adjacent transposition refactors by a single swap. -/
theorem permRefactor_swap {m : ℕ} (k : Fin m) {X : Fin (m + 1) → Matrix n n K}
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    (Equiv.swap k.castSucc k.succ).permRefactor X = k.adjacentSwap X := by
  rw [permRefactor_def, permRefactorPresentation_swap, Fin.eval_adjacentSwapPresentation k h]

/-- For a nonempty tuple, `σ.permRefactor` evaluates `List.swapWord` along its chosen word
`σ.permRefactorWord`. -/
theorem permRefactor_succ {m : ℕ} (σ : Perm (Fin (m + 1)))
    (X : Fin (m + 1) → Matrix n n K) :
    σ.permRefactor X = σ.permRefactorWord.swapWord X := (rfl)

/-- On any word `l` with product `σ`, `σ.permRefactor X` equals `l.swapWord X` whenever `X` lies
in both domains and its characteristic polynomials are pairwise coprime. -/
theorem permRefactor_eq_swapWord {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (l : List (Fin m))
    (hl : (l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod = σ)
    {X : Fin (m + 1) → Matrix n n K}
    (hxσ : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom)
    (hxl : tuplePointEquiv X ∈ (l.swapWordPresentation n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    σ.permRefactor X = List.swapWord l X := by
  rw [permRefactor_succ]
  rw [permRefactorPresentation_succ] at hxσ
  exact List.swapWord_eq_of_prod_eq (σ.permRefactorWord_prod.trans hl.symm) hxσ hxl hcop

/-- Any tuple of diagonal matrices with pairwise disjoint spectra
(`∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s`) lies in the Zariski-open domain of
`σ.permRefactorPresentation n K`. -/
theorem mem_dom_permRefactorPresentation_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d))
    (a : Fin d → n → K) (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    tuplePointEquiv (fun i ↦ diagonal (a i)) ∈ (σ.permRefactorPresentation n K).dom := by
  cases d with
  | zero => simp [permRefactorPresentation]
  | succ m =>
    rw [permRefactorPresentation_succ]
    exact (List.swapWord_diagonal _ a ha).1

/-- The permutation presentation has nonempty domain when there are `d` distinct field
elements, as witnessed by the scalar diagonal matrices with those entries. -/
theorem nonempty_dom_permRefactorPresentation {d : ℕ} (σ : Equiv.Perm (Fin d)) (e : Fin d ↪ K) :
    (σ.permRefactorPresentation n K).dom.Nonempty :=
  ⟨_, σ.mem_dom_permRefactorPresentation_diagonal (fun i _ ↦ e i)
    (fun _ _ hij _ _ ↦ e.injective.ne hij)⟩

/-- On diagonal matrices with pairwise disjoint spectra (`∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s`),
`σ.permRefactor` simply permutes the diagonal factors according to `σ`. -/
theorem permRefactor_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    σ.permRefactor (fun i ↦ diagonal (a i)) = fun i ↦ diagonal (a (σ i)) := by
  cases d with
  | zero => funext i; exact i.elim0
  | succ m =>
    rw [permRefactor_succ]
    simpa only [permRefactorWord_prod] using (List.swapWord_diagonal σ.permRefactorWord a ha).2

/-- Whenever `tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom`, `σ.permRefactor X`
preserves the ordered linear-factor product `linearFactorProd X`. -/
theorem linearFactorProd_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom) :
    linearFactorProd (σ.permRefactor X) = linearFactorProd X := by
  cases d with
  | zero => simp [permRefactor, permRefactorPresentation]
  | succ m =>
    rw [permRefactor_succ]
    rw [permRefactorPresentation_succ] at hx
    exact List.linearFactorProd_swapWord _ hx

/-- Whenever `tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom`, `σ.permRefactor X`
permutes the characteristic polynomials of `X` by `σ`. -/
theorem charpoly_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom) (i : Fin d) :
    (σ.permRefactor X i).charpoly = (X (σ i)).charpoly := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    rw [permRefactor_succ]
    rw [permRefactorPresentation_succ] at hx
    simpa only [permRefactorWord_prod] using List.charpoly_swapWord _ hx i

/-- When `tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom` and the characteristic
polynomials of `X` are pairwise coprime, `σ.permRefactor X` is the unique tuple with the same
`linearFactorProd` and characteristic polynomials permuted by `σ`. -/
theorem existsUnique_permRefactor_of_mem_dom {d : ℕ} (σ : Equiv.Perm (Fin d))
    {X : Fin d → Matrix n n K} (hx : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    ∃! Y : Fin d → Matrix n n K,
      linearFactorProd Y = linearFactorProd X ∧ ∀ i, (Y i).charpoly = (X (σ i)).charpoly :=
  ⟨σ.permRefactor X, ⟨σ.linearFactorProd_permRefactor hx, σ.charpoly_permRefactor hx⟩,
    fun Y ⟨hp, hc⟩ ↦ eq_of_linearFactorProd_eq_of_charpoly_eq_perm (A := Y) (X := X) σ
      (hp.trans (σ.linearFactorProd_permRefactor hx).symm) hc (σ.charpoly_permRefactor hx) hcop⟩

/-- Compatibility of `permRefactor` with permutation multiplication, assuming `X`,
`σ.permRefactor X`, and `X` lie in the respective domains of `σ`, `τ`, and `σ * τ` and the
characteristic polynomials of `X` are pairwise coprime. -/
theorem permRefactor_permRefactor {d : ℕ} (σ τ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom)
    (hxτ : tuplePointEquiv (σ.permRefactor X) ∈ (τ.permRefactorPresentation n K).dom)
    (hxστ : tuplePointEquiv X ∈ ((σ * τ).permRefactorPresentation n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    τ.permRefactor (σ.permRefactor X) = (σ * τ).permRefactor X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq_perm (X := X) (σ * τ)
    (by rw [τ.linearFactorProd_permRefactor hxτ, σ.linearFactorProd_permRefactor hxσ,
      (σ * τ).linearFactorProd_permRefactor hxστ])
    (fun i ↦ by simp only [τ.charpoly_permRefactor hxτ, σ.charpoly_permRefactor hxσ,
      Equiv.Perm.mul_apply])
    ((σ * τ).charpoly_permRefactor hxστ) hcop

/-- Inversion law for `permRefactor`: when `X` is in the domain of `σ`, `σ.permRefactor X` is in
the domain of `σ⁻¹`, and the characteristic polynomials of `X` are pairwise coprime, applying `σ⁻¹`
recovers `X`. -/
theorem inv_permRefactor_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom)
    (hxinv : tuplePointEquiv (σ.permRefactor X) ∈ (σ⁻¹.permRefactorPresentation n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    σ⁻¹.permRefactor (σ.permRefactor X) = X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq_perm (X := X) 1
    (by rw [σ⁻¹.linearFactorProd_permRefactor hxinv, σ.linearFactorProd_permRefactor hxσ])
    (fun i ↦ by simp [σ⁻¹.charpoly_permRefactor hxinv i, σ.charpoly_permRefactor hxσ])
    (fun i ↦ by simp) hcop

/-- Simultaneous conjugation preserves and reflects membership in the domain of
`σ.permRefactorPresentation`. -/
theorem mem_dom_permRefactorPresentation_conj_iff {d : ℕ} (σ : Equiv.Perm (Fin d))
    (G : (Matrix n n K)ˣ) {X : Fin d → Matrix n n K} :
    tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        (σ.permRefactorPresentation n K).dom ↔
      tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom := by
  cases d with
  | zero => simp [permRefactorPresentation]
  | succ m =>
    rw [permRefactorPresentation_succ]
    exact List.mem_dom_swapWordPresentation_conj_iff _ G

/-- On `tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom`, `σ.permRefactor` commutes with
simultaneous conjugation by `G : (Matrix n n K)ˣ`. -/
theorem permRefactor_conj {d : ℕ} (σ : Equiv.Perm (Fin d)) (G : (Matrix n n K)ˣ)
    {X : Fin d → Matrix n n K} (hx : tuplePointEquiv X ∈ (σ.permRefactorPresentation n K).dom) :
    σ.permRefactor (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * σ.permRefactor X i * (↑G⁻¹ : Matrix n n K) := by
  cases d with
  | zero => exact funext fun i ↦ i.elim0
  | succ m =>
    rw [permRefactor_succ, permRefactor_succ]
    rw [permRefactorPresentation_succ] at hx
    exact List.swapWord_conj _ G hx

/-- Block-diagonal compatibility for `permRefactor`: if `X₁` and `X₂` lie in the domains of
`σ.permRefactorPresentation` and the combined block-diagonal matrices have pairwise coprime
characteristic polynomials, then the block-diagonal tuple lies in
`(σ.permRefactorPresentation (n ⊕ p) K).dom` and `σ.permRefactor` acts blockwise. -/
theorem permRefactor_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix p p K}
    (hcop : Pairwise fun i j ↦ IsCoprime
      (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly)
    (h1 : tuplePointEquiv X₁ ∈ (σ.permRefactorPresentation n K).dom)
    (h2 : tuplePointEquiv X₂ ∈ (σ.permRefactorPresentation p K).dom) :
    tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈
        (σ.permRefactorPresentation (n ⊕ p) K).dom ∧
      σ.permRefactor (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
        fun i ↦ fromBlocks (σ.permRefactor X₁ i) 0 0 (σ.permRefactor X₂ i) := by
  cases d with
  | zero => simp [permRefactor, permRefactorPresentation]
  | succ m =>
    rw [permRefactorPresentation_succ, permRefactor_succ, permRefactor_succ, permRefactor_succ]
    rw [permRefactorPresentation_succ] at h1 h2
    exact List.swapWord_fromBlocks _ hcop h1 h2

/-- If a block-diagonal tuple lies in the permutation presentation's domain, both block tuples
lie in the corresponding domains. -/
theorem mem_dom_permRefactorPresentation_of_mem_dom_fromBlocks {p : Type*} [Fintype p]
    [DecidableEq p] {d : ℕ} (σ : Equiv.Perm (Fin d)) {X₁ : Fin d → Matrix n n K}
    {X₂ : Fin d → Matrix p p K}
    (hx : tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈
      (σ.permRefactorPresentation (n ⊕ p) K).dom) :
    tuplePointEquiv X₁ ∈ (σ.permRefactorPresentation n K).dom ∧
      tuplePointEquiv X₂ ∈ (σ.permRefactorPresentation p K).dom := by
  cases d with
  | zero => simp [permRefactorPresentation]
  | succ m =>
    simp only [permRefactorPresentation_succ] at hx ⊢
    exact (List.swapWord_fromBlocks_of_mem_dom σ.permRefactorWord hx).1

end PermRefactor

end Equiv.Perm
