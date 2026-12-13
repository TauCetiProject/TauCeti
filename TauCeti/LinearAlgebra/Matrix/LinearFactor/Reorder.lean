/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Swap
public import TauCeti.RingTheory.MvPolynomial.RationalMap
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-!
# Multi-factor reordering of linear matrix polynomials

For `A : Fin d → Matrix n n R`, `TauCeti.linearFactorProd A = ∏ i, (z I - Aᵢ)` is uniquely
determined when `(Aᵢ).charpoly` and `(Bⱼ).charpoly` are cross-coprime for `i < j`
(`TauCeti.eq_of_linearFactorProd_eq`), and in particular when the ordered characteristic
polynomials are prescribed and pairwise coprime
(`TauCeti.eq_of_linearFactorProd_eq_of_charpoly_eq`).
Over a field `K`, composing `Matrix.factorSwap` along adjacent transpositions produces an affine
rational map `Equiv.Perm.permRefactorRat σ n K` (`Equiv.Perm.permRefactor`) whose complement
of definition is Zariski-closed, which is defined on pairwise-disjoint diagonal tuples, and
which satisfies uniqueness, composition, inversion, conjugation, and block-diagonal
compatibilities.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial Matrix

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Right-factor uniqueness.** If `P * (z I - U) = Q * (z I - V)`
and `IsCoprime P.det V.charpoly`,
then `U = V` and `P = Q`. -/
theorem eq_and_eq_of_mul_charmatrix_eq {P Q : Matrix n n R[X]} {U V : Matrix n n R}
    (h : P * U.charmatrix = Q * V.charmatrix) (hc : IsCoprime P.det V.charpoly) :
    U = V ∧ P = Q := by
  have h1 : P.det • (U.charmatrix * V.charmatrix.adjugate) = V.charpoly • (P.adjugate * Q) := by
    calc P.det • (U.charmatrix * V.charmatrix.adjugate)
        = (P.adjugate * P) * (U.charmatrix * V.charmatrix.adjugate) := by
            rw [adjugate_mul, smul_mul_assoc, one_mul]
      _ = P.adjugate * (Q * V.charmatrix) * V.charmatrix.adjugate := by
            rw [← h]; simp [Matrix.mul_assoc]
      _ = V.charpoly • (P.adjugate * Q) := by simp [Matrix.mul_assoc, mul_adjugate, charpoly]
  choose Rmat hR using fun i j ↦ hc.symm.dvd_of_dvd_mul_left ⟨(P.adjugate * Q) i j, by
    simpa [smul_apply] using congrFun (congrFun h1 i) j⟩
  have hRmat : U.charmatrix * V.charmatrix.adjugate = V.charpoly • of Rmat := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, of_apply, smul_eq_mul]
    exact hR i j
  have h2 := congrArg (· * V.charmatrix) hRmat
  rw [Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, mul_smul_one] at h2
  have hUV : U.charmatrix = of Rmat * V.charmatrix := Matrix.ext fun i j ↦
    V.charpoly_monic.isRegular.left (by
      simpa [charpoly, smul_mul_assoc, smul_apply] using congrFun (congrFun h2 i) j)
  have hmp := congrArg matPolyEquiv hUV
  rw [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix] at hmp
  have hVU : V - U = 0 := by
    simpa [Polynomial.eval_mul_X_sub_C] using congrArg (Polynomial.eval V) hmp
  have hUV' : U = V := (sub_eq_zero.1 hVU).symm
  subst hUV'
  exact ⟨rfl, matPolyEquiv.injective ((monic_X_sub_C U).isRegular.right (by
    simpa [map_mul, matPolyEquiv_charmatrix] using congrArg matPolyEquiv h))⟩

end Matrix

namespace TauCeti

section Prod
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The ordered product of monic linear matrix factors `(z I - A₀) ⋯ (z I - A_{d-1})`. -/
noncomputable def linearFactorProd {d : ℕ} (A : Fin d → Matrix n n R) : Matrix n n R[X] :=
  (List.ofFn fun i ↦ (A i).charmatrix).prod

@[simp] theorem linearFactorProd_zero (A : Fin 0 → Matrix n n R) : linearFactorProd A = 1 := by
  simp [linearFactorProd]
theorem linearFactorProd_succ {m : ℕ} (A : Fin (m + 1) → Matrix n n R) :
    linearFactorProd A = (A 0).charmatrix * linearFactorProd (A ∘ Fin.succ) := by
  simp [linearFactorProd, List.ofFn_succ]
theorem linearFactorProd_snoc {m : ℕ} (A : Fin (m + 1) → Matrix n n R) :
    linearFactorProd A = linearFactorProd (A ∘ Fin.castSucc) * (A (Fin.last m)).charmatrix := by
  rw [linearFactorProd, List.ofFn_succ', List.prod_concat]; rfl
@[simp] theorem det_linearFactorProd {d : ℕ} (A : Fin d → Matrix n n R) :
    (linearFactorProd A).det = ∏ i : Fin d, (A i).charpoly := by
  change Matrix.detMonoidHom (linearFactorProd A) = ∏ i : Fin d, (A i).charpoly
  rw [linearFactorProd, map_list_prod, ← List.ofFn_comp', Fin.prod_ofFn]
  rfl

/-- **Multi-factor uniqueness.** Two linear factorizations with the same product and
`IsCoprime (A i).charpoly (B j).charpoly` (`i < j`) agree factor by factor. -/
theorem eq_of_linearFactorProd_eq {d : ℕ} {A B : Fin d → Matrix n n R}
    (hprod : linearFactorProd A = linearFactorProd B)
    (hcop : ∀ i j : Fin d, i < j → IsCoprime (A i).charpoly (B j).charpoly) : A = B := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    rw [linearFactorProd_snoc, linearFactorProd_snoc] at hprod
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

end Prod

section Coordinates

/-- Equivalence between `d`-tuples of `n × n` matrices and affine coordinate points
`Fin d × n × n → R`. -/
@[expose] def tuplePointEquiv {d : ℕ} {n R : Type*} :
    (Fin d → Matrix n n R) ≃ (Fin d × n × n → R) :=
  ((Equiv.curry (Fin d) (n × n) R).trans
    (Equiv.piCongrRight fun _ ↦ (Equiv.curry n n R).trans Matrix.of)).symm

@[simp] theorem tuplePointEquiv_apply {d : ℕ} {n R : Type*} (X : Fin d → Matrix n n R)
    (p : Fin d × n × n) : tuplePointEquiv X p = X p.1 p.2.1 p.2.2 := rfl

private noncomputable def univMat {m : ℕ} {n K : Type*} [Field K] (j : Fin (m + 1)) :
    Matrix n n (MvPolynomial (Fin (m + 1) × n × n) K) :=
  (Matrix.mvPolynomialX n n K).map (MvPolynomial.rename fun p ↦ (j, p))

private theorem eval_univMat {m : ℕ} {n K : Type*} [Field K]
    (X : Fin (m + 1) → Matrix n n K) (j : Fin (m + 1)) :
    (univMat j).map (MvPolynomial.eval (tuplePointEquiv X)) = X j := by
  rw [univMat, Matrix.map_map]
  have hcomp :
      MvPolynomial.eval (tuplePointEquiv X) ∘ MvPolynomial.rename (fun p : n × n ↦ (j, p)) =
        MvPolynomial.eval₂ (RingHom.id K) (fun p : n × n ↦ X j p.1 p.2) := by
    funext p; rw [Function.comp_apply, MvPolynomial.eval_rename]; rfl
  rw [hcomp, Matrix.mvPolynomialX_map_eval₂]

end Coordinates
section AdjacentSwap
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Swap the adjacent factors at positions `k.castSucc` and `k.succ` using `Matrix.factorSwap`. -/
noncomputable def adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    Fin (m + 1) → Matrix n n K :=
  Function.update (Function.update X k.succ (factorSwap (X k.castSucc) (X k.succ)).2)
    k.castSucc (factorSwap (X k.castSucc) (X k.succ)).1

@[simp] theorem adjacentSwap_castSucc {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    adjacentSwap k X k.castSucc = (factorSwap (X k.castSucc) (X k.succ)).1 := by simp [adjacentSwap]
@[simp] theorem adjacentSwap_succ {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    adjacentSwap k X k.succ = (factorSwap (X k.castSucc) (X k.succ)).2 := by
  simp [adjacentSwap, Function.update_of_ne Fin.castSucc_lt_succ.ne.symm]
theorem adjacentSwap_of_ne {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    {i : Fin (m + 1)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ) :
    adjacentSwap k X i = X i := by simp [adjacentSwap, hi1, hi2]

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

theorem charpoly_adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    (h : CanSwap (X k.castSucc) (X k.succ)) (i : Fin (m + 1)) :
    (adjacentSwap k X i).charpoly = (X (Equiv.swap k.castSucc k.succ i)).charpoly := by
  have hfun : Matrix.charpoly ∘ adjacentSwap k X =
      (Matrix.charpoly ∘ X) ∘ Equiv.swap k.castSucc k.succ := by
    simp only [adjacentSwap, Function.comp_update, charpoly_factorSwap_fst h,
      charpoly_factorSwap_snd h, Equiv.comp_swap_eq_update, Function.comp_apply]
  exact congrFun hfun i

theorem adjacentSwap_conj {m : ℕ} (k : Fin m) (G : (Matrix n n K)ˣ)
    (X : Fin (m + 1) → Matrix n n K) (h : CanSwap (X k.castSucc) (X k.succ)) :
    adjacentSwap k (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * adjacentSwap k X i * (↑G⁻¹ : Matrix n n K) := by
  change adjacentSwap k ((fun M ↦ (G : Matrix n n K) * M * (↑G⁻¹ : Matrix n n K)) ∘ X) =
    (fun M ↦ (G : Matrix n n K) * M * (↑G⁻¹ : Matrix n n K)) ∘ adjacentSwap k X
  simp only [adjacentSwap, Function.comp_update, Function.comp_apply, factorSwap_conj G h]

theorem adjacentSwap_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ} (k : Fin m)
    (X₁ : Fin (m + 1) → Matrix n n K) (X₂ : Fin (m + 1) → Matrix p p K)
    (h₁ : CanSwap (X₁ k.castSucc) (X₁ k.succ)) (h₂ : CanSwap (X₂ k.castSucc) (X₂ k.succ))
    (h : sylvesterDet (fromBlocks (X₁ k.succ) 0 0 (X₂ k.succ))
        (fromBlocks (X₁ k.castSucc) 0 0 (X₂ k.castSucc)) ≠ 0) :
    adjacentSwap k (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
      fun i ↦ fromBlocks (adjacentSwap k X₁ i) 0 0 (adjacentSwap k X₂ i) := by
  funext i; dsimp only [adjacentSwap]
  have h1 : (fun k_1 ↦ fromBlocks
      (Function.update X₁ k.succ (factorSwap (X₁ k.castSucc) (X₁ k.succ)).2 k_1) 0 0
      (Function.update X₂ k.succ (factorSwap (X₂ k.castSucc) (X₂ k.succ)).2 k_1)) =
      Function.update (fun k_1 ↦ fromBlocks (X₁ k_1) 0 0 (X₂ k_1)) k.succ
        (fromBlocks (factorSwap (X₁ k.castSucc) (X₁ k.succ)).2 0 0
          (factorSwap (X₂ k.castSucc) (X₂ k.succ)).2) :=
    funext fun k_1 ↦ Function.apply_update₂ (fun _ A B ↦ fromBlocks A 0 0 B) X₁ X₂ k.succ
      (factorSwap (X₁ k.castSucc) (X₁ k.succ)).2
      (factorSwap (X₂ k.castSucc) (X₂ k.succ)).2 k_1
  have h2 := Function.apply_update₂ (fun _ A B ↦ fromBlocks A 0 0 B)
    (Function.update X₁ k.succ (factorSwap (X₁ k.castSucc) (X₁ k.succ)).2)
    (Function.update X₂ k.succ (factorSwap (X₂ k.castSucc) (X₂ k.succ)).2) k.castSucc
    (factorSwap (X₁ k.castSucc) (X₁ k.succ)).1 (factorSwap (X₂ k.castSucc) (X₂ k.succ)).1 i
  rw [h2, h1, factorSwap_fromBlocks h₁ h₂ h]

theorem adjacentSwap_diagonal {m : ℕ} (k : Fin m) (a : Fin (m + 1) → n → K)
    (h : ∀ r s, a k.castSucc r ≠ a k.succ s) :
    adjacentSwap k (fun i ↦ diagonal (a i)) =
      fun i ↦ diagonal (a (Equiv.swap k.castSucc k.succ i)) := by
  change adjacentSwap k (diagonal ∘ a) = diagonal ∘ (a ∘ Equiv.swap k.castSucc k.succ)
  rw [Equiv.comp_swap_eq_update, adjacentSwap, Function.comp_update, Function.comp_update,
    Function.comp_apply, Function.comp_apply, factorSwap_diagonal h]

/-- Rational presentation of `adjacentSwap k` on `Fin (m + 1) × n × n`. -/
noncomputable def adjacentSwapRat (m : ℕ) (n K : Type*) [Fintype n] [DecidableEq n] [Field K]
    (k : Fin m) : AffineRationalMap (Fin (m + 1) × n × n) (Fin (m + 1) × n × n) K :=
  let Δ := sylvesterDet (univMat (n := n) (K := K) k.succ) (univMat k.castSucc)
  let A := sylvesterAdj (univMat (n := n) (K := K) k.succ) (univMat k.castSucc)
  { denom := Δ * A.det
    num := fun ⟨j, r, s⟩ ↦
      if j = k.castSucc then Δ * A.det * MvPolynomial.X (k.castSucc, r, s) + Δ ^ 2 * A.adjugate r s
      else if j = k.succ then Δ * A.det * MvPolynomial.X (k.succ, r, s) - Δ ^ 2 * A.adjugate r s
      else Δ * A.det * MvPolynomial.X (j, r, s) }

theorem mem_dom_adjacentSwapRat_iff {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    tuplePointEquiv X ∈ (adjacentSwapRat m n K k).dom ↔ CanSwap (X k.castSucc) (X k.succ) := by
  rw [AffineRationalMap.mem_dom_iff]
  dsimp only [adjacentSwapRat]
  rw [map_mul, map_sylvesterDet, RingHom.map_det, RingHom.mapMatrix_apply, sylvesterAdj_map,
    eval_univMat, eval_univMat, mul_ne_zero_iff, canSwap_iff]

theorem eval_adjacentSwapRat {m : ℕ} (k : Fin m) {X : Fin (m + 1) → Matrix n n K}
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    tuplePointEquiv.symm ((adjacentSwapRat m n K k).eval (tuplePointEquiv X)) =
      adjacentSwap k X := by
  have h1 := h.sylvesterDet_ne_zero
  have h2 := h.det_sylvesterAdj_ne_zero
  let ev := MvPolynomial.eval (tuplePointEquiv X)
  have hev_det : ev (sylvesterDet (univMat k.succ) (univMat k.castSucc)) =
      sylvesterDet (X k.succ) (X k.castSucc) := by
    simp only [ev, map_sylvesterDet, eval_univMat]
  have hev_adj_det : ev (sylvesterAdj (univMat k.succ) (univMat k.castSucc)).det =
      (sylvesterAdj (X k.succ) (X k.castSucc)).det := by
    simp only [ev, RingHom.map_det, RingHom.mapMatrix_apply, sylvesterAdj_map, eval_univMat]
  have hev_adj_adj (r s : n) :
      ev ((sylvesterAdj (univMat k.succ) (univMat k.castSucc)).adjugate r s) =
        (sylvesterAdj (X k.succ) (X k.castSucc)).adjugate r s := by
    have hadj := congrArg (fun M ↦ M r s) (by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
        sylvesterAdj_map, eval_univMat, eval_univMat] :
      (sylvesterAdj (univMat k.succ) (univMat k.castSucc)).adjugate.map ev =
        (sylvesterAdj (X k.succ) (X k.castSucc)).adjugate)
    simpa [ev] using hadj
  ext j r s
  change ((adjacentSwapRat m n K k).eval (tuplePointEquiv X)) (j, r, s) = adjacentSwap k X j r s
  rw [AffineRationalMap.eval_apply]
  dsimp only [adjacentSwapRat]
  split_ifs with hcs hs
  · subst hcs
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, tuplePointEquiv_apply,
      adjacentSwap_castSucc, factorSwap_def, Matrix.add_apply, inv_sylvesterSol, Matrix.smul_apply,
      smul_eq_mul]
    rw [show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_det,
      show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_adj_det,
      show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_adj_adj r s]
    field_simp [h1, h2]
  · subst hs
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, tuplePointEquiv_apply,
      adjacentSwap_succ, factorSwap_def, Matrix.sub_apply, inv_sylvesterSol, Matrix.smul_apply,
      smul_eq_mul]
    rw [show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_det,
      show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_adj_det,
      show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_adj_adj r s]
    field_simp [h1, h2]
  · simp only [map_mul, MvPolynomial.eval_X, tuplePointEquiv_apply,
      adjacentSwap_of_ne _ _ hcs hs]
    rw [show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_det,
      show MvPolynomial.eval (tuplePointEquiv X) _ = _ from hev_adj_det]
    field_simp [h1, h2]

end AdjacentSwap

end TauCeti

namespace Equiv.Perm

open TauCeti

section PermRefactor
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Composition of adjacent rational swaps along a word `l : List (Fin m)`. -/
private noncomputable def swapWordRat (m : ℕ) (n K : Type*) [Fintype n] [DecidableEq n] [Field K]
    (l : List (Fin m)) : AffineRationalMap (Fin (m + 1) × n × n) (Fin (m + 1) × n × n) K :=
  l.foldl (fun acc k ↦ (adjacentSwapRat m n K k).comp acc) (AffineRationalMap.id _ K)

private noncomputable def swapWord {m : ℕ} (l : List (Fin m)) (X : Fin (m + 1) → Matrix n n K) :
    Fin (m + 1) → Matrix n n K :=
  tuplePointEquiv.symm ((swapWordRat m n K l).eval (tuplePointEquiv X))

private theorem mem_dom_swapWordRat_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K} :
    tuplePointEquiv X ∈ (swapWordRat m n K (l ++ [k])).dom ↔
      tuplePointEquiv X ∈ (swapWordRat m n K l).dom ∧
        CanSwap (swapWord l X k.castSucc) (swapWord l X k.succ) := by
  rw [swapWordRat, List.foldl_concat, AffineRationalMap.mem_dom_comp_iff]
  exact and_congr_right fun _ ↦ by
    rw [← mem_dom_adjacentSwapRat_iff, swapWord, Equiv.apply_symm_apply]; rfl

private theorem swapWord_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K} (hx : tuplePointEquiv X ∈ (swapWordRat m n K (l ++ [k])).dom) :
    swapWord (l ++ [k]) X = adjacentSwap k (swapWord l X) := by
  obtain ⟨_, hcan⟩ := (mem_dom_swapWordRat_append l k).1 hx
  have hfold : swapWordRat m n K (l ++ [k]) =
      (adjacentSwapRat m n K k).comp (swapWordRat m n K l) := by
    simp only [swapWordRat, List.foldl_concat]
  have hcomp : tuplePointEquiv X ∈ ((adjacentSwapRat m n K k).comp (swapWordRat m n K l)).dom :=
    hfold ▸ hx
  rw [swapWord, hfold, AffineRationalMap.eval_comp _ _ hcomp,
    ← eval_adjacentSwapRat k hcan, swapWord, Equiv.apply_symm_apply]

private theorem linearFactorProd_and_charpoly_swapWord {m : ℕ} (l : List (Fin m))
    {X : Fin (m + 1) → Matrix n n K} (hx : tuplePointEquiv X ∈ (swapWordRat m n K l).dom) :
    linearFactorProd (swapWord l X) = linearFactorProd X ∧
      ∀ i, (swapWord l X i).charpoly =
        (X ((l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod i)).charpoly := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord, swapWordRat]
  | append_singleton l k ih =>
    obtain ⟨hl, hcan⟩ := (mem_dom_swapWordRat_append l k).1 hx
    obtain ⟨hprod, hchar⟩ := ih hl; rw [swapWord_append l k hx]
    exact ⟨(linearFactorProd_adjacentSwap k _ hcan).trans hprod,
      fun i ↦ by simp [charpoly_adjacentSwap k _ hcan i, hchar]⟩

private theorem eval_swapWordRat_conj {m : ℕ} (l : List (Fin m)) (G : (Matrix n n K)ˣ)
    {X : Fin (m + 1) → Matrix n n K} :
    (tuplePointEquiv (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        (swapWordRat m n K l).dom ↔ tuplePointEquiv X ∈ (swapWordRat m n K l).dom) ∧
      (tuplePointEquiv X ∈ (swapWordRat m n K l).dom →
        swapWord l (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
          fun i ↦ (G : Matrix n n K) * swapWord l X i * (↑G⁻¹ : Matrix n n K)) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord, swapWordRat]
  | append_singleton l k ih =>
    refine ⟨by rw [mem_dom_swapWordRat_append, mem_dom_swapWordRat_append, ih.1]; exact
      and_congr_right fun hx ↦ by rw [ih.2 hx]; exact canSwap_conj_iff G _ _, fun hx ↦ ?_⟩
    obtain ⟨hx0, hcan⟩ := (mem_dom_swapWordRat_append l k).1 hx
    have hx' := (mem_dom_swapWordRat_append l k).2
      ⟨ih.1.2 hx0, by rw [ih.2 hx0, canSwap_conj_iff]; exact hcan⟩
    rw [swapWord_append l k hx', swapWord_append l k hx, ih.2 hx0, adjacentSwap_conj k G _ hcan]

private theorem eval_swapWordRat_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ}
    (l : List (Fin m)) {X₁ : Fin (m + 1) → Matrix n n K} {X₂ : Fin (m + 1) → Matrix p p K}
    (hcop : Pairwise fun i j ↦ IsCoprime
      (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly)
    (h1 : tuplePointEquiv X₁ ∈ (swapWordRat m n K l).dom)
    (h2 : tuplePointEquiv X₂ ∈ (swapWordRat m p K l).dom) :
    tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈ (swapWordRat m (n ⊕ p) K l).dom ∧
      swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
        fun i ↦ fromBlocks (swapWord l X₁ i) 0 0 (swapWord l X₂ i) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord, swapWordRat]
  | append_singleton l k ih =>
    obtain ⟨hl1, hc1⟩ := (mem_dom_swapWordRat_append l k).1 h1
    obtain ⟨hl2, hc2⟩ := (mem_dom_swapWordRat_append l k).1 h2
    obtain ⟨hl, hev⟩ := ih hl1 hl2
    have hcopk : IsCoprime (swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) k.castSucc).charpoly
        (swapWord l (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) k.succ).charpoly := by
      have hchar := (linearFactorProd_and_charpoly_swapWord l hl).2
      rw [hchar, hchar]; exact hcop ((Equiv.injective _).ne Fin.castSucc_lt_succ.ne)
    rw [hev] at hcopk
    have hsyl := isUnit_iff_ne_zero.1 (isUnit_sylvesterDet_of_isCoprime hcopk)
    have hdom := (mem_dom_swapWordRat_append l k).2
      ⟨hl, by rw [hev]; exact canSwap_fromBlocks hc1 hc2 hsyl⟩
    exact ⟨hdom, by rw [swapWord_append l k hdom, hev,
      adjacentSwap_fromBlocks k _ _ hc1 hc2 hsyl, swapWord_append l k h1, swapWord_append l k h2]⟩

private theorem eval_swapWordRat_diagonal {m : ℕ} (l : List (Fin m)) (a : Fin (m + 1) → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    tuplePointEquiv (fun i ↦ diagonal (a i)) ∈ (swapWordRat m n K l).dom ∧
      swapWord l (fun i ↦ diagonal (a i)) =
        fun i ↦ diagonal (a ((l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod i)) := by
  induction l using List.reverseRecOn with
  | nil => simp [swapWord, swapWordRat]
  | append_singleton l k ih =>
    obtain ⟨hl, hev⟩ := ih
    let σ := (l.map fun j ↦ Equiv.swap j.castSucc j.succ).prod
    have hne : ∀ r s, a (σ k.castSucc) r ≠ a (σ k.succ) s :=
      ha _ _ (σ.injective.ne Fin.castSucc_lt_succ.ne)
    have hdom := (mem_dom_swapWordRat_append l k).2 ⟨hl, by rw [hev]; exact canSwap_diagonal hne⟩
    refine ⟨hdom, ?_⟩
    rw [swapWord_append l k hdom, hev, adjacentSwap_diagonal k _ hne]; simp [Equiv.Perm.mul_apply]

/-- Rational refactorization map for a permutation `σ : Equiv.Perm (Fin d)`. -/
noncomputable def permRefactorRat {d : ℕ} (σ : Equiv.Perm (Fin d))
    (n K : Type*) [Fintype n] [DecidableEq n] [Field K] :
    AffineRationalMap (Fin d × n × n) (Fin d × n × n) K :=
  match d with
  | 0 => AffineRationalMap.id _ K
  | m + 1 =>
    let h : ∃ w : FreeMonoid (Fin m),
        FreeMonoid.lift (fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) w = σ := by
      simpa only [← MonoidHom.mem_mrange, FreeMonoid.mrange_lift,
        Equiv.Perm.mclosure_swap_castSucc_succ] using Submonoid.mem_top σ
    swapWordRat m n K (Classical.choose h).toList

/-- Reorder a tuple of `n × n` matrices by a permutation `σ` using `permRefactorRat`. -/
noncomputable def permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  tuplePointEquiv.symm ((σ.permRefactorRat n K).eval (tuplePointEquiv X))

theorem permRefactor_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    σ.permRefactor X = tuplePointEquiv.symm ((σ.permRefactorRat n K).eval (tuplePointEquiv X)) :=
  by rfl

/-- Any tuple of diagonal matrices with pairwise disjoint spectra
(`∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s`) lies in the Zariski-open domain of
`σ.permRefactorRat n K`. -/
theorem mem_dom_permRefactorRat_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    tuplePointEquiv (fun i ↦ diagonal (a i)) ∈ (σ.permRefactorRat n K).dom := by
  cases d <;> [simp [permRefactorRat]; exact (eval_swapWordRat_diagonal _ a ha).1]

/-- On diagonal matrices with pairwise disjoint spectra (`∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s`),
`σ.permRefactor` simply permutes the diagonal factors according to `σ`. -/
theorem permRefactor_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    σ.permRefactor (fun i ↦ diagonal (a i)) = fun i ↦ diagonal (a (σ i)) := by
  cases d with
  | zero => funext i; exact i.elim0
  | succ m =>
    have hw : ∃ w : FreeMonoid (Fin m),
        FreeMonoid.lift (fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) w = σ := by
      simpa only [← MonoidHom.mem_mrange, FreeMonoid.mrange_lift,
        Equiv.Perm.mclosure_swap_castSucc_succ] using Submonoid.mem_top σ
    have h := (eval_swapWordRat_diagonal (Classical.choose hw).toList a ha).2
    change swapWord (Classical.choose hw).toList (fun i ↦ diagonal (a i)) = _
    simpa [← FreeMonoid.lift_apply, Classical.choose_spec hw] using h

/-- Whenever `tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom`, `σ.permRefactor X` preserves the
ordered linear-factor product `linearFactorProd X`. -/
theorem linearFactorProd_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom) :
    linearFactorProd (σ.permRefactor X) = linearFactorProd X := by
  cases d <;>
    [simp [permRefactor, permRefactorRat]; exact (linearFactorProd_and_charpoly_swapWord _ hx).1]

/-- Whenever `tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom`, `σ.permRefactor X` permutes the
characteristic polynomials of `X` by `σ`. -/
theorem charpoly_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom) (i : Fin d) :
    (σ.permRefactor X i).charpoly = (X (σ i)).charpoly := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    have hw : ∃ w : FreeMonoid (Fin m),
        FreeMonoid.lift (fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) w = σ := by
      simpa only [← MonoidHom.mem_mrange, FreeMonoid.mrange_lift,
        Equiv.Perm.mclosure_swap_castSucc_succ] using Submonoid.mem_top σ
    have h := (linearFactorProd_and_charpoly_swapWord (Classical.choose hw).toList hx).2 i
    change (swapWord (Classical.choose hw).toList X i).charpoly = _
    simpa [← FreeMonoid.lift_apply, Classical.choose_spec hw] using h

/-- When `tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom` and the characteristic polynomials of `X`
are pairwise coprime, `σ.permRefactor X` is the unique tuple with the same `linearFactorProd` and
characteristic polynomials permuted by `σ`. -/
theorem existsUnique_permRefactor_of_mem_dom {d : ℕ} (σ : Equiv.Perm (Fin d))
    {X : Fin d → Matrix n n K} (hx : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    ∃! Y : Fin d → Matrix n n K,
      linearFactorProd Y = linearFactorProd X ∧ ∀ i, (Y i).charpoly = (X (σ i)).charpoly :=
  ⟨σ.permRefactor X, ⟨σ.linearFactorProd_permRefactor hx, σ.charpoly_permRefactor hx⟩,
    fun Y ⟨hp, hc⟩ ↦ eq_of_linearFactorProd_eq_of_charpoly_eq
      (hp.trans (σ.linearFactorProd_permRefactor hx).symm)
      (fun i ↦ (hc i).trans (σ.charpoly_permRefactor hx i).symm)
      fun i j hij ↦ by dsimp only; rw [hc i, hc j]; exact hcop (σ.injective.ne hij)⟩

/-- Compatibility of `permRefactor` with permutation multiplication, assuming `X`,
`σ.permRefactor X`, and `X` lie in the respective domains of `σ`, `τ`, and `σ * τ` and the
characteristic polynomials of `X` are pairwise coprime. -/
theorem permRefactor_comp {d : ℕ} (σ τ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom)
    (hxτ : tuplePointEquiv (σ.permRefactor X) ∈ (τ.permRefactorRat n K).dom)
    (hxστ : tuplePointEquiv X ∈ ((σ * τ).permRefactorRat n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    τ.permRefactor (σ.permRefactor X) = (σ * τ).permRefactor X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq
    (by rw [τ.linearFactorProd_permRefactor hxτ, σ.linearFactorProd_permRefactor hxσ,
      (σ * τ).linearFactorProd_permRefactor hxστ])
    (fun i ↦ by rw [τ.charpoly_permRefactor hxτ i, σ.charpoly_permRefactor hxσ (τ i),
      (σ * τ).charpoly_permRefactor hxστ i, Equiv.Perm.mul_apply])
    fun i j hij ↦ by dsimp only; rw [τ.charpoly_permRefactor hxτ i,
      σ.charpoly_permRefactor hxσ (τ i), τ.charpoly_permRefactor hxτ j,
      σ.charpoly_permRefactor hxσ (τ j)]; exact hcop (σ.injective.ne (τ.injective.ne hij))

/-- Inversion law for `permRefactor`: when `X` is in the domain of `σ`, `σ.permRefactor X` is in
the domain of `σ⁻¹`, and the characteristic polynomials of `X` are pairwise coprime, applying `σ⁻¹`
recovers `X`. -/
theorem permRefactor_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom)
    (hxinv : tuplePointEquiv (σ.permRefactor X) ∈ (σ⁻¹.permRefactorRat n K).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    σ⁻¹.permRefactor (σ.permRefactor X) = X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq
    (by rw [σ⁻¹.linearFactorProd_permRefactor hxinv, σ.linearFactorProd_permRefactor hxσ])
    (fun i ↦ by simp [σ⁻¹.charpoly_permRefactor hxinv i, σ.charpoly_permRefactor hxσ])
    fun i j hij ↦ by dsimp only; rw [σ⁻¹.charpoly_permRefactor hxinv i,
      σ.charpoly_permRefactor hxσ, σ⁻¹.charpoly_permRefactor hxinv j,
      σ.charpoly_permRefactor hxσ]; simp [hcop hij]

/-- On `tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom`, `σ.permRefactor` commutes with
simultaneous conjugation by `G : (Matrix n n K)ˣ`. -/
theorem permRefactor_conj {d : ℕ} (σ : Equiv.Perm (Fin d)) (G : (Matrix n n K)ˣ)
    {X : Fin d → Matrix n n K} (hx : tuplePointEquiv X ∈ (σ.permRefactorRat n K).dom) :
    σ.permRefactor (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * σ.permRefactor X i * (↑G⁻¹ : Matrix n n K) := by
  cases d <;> [exact funext fun i ↦ i.elim0; exact (eval_swapWordRat_conj _ G).2 hx]

/-- Block-diagonal compatibility for `permRefactor`: if `X₁` and `X₂` lie in the domains of
`σ.permRefactorRat` and the combined block-diagonal matrices have pairwise coprime characteristic
polynomials, then the block-diagonal tuple lies in `(σ.permRefactorRat (n ⊕ p) K).dom` and
`σ.permRefactor` acts blockwise. -/
theorem permRefactor_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix p p K}
    (hcop : Pairwise fun i j ↦ IsCoprime
      (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly)
    (h1 : tuplePointEquiv X₁ ∈ (σ.permRefactorRat n K).dom)
    (h2 : tuplePointEquiv X₂ ∈ (σ.permRefactorRat p K).dom) :
    tuplePointEquiv (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈ (σ.permRefactorRat (n ⊕ p) K).dom ∧
      σ.permRefactor (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
        fun i ↦ fromBlocks (σ.permRefactor X₁ i) 0 0 (σ.permRefactor X₂ i) := by
  cases d <;> [simp [permRefactor, permRefactorRat]; exact eval_swapWordRat_fromBlocks _ hcop h1 h2]

end PermRefactor

end Equiv.Perm
