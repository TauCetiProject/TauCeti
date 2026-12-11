/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Swap
public import TauCeti.RingTheory.MvPolynomial.RationalMap
import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-!
# Multi-factor reordering of linear matrix polynomials

For `A : Fin d → Matrix n n R`, `TauCeti.linearFactorProd A = ∏ i, (z I - Aᵢ)` is uniquely
determined when `(Aᵢ).charpoly` are pairwise coprime (`TauCeti.eq_of_linearFactorProd_eq`).
Over a field `K`, composing `Matrix.factorSwap` along adjacent transpositions produces an affine
rational map `TauCeti.permRefactorRat σ` (`TauCeti.permRefactor`) whose complement of definition is
Zariski-closed, which is defined on pairwise-disjoint diagonal tuples, and which satisfies
uniqueness, composition, inversion, conjugation, and block-diagonal compatibilities.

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
  by_cases hn : IsEmpty n; · exact ⟨Subsingleton.elim U V, Subsingleton.elim P Q⟩
  by_cases hr : Subsingleton R; · exact ⟨Subsingleton.elim U V, Subsingleton.elim P Q⟩
  have : Nonempty n := not_isEmpty_iff.1 hn
  have : Nontrivial R := not_subsingleton_iff_nontrivial.1 hr
  have h1 : P.det • (U.charmatrix * V.charmatrix.adjugate) = V.charpoly • (P.adjugate * Q) := by
    calc P.det • (U.charmatrix * V.charmatrix.adjugate)
        = (P.adjugate * P) * (U.charmatrix * V.charmatrix.adjugate) := by
            rw [adjugate_mul, smul_mul_assoc, one_mul]
      _ = P.adjugate * (Q * V.charmatrix) * V.charmatrix.adjugate := by
            rw [← h]; simp [Matrix.mul_assoc]
      _ = V.charpoly • (P.adjugate * Q) := by simp [Matrix.mul_assoc, mul_adjugate, charpoly]
  choose Rmat hR using fun i j ↦ hc.symm.dvd_of_dvd_mul_left ⟨(P.adjugate * Q) i j, by
    simpa [smul_apply] using congrFun (congrFun h1 i) j⟩
  have h2 := congrArg (· * V.charmatrix) (show U.charmatrix * V.charmatrix.adjugate =
      V.charpoly • of Rmat from Matrix.ext hR)
  rw [Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, mul_smul_one] at h2
  have hUV : U.charmatrix = of Rmat * V.charmatrix := Matrix.ext fun i j ↦
    V.charpoly_monic.isRegular.left (by
      simpa [charpoly, smul_mul_assoc, smul_apply] using congrFun (congrFun h2 i) j)
  have hmp := congrArg matPolyEquiv hUV
  rw [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix] at hmp
  have hne : matPolyEquiv (of Rmat) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmp; simpa using congrArg (fun p : (Matrix n n R)[X] ↦ p.coeff 1) hmp
  have hdeg : (X - C U : (Matrix n n R)[X]).natDegree =
      (matPolyEquiv (of Rmat)).natDegree + (X - C V : (Matrix n n R)[X]).natDegree := by
    rw [hmp, ← (monic_X_sub_C V).natDegree_mul_comm, (monic_X_sub_C V).natDegree_mul' hne, add_comm]
  rw [natDegree_X_sub_C, natDegree_X_sub_C] at hdeg
  rw [eq_C_of_natDegree_eq_zero (by omega : (matPolyEquiv (of Rmat)).natDegree = 0)] at hmp
  have hW1 : (matPolyEquiv (of Rmat)).coeff 0 = 1 :=
    (by simpa using congrArg (fun p : (Matrix n n R)[X] ↦ p.coeff 1) hmp :
      (1 : Matrix n n R) = _).symm
  rw [hW1, C_1, one_mul] at hmp
  have hUV' : U = V := by simpa using congrArg (fun p : (Matrix n n R)[X] ↦ p.coeff 0) hmp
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
  induction d with
  | zero => simp
  | succ m ih => rw [linearFactorProd_succ, det_mul, ih, Fin.prod_univ_succ]; rfl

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

theorem eq_of_linearFactorProd_eq_of_charpoly_eq {d : ℕ} {A B : Fin d → Matrix n n R}
    (hprod : linearFactorProd A = linearFactorProd B)
    (hchar : ∀ i, (A i).charpoly = (B i).charpoly)
    (hcop : Pairwise fun i j : Fin d ↦ IsCoprime (A i).charpoly (A j).charpoly) : A = B :=
  eq_of_linearFactorProd_eq hprod fun i j hij ↦ by rw [← hchar j]; exact hcop hij.ne

end Prod

section Coordinates

/-- Flatten a `d`-tuple of `n × n` matrices into an affine coordinate point. -/
def tupleToPoint {d : ℕ} {n R : Type*} (X : Fin d → Matrix n n R) : Fin d × n × n → R :=
  fun ⟨k, i, j⟩ ↦ X k i j
/-- Reconstruct a `d`-tuple of `n × n` matrices from an affine coordinate point. -/
def pointToTuple {d : ℕ} {n R : Type*} (x : Fin d × n × n → R) : Fin d → Matrix n n R :=
  fun k i j ↦ x (k, i, j)
@[simp] theorem pointToTuple_tupleToPoint {d : ℕ} {n R : Type*} (X : Fin d → Matrix n n R) :
    pointToTuple (tupleToPoint X) = X := by ext k i j; rfl
@[simp] theorem tupleToPoint_pointToTuple {d : ℕ} {n R : Type*} (x : Fin d × n × n → R) :
    tupleToPoint (pointToTuple x) = x := by ext ⟨k, i, j⟩; rfl
private noncomputable def univMat {m : ℕ} {n K : Type*} [Field K] (j : Fin (m + 1)) :
    Matrix n n (MvPolynomial (Fin (m + 1) × n × n) K) := of fun r s ↦ MvPolynomial.X (j, r, s)
private theorem eval_univMat {m : ℕ} {n K : Type*} [Field K]
    (X : Fin (m + 1) → Matrix n n K) (j : Fin (m + 1)) :
    (univMat j).map (MvPolynomial.eval (tupleToPoint X)) = X j := by
  ext r s; simp [univMat, tupleToPoint]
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
        funext i; by_cases hi1 : i = j.castSucc
        · subst hi1; rw [Function.comp_apply, ← Fin.castSucc_succ, adjacentSwap_castSucc,
            adjacentSwap_castSucc]; rfl
        · by_cases hi2 : i = j.succ
          · subst hi2; simp
          · simp [adjacentSwap_of_ne, hi1, hi2, Fin.succ_inj, Fin.castSucc_succ]
      rw [h0, hrec, ih j (X ∘ Fin.succ) h]

theorem charpoly_adjacentSwap {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K)
    (h : CanSwap (X k.castSucc) (X k.succ)) (i : Fin (m + 1)) :
    (adjacentSwap k X i).charpoly = (X (Equiv.swap k.castSucc k.succ i)).charpoly := by
  by_cases h1 : i = k.castSucc; · subst h1; simp [charpoly_factorSwap_fst h]
  · by_cases h2 : i = k.succ; · subst h2; simp [charpoly_factorSwap_snd h]
    · simp [adjacentSwap_of_ne k X h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem adjacentSwap_conj {m : ℕ} (k : Fin m) (G : (Matrix n n K)ˣ)
    (X : Fin (m + 1) → Matrix n n K) (h : CanSwap (X k.castSucc) (X k.succ)) :
    adjacentSwap k (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * adjacentSwap k X i * (↑G⁻¹ : Matrix n n K) := by
  funext i; by_cases h1 : i = k.castSucc; · subst h1; simp only [adjacentSwap_castSucc,
      factorSwap_conj G h]
  · by_cases h2 : i = k.succ; · subst h2; simp only [adjacentSwap_succ, factorSwap_conj G h]
    · simp [adjacentSwap_of_ne _ _ h1 h2]

theorem adjacentSwap_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ} (k : Fin m)
    (X₁ : Fin (m + 1) → Matrix n n K) (X₂ : Fin (m + 1) → Matrix p p K)
    (h₁ : CanSwap (X₁ k.castSucc) (X₁ k.succ)) (h₂ : CanSwap (X₂ k.castSucc) (X₂ k.succ))
    (h : sylvesterDet (fromBlocks (X₁ k.succ) 0 0 (X₂ k.succ))
        (fromBlocks (X₁ k.castSucc) 0 0 (X₂ k.castSucc)) ≠ 0) :
    adjacentSwap k (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
      fun i ↦ fromBlocks (adjacentSwap k X₁ i) 0 0 (adjacentSwap k X₂ i) := by
  funext i; by_cases h1 : i = k.castSucc
  · subst h1; simp only [adjacentSwap_castSucc, factorSwap_fromBlocks h₁ h₂ h]
  · by_cases h2 : i = k.succ
    · subst h2; simp only [adjacentSwap_succ, factorSwap_fromBlocks h₁ h₂ h]
    · simp [adjacentSwap_of_ne _ _ h1 h2]

theorem adjacentSwap_diagonal {m : ℕ} (k : Fin m) (a : Fin (m + 1) → n → K)
    (h : ∀ r s, a k.castSucc r ≠ a k.succ s) :
    adjacentSwap k (fun i ↦ diagonal (a i)) =
      fun i ↦ diagonal (a (Equiv.swap k.castSucc k.succ i)) := by
  funext i; by_cases h1 : i = k.castSucc; · subst h1; simp [factorSwap_diagonal h]
  · by_cases h2 : i = k.succ; · subst h2; simp [factorSwap_diagonal h]
    · simp [adjacentSwap_of_ne _ _ h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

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

private theorem eval_sylvesterDet_univMat {m : ℕ} (X : Fin (m + 1) → Matrix n n K)
    (j₁ j₂ : Fin (m + 1)) :
    MvPolynomial.eval (tupleToPoint X) (sylvesterDet (univMat j₁) (univMat j₂)) =
      sylvesterDet (X j₁) (X j₂) := by
  rw [map_sylvesterDet, eval_univMat, eval_univMat]

private theorem eval_det_sylvesterAdj_univMat {m : ℕ} (X : Fin (m + 1) → Matrix n n K)
    (j₁ j₂ : Fin (m + 1)) :
    MvPolynomial.eval (tupleToPoint X) (sylvesterAdj (univMat j₁) (univMat j₂)).det =
      (sylvesterAdj (X j₁) (X j₂)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, sylvesterAdj_map, eval_univMat, eval_univMat]

private theorem eval_adjugate_sylvesterAdj_univMat {m : ℕ} (X : Fin (m + 1) → Matrix n n K)
    (j₁ j₂ : Fin (m + 1)) (r s : n) :
    MvPolynomial.eval (tupleToPoint X) ((sylvesterAdj (univMat j₁) (univMat j₂)).adjugate r s) =
      (sylvesterAdj (X j₁) (X j₂)).adjugate r s := by
  have h : (sylvesterAdj (univMat j₁) (univMat j₂)).adjugate.map
      (MvPolynomial.eval (tupleToPoint X)) = (sylvesterAdj (X j₁) (X j₂)).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, sylvesterAdj_map,
      eval_univMat, eval_univMat]
  exact congrArg (fun M ↦ M r s) h

theorem mem_dom_adjacentSwapRat_iff {m : ℕ} (k : Fin m) (X : Fin (m + 1) → Matrix n n K) :
    tupleToPoint X ∈ (adjacentSwapRat m n K k).dom ↔ CanSwap (X k.castSucc) (X k.succ) := by
  rw [AffineRationalMap.mem_dom_iff]
  dsimp only [adjacentSwapRat]
  rw [map_mul, eval_sylvesterDet_univMat, eval_det_sylvesterAdj_univMat,
    mul_ne_zero_iff, canSwap_iff]

theorem eval_adjacentSwapRat {m : ℕ} (k : Fin m) {X : Fin (m + 1) → Matrix n n K}
    (h : CanSwap (X k.castSucc) (X k.succ)) :
    pointToTuple ((adjacentSwapRat m n K k).eval (tupleToPoint X)) = adjacentSwap k X := by
  have h1 := h.sylvesterDet_ne_zero
  have h2 := h.det_sylvesterAdj_ne_zero
  ext j r s
  rw [pointToTuple, AffineRationalMap.eval_apply]
  dsimp only [adjacentSwapRat]
  split_ifs with hcs hs
  · subst hcs
    simp [adjacentSwap_castSucc, factorSwap_def, h.inv_sylvesterSol, eval_univMat,
      eval_det_sylvesterAdj_univMat, eval_adjugate_sylvesterAdj_univMat, tupleToPoint]
    field_simp [h1, h2]
  · subst hs
    simp [adjacentSwap_succ, factorSwap_def, h.inv_sylvesterSol, eval_univMat,
      eval_det_sylvesterAdj_univMat, eval_adjugate_sylvesterAdj_univMat, tupleToPoint]
    field_simp [h1, h2]
  · simp [adjacentSwap_of_ne _ _ hcs hs, eval_univMat, eval_det_sylvesterAdj_univMat,
      tupleToPoint, h1, h2]

end AdjacentSwap

section PermRefactor
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem exists_list_swap_prod_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ l : List (Fin m), (l.map fun k ↦ Equiv.swap k.castSucc k.succ).prod = σ := by
  have hmem : σ ∈ Submonoid.closure (Set.range fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact ⟨[k], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨l1, rfl⟩ := ih1; obtain ⟨l2, rfl⟩ := ih2; exact ⟨l1 ++ l2, by simp⟩
/-- Composition of adjacent rational swaps along a word `l : List (Fin m)`. -/
private noncomputable def swapWordRat (m : ℕ) (n K : Type*) [Fintype n] [DecidableEq n] [Field K]
    (l : List (Fin m)) : AffineRationalMap (Fin (m + 1) × n × n) (Fin (m + 1) × n × n) K :=
  l.foldl (fun acc k ↦ (adjacentSwapRat m n K k).comp acc) (AffineRationalMap.id _ K)
private noncomputable def swapWord {m : ℕ} (l : List (Fin m)) (X : Fin (m + 1) → Matrix n n K) :
    Fin (m + 1) → Matrix n n K :=
  pointToTuple ((swapWordRat m n K l).eval (tupleToPoint X))
private theorem swapWordRat_append {m : ℕ} (l : List (Fin m)) (k : Fin m) :
    swapWordRat m n K (l ++ [k]) = (adjacentSwapRat m n K k).comp (swapWordRat m n K l) := by
  simp [swapWordRat]
private theorem mem_dom_swapWordRat_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K} :
    tupleToPoint X ∈ (swapWordRat m n K (l ++ [k])).dom ↔
      tupleToPoint X ∈ (swapWordRat m n K l).dom ∧
        CanSwap (swapWord l X k.castSucc) (swapWord l X k.succ) := by
  rw [swapWordRat_append, AffineRationalMap.mem_dom_comp_iff]
  exact and_congr_right fun _ ↦ by
    rw [← mem_dom_adjacentSwapRat_iff, swapWord, tupleToPoint_pointToTuple]
private theorem swapWord_append {m : ℕ} (l : List (Fin m)) (k : Fin m)
    {X : Fin (m + 1) → Matrix n n K} (hx : tupleToPoint X ∈ (swapWordRat m n K (l ++ [k])).dom) :
    swapWord (l ++ [k]) X = adjacentSwap k (swapWord l X) := by
  obtain ⟨_, hcan⟩ := (mem_dom_swapWordRat_append l k).1 hx
  rw [swapWord, swapWordRat_append, AffineRationalMap.eval_comp _ _ (by rwa [← swapWordRat_append]),
    ← eval_adjacentSwapRat k hcan, swapWord, tupleToPoint_pointToTuple]
private theorem linearFactorProd_and_charpoly_swapWord {m : ℕ} (l : List (Fin m))
    {X : Fin (m + 1) → Matrix n n K} (hx : tupleToPoint X ∈ (swapWordRat m n K l).dom) :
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
    (tupleToPoint (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) ∈
        (swapWordRat m n K l).dom ↔ tupleToPoint X ∈ (swapWordRat m n K l).dom) ∧
      (tupleToPoint X ∈ (swapWordRat m n K l).dom →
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
    (h1 : tupleToPoint X₁ ∈ (swapWordRat m n K l).dom)
    (h2 : tupleToPoint X₂ ∈ (swapWordRat m p K l).dom) :
    tupleToPoint (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈ (swapWordRat m (n ⊕ p) K l).dom ∧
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
    tupleToPoint (fun i ↦ diagonal (a i)) ∈ (swapWordRat m n K l).dom ∧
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
noncomputable def permRefactorRat {d : ℕ} (n K : Type*) [Fintype n] [DecidableEq n] [Field K]
    (σ : Equiv.Perm (Fin d)) : AffineRationalMap (Fin d × n × n) (Fin d × n × n) K :=
  match d with
  | 0 => AffineRationalMap.id _ K
  | m + 1 => swapWordRat m n K (Classical.choose (exists_list_swap_prod_eq σ))

/-- Reorder a tuple of `n × n` matrices by a permutation `σ` using `permRefactorRat`. -/
noncomputable def permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  pointToTuple ((permRefactorRat n K σ).eval (tupleToPoint X))

theorem permRefactor_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Matrix n n K) :
    permRefactor σ X = pointToTuple ((permRefactorRat n K σ).eval (tupleToPoint X)) := by rfl

theorem isClosed_compl_dom_permRefactorRat {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (MvPolynomial.zariskiClosure K).IsClosed (permRefactorRat n K σ).domᶜ :=
  (permRefactorRat n K σ).isClosed_compl_dom

theorem mem_dom_permRefactorRat_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    tupleToPoint (fun i ↦ diagonal (a i)) ∈ (permRefactorRat n K σ).dom := by
  cases d <;> [simp [permRefactorRat]; exact (eval_swapWordRat_diagonal _ a ha).1]

theorem permRefactor_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → n → K)
    (ha : ∀ i j, i ≠ j → ∀ r s, a i r ≠ a j s) :
    permRefactor σ (fun i ↦ diagonal (a i)) = fun i ↦ diagonal (a (σ i)) := by
  cases d with
  | zero => funext i; exact i.elim0
  | succ m =>
    have h := (eval_swapWordRat_diagonal (Classical.choose (exists_list_swap_prod_eq σ)) a ha).2
    rwa [Classical.choose_spec (exists_list_swap_prod_eq σ)] at h

theorem linearFactorProd_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tupleToPoint X ∈ (permRefactorRat n K σ).dom) :
    linearFactorProd (permRefactor σ X) = linearFactorProd X := by
  cases d <;>
    [simp [permRefactor, permRefactorRat]; exact (linearFactorProd_and_charpoly_swapWord _ hx).1]

theorem charpoly_permRefactor {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hx : tupleToPoint X ∈ (permRefactorRat n K σ).dom) (i : Fin d) :
    (permRefactor σ X i).charpoly = (X (σ i)).charpoly := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    have h := (linearFactorProd_and_charpoly_swapWord
      (Classical.choose (exists_list_swap_prod_eq σ)) hx).2 i
    rwa [Classical.choose_spec (exists_list_swap_prod_eq σ)] at h

theorem existsUnique_permRefactor_of_mem_dom {d : ℕ} (σ : Equiv.Perm (Fin d))
    {X : Fin d → Matrix n n K} (hx : tupleToPoint X ∈ (permRefactorRat n K σ).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    ∃! Y : Fin d → Matrix n n K,
      linearFactorProd Y = linearFactorProd X ∧ ∀ i, (Y i).charpoly = (X (σ i)).charpoly :=
  ⟨permRefactor σ X, ⟨linearFactorProd_permRefactor σ hx, charpoly_permRefactor σ hx⟩,
    fun Y ⟨hp, hc⟩ ↦ eq_of_linearFactorProd_eq_of_charpoly_eq
      (hp.trans (linearFactorProd_permRefactor σ hx).symm)
      (fun i ↦ (hc i).trans (charpoly_permRefactor σ hx i).symm)
      fun i j hij ↦ by dsimp only; rw [hc i, hc j]; exact hcop (σ.injective.ne hij)⟩

theorem permRefactor_comp {d : ℕ} (σ τ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tupleToPoint X ∈ (permRefactorRat n K σ).dom)
    (hxτ : tupleToPoint (permRefactor σ X) ∈ (permRefactorRat n K τ).dom)
    (hxστ : tupleToPoint X ∈ (permRefactorRat n K (σ * τ)).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    permRefactor τ (permRefactor σ X) = permRefactor (σ * τ) X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq
    (by rw [linearFactorProd_permRefactor τ hxτ, linearFactorProd_permRefactor σ hxσ,
      linearFactorProd_permRefactor (σ * τ) hxστ])
    (fun i ↦ by rw [charpoly_permRefactor τ hxτ i, charpoly_permRefactor σ hxσ (τ i),
      charpoly_permRefactor (σ * τ) hxστ i, Equiv.Perm.mul_apply])
    fun i j hij ↦ by dsimp only; rw [charpoly_permRefactor τ hxτ i,
      charpoly_permRefactor σ hxσ (τ i), charpoly_permRefactor τ hxτ j,
      charpoly_permRefactor σ hxσ (τ j)]; exact hcop (σ.injective.ne (τ.injective.ne hij))

theorem permRefactor_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) {X : Fin d → Matrix n n K}
    (hxσ : tupleToPoint X ∈ (permRefactorRat n K σ).dom)
    (hxinv : tupleToPoint (permRefactor σ X) ∈ (permRefactorRat n K σ⁻¹).dom)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) :
    permRefactor σ⁻¹ (permRefactor σ X) = X :=
  eq_of_linearFactorProd_eq_of_charpoly_eq
    (by rw [linearFactorProd_permRefactor σ⁻¹ hxinv, linearFactorProd_permRefactor σ hxσ])
    (fun i ↦ by simp [charpoly_permRefactor σ⁻¹ hxinv i, charpoly_permRefactor σ hxσ])
    fun i j hij ↦ by dsimp only; rw [charpoly_permRefactor σ⁻¹ hxinv i,
      charpoly_permRefactor σ hxσ, charpoly_permRefactor σ⁻¹ hxinv j,
      charpoly_permRefactor σ hxσ]; simp [hcop hij]

theorem permRefactor_conj {d : ℕ} (σ : Equiv.Perm (Fin d)) (G : (Matrix n n K)ˣ)
    {X : Fin d → Matrix n n K} (hx : tupleToPoint X ∈ (permRefactorRat n K σ).dom) :
    permRefactor σ (fun i ↦ (G : Matrix n n K) * X i * (↑G⁻¹ : Matrix n n K)) =
      fun i ↦ (G : Matrix n n K) * permRefactor σ X i * (↑G⁻¹ : Matrix n n K) := by
  cases d <;> [exact funext fun i ↦ i.elim0; exact (eval_swapWordRat_conj _ G).2 hx]

theorem permRefactor_fromBlocks {p : Type*} [Fintype p] [DecidableEq p] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) {X₁ : Fin d → Matrix n n K} {X₂ : Fin d → Matrix p p K}
    (hcop : Pairwise fun i j ↦ IsCoprime
      (fromBlocks (X₁ i) 0 0 (X₂ i)).charpoly (fromBlocks (X₁ j) 0 0 (X₂ j)).charpoly)
    (h1 : tupleToPoint X₁ ∈ (permRefactorRat n K σ).dom)
    (h2 : tupleToPoint X₂ ∈ (permRefactorRat p K σ).dom) :
    tupleToPoint (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) ∈ (permRefactorRat (n ⊕ p) K σ).dom ∧
      permRefactor σ (fun i ↦ fromBlocks (X₁ i) 0 0 (X₂ i)) =
        fun i ↦ fromBlocks (permRefactor σ X₁ i) 0 0 (permRefactor σ X₂ i) := by
  cases d <;> [simp [permRefactor, permRefactorRat]; exact eval_swapWordRat_fromBlocks _ hcop h1 h2]

end PermRefactor

end TauCeti
