/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Chebyshev

/-!
# Existence of two-generator trace polynomials

Let `F₂ = FreeGroup (Fin 2)`. For every word `w ∈ F₂` this file constructs an integer polynomial
`P_w ∈ ℤ[x, y, z]` such that, for every commutative ring `R` and all `A, B ∈ SL(2, R)`,

`tr (ρ_{A,B}(w)) = P_w(tr A, tr B, tr (A B))`.

This is the existence half of `SurfaceGroupCharacterVarieties` §0.5's
`existsUnique_tracePolynomial_two`; the uniqueness half is proved separately in
`TracePolynomialUnique.lean` and is not used here.

## Method

Let `S = ℤ[x, y, z]`. The `S`-span of `1, A, B, A B` is closed under left multiplication by `A`
and `B` for every pair in `SL(2, R)`:
`A² = x A - 1`, `B² = y B - 1`, and the polarized Cayley–Hamilton identity gives
`B A = x B + y A + (z - x y) 1 - A B`, `B A B = A - x 1 + z B`.
We encode these left multiplications by explicit `4 × 4` matrices `UA`, `UB` over `S` (in the
basis `1, A, B, A B`), together with explicit inverse matrices for `A⁻¹ = x 1 - A` and
`B⁻¹ = y 1 - B`. Sending the two generators of `F₂` to the resulting units and reading off the
first column (the coefficients of the word in the basis) gives `P_w`; the trace functional
`2 e₀ + x e₁ + y e₂ + z e₃` evaluates to the trace of the word. The identity is proved for all
words by `FreeGroup.induction_on`, using the intertwining of the four-dimensional action with the
actual left multiplication on `M₂(R)` and the Cayley–Hamilton identities.

## Main result

* `TauCeti.exists_tracePolynomial_two`: every word `w ∈ F₂` has a trace polynomial `P_w`.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace TauCeti

universe u

/-- The polynomial ring `ℤ[x, y, z]` of trace coordinates. -/
private abbrev Poly := MvPolynomial (Fin 3) ℤ

private noncomputable def xP : Poly := MvPolynomial.X 0

private noncomputable def yP : Poly := MvPolynomial.X 1

private noncomputable def zP : Poly := MvPolynomial.X 2

/-- Left multiplication by `A` on the basis `1, A, B, A B`. -/
private noncomputable def UAOf (R : Type*) [CommRing R] (x _y _z : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![0, -1, 0, 0;
      1, x, 0, 0;
      0, 0, 0, -1;
      0, 0, 1, x]

/-- Left multiplication by `B` on the basis `1, A, B, A B`. -/
private noncomputable def UBOf (R : Type*) [CommRing R] (x y z : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![0, z - x * y, -1, -x;
      0, y, 0, 1;
      1, x, y, z;
      0, -1, 0, 0]

/-- Left multiplication by `A⁻¹ = x 1 - A` on the basis `1, A, B, A B`. -/
private noncomputable def UAIOf (R : Type*) [CommRing R] (x _y _z : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![x, 1, 0, 0;
      -1, 0, 0, 0;
      0, 0, x, 1;
      0, 0, -1, 0]

/-- Left multiplication by `B⁻¹ = y 1 - B` on the basis `1, A, B, A B`. -/
private noncomputable def UBIOf (R : Type*) [CommRing R] (x y z : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![y, x * y - z, 1, x;
      0, 0, 0, -1;
      -1, -x, 0, -z;
      0, 1, 0, y]

private noncomputable def UA : Matrix (Fin 4) (Fin 4) Poly := UAOf Poly xP yP zP

private noncomputable def UB : Matrix (Fin 4) (Fin 4) Poly := UBOf Poly xP yP zP

private noncomputable def UAI : Matrix (Fin 4) (Fin 4) Poly := UAIOf Poly xP yP zP

private noncomputable def UBI : Matrix (Fin 4) (Fin 4) Poly := UBIOf Poly xP yP zP

private lemma UA_mul_UAI_of {R : Type*} [CommRing R] (x y z : R) :
    UAOf R x y z * UAIOf R x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, UAOf, UAIOf]

private lemma UAI_mul_UA_of {R : Type*} [CommRing R] (x y z : R) :
    UAIOf R x y z * UAOf R x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, UAOf, UAIOf]

private lemma UB_mul_UBI_of {R : Type*} [CommRing R] (x y z : R) :
    UBOf R x y z * UBIOf R x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, UBOf, UBIOf] <;> ring

private lemma UBI_mul_UB_of {R : Type*} [CommRing R] (x y z : R) :
    UBIOf R x y z * UBOf R x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, UBOf, UBIOf] <;> ring

private lemma UA_mul_UAI : UA * UAI = 1 := UA_mul_UAI_of xP yP zP

private lemma UAI_mul_UA : UAI * UA = 1 := UAI_mul_UA_of xP yP zP

private lemma UB_mul_UBI : UB * UBI = 1 := UB_mul_UBI_of xP yP zP

private lemma UBI_mul_UB : UBI * UB = 1 := UBI_mul_UB_of xP yP zP

private noncomputable def unitA : (Matrix (Fin 4) (Fin 4) Poly)ˣ :=
  ⟨UA, UAI, UA_mul_UAI, UAI_mul_UA⟩

private noncomputable def unitB : (Matrix (Fin 4) (Fin 4) Poly)ˣ :=
  ⟨UB, UBI, UB_mul_UBI, UBI_mul_UB⟩

/-- The matrix of the word `w` in the four-dimensional left-multiplication representation on
`1, A, B, A B`. -/
private noncomputable def wordMatrix (w : FreeGroup (Fin 2)) :
    Matrix (Fin 4) (Fin 4) Poly :=
  ((FreeGroup.lift ![unitA, unitB] w : (Matrix (Fin 4) (Fin 4) Poly)ˣ) :
    Matrix (Fin 4) (Fin 4) Poly)

/-- The trace polynomial of the word `w`, read off the first column of `wordMatrix w` through the
trace functional `2 e₀ + x e₁ + y e₂ + z e₃`. -/
private noncomputable def tracePolyOfWord (w : FreeGroup (Fin 2)) : Poly :=
  2 * wordMatrix w 0 0 + xP * wordMatrix w 1 0 + yP * wordMatrix w 2 0 +
    zP * wordMatrix w 3 0

private lemma sq_eq_trace_smul_sub_one {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) ^ 2 =
      (A : Matrix (Fin 2) (Fin 2) R).trace • (A : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have h := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R)
  rw [A.property, one_smul] at h
  exact h

private lemma BA_eq {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (B : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R).trace • (B : Matrix (Fin 2) (Fin 2) R) +
          (B : Matrix (Fin 2) (Fin 2) R).trace • (A : Matrix (Fin 2) (Fin 2) R) +
          (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
              (A : Matrix (Fin 2) (Fin 2) R).trace *
                (B : Matrix (Fin 2) (Fin 2) R).trace) • 1 -
        (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) := by
  have h := Matrix.mul_add_mul_eq_fin_two
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R)
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

private lemma A_mul_A_eq {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R).trace • (A : Matrix (Fin 2) (Fin 2) R) - 1 := by
  simpa [sq] using sq_eq_trace_smul_sub_one A

private lemma B_mul_B_eq {R : Type*} [CommRing R] (B : SL(2, R)) :
    (B : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) =
      (B : Matrix (Fin 2) (Fin 2) R).trace • (B : Matrix (Fin 2) (Fin 2) R) - 1 := by
  simpa [sq] using sq_eq_trace_smul_sub_one B

private lemma A_mul_A_mul_B_eq {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) *
        ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) =
      (A : Matrix (Fin 2) (Fin 2) R).trace •
          ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) -
        (B : Matrix (Fin 2) (Fin 2) R) := by
  rw [← mul_assoc, A_mul_A_eq, sub_mul, smul_mul_assoc, one_mul]

private lemma BAB_eq {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (B : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) *
        (B : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) -
          (A : Matrix (Fin 2) (Fin 2) R).trace • 1 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace •
          (B : Matrix (Fin 2) (Fin 2) R) := by
  let x := (A : Matrix (Fin 2) (Fin 2) R).trace
  let y := (B : Matrix (Fin 2) (Fin 2) R).trace
  let z := ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace
  have hBA := BA_eq A B
  have hB2 := B_mul_B_eq B
  have hBA' : (B : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) =
      x • (B : Matrix (Fin 2) (Fin 2) R) + y • (A : Matrix (Fin 2) (Fin 2) R) +
          (z - x * y) • 1 - (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) := by
    simpa [x, y, z] using hBA
  have hB2' : (B : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) =
      y • (B : Matrix (Fin 2) (Fin 2) R) - 1 := by
    simpa [y] using hB2
  calc
    (B : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) *
        (B : Matrix (Fin 2) (Fin 2) R)
        = ((x • (B : Matrix (Fin 2) (Fin 2) R) +
              y • (A : Matrix (Fin 2) (Fin 2) R) + (z - x * y) • 1) -
            (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) *
            (B : Matrix (Fin 2) (Fin 2) R) := by
          rw [hBA']
    _ = x • ((B : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) +
          y • ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) +
          (z - x * y) • (B : Matrix (Fin 2) (Fin 2) R) -
          (A : Matrix (Fin 2) (Fin 2) R) *
            ((B : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) := by
          simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, mul_assoc]
    _ = x • (y • (B : Matrix (Fin 2) (Fin 2) R) - 1) +
          y • ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) +
          (z - x * y) • (B : Matrix (Fin 2) (Fin 2) R) -
          (A : Matrix (Fin 2) (Fin 2) R) *
            (y • (B : Matrix (Fin 2) (Fin 2) R) - 1) := by
          rw [hB2']
    _ = (A : Matrix (Fin 2) (Fin 2) R) - x • 1 + z • (B : Matrix (Fin 2) (Fin 2) R) := by
          have hx : x • (y • (B : Matrix (Fin 2) (Fin 2) R) - 1) =
              (x * y) • (B : Matrix (Fin 2) (Fin 2) R) - x • 1 := by
            simp [smul_sub, smul_smul]
          have hAy : (A : Matrix (Fin 2) (Fin 2) R) *
                (y • (B : Matrix (Fin 2) (Fin 2) R) - 1) =
              y • ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) -
                (A : Matrix (Fin 2) (Fin 2) R) := by
            simp [mul_sub]
          have hz : (z - x * y) • (B : Matrix (Fin 2) (Fin 2) R) =
              z • (B : Matrix (Fin 2) (Fin 2) R) -
                (x * y) • (B : Matrix (Fin 2) (Fin 2) R) := by
            rw [sub_smul]
          rw [hx, hAy, hz]
          abel

private lemma BAB_eq' {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (B : Matrix (Fin 2) (Fin 2) R) *
        ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) =
      (A : Matrix (Fin 2) (Fin 2) R) -
          (A : Matrix (Fin 2) (Fin 2) R).trace • 1 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace •
          (B : Matrix (Fin 2) (Fin 2) R) := by
  simpa only [← mul_assoc] using BAB_eq A B

/-- The trace functional on multiples of `1, A, B, A B` evaluated at the traces of `A`, `B` and
`A B`. -/
private noncomputable def evalAt {R : Type*} [CommRing R] (A B : SL(2, R))
    (v : Fin 4 → Poly) : Matrix (Fin 2) (Fin 2) R :=
  let x := (A : Matrix (Fin 2) (Fin 2) R).trace
  let y := (B : Matrix (Fin 2) (Fin 2) R).trace
  let z := ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace
  MvPolynomial.aeval ![x, y, z] (v 0) • (1 : Matrix (Fin 2) (Fin 2) R) +
    MvPolynomial.aeval ![x, y, z] (v 1) • (A : Matrix (Fin 2) (Fin 2) R) +
    MvPolynomial.aeval ![x, y, z] (v 2) • (B : Matrix (Fin 2) (Fin 2) R) +
    MvPolynomial.aeval ![x, y, z] (v 3) •
      ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)

private lemma evalAt_add {R : Type*} [CommRing R] (A B : SL(2, R)) (v w : Fin 4 → Poly) :
    evalAt A B (v + w) = evalAt A B v + evalAt A B w := by
  simp [evalAt, map_add, add_smul]
  abel

private lemma evalAt_smul {R : Type*} [CommRing R] (A B : SL(2, R)) (s : Poly)
    (v : Fin 4 → Poly) :
    evalAt A B (s • v) = MvPolynomial.aeval
      ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ] s • evalAt A B v := by
  simp [evalAt, map_mul, smul_add, smul_smul, add_assoc]

/-- The standard basis vector of `Fin 4 → Poly`. -/
private noncomputable def basisVec (i : Fin 4) : Fin 4 → Poly := Pi.single i 1

private lemma evalAt_basis {R : Type*} [CommRing R] (A B : SL(2, R)) (i : Fin 4) :
    evalAt A B (basisVec i) =
      ![ (1 : Matrix (Fin 2) (Fin 2) R), (A : Matrix (Fin 2) (Fin 2) R),
        (B : Matrix (Fin 2) (Fin 2) R),
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) ] i := by
  fin_cases i <;> simp [evalAt, basisVec]

private lemma evalAt_basis_zero {R : Type*} [CommRing R] (A B : SL(2, R)) :
    evalAt A B (basisVec 0) = 1 := by
  simp [evalAt, basisVec]

private lemma evalAt_basis_one {R : Type*} [CommRing R] (A B : SL(2, R)) :
    evalAt A B (basisVec 1) = (A : Matrix (Fin 2) (Fin 2) R) := by
  simp [evalAt, basisVec]

private lemma evalAt_basis_two {R : Type*} [CommRing R] (A B : SL(2, R)) :
    evalAt A B (basisVec 2) = (B : Matrix (Fin 2) (Fin 2) R) := by
  simp [evalAt, basisVec]

private lemma evalAt_basis_three {R : Type*} [CommRing R] (A B : SL(2, R)) :
    evalAt A B (basisVec 3) = ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  simp [evalAt, basisVec]

private lemma evalAt_UA_basis {R : Type*} [CommRing R] (A B : SL(2, R)) (j : Fin 4) :
    evalAt A B (UA.mulVec (basisVec j)) =
      (A : Matrix (Fin 2) (Fin 2) R) * evalAt A B (basisVec j) := by
  fin_cases j <;>
    simp [evalAt, basisVec, UA, UAOf, Matrix.mulVec, xP, A_mul_A_eq, A_mul_A_mul_B_eq]
  all_goals module

private lemma evalAt_UB_basis {R : Type*} [CommRing R] (A B : SL(2, R)) (j : Fin 4) :
    evalAt A B (UB.mulVec (basisVec j)) =
      (B : Matrix (Fin 2) (Fin 2) R) * evalAt A B (basisVec j) := by
  fin_cases j
  · simp [evalAt, basisVec, UB, UBOf, Matrix.mulVec]
  · change evalAt A B (UB.mulVec (basisVec 1)) = (B : Matrix (Fin 2) (Fin 2) R) *
      evalAt A B (basisVec 1)
    rw [evalAt_basis_one, BA_eq]
    simp [evalAt, basisVec, UB, UBOf, Matrix.mulVec, xP, yP, zP, MvPolynomial.aeval_X,
      sub_eq_add_neg, add_comm, add_assoc]
  · change evalAt A B (UB.mulVec (basisVec 2)) = (B : Matrix (Fin 2) (Fin 2) R) *
      evalAt A B (basisVec 2)
    rw [evalAt_basis_two, B_mul_B_eq]
    simp [evalAt, basisVec, UB, UBOf, Matrix.mulVec, yP, MvPolynomial.aeval_X, sub_eq_add_neg,
      add_comm]
  · change evalAt A B (UB.mulVec (basisVec 3)) = (B : Matrix (Fin 2) (Fin 2) R) *
      evalAt A B (basisVec 3)
    rw [evalAt_basis_three, Matrix.SpecialLinearGroup.coe_mul, BAB_eq']
    simp [evalAt, basisVec, UB, UBOf, Matrix.mulVec, xP, zP, MvPolynomial.aeval_X,
      sub_eq_add_neg, add_comm]

private lemma basis_decomp (v : Fin 4 → Poly) :
    v = ∑ i : Fin 4, v i • basisVec i := by
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hk
    simp at hk

private lemma mulVec_sum {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (s : Finset (Fin 4)) (f : Fin 4 → Fin 4 → R) :
    M.mulVec (∑ i ∈ s, f i) = ∑ i ∈ s, M.mulVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

private lemma evalAt_sum {R : Type*} [CommRing R] (A B : SL(2, R))
    (s : Finset (Fin 4)) (f : Fin 4 → Fin 4 → Poly) :
    evalAt A B (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalAt]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalAt_add, ih]

private lemma evalAt_mulVec_of_basis {R : Type*} [CommRing R] (A B : SL(2, R))
    (M : Matrix (Fin 4) (Fin 4) Poly) (C : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ j : Fin 4, evalAt A B (M.mulVec (basisVec j)) = C * evalAt A B (basisVec j))
    (v : Fin 4 → Poly) :
    evalAt A B (M.mulVec v) = C * evalAt A B v := by
  have hv : v = ∑ i : Fin 4, v i • basisVec i := basis_decomp v
  have hmv : M.mulVec v = ∑ i : Fin 4, v i • M.mulVec (basisVec i) := by
    conv_lhs => rw [hv]
    rw [mulVec_sum]
    simp [Matrix.mulVec_smul]
  have hsum : evalAt A B (∑ i : Fin 4, v i • M.mulVec (basisVec i)) =
      ∑ i : Fin 4, MvPolynomial.aeval
        ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ] (v i) •
        evalAt A B (M.mulVec (basisVec i)) := by
    rw [evalAt_sum]
    simp_rw [evalAt_smul]
  have hvE : evalAt A B v =
      ∑ i : Fin 4, MvPolynomial.aeval
        ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ] (v i) •
        evalAt A B (basisVec i) := by
    conv_lhs => rw [hv]
    rw [evalAt_sum]
    simp_rw [evalAt_smul]
  rw [hmv, hsum, hvE, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, Matrix.mul_smul]

private lemma evalAt_UA {R : Type*} [CommRing R] (A B : SL(2, R)) (v : Fin 4 → Poly) :
    evalAt A B (UA.mulVec v) = (A : Matrix (Fin 2) (Fin 2) R) * evalAt A B v :=
  evalAt_mulVec_of_basis A B UA A (evalAt_UA_basis A B) v

private lemma evalAt_UB {R : Type*} [CommRing R] (A B : SL(2, R)) (v : Fin 4 → Poly) :
    evalAt A B (UB.mulVec v) = (B : Matrix (Fin 2) (Fin 2) R) * evalAt A B v :=
  evalAt_mulVec_of_basis A B UB B (evalAt_UB_basis A B) v

private lemma A_inv_mul_A {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one]

private lemma B_inv_mul_B {R : Type*} [CommRing R] (B : SL(2, R)) :
    ((B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one]

private lemma wordMatrix_one : wordMatrix (1 : FreeGroup (Fin 2)) = 1 := by
  simp [wordMatrix]

private lemma wordMatrix_of_zero : wordMatrix (FreeGroup.of 0) = UA := by
  simp [wordMatrix, unitA]

private lemma wordMatrix_of_one : wordMatrix (FreeGroup.of 1) = UB := by
  simp [wordMatrix, unitB]

private lemma wordMatrix_mul (x y : FreeGroup (Fin 2)) :
    wordMatrix (x * y) = wordMatrix x * wordMatrix y := by
  simp [wordMatrix, map_mul]

private lemma wordMatrix_inv_zero : wordMatrix (FreeGroup.of 0)⁻¹ = UAI := by
  simp [wordMatrix, unitA]

private lemma wordMatrix_inv_one : wordMatrix (FreeGroup.of 1)⁻¹ = UBI := by
  simp [wordMatrix, unitB]

private lemma evalAt_wordMatrix {R : Type*} [CommRing R] (A B : SL(2, R))
    (w : FreeGroup (Fin 2)) :
    ∀ v : Fin 4 → Poly,
      evalAt A B (wordMatrix w |>.mulVec v) =
        ((FreeGroup.lift ![A, B] w : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
          evalAt A B v := by
  induction w using FreeGroup.induction_on with
  | one =>
      intro v
      simp [wordMatrix_one]
  | of i =>
      intro v
      fin_cases i
      · simp only [Fin.reduceFinMk, Fin.isValue]
        simp [wordMatrix_of_zero, evalAt_UA]
      · simp only [Fin.reduceFinMk, Fin.isValue]
        simp [wordMatrix_of_one, evalAt_UB]
  | inv_of i h =>
      intro v
      fin_cases i
      · simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
        have hUA := h
        have h1 : (A : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UAI.mulVec v) =
            evalAt A B v := by
          have hcalc := hUA (UAI.mulVec v)
          rw [wordMatrix_of_zero, Matrix.mulVec_mulVec, UA_mul_UAI, Matrix.one_mulVec] at hcalc
          simpa [FreeGroup.lift_apply_of] using hcalc.symm
        rw [wordMatrix_inv_zero]
        simp only [map_inv, FreeGroup.lift_apply_of]
        calc evalAt A B (UAI.mulVec v)
            = (1 : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UAI.mulVec v) :=
                (one_mul _).symm
          _ = (((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
                (A : Matrix (Fin 2) (Fin 2) R)) * evalAt A B (UAI.mulVec v) := by
                rw [A_inv_mul_A]
          _ = ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
                ((A : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UAI.mulVec v)) := by
                rw [mul_assoc]
          _ = ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * evalAt A B v := by
                rw [h1]
      · simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
        have hUB := h
        have h1 : (B : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UBI.mulVec v) =
            evalAt A B v := by
          have hcalc := hUB (UBI.mulVec v)
          rw [wordMatrix_of_one, Matrix.mulVec_mulVec, UB_mul_UBI, Matrix.one_mulVec] at hcalc
          simpa [FreeGroup.lift_apply_of] using hcalc.symm
        rw [wordMatrix_inv_one]
        simp only [map_inv, FreeGroup.lift_apply_of]
        calc evalAt A B (UBI.mulVec v)
            = (1 : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UBI.mulVec v) :=
                (one_mul _).symm
          _ = (((B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
                (B : Matrix (Fin 2) (Fin 2) R)) * evalAt A B (UBI.mulVec v) := by
                rw [B_inv_mul_B]
          _ = ((B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
                ((B : Matrix (Fin 2) (Fin 2) R) * evalAt A B (UBI.mulVec v)) := by
                rw [mul_assoc]
          _ = ((B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * evalAt A B v := by
                rw [h1]
  | mul x y hx hy =>
      intro v
      rw [wordMatrix_mul]
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
      rw [← Matrix.mulVec_mulVec, hx, hy, mul_assoc]

private lemma trace_evalAt {R : Type*} [CommRing R] (A B : SL(2, R)) (v : Fin 4 → Poly) :
    (evalAt A B v).trace =
      MvPolynomial.aeval
        ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]
        (2 * v 0 + xP * v 1 + yP * v 2 + zP * v 3) := by
  simp [evalAt, map_add, map_mul, map_ofNat, xP, yP, zP, MvPolynomial.aeval_X,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  ring

/-- **Existence of two-generator trace polynomials.** For every word `w ∈ F₂` there is an
integer polynomial `P_w ∈ ℤ[x, y, z]` such that
`tr (ρ_{A,B}(w)) = P_w(tr A, tr B, tr (A B))` for every commutative ring `R` and all
`A, B ∈ SL(2, R)`. -/
theorem exists_tracePolynomial_two (w : FreeGroup (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℤ,
      ∀ {R : Type u} [CommRing R] (A B : SL(2, R)),
        (((FreeGroup.lift ![A, B] w : SL(2, R)) :
            Matrix (Fin 2) (Fin 2) R).trace) =
          MvPolynomial.aeval
            ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
              ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]
            P := by
  refine ⟨tracePolyOfWord w, ?_⟩
  intro R _ A B
  have h := evalAt_wordMatrix A B w (basisVec 0)
  rw [evalAt_basis_zero, mul_one] at h
  have hcol : (wordMatrix w).mulVec (basisVec 0) = fun i : Fin 4 => wordMatrix w i 0 := by
    change (wordMatrix w) *ᵥ Pi.single 0 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← h]
  rw [hcol]
  rw [trace_evalAt]
  simp [tracePolyOfWord]

end TauCeti
