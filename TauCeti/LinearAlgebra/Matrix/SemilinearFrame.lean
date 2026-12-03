/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.Algebra.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.SeparatingRows

/-!
# Matrix divisibility, Frobenius chains, and semilinear frame transport

Commutative-algebraic matrix toolkit for period-matrix frames:
- `TauCeti.exists_mul_eq_iff_forall_det_dvd_adjugate_mul`,
  `TauCeti.exists_mul_eq_of_forall_vecMul_eq_smul_dvd`: adjugate divisibility criterion for
  `Q * L = X` when `Q.det ∈ nonZeroDivisors R`.
- `TauCeti.not_dvd_det_of_map_eq_mul`: over a `p`-adically separated ring with an endomorphism `φ`
  reflecting `p ^ n`-divisibility, `Q.det ≠ 0` and `Q.map φ = C * (Q * B)` force `¬ p ∣ B.det`.
- `TauCeti.exists_frobenius_chain_dvd_pow`: iterated Frobenius chain `C` carrying `a ^ q ^ n` into
  `ker (Q.map π)` with `(π (i B.det) * k) * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n`.
- `TauCeti.mul_smul_mul_map_eq_smul_map_of_mul_eq`: semilinear transport of
  `U * Z = f E ^ h • Q.map f` along commuting ring endomorphisms.
- `TauCeti.exists_map_det_ne_zero_and_mulVec_eq_linearMap`: separating family of `S`-linear
  functionals on rows of `Q` yields `N` over `S` with `R N.det ≠ 0`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`exists_mul_eq_of_mul_eq_smul`,
`constantCoeff_det_ne_zero`, `exists_dvd_pow_and_mulVec_pow_eq_zero`,
`mul_smul_mul_smul_eq_smul_map_of_mul_eq`, and `exists_det_ne_zero_and_mulVec_eq_coord`).
-/

public section

namespace TauCeti

open Matrix

section AdjugateDivisibility

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- Over a commutative ring `R`, if `Q.det` is a non-zero-divisor, then `X = Q * L` for some `L`
if and only if `Q.det` divides every entry of `Q.adjugate * X`. -/
theorem exists_mul_eq_iff_forall_det_dvd_adjugate_mul {Q X : Matrix d d R}
    (hQ : Q.det ∈ nonZeroDivisors R) :
    (∃ L : Matrix d d R, Q * L = X) ↔ ∀ i j : d, Q.det ∣ (Q.adjugate * X) i j := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨L, rfl⟩ i j
    rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, one_mul]
    exact ⟨L i j, rfl⟩
  · choose L hL using h
    have hadj : Q.adjugate * X = Q.det • of L := Matrix.ext hL
    have hmul : Q.det • (Q * of L) = Q.det • X := by
      rw [← mul_smul_comm, ← hadj, ← Matrix.mul_assoc, mul_adjugate, smul_mul, one_mul]
    refine ⟨of L, Matrix.ext fun i j ↦ ?_⟩
    have hij : Q.det * (Q * of L) i j = Q.det * X i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix d d R ↦ M i j) hmul
    exact sub_eq_zero.mp ((mul_left_mem_nonZeroDivisors_eq_zero_iff hQ).mp
      (by rw [mul_sub, sub_eq_zero]; exact hij))

/-- If `Q.det` is a non-zero-divisor and every left relation `l ᵥ* Q = Q.det • g` forces `Q.det`
to divide `l ⬝ᵥ X.col j`, then `X = Q * L` for some matrix `L`. -/
theorem exists_mul_eq_of_forall_vecMul_eq_smul_dvd {Q X : Matrix d d R}
    (hQ : Q.det ∈ nonZeroDivisors R)
    (hdvd : ∀ (l g : d → R), l ᵥ* Q = Q.det • g → ∀ j : d, Q.det ∣ l ⬝ᵥ fun k ↦ X k j) :
    ∃ L : Matrix d d R, Q * L = X :=
  (exists_mul_eq_iff_forall_det_dvd_adjugate_mul hQ).mpr fun i j ↦
    hdvd (Q.adjugate i) ((1 : Matrix d d R) i)
      (funext fun k ↦ by
        have h := congrFun (congrFun (adjugate_mul Q) i) k
        simpa [vecMul, dotProduct, Matrix.mul_apply] using h) j

end AdjugateDivisibility

section FrobeniusDeterminant

variable {d A : Type*} [Fintype d] [DecidableEq d] [CommRing A]

/-- If `A` is `p`-adically separated, `φ : A →+* A` reflects divisibility by powers of `p`,
`Q.det ≠ 0`, and `Q.map φ = C * (Q * B)`, then `p` does not divide `B.det`. -/
theorem not_dvd_det_of_map_eq_mul {φ : A →+* A} {p : A} {Q B C : Matrix d d A}
    (hsep : ∀ x : A, (∀ n : ℕ, p ^ n ∣ x) → x = 0)
    (hφ : ∀ (n : ℕ) (x : A), p ^ n ∣ φ x → p ^ n ∣ x)
    (hQ : Q.det ≠ 0) (hB : Q.map φ = C * (Q * B)) :
    ¬ p ∣ B.det := by
  intro hp
  refine hQ (hsep Q.det fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    refine hφ (n + 1) Q.det ?_
    have hdet : φ Q.det = (Q.map φ).det := φ.map_det Q
    rw [hdet, hB, det_mul, det_mul, pow_succ]
    exact (mul_dvd_mul ih hp).mul_left C.det

/-- Given `Q * B.map i = ρ * Q.map φA` and a reduction `π : A →+* F` intertwining `φA` and `φS`
with a `q`-th-power endomorphism `frob` of `F`, every kernel vector `a` of `Q.map π` and `n : ℕ`
yield `C` over `S` carrying `a ^ q ^ n` into `ker (Q.map π)` while
`(π (i B.det) * k) * π (i C.det)` divides `(π (i B.det) * k) ^ q ^ n`. -/
theorem exists_frobenius_chain_dvd_pow {S F : Type*} [CommRing S] [CommRing F]
    {i : S →+* A} {π : A →+* F} {φS : S →+* S} {φA : A →+* A} {frob : F →+* F}
    {q : ℕ} (hfrob : ∀ x : F, frob x = x ^ q)
    (hπ : ∀ x : A, π (φA x) = frob (π x)) (hS : ∀ s : S, π (i (φS s)) = frob (π (i s)))
    {Q ρ : Matrix d d A} {B : Matrix d d S} {a : d → F}
    (hφ : Q * B.map i = ρ * Q.map φA) (ha : Q.map π *ᵥ a = 0) (k : F) (n : ℕ) :
    ∃ C : Matrix d d S,
      π (i B.det) * k * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n ∧
      Q.map π *ᵥ (C.map (π.comp i) *ᵥ a ^ q ^ n) = 0 := by
  rcases lt_trichotomy q 1 with hq0 | rfl | hq
  · have h01 : (0 : F) = 1 := by
      simpa [Nat.lt_one_iff.mp hq0] using (map_zero frob).symm.trans (hfrob 0)
    have : Subsingleton F := subsingleton_of_zero_eq_one h01
    exact ⟨1, ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · exact ⟨1, by simp, by simpa using ha⟩
  set R : S →+* F := π.comp i
  set K : F := R B.det * k
  induction n with
  | zero => exact ⟨1, by simp, by simpa [pow_one] using ha⟩
  | succ n ih =>
    obtain ⟨C, hCK, hCa⟩ := ih
    have hmap : (C.map φS).map R = (C.map R).map frob := Matrix.ext fun r c ↦ hS (C r c)
    have hmul : Q.map π *ᵥ ((B * C.map φS).map R *ᵥ a ^ q ^ (n + 1)) = 0 := by
      have h1 : (B * C.map φS).map R = B.map R * (C.map R).map frob := by
        rw [Matrix.map_mul, hmap]
      have h2 : Q.map π * B.map R = ρ.map π * (Q.map π).map frob := by
        have h := congrArg (Matrix.map · π) hφ
        simp only [Matrix.map_mul, Matrix.map_map] at h
        exact h.trans (by congr 1; ext r c; exact hπ (Q r c))
      have h3 : a ^ q ^ (n + 1) = frob ∘ (a ^ q ^ n) :=
        funext fun r ↦ by simp [hfrob, pow_succ, pow_mul]
      have h4 : (Q.map π).map frob *ᵥ ((C.map R).map frob *ᵥ (frob ∘ (a ^ q ^ n))) =
          frob ∘ (Q.map π *ᵥ (C.map R *ᵥ a ^ q ^ n)) := by
        ext r
        have hC : (C.map R).map frob *ᵥ (frob ∘ (a ^ q ^ n)) = frob ∘ (C.map R *ᵥ a ^ q ^ n) :=
          funext fun s ↦ (frob.map_mulVec (C.map R) (a ^ q ^ n) s).symm
        rw [hC]; exact (frob.map_mulVec (Q.map π) (C.map R *ᵥ a ^ q ^ n) r).symm
      rw [h1, h3, mulVec_mulVec, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, h4, hCa]
      simp [Function.comp_def, ← Pi.zero_def]
    refine ⟨B * C.map φS, ?_, hmul⟩
    have hdetC : π (i (C.map φS).det) = (R C.det) ^ q := by
      calc π (i (C.map φS).det) = ((C.map φS).map R).det := R.map_det _
        _ = ((C.map R).map frob).det := by rw [hmap]
        _ = frob (C.map R).det := (frob.map_det _).symm
        _ = (R C.det) ^ q := by
          have hRC : (C.map R).det = R C.det := (R.map_det C).symm
          rw [hfrob, hRC]
    rw [det_mul, map_mul, map_mul, hdetC, pow_succ, pow_mul, ← mul_assoc]
    have h1 : K * R B.det ∣ K ^ q :=
      (mul_dvd_mul_left K (dvd_mul_right (R B.det) k)).trans
        (by rw [← sq]; exact pow_dvd_pow K hq)
    exact (mul_dvd_mul h1 dvd_rfl).trans (by rw [← mul_pow]; exact pow_dvd_pow_of_dvd hCK q)

end FrobeniusDeterminant

section SemilinearTransport

/-- Transport of a matrix factorization `U * Z = f E ^ h • Q.map f` along commuting ring
endomorphisms `(mA, mB)` under `ρ.map f * U.map mB = U * F` and `w * f (mA E) = f (E * r)`. -/
theorem mul_smul_mul_map_eq_smul_map_of_mul_eq {d A B : Type*} [Fintype d]
    [CommRing A] [CommRing B] (f : A →+* B) (mA : A →+* A) (mB : B →+* B)
    (hm : ∀ a : A, mB (f a) = f (mA a)) {U Z F : Matrix d d B} {Q ρ : Matrix d d A}
    {E r : A} {w : B} {h : ℕ} (hUZ : U * Z = f E ^ h • Q.map f)
    (hU : ρ.map f * U.map mB = U * F) (hE : w * f (mA E) = f (E * r)) :
    U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f := by
  have hUZm : U.map mB * Z.map mB = (f E ^ h • Q.map f).map mB := by
    rw [← Matrix.map_mul (f := mB), hUZ]
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc, hUZm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
    map_sum, map_pow, map_mul, hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc w ^ h * (f (ρ i k) * (f (mA E) ^ h * f (mA (Q k j))))
      = (w * f (mA E)) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [mul_pow]; ring
    _ = f (E * r) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [hE]
    _ = f E ^ h * (f r ^ h * (f (ρ i k) * f (mA (Q k j)))) := by rw [map_mul, mul_pow]; ring

/-- If a family of `S`-linear functionals `f : ι → (A →ₗ[S] S)` separates vectors modulo
`R : S →+* D` after multiplication by `Q : Matrix d d A`, then some square matrix `N` over `S`
with `R N.det ≠ 0` has `(N *ᵥ t) k = f (σ k) ((Q *ᵥ (algebraMap S A ∘ t)) (τ k))`. -/
theorem exists_map_det_ne_zero_and_mulVec_eq_linearMap {d S A D ι : Type*}
    [Fintype d] [DecidableEq d] [CommRing S] [CommRing A] [Algebra S A]
    [NonAssocSemiring D] [Nontrivial D] (R : S →+* D) (f : ι → (A →ₗ[S] S))
    (Q : Matrix d d A)
    (hsep : ∀ t : d → S,
      (∀ (i : ι) (j : d), R (f i ((Q *ᵥ (algebraMap S A ∘ t)) j)) = 0) →
      ∀ k : d, R (t k) = 0) :
    ∃ (N : Matrix d d S) (σ : d → ι) (τ : d → d),
      R N.det ≠ 0 ∧
      ∀ (k : d) (t : d → S),
        (N *ᵥ t) k = f (σ k) ((Q *ᵥ (algebraMap S A ∘ t)) (τ k)) := by
  have hdot (i : ι) (j : d) (t : d → S) :
      t ⬝ᵥ (f i ∘ Q j) = f i ((Q *ᵥ (algebraMap S A ∘ t)) j) := by
    simp only [dotProduct, mulVec, Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm (Q j l), ← Algebra.smul_def, map_smul, smul_eq_mul]
  let X : Set (d → S) := {x | ∃ (i : ι) (j : d), f i ∘ Q j = x}
  obtain ⟨N, hN, hrows⟩ := exists_map_det_ne_zero_of_forall_dotProduct_eq_zero R X fun t ht ↦
    hsep t fun i j ↦ by simpa only [hdot] using ht (f i ∘ Q j) ⟨i, j, rfl⟩
  choose σ τ hστ using hrows
  exact ⟨N, σ, τ, hN, fun k t ↦ by rw [mulVec, dotProduct_comm, ← hστ k, hdot]⟩

end SemilinearTransport

end TauCeti
