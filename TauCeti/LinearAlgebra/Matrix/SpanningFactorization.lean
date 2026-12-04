/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Divisibility, saturation, and endomorphism transport for spanning matrix factorizations

This file collects the abstract linear-algebra steps used in the frame theorem for period
matrices of Kisin modules and crystalline representations, where `f : A →+* B` models an
inclusion of period rings, `φA` and `φB` are compatible Frobenius endomorphisms, `e` is a
period scalar, and `Q : Matrix d d A` spans solutions of a matrix equation `U *ᵥ y = e • f ∘ x`.

## Main results

* `RingHom.exists_mul_eq_and_map_dvd`: from `U * U' = f (e * τ) • 1`, matrix-level spanning of
  `U * Y = f e • X.map f` by `Q`, `q * f p = 1`, and `p`-power approximations of `U` modulo
  `f (e * τ * t)`, we obtain `L` with `Q * L = τ • 1` and `Q.map f ∣ U`.
* `RingHom.exists_mul_map_eq_smul_of_spanning`: given `Q` spanning `sB`-solutions of
  `U *ᵥ y = f e • f ∘ x` over a base semiring `S`, transports `C.map f * U.map φB = U * F` along
  `U * Z = f e • Q.map f` to `Q * M.map iSA = r • (C * Q.map φA)`.
* `RingHom.exists_map_eq_mul_of_dvd_mulVec_of_spanning`: given an arbitrary scalar `e : B` and `Q`
  spanning `sB`-solutions of `U *ᵥ y = e • f ∘ x` over `S`, proves `p`-saturation of `S`-solutions
  when `Q.mulVec` is injective and `f (iSA p)` is invertible in the subsemiring containing `Z`.
* `RingHom.eq_smul_mul_map_of_map_eq_self`: when `f` is injective, `f e` is left-regular,
  `U * Z = f e • Q.map f`, `Z.map φB = Z`, `C.map f * U.map φB = U`, and `φA e = e * r`, then
  `Q = r • (C * Q.map φA)`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`exists_mul_eq_tau_pow_and_map_dvd`,
  `exists_mul_map_eq_frobenius_smul`, `constantCoeff_eq_zero_of_p_dvd_mulVec`,
  `IsPeriodMatrix.exists_eq_mul_smul_of_forall_smul_eq`).
-/

public section

namespace RingHom

open scoped Matrix

section ApproxDivisibility

variable {d A B : Type*} [Fintype d] [DecidableEq d] [Semiring A] [CommRing B]

/-- If `U * U' = f (e * τ) • 1`, `Q` spans matrix solutions of `U * Y = f e • X.map f`,
`q * f p = 1`, and each entry of `U` admits a `p`-power approximation modulo `f (e * τ * t)`, then
`Q * L = τ • 1` for some `L` over `A` and `Q.map f ∣ U`. -/
theorem exists_mul_eq_and_map_dvd (f : A →+* B) {U U' : Matrix d d B} {Q : Matrix d d A}
    {e τ t p : A} {q : B} (hqp : q * f p = 1) (hUU' : U * U' = f (e * τ) • (1 : Matrix d d B))
    (hQ : ∀ {X : Matrix d d A} {Y : Matrix d d B},
      U * Y = f e • X.map f → ∃ L : Matrix d d A, Q * L = X)
    (happrox : ∀ i j : d, ∃ (m : ℕ) (a : A) (w : B),
      f p ^ m * U i j = f a + f p ^ m * f (e * τ * t) * w) :
    ∃ L : Matrix d d A, Q * L = τ • (1 : Matrix d d A) ∧ Q.map f ∣ U := by
  have hτ : (τ • (1 : Matrix d d A)).map f = f τ • (1 : Matrix d d B) := by
    rw [← Matrix.map_one f (map_zero f) (map_one f)]
    exact Matrix.ext fun i j ↦ map_mul f τ _
  have hUU'_eq : U * U' = f e • (τ • (1 : Matrix d d A)).map f := by
    rw [hUU', map_mul, ← smul_smul, hτ]
  obtain ⟨L, hL⟩ := hQ hUU'_eq
  choose k a w hka using happrox
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ ij : d × d, k ij.fst ij.snd ≤ n := Finite.exists_le _
  let X : Matrix d d A := .of fun i j ↦ p ^ (n - k i j) * a i j
  let W : Matrix d d B := .of w
  have hU_mul_W : U * (f t • U' * W) = f (e * τ * t) • W := by
    calc U * (f t • U' * W)
        = f t • ((U * U') * W) := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (f t * f (e * τ)) • W := by rw [hUU', Matrix.smul_mul, Matrix.one_mul, smul_smul]
      _ = f (e * τ * t) • W := by rw [mul_comm (f t), ← map_mul]
  have hX : X.map f = U * (f p ^ n • (1 - f t • U' * W)) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hU_mul_W]
    ext i j
    have hpow : f p ^ (n - k i j) * f p ^ k i j = f p ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (hn (i, j))]
    simp only [X, W, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    rw [map_mul, map_pow]
    linear_combination -f p ^ (n - k i j) * hka i j + (U i j - f (e * τ * t) * w i j) * hpow
  obtain ⟨γ, hγ⟩ := hQ (Y := f e • f p ^ n • (1 - f t • U' * W)) (by rw [hX, Matrix.mul_smul])
  have hQγ : Q.map f * (q ^ n • γ.map f) = U - f (e * τ * t) • W := by
    calc Q.map f * (q ^ n • γ.map f)
        = q ^ n • (Q * γ).map f := by rw [Matrix.mul_smul, Matrix.map_mul]
      _ = q ^ n • (f p ^ n • (U - f (e * τ * t) • W)) := by
            rw [hγ, hX, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hU_mul_W]
      _ = (q * f p) ^ n • (U - f (e * τ * t) • W) := by rw [smul_smul, mul_pow]
      _ = U - f (e * τ * t) • W := by rw [hqp, one_pow, one_smul]
  have hQLW : Q.map f * (f (t * e) • L.map f * W) = f (e * τ * t) • W := by
    calc Q.map f * (f (t * e) • L.map f * W)
        = f (t * e) • ((Q * L).map f * W) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.map_mul]
      _ = f (t * e) • (f τ • W) := by rw [hL, hτ, Matrix.smul_mul, Matrix.one_mul]
      _ = f (e * τ * t) • W := by
            rw [smul_smul]
            congr 1
            simp only [map_mul]
            ring
  exact ⟨L, hL, q ^ n • γ.map f + f (t * e) • L.map f * W, by
    rw [Matrix.mul_add, hQγ, hQLW, sub_add_cancel]⟩

end ApproxDivisibility

section SpanningTransport

variable {d S B SB : Type*} [Fintype d] [Semiring S] [CommSemiring B]
  [SetLike SB B] [SubsemiringClass SB B]

/-- If `U * Z = f e • Q.map f` with `Z` over `sB`, endomorphisms `φA`, `φB` intertwining `f`
preserve `sB` and satisfy `C.map f * U.map φB = U * F` (`F` over `sB`) and
`w * f (φA e) = f (e * r)` (`w ∈ sB`), and `Q` spans `sB`-solutions of `U *ᵥ y = f e • f ∘ x` over
`S`, then `Q * M.map iSA = r • (C * Q.map φA)` for some `M : Matrix d d S`. -/
theorem exists_mul_map_eq_smul_of_spanning {A : Type*} [Semiring A] (iSA : S →+* A) (f : A →+* B)
    {φA : A →+* A}
    {φB : B →+* B} (hφ : ∀ a, φB (f a) = f (φA a)) (sB : SB) (hφB : ∀ b ∈ sB, φB b ∈ sB)
    {U Z F : Matrix d d B} {Q C : Matrix d d A} {e r : A} {w : B}
    (hZ : ∀ i j, Z i j ∈ sB) (hF : ∀ i j, F i j ∈ sB) (hw : w ∈ sB)
    (hUZ : U * Z = f e • Q.map f) (hU : C.map f * U.map φB = U * F)
    (he : w * f (φA e) = f (e * r))
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = f e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x) :
    ∃ M : Matrix d d S, Q * M.map iSA = r • (C * Q.map φA) := by
  have hcomm : (Q.map f).map φB = (Q.map φA).map f := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg Q.map (funext hφ)
  have hsmulA (c : A) (M : Matrix d d A) : (c • M).map f = f c • M.map f :=
    Matrix.ext fun i j ↦ map_mul f c (M i j)
  have hsmulB (c : B) (M : Matrix d d B) : (c • M).map φB = φB c • M.map φB :=
    Matrix.ext fun i j ↦ map_mul φB c (M i j)
  have hact : U * (w • (F * Z.map φB)) = f e • (r • (C * Q.map φA)).map f := by
    calc U * (w • (F * Z.map φB))
        = w • ((U * F) * Z.map φB) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = w • (C.map f * (U * Z).map φB) := by rw [← hU, Matrix.mul_assoc, Matrix.map_mul]
      _ = (w * f (φA e)) • (C.map f * (Q.map φA).map f) := by
            rw [hUZ, hsmulB, hφ, hcomm, Matrix.mul_smul, smul_smul]
      _ = f e • (r • (C * Q.map φA)).map f := by
            rw [he, map_mul, ← smul_smul, ← Matrix.map_mul, hsmulA]
  have hmem (j i : d) : (w • (F * Z.map φB)) i j ∈ sB :=
    mul_mem hw (Matrix.mul_apply_mem hF (fun k l ↦ hφB _ (hZ k l)) i j)
  have hcol (j : d) : ∃ s : d → S, Q *ᵥ (iSA ∘ s) = (r • (C * Q.map φA)).col j :=
    hspan _ ((w • (F * Z.map φB)).col j) (hmem j) <| by
      rw [← Matrix.col_mul_eq_mulVec_col, hact, Matrix.col_smul, Pi.smul_apply, Matrix.col_map]
  choose m hm using hcol
  refine ⟨(Matrix.of m)ᵀ, Matrix.ext_col fun j ↦ ?_⟩
  rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_map, Matrix.col_transpose]
  have hrow : (Matrix.of m).row j = m j := funext fun i ↦ by rw [Matrix.row_apply, Matrix.of_apply]
  rw [hrow]
  exact hm j

/-- If `Q.mulVec` is injective, `U * Z = e • Q.map f` with `Z` over `sB`, `q ∈ sB` satisfies
`q * f (iSA p) = 1`, and `Q` spans `sB`-solutions of `U *ᵥ y = e • f ∘ x` over `S`, then
`iSA p ∣ (Q *ᵥ (iSA ∘ s)) j` for all `j` yields `s' : d → S` with `iSA (s i) = iSA (p * s' i)`. -/
theorem exists_map_eq_mul_of_dvd_mulVec_of_spanning {A : Type*} [CommSemiring A] (iSA : S →+* A)
    (f : A →+* B) (sB : SB)
    {U Z : Matrix d d B} {Q : Matrix d d A} {e : B} {p : S} {q : B}
    (hQ : Function.Injective Q.mulVec) (hUZ : U * Z = e • Q.map f)
    (hZ : ∀ i j, Z i j ∈ sB) (hsB : ∀ s : S, f (iSA s) ∈ sB) (hq : q ∈ sB)
    (hqp : q * f (iSA p) = 1)
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x)
    {s : d → S} (hs : ∀ j, iSA p ∣ (Q *ᵥ (iSA ∘ s)) j) :
    ∃ s' : d → S, ∀ i, iSA (s i) = iSA (p * s' i) := by
  choose w hw using hs
  have hmem (i : d) : (Z *ᵥ (q • f ∘ (iSA ∘ s))) i ∈ sB :=
    Matrix.mulVec_apply_mem hZ (fun j ↦ mul_mem hq (hsB (s j))) i
  have hsol : U *ᵥ (Z *ᵥ (q • f ∘ (iSA ∘ s))) = e • f ∘ w := by
    rw [Matrix.mulVec_mulVec, hUZ, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← f.map_mulVec, hw i, map_mul]
    rw [← mul_assoc q, hqp, one_mul]
  obtain ⟨s', hs'⟩ := hspan w _ hmem hsol
  have heq : iSA ∘ s = iSA p • (iSA ∘ s') := hQ (by rw [Matrix.mulVec_smul, hs']; exact funext hw)
  exact ⟨s', fun i ↦ by simpa [map_mul] using congrFun heq i⟩

end SpanningTransport

/-- If `f : A →+* B` is injective, `f e` is left-regular, `U * Z = f e • Q.map f`, and
endomorphisms `φA`, `φB` intertwining `f` satisfy `Z.map φB = Z`, `C.map f * U.map φB = U`, and
`φA e = e * r`, then `Q = r • (C * Q.map φA)`. -/
theorem eq_smul_mul_map_of_map_eq_self {d A B : Type*} [Fintype d] [Semiring A]
    [CommSemiring B] (f : A →+* B) (hf : Function.Injective f) {φA : A →+* A} {φB : B →+* B}
    (hφ : ∀ a, φB (f a) = f (φA a)) {U Z : Matrix d d B} {Q C : Matrix d d A} {e r : A}
    (he_reg : IsLeftRegular (f e)) (hUZ : U * Z = f e • Q.map f) (hZ : Z.map φB = Z)
    (hU : C.map f * U.map φB = U) (he : φA e = e * r) :
    Q = r • (C * Q.map φA) := by
  have hcomm : (Q.map f).map φB = (Q.map φA).map f := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg Q.map (funext hφ)
  have hsmulA (c : A) (M : Matrix d d A) : (c • M).map f = f c • M.map f :=
    Matrix.ext fun i j ↦ map_mul f c (M i j)
  have hsmulB (c : B) (M : Matrix d d B) : (c • M).map φB = φB c • M.map φB :=
    Matrix.ext fun i j ↦ map_mul φB c (M i j)
  have hact : f e • Q.map f = f e • (r • (C * Q.map φA)).map f := by
    calc f e • Q.map f = U * Z := hUZ.symm
      _ = C.map f * (U * Z).map φB := by rw [Matrix.map_mul, hZ, ← Matrix.mul_assoc, hU]
      _ = f (φA e) • (C.map f * (Q.map φA).map f) := by
            rw [hUZ, hsmulB, hφ, hcomm, Matrix.mul_smul]
      _ = f e • (r • (C * Q.map φA)).map f := by
            rw [he, map_mul, ← smul_smul, ← Matrix.map_mul, hsmulA]
  exact Matrix.ext fun i j ↦ hf (he_reg (congrFun (congrFun hact i) j))

end RingHom
