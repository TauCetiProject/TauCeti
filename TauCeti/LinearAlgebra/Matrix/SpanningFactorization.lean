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

Given `f : A →+* B`, `U : Matrix d d B`, a scalar `e`, and `Q : Matrix d d A` spanning solutions
of `U *ᵥ y = f e • f ∘ x`:

* `TauCeti.exists_mul_eq_and_map_dvd`: from `U * U' = f (e * τ) • 1`, matrix-level spanning,
  `q * f p = 1`, and `p`-power approximations of `U` modulo `f (e * τ * t)`, we obtain `L` with
  `Q * L = τ • 1` and `Q.map f ∣ U`.
* `TauCeti.exists_mul_map_eq_of_spanning`: transports `C.map f * U.map φB = U * F` along
  `U * Z = f e • Q.map f` to `Q * M.map iSA = r • (C * Q.map φA)` over a base ring `S`.
* `TauCeti.exists_map_eq_mul_of_dvd_mulVec_of_spanning`: `p`-saturation of `S`-solutions when
  `Q.mulVec` is injective and `f (iSA p)` is invertible in the subsemiring containing `Z`.
* `TauCeti.eq_mul_map_of_map_eq_self`: when `f` is injective, `f e` is left-regular,
  `Z.map φB = Z`, `C.map f * U.map φB = U`, and `φA e = e * r`, then `Q = r • (C * Q.map φA)`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`exists_mul_eq_tau_pow_and_map_dvd`,
  `exists_mul_map_eq_frobenius_smul`, `constantCoeff_eq_zero_of_p_dvd_mulVec`,
  `IsPeriodMatrix.exists_eq_mul_smul_of_forall_smul_eq`).
-/

public section

namespace TauCeti

open scoped Matrix

section ApproxDivisibility

variable {d A B : Type*} [Fintype d] [DecidableEq d] [CommRing A] [CommRing B]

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
  have hUU'_eq : U * U' = f e • (τ • (1 : Matrix d d A)).map f := by
    ext i j; by_cases hij : i = j <;> simp [hUU', hij, map_mul]
  obtain ⟨L, hL⟩ := hQ hUU'_eq
  choose k a w hka using happrox
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ ij : d × d, k ij.fst ij.snd ≤ n := Finite.exists_le _
  let X : Matrix d d A := .of fun i j ↦ p ^ (n - k i j) * a i j
  let W : Matrix d d B := .of w
  have hU_mul_W : U * (f t • U' * W) = f (e * τ * t) • W := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hUU', Matrix.smul_mul,
      Matrix.one_mul, smul_smul, ← map_mul, mul_comm t]
  have hX : X.map f = U * (f p ^ n • (1 - f t • U' * W)) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hU_mul_W]
    ext i j
    have hmul := congrArg (f p ^ (n - k i j) * ·) (hka i j)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn (i, j)), mul_add, ← mul_assoc,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn (i, j))] at hmul
    simp only [map_mul] at hmul
    simp only [X, W, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, map_mul, map_pow]
    linear_combination -hmul
  obtain ⟨γ, hγ⟩ := hQ (Y := f e • f p ^ n • (1 - f t • U' * W)) (by rw [hX, Matrix.mul_smul])
  have hτ : (τ • (1 : Matrix d d A)).map f = f τ • (1 : Matrix d d B) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  refine ⟨L, hL, q ^ n • γ.map f + f (t * e) • L.map f * W, ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.map_mul, hγ, hX, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.mul_one, hU_mul_W, smul_smul, ← mul_pow, hqp, one_pow, one_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, hL, hτ,
    Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; ring

end ApproxDivisibility

section SpanningTransport

variable {d S A B SB : Type*} [Fintype d] [CommSemiring S] [CommSemiring A] [CommSemiring B]
  [SetLike SB B] [SubsemiringClass SB B]

/-- If `U * Z = f e • Q.map f` with `Z` over `sB`, endomorphisms `φA`, `φB` intertwining `f`
preserve `sB` and satisfy `C.map f * U.map φB = U * F` (`F` over `sB`) and
`w * f (φA e) = f (e * r)` (`w ∈ sB`), and `Q` spans `sB`-solutions of `U *ᵥ y = f e • f ∘ x` over
`S`, then `Q * M.map iSA = r • (C * Q.map φA)` for some `M : Matrix d d S`. -/
theorem exists_mul_map_eq_of_spanning (iSA : S →+* A) (f : A →+* B) {φA : A →+* A} {φB : B →+* B}
    (hφ : ∀ a, φB (f a) = f (φA a)) (sB : SB) (hφB : ∀ b ∈ sB, φB b ∈ sB)
    {U Z F : Matrix d d B} {Q C : Matrix d d A} {e r : A} {w : B}
    (hZ : ∀ i j, Z i j ∈ sB) (hF : ∀ i j, F i j ∈ sB) (hw : w ∈ sB)
    (hUZ : U * Z = f e • Q.map f) (hU : C.map f * U.map φB = U * F)
    (he : w * f (φA e) = f (e * r))
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = f e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x) :
    ∃ M : Matrix d d S, Q * M.map iSA = r • (C * Q.map φA) := by
  have hact : U * (w • (F * Z.map φB)) = f e • (r • (C * Q.map φA)).map f := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc, ← Matrix.map_mul, hUZ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      map_sum, hφ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc w * (f (C i k) * (f (φA e) * f (φA (Q k j))))
        = f (C i k) * ((w * f (φA e)) * f (φA (Q k j))) := by ring
      _ = f e * (f r * (f (C i k) * f (φA (Q k j)))) := by rw [he, map_mul]; ring
  have hmem (j i : d) : (w • (F * Z.map φB)) i j ∈ sB :=
    mul_mem hw (Matrix.mul_apply_mem hF (fun k l ↦ hφB _ (hZ k l)) i j)
  have hcol (j : d) : ∃ s : d → S, Q *ᵥ (iSA ∘ s) = (r • (C * Q.map φA)).col j :=
    hspan _ _ (hmem j) <| by
      ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hact i) j
  choose m hm using hcol
  exact ⟨(Matrix.of m)ᵀ, Matrix.ext fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hm j) i⟩

/-- If `Q.mulVec` is injective, `U * Z = e • Q.map f` with `Z` over `sB`, `q ∈ sB` satisfies
`q * f (iSA p) = 1`, and `Q` spans `sB`-solutions of `U *ᵥ y = e • f ∘ x` over `S`, then
`iSA p ∣ (Q *ᵥ (iSA ∘ s)) j` for all `j` yields `s' : d → S` with `iSA (s i) = iSA (p * s' i)`. -/
theorem exists_map_eq_mul_of_dvd_mulVec_of_spanning (iSA : S →+* A) (f : A →+* B) (sB : SB)
    {U Z : Matrix d d B} {Q : Matrix d d A} {e : B} {p : S} {q : B}
    (hQ : Function.Injective Q.mulVec) (hUZ : U * Z = e • Q.map f)
    (hZ : ∀ i j, Z i j ∈ sB) (hsB : ∀ s : S, f (iSA s) ∈ sB) (hq : q ∈ sB)
    (hqp : q * f (iSA p) = 1)
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x)
    {s : d → S} (hs : ∀ j, iSA p ∣ (Q *ᵥ (iSA ∘ s)) j) :
    ∃ s' : d → S, ∀ i, iSA (s i) = iSA (p * s' i) := by
  choose w hw using hs
  have hmem (i : d) : (Z *ᵥ (q • fun j ↦ f (iSA (s j)))) i ∈ sB :=
    Matrix.mulVec_apply_mem hZ (fun j ↦ mul_mem hq (hsB (s j))) i
  have hsol : U *ᵥ (Z *ᵥ (q • fun j ↦ f (iSA (s j)))) = e • f ∘ w := by
    rw [Matrix.mulVec_mulVec, hUZ, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    have hmap : (Q.map f *ᵥ fun j ↦ f (iSA (s j))) i = f ((Q *ᵥ (iSA ∘ s)) i) := by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hmap, hw i, map_mul]
    rw [← mul_assoc q, hqp, one_mul]
  obtain ⟨s', hs'⟩ := hspan w _ hmem hsol
  have heq : iSA ∘ s = iSA p • (iSA ∘ s') := hQ (by rw [Matrix.mulVec_smul, hs']; exact funext hw)
  exact ⟨s', fun i ↦ by simpa [map_mul] using congrFun heq i⟩

end SpanningTransport

/-- If `f : A →+* B` is injective, `f e` is left-regular, `U * Z = f e • Q.map f`, and
endomorphisms `φA`, `φB` intertwining `f` satisfy `Z.map φB = Z`, `C.map f * U.map φB = U`, and
`φA e = e * r`, then `Q = r • (C * Q.map φA)`. -/
theorem eq_mul_map_of_map_eq_self {d A B : Type*} [Fintype d] [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (hf : Function.Injective f) {φA : A →+* A} {φB : B →+* B}
    (hφ : ∀ a, φB (f a) = f (φA a)) {U Z : Matrix d d B} {Q C : Matrix d d A} {e r : A}
    (he_reg : IsLeftRegular (f e)) (hUZ : U * Z = f e • Q.map f) (hZ : Z.map φB = Z)
    (hU : C.map f * U.map φB = U) (he : φA e = e * r) :
    Q = r • (C * Q.map φA) := by
  have hact : f e • Q.map f = f e • (r • (C * Q.map φA)).map f := by
    calc f e • Q.map f = U * Z := hUZ.symm
      _ = C.map f * (U.map φB * Z.map φB) := by rw [hZ, ← Matrix.mul_assoc, hU]
      _ = C.map f * (f e • Q.map f).map φB := by rw [← Matrix.map_mul, hUZ]
      _ = f e • (r • (C * Q.map φA)).map f := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
          map_sum, hφ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [he, map_mul]; ring
  exact Matrix.ext fun i j ↦ hf (he_reg (congrFun (congrFun hact i) j))

end TauCeti
