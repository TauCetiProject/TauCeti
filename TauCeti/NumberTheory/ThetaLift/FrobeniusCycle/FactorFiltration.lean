/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
public import TauCeti.RingTheory.MvPolynomial.GaussFiltration
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Filtration of conjugated Frobenius factors

Conjugate a polynomial matrix at an earlier letter, take entrywise Frobenius powers, and
transport back at the current letter. Modulo the residue prime the two frame changes cancel.
The error is homogeneous, involves only the variables of the input matrix, and has coefficients
divisible by the square of the cycle's `w`. Thus the error in a product of such factors can be
controlled using a Gauss filtration even when the weights of the variables are not all positive.

The factor and its weight estimate are the local step of the weighted Frobenius substitution in
`New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.FrobeniusCycle

variable {W R ι σ : Type*} [CommRing W] [IsLocalRing W] [CommRing R]
  [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Conjugate `A` by `h⁻¹` at letter `s - d`, raise its entries to `P ^ d`, and conjugate
by `h` at letter `s`. The letter maps act on the coefficients of the constant matrices;
no transpose is taken at odd letters. -/
def conjFrobFactor (T : FrobeniusCycle W R N) (s : ZMod N) (d : ℕ) (h : GL ι W)
    (A : Matrix ι ι (MvPolynomial σ R)) : Matrix ι ι (MvPolynomial σ R) :=
  let ρ (t : ZMod N) := C.comp (T.ι t)
  h.val.map (ρ s) *
    ((h⁻¹).val.map (ρ (s - d)) * A * h.val.map (ρ (s - d))).map (· ^ T.P ^ d) *
    (h⁻¹).val.map (ρ s)

/-- Formula for the conjugated Frobenius factor in terms of matrix multiplication and
entrywise powers. -/
theorem conjFrobFactor_def (T : FrobeniusCycle W R N) (s : ZMod N) (d : ℕ) (h : GL ι W)
    (A : Matrix ι ι (MvPolynomial σ R)) :
    T.conjFrobFactor s d h A =
      h.val.map (C.comp (T.ι s)) *
        ((h⁻¹).val.map (C.comp (T.ι (s - d))) * A * h.val.map (C.comp (T.ι (s - d)))).map
          (· ^ T.P ^ d) * (h⁻¹).val.map (C.comp (T.ι s)) := (rfl)

/-- Each coefficient of the difference from the plain entrywise `P ^ d`-th power is
divisible by `p`. In the quotient by `p`, the iterated Frobenius is a ring map, and it
sends the conjugating matrices at `s - d` to those at `s`. -/
theorem dvd_coeff_conjFrobFactor_sub_pow (T : FrobeniusCycle W R N) (s : ZMod N) (d : ℕ)
    (h : GL ι W) (A : Matrix ι ι (MvPolynomial σ R)) (i j : ι) (α : σ →₀ ℕ) :
    (T.p : R) ∣ (T.conjFrobFactor s d h A i j - (A i j) ^ T.P ^ d).coeff α := by
  let I := Ideal.span ({(T.p : R)} : Set R)
  let π := Ideal.Quotient.mk I
  have hzero (x : R) : π x = 0 ↔ (T.p : R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  apply (hzero _).mp
  by_cases hI : I = ⊤
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Submodule.mem_top)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Fact T.p.Prime := ⟨T.prime⟩
  have : CharP (R ⧸ I) T.p := (CharP.charP_iff_prime_eq_zero T.prime).mpr (by
    rw [← map_natCast π]
    exact (hzero _).mpr dvd_rfl)
  let π' : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ I) := MvPolynomial.map π
  let φ := iterateFrobenius (MvPolynomial σ (R ⧸ I)) T.p (T.e * d)
  have hpow (z : MvPolynomial σ (R ⧸ I)) : φ z = z ^ T.P ^ d := by
    rw [iterateFrobenius_def, T.P_def, pow_mul]
  have hframe (g : GL ι W) :
      φ.mapMatrix (π'.mapMatrix (g.val.map (C.comp (T.ι (s - d))))) =
        π'.mapMatrix (g.val.map (C.comp (T.ι s))) := by
    apply Matrix.ext
    intro a b
    let : CharP (R ⧸ I) (T.map π).p := by simpa only [map_p] using ‹CharP (R ⧸ I) T.p›
    have he := (T.map π).ι_add_natCast (s - d) (g.val a b) d
    simp only [sub_add_cancel, map_P, map_ι] at he
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply, hpow,
      π', MvPolynomial.map_C, ← map_pow] using
        congrArg (C : R ⧸ I →+* MvPolynomial σ (R ⧸ I)) he.symm
  have hmap : π'.mapMatrix (T.conjFrobFactor s d h A) = φ.mapMatrix (π'.mapMatrix A) := by
    rw [conjFrobFactor_def, map_mul, map_mul]
    have he (B : Matrix ι ι (MvPolynomial σ R)) :
        π'.mapMatrix (B.map (· ^ T.P ^ d)) = φ.mapMatrix (π'.mapMatrix B) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hpow, map_pow]
    rw [he, map_mul, map_mul, map_mul, map_mul, hframe, hframe]
    let ρ := (C : R →+* MvPolynomial σ R).comp (T.ι s)
    have hinv : h.val.map ρ * (h⁻¹).val.map ρ = 1 := by
      have hunit := congrArg Units.val (mul_inv_cancel h)
      simp only [Units.val_mul, Units.val_one] at hunit
      rw [← Matrix.map_mul, hunit]
      exact map_one ρ.mapMatrix
    have hinv' := congrArg π'.mapMatrix hinv
    simp only [map_mul, map_one] at hinv'
    simp only [← mul_assoc, ρ] at hinv' ⊢
    rw [hinv', one_mul, mul_assoc, hinv', mul_one]
  have hij := congrArg (fun M : Matrix ι ι (MvPolynomial σ (R ⧸ I)) ↦ M i j) hmap
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hpow] at hij
  rw [← coeff_map, map_sub, hij, map_pow, sub_self]
  simp

/-- The error in the conjugated Frobenius factor has Gauss level `2 + n * P ^ d * b`
when each input entry is homogeneous of degree `n` and all variables occurring in the
input have weight at least `b`. Only the variables in this factor need a weight bound. -/
theorem conjFrobFactor_sub_pow_mem_gaussFiltration (T : FrobeniusCycle W R N)
    (s : ZMod N) (d : ℕ) (h : GL ι W) (A : Matrix ι ι (MvPolynomial σ R))
    {n : ℕ} (hA : ∀ i j, (A i j).IsHomogeneous n) {c : σ → ℝ} {b : ℝ}
    (hc : ∀ i j z, z ∈ (A i j).vars → b ≤ c z) (i j : ι) :
    T.conjFrobFactor s d h A i j - (A i j) ^ T.P ^ d ∈
      gaussFiltration (adicFiltration T.w) c (2 + (n * T.P ^ d : ℕ) * b) := by
  let S := MvPolynomial.supported R {z : σ | b ≤ c z}
  have hAS (a b' : ι) : A a b' ∈ S := mem_supported.mpr (hc a b')
  -- Constant frame changes preserve both the homogeneous degree and the allowed variables.
  have hconj {m : ℕ} {B : Matrix ι ι (MvPolynomial σ R)}
      (hB : ∀ a b', (B a b').IsHomogeneous m ∧ B a b' ∈ S)
      (g g' : GL ι W) (t : ZMod N) (a b' : ι) :
      let ρ := (C : R →+* MvPolynomial σ R).comp (T.ι t)
      let q : MvPolynomial σ R := (g.val.map ρ * B * g'.val.map ρ) a b'
      q.IsHomogeneous m ∧ q ∈ S := by
    dsimp only
    simp only [Matrix.mul_apply, Matrix.map_apply, RingHom.comp_apply]
    refine ⟨IsHomogeneous.sum _ _ _ (fun u _ ↦ ?_), S.sum_mem (fun u _ ↦ ?_)⟩
    · simpa only [add_zero] using (IsHomogeneous.sum _ _ _ (fun v _ ↦
        by simpa only [zero_add] using (isHomogeneous_C σ _).mul (hB v u).1)).mul
          (isHomogeneous_C σ _)
    · exact S.mul_mem (S.sum_mem fun v _ ↦
        S.mul_mem (S.algebraMap_mem _) (hB v u).2) (S.algebraMap_mem _)
  have hmid (a b' : ι) := hconj (fun u v ↦ ⟨hA u v, hAS u v⟩) h⁻¹ h (s - d) a b'
  have houter : (T.conjFrobFactor s d h A i j).IsHomogeneous (n * T.P ^ d) ∧
      T.conjFrobFactor s d h A i j ∈ S := by
    rw [conjFrobFactor_def]
    refine hconj (fun a b' ↦ ?_) h h⁻¹ s i j
    rw [Matrix.map_apply]
    exact ⟨(hmid a b').1.pow _, S.pow_mem (hmid a b').2 _⟩
  have herr := houter.1.sub ((hA i j).pow (T.P ^ d))
  apply herr.mem_gaussFiltration_of_dvd_coeff (a := 2)
  · exact mem_supported.mp (S.sub_mem houter.2 (S.pow_mem (hAS i j) _))
  · intro α
    rw [T.w_sq]
    exact T.dvd_coeff_conjFrobFactor_sub_pow s d h A i j α

/-- A generic factor stays at the Gauss level of its pure Frobenius term if the gap from
that term's variable weight to the minimum weight in the copy, multiplied by `P ^ d`,
is at most `2`. Use the bound with opposite weights to control the opposite inequality. -/
theorem conjFrobFactor_mem_gaussFiltration (T : FrobeniusCycle W R N)
    (s : ZMod N) (d : ℕ) (h : GL ι W) (v : ι → ι → σ) (i j : ι)
    {c : σ → ℝ} {b : ℝ} (hb : ∀ a a', b ≤ c (v a a'))
    (hgap : (T.P ^ d : ℕ) * (c (v i j) - b) ≤ 2) :
    T.conjFrobFactor s d h (Matrix.of fun a a' ↦ X (v a a')) i j ∈
      gaussFiltration (adicFiltration T.w) c ((T.P ^ d : ℕ) * c (v i j)) := by
  let A : Matrix ι ι (MvPolynomial σ R) := Matrix.of fun a a' ↦ X (v a a')
  have hA (a a' : ι) : (A a a').IsHomogeneous 1 := isHomogeneous_X R (v a a')
  have hvars (a a' : ι) : A a a' ∈ MvPolynomial.supported R {z : σ | b ≤ c z} := by
    rw [supported_eq_adjoin_X]
    exact Algebra.subset_adjoin ⟨v a a', hb a a', rfl⟩
  have herr := T.conjFrobFactor_sub_pow_mem_gaussFiltration s d h A hA
    (fun a a' ↦ mem_supported.mp (hvars a a')) i j
  rw [one_mul] at herr
  have hlevel : (T.P ^ d : ℕ) * c (v i j) ≤ 2 + (T.P ^ d : ℕ) * b := by
    simpa only [mul_sub, sub_le_iff_le_add, add_comm] using hgap
  have hmono : (A i j) ^ T.P ^ d ∈
      gaussFiltration (adicFiltration T.w) c ((T.P ^ d : ℕ) * c (v i j)) := by
    have hX : A i j = X (v i j) := rfl
    rw [hX, X_pow_eq_monomial]
    apply monomial_mem_gaussFiltration
    simp [Finsupp.weight_single, nsmul_eq_mul]
  simpa only [sub_add_cancel] using add_mem
    (antitone_gaussFiltration (antitone_adicFiltration _) hlevel herr) hmono

end TauCeti.FrobeniusCycle
