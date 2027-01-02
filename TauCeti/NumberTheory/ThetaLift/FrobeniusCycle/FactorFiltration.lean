/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
public import TauCeti.RingTheory.MvPolynomial.GaussFiltration
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Filtration of conjugated Frobenius factors

Conjugate a polynomial matrix at an earlier letter, take entrywise Frobenius powers, and
transport back at the current letter. Modulo the residue prime the two frame changes cancel.
The error involves only the variables of the input matrix and has coefficients divisible by the
square of the cycle's `w`. For a matrix whose entries are homogeneous of the same degree,
the error is homogeneous. The Gauss estimate is a per-factor input for controlling products of
such factors, even with negative variable weights. The factor of the generic matrix of one copy,
`TauCeti.FrobeniusCycle.conjFrobGenericMatrix`, is the one entering the Frobenius substitution.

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

/-- The factor at `(s, d)` of the Frobenius substitution after a change of frame by `h`: the
generic matrix of the copy `s - d`, with entries `X (s - d, b, c)`, is conjugated by `h⁻¹` at the
letter `s - d`, its entries are raised to the power `P ^ d`, and the result is conjugated by `h`
at the letter `s`. -/
def conjFrobGenericMatrix (T : FrobeniusCycle W R N) (h : GL ι W) (s : ZMod N) (d : ℕ) :
    Matrix ι ι (MvPolynomial (ZMod N × ι × ι) R) :=
  T.conjFrobFactor s d h (Matrix.of fun b c ↦ X (s - (d : ZMod N), b, c))

/-- The generic factor after a change of frame is the conjugated Frobenius factor of the copy
`s - d`. -/
theorem conjFrobGenericMatrix_def (T : FrobeniusCycle W R N) (h : GL ι W) (s : ZMod N) (d : ℕ) :
    T.conjFrobGenericMatrix h s d =
      T.conjFrobFactor s d h (Matrix.of fun b c ↦ X (s - (d : ZMod N), b, c)) :=
  (rfl)

/-- Over a coefficient ring of characteristic `p`, iterated Frobenius advances a constant
frame matrix from letter `s - d` to letter `s`. -/
private theorem iterateFrobenius_map_frame (T : FrobeniusCycle W R N) {S : Type*} [CommRing S]
    (f : R →+* S) [CharP S T.p] (s : ZMod N) (d : ℕ) (g : GL ι W) :
    let _ : Fact T.p.Prime := ⟨T.prime⟩
    (iterateFrobenius (MvPolynomial σ S) T.p (T.e * d)).mapMatrix
        ((MvPolynomial.map f).mapMatrix (g.val.map (C.comp (T.ι (s - d))))) =
      (MvPolynomial.map f).mapMatrix (g.val.map (C.comp (T.ι s))) := by
  intro _
  apply Matrix.ext
  intro a b
  let : CharP S (T.map f).p := by simpa only [map_p] using ‹CharP S T.p›
  have he := (T.map f).ι_add_natCast (s - d) (g.val a b) d
  simp only [sub_add_cancel, map_P, map_ι] at he
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply,
    iterateFrobenius_def, T.P_def, pow_mul, MvPolynomial.map_C, ← map_pow] using
      congrArg (C : S →+* MvPolynomial σ S) he.symm

/-- Modulo `p`, the conjugated factor reduces to the plain entrywise `P ^ d`-th power. -/
private theorem mapMatrix_conjFrobFactor_mod_p (T : FrobeniusCycle W R N) (s : ZMod N) (d : ℕ)
    (h : GL ι W) (A : Matrix ι ι (MvPolynomial σ R)) :
    let I := Ideal.span ({(T.p : R)} : Set R)
    let π' := MvPolynomial.map (σ := σ) (Ideal.Quotient.mk I)
    π'.mapMatrix (T.conjFrobFactor s d h A) = π'.mapMatrix (A.map (· ^ T.P ^ d)) := by
  intro I π'
  by_cases hI : I = ⊤
  · have := Ideal.Quotient.subsingleton_iff.mpr hI
    exact Subsingleton.elim _ _
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Fact T.p.Prime := ⟨T.prime⟩
  let π := Ideal.Quotient.mk I
  have : CharP (R ⧸ I) T.p := (CharP.charP_iff_prime_eq_zero T.prime).mpr (by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl))
  let φ := iterateFrobenius (MvPolynomial σ (R ⧸ I)) T.p (T.e * d)
  have hpow (B : Matrix ι ι (MvPolynomial σ R)) :
      π'.mapMatrix (B.map (· ^ T.P ^ d)) = φ.mapMatrix (π'.mapMatrix B) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, iterateFrobenius_def,
      T.P_def, pow_mul, map_pow, φ]
  -- The iterated Frobenius is a ring map, so both frame changes advance and cancel.
  simp only [conjFrobFactor_def, map_mul, hpow]
  rw [T.iterateFrobenius_map_frame π s d h⁻¹, T.iterateFrobenius_map_frame π s d h]
  let ρ := (C : R →+* MvPolynomial σ R).comp (T.ι s)
  have hinv : h.val.map ρ * (h⁻¹).val.map ρ = 1 := by
    simpa only [Matrix.coe_units_inv] using Matrix.GeneralLinearGroup.coe_map_mul_map_inv ρ h
  have hinv' : π'.mapMatrix (h.val.map ρ) * π'.mapMatrix ((h⁻¹).val.map ρ) = 1 := by
    rw [← map_mul, hinv, map_one]
  calc
    _ = (π'.mapMatrix (h.val.map ρ) * π'.mapMatrix ((h⁻¹).val.map ρ)) *
        φ.mapMatrix (π'.mapMatrix A) *
        (π'.mapMatrix (h.val.map ρ) * π'.mapMatrix ((h⁻¹).val.map ρ)) := by
      simp only [ρ, π, π', mul_assoc]
    _ = _ := by simp only [hinv', one_mul, mul_one]

/-- Each coefficient of the difference from the plain entrywise `P ^ d`-th power is
divisible by `p`. -/
theorem dvd_coeff_conjFrobFactor_sub_pow (T : FrobeniusCycle W R N) (s : ZMod N) (d : ℕ)
    (h : GL ι W) (A : Matrix ι ι (MvPolynomial σ R)) (i j : ι) (α : σ →₀ ℕ) :
    (T.p : R) ∣ (T.conjFrobFactor s d h A i j - (A i j) ^ T.P ^ d).coeff α := by
  let I := Ideal.span ({(T.p : R)} : Set R)
  let π := Ideal.Quotient.mk I
  have hij := congrArg (fun M : Matrix ι ι (MvPolynomial σ (R ⧸ I)) ↦ M i j)
    (T.mapMatrix_conjFrobFactor_mod_p s d h A)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hij
  refine Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_)
  rw [← coeff_map π, map_sub, hij, sub_self]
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

/-- A generic factor stays at the Gauss level of its pure Frobenius term if `P ^ d` times the
excess of that term's variable weight over a lower bound `b` for the copy's variable weights
is at most `2`. -/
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
    rwa [← sub_le_iff_le_add, ← mul_sub]
  have hmono : (A i j) ^ T.P ^ d ∈
      gaussFiltration (adicFiltration T.w) c ((T.P ^ d : ℕ) * c (v i j)) := by
    simp only [A, Matrix.of_apply, X_pow_eq_monomial]
    apply monomial_mem_gaussFiltration
    simp [Finsupp.weight_single, nsmul_eq_mul]
  simpa only [sub_add_cancel] using add_mem
    (antitone_gaussFiltration (antitone_adicFiltration _) hlevel herr) hmono

end TauCeti.FrobeniusCycle
