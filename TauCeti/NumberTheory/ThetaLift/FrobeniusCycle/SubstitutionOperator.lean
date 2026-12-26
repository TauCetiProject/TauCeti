/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LeviConjugation

/-!
# The Frobenius substitution operator on forms

Fix a Frobenius cycle `T` with `N` letters over `(W, R)`. Given a family of `k × k` matrices
`ψ s d` over a commutative ring `S` (`s : ZMod N`, `d : ℕ`), the letter matrix
`T.substitutionLetterMatrix r ℓ ψ s` has row `b` taken from the product
`ψ s (m - 1) * ⋯ * ψ s 0` when `s` is even and from its transposed adjugate when `s` is odd,
where `m = ℓ + 1` if `(b, s)` is deep for `r` and `m = ℓ` otherwise. Acting letterwise on forms
of degree `n` in each letter via `blockLetterRep` produces the substitution operator
`T.substitutionOperator r ℓ n ψ`.

The case of interest is `ψ = T.frobGenericMatrix`. Take `N` independent generic `k × k` matrices,
one for each `j : ZMod N`; the matrix with index `j` is called the copy `j`, and its entries are the
variables `X (j, b, c)`. The factor `T.frobGenericMatrix s d` is the copy `s - d` with every entry
raised to the power `T.P ^ d`, so applying the operator to a form gives a form whose coefficients
are polynomials in the entries of the `N` copies. One can then average over each copy separately,
which serves to remove the terms of large defect from a form. The degree bound limits the
monomials that such an average has to handle in each copy, and Levi conjugation carries statements
about a form to its translates by the two-block Levi subgroup.

## Main definitions

* `TauCeti.FrobeniusCycle.substitutionLetterMatrix`: the letter matrix of `ψ` at `(r, ℓ, s)`.
* `TauCeti.FrobeniusCycle.substitutionOperator`: the operator `𝒯_{r,ℓ,n}(ψ)` on forms of degree
  `n` in each letter.
* `TauCeti.FrobeniusCycle.frobGenericMatrix`: the generic matrix `X_{s-d}^{∘ P^d}` of entrywise
  Frobenius powers.

## Main results

* `TauCeti.FrobeniusCycle.substitutionLetterMatrix_one`,
  `TauCeti.FrobeniusCycle.substitutionLetterMatrix_map`: identity and base-change properties of the
  letter matrices.
* `TauCeti.FrobeniusCycle.substitutionOperator_one`,
  `TauCeti.FrobeniusCycle.substitutionOperator_map`: the same properties of the operator.
* `TauCeti.FrobeniusCycle.substitutionOperator_conj`: for a ring homomorphism `f : R →+* S` and a
  two-block Levi element `h`, conjugating each factor `ψ s d` by the image of `h` under
  `f ∘ T.ι s` conjugates `T.substitutionOperator r ℓ n ψ` by `(T.letterRep n h).map f`.
* `TauCeti.FrobeniusCycle.totalDegree_substitutionOperator_frobGenericMatrix_le` and
  `TauCeti.FrobeniusCycle.sum_le_of_coeff_substitutionOperator_frobGenericMatrix_ne_zero`: every
  monomial occurring in an entry of `T.substitutionOperator r ℓ n T.frobGenericMatrix` has total
  degree at most `N * n * k * (ℓ + 1) * T.P ^ ℓ` (hence degree at most
  `N * n * k * (ℓ + 2) * T.P ^ ℓ` in each copy).

## Provenance

Adapted from `New.FrobeniusCycle.frobGenericMatrix`, `New.FrobeniusCycle.substitutionLetterMatrix`,
`New.FrobeniusCycle.substitutionOperator`, `New.FrobeniusCycle.substitutionOperator_one`,
`New.FrobeniusCycle.substitutionOperator_map_eq_conj`, and
`New.FrobeniusCycle.degree_le_of_coeff_substitutionOperator` in
`New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC, commit `72fead1`).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public noncomputable section

open Matrix MvPolynomial TauCeti.GeneralLinear IsLocalRing

namespace TauCeti.FrobeniusCycle

/-! ### The substitution operator and Levi conjugation -/

section Substitution

variable {W R S : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing S]
  {N k : ℕ} (T : FrobeniusCycle W R N)

/-- The letter matrix at `s` of the Frobenius substitution with factors `ψ`: row `b` is row `b` of
`ψ s (m - 1) * ⋯ * ψ s 0` when `s` is even and of its transposed adjugate when `s` is odd, where
`m = ℓ + 1` if `(b, s)` is deep for `r` and `m = ℓ` otherwise. -/
def substitutionLetterMatrix (r ℓ : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) (s : ZMod N) :
    Matrix (Fin k) (Fin k) S :=
  Matrix.of fun b ↦
    let m := ℓ + if T.IsDeep r (b, s) then 1 else 0
    let P := ((List.range m).map (ψ s)).reverse.prod
    (if T.isEven s then P else P.adjugateᵀ) b

/-- Entry formula for `T.substitutionLetterMatrix r ℓ ψ s`. -/
theorem substitutionLetterMatrix_apply (r ℓ : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S)
    (s : ZMod N) (b c : Fin k) :
    T.substitutionLetterMatrix r ℓ ψ s b c =
      let m := ℓ + if T.IsDeep r (b, s) then 1 else 0
      let P := ((List.range m).map (ψ s)).reverse.prod
      (if T.isEven s then P else P.adjugateᵀ) b c :=
  (rfl)

/-- If every factor is the identity matrix, each letter matrix is the identity matrix. -/
@[simp]
theorem substitutionLetterMatrix_one (r ℓ : ℕ) (s : ZMod N) :
    T.substitutionLetterMatrix r ℓ (fun _ _ ↦ (1 : Matrix (Fin k) (Fin k) S)) s = 1 := by
  ext b c
  have hone (m : ℕ) : (((List.range m).map fun _ ↦ (1 : Matrix (Fin k) (Fin k) S)).reverse).prod =
      1 := by
    simp [List.prod_eq_one]
  simp only [substitutionLetterMatrix_apply, hone]
  split_ifs <;> simp [Matrix.adjugate_one, Matrix.one_apply, eq_comm]

/-- Applying a ring homomorphism commutes with `substitutionLetterMatrix`. -/
theorem substitutionLetterMatrix_map {S' : Type*} [CommRing S'] (f : S →+* S') (r ℓ : ℕ)
    (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) (s : ZMod N) :
    (T.substitutionLetterMatrix r ℓ ψ s).map f =
      T.substitutionLetterMatrix r ℓ (fun t d ↦ (ψ t d).map f) s := by
  ext b c
  have hprod (m : ℕ) :
      (((List.range m).map (ψ s)).reverse.prod).map f =
        ((List.range m).map fun d ↦ (ψ s d).map f).reverse.prod := by
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_reverse, List.map_map]
    simp only [Function.comp_def, RingHom.mapMatrix_apply]
  simp only [Matrix.map_apply, substitutionLetterMatrix_apply]
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply]
    rw [← Matrix.map_apply (f := f), ← RingHom.mapMatrix_apply, f.map_adjugate,
      RingHom.mapMatrix_apply, hprod]
  · simp only [↓reduceIte]
    rw [← Matrix.map_apply (f := f), hprod]

/-- The substitution operator `𝒯_{r,ℓ,n}(ψ)` on forms of degree `n` in each letter. -/
def substitutionOperator (r ℓ n : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    Matrix (Exponent N k n) (Exponent N k n) S :=
  letI := T.neZero
  blockLetterRep n (T.substitutionLetterMatrix r ℓ ψ)

/-- Definitional formula for `T.substitutionOperator r ℓ n ψ` in terms of `blockLetterRep`. -/
theorem substitutionOperator_def (r ℓ n : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    letI := T.neZero
    T.substitutionOperator r ℓ n ψ = blockLetterRep n (T.substitutionLetterMatrix r ℓ ψ) :=
  (rfl)

/-- If every factor is the identity matrix, the substitution operator is the identity matrix. -/
@[simp]
theorem substitutionOperator_one (r ℓ n : ℕ) :
    T.substitutionOperator r ℓ n (fun _ _ ↦ (1 : Matrix (Fin k) (Fin k) S)) = 1 := by
  let := T.neZero
  rw [substitutionOperator_def, funext (T.substitutionLetterMatrix_one r ℓ), blockLetterRep_one]

/-- Applying a ring homomorphism commutes with `substitutionOperator`. -/
theorem substitutionOperator_map {S' : Type*} [CommRing S'] (f : S →+* S') (r ℓ n : ℕ)
    (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    (T.substitutionOperator r ℓ n ψ).map f =
      T.substitutionOperator r ℓ n (fun s d ↦ (ψ s d).map f) := by
  let := T.neZero
  simp only [substitutionOperator_def, blockLetterRep_map, substitutionLetterMatrix_map]

/-- Conjugating each factor `ψ s d` by a two-block Levi element `h` through `f ∘ T.ι s`
intertwines `substitutionLetterMatrix` with `(T.letterMatrix s h).map f`. -/
theorem letterMatrix_map_mul_substitutionLetterMatrix (f : R →+* S) {r ℓ : ℕ}
    {h : GL (Fin k) W} (hh : h ∈ leviSubgroup (twoBlockLabel r) W) (s : ZMod N)
    (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    (T.letterMatrix s h).map f * T.substitutionLetterMatrix r ℓ ψ s =
      T.substitutionLetterMatrix r ℓ (fun t d ↦
        let u := GeneralLinearGroup.map (f.comp (T.ι t)) h
        (u : Matrix (Fin k) (Fin k) S) * ψ t d * (↑u⁻¹ : Matrix (Fin k) (Fin k) S)) s *
        (T.letterMatrix s h).map f := by
  let τ : Fin k → Bool := fun b ↦ decide (T.IsDeep r (b, s))
  have hh' : h ∈ leviSubgroup τ W := (mem_leviSubgroup τ).mpr fun i j hij ↦
    (mem_leviSubgroup (twoBlockLabel r)).mp hh i j fun hEq ↦ hij <| by
      simp only [τ, decide_eq_decide]
      exact (T.twoBlockLabel_eq_iff_isDeep_iff r i j s).mp hEq
  let L : Bool → List ℕ := fun t ↦ (List.range (ℓ + if t then 1 else 0)).reverse
  have h1 := T.letterMatrix_map_mul_of_eq_of_mul_letterMatrix_map f hh' s L (ψ s)
  have hL (ψ' : ℕ → Matrix (Fin k) (Fin k) S) (b : Fin k) :
      ((L (τ b)).map ψ').prod =
        ((List.range (ℓ + if T.IsDeep r (b, s) then 1 else 0)).map ψ').reverse.prod := by
    simp [L, τ, List.map_reverse]
  convert h1 using 2 <;>
    · ext b c
      simp only [substitutionLetterMatrix_apply, Matrix.of_apply, hL]

/-- **Levi conjugation of the substitution operator.** For a ring homomorphism `f : R →+* S` and
`h` in the two-block Levi subgroup at `r`, conjugating each factor `ψ s d` by the image of `h` under
`f ∘ T.ι s` conjugates `T.substitutionOperator r ℓ n ψ` by `(T.letterRep n h).map f`. -/
theorem substitutionOperator_conj (f : R →+* S) {r ℓ n : ℕ}
    {h : GL (Fin k) W} (hh : h ∈ leviSubgroup (twoBlockLabel r) W)
    (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    T.substitutionOperator r ℓ n (fun t d ↦
      let u := GeneralLinearGroup.map (f.comp (T.ι t)) h
      (u : Matrix (Fin k) (Fin k) S) * ψ t d * (↑u⁻¹ : Matrix (Fin k) (Fin k) S)) =
      (T.letterRep n h).map f * T.substitutionOperator r ℓ n ψ * (T.letterRep n h⁻¹).map f := by
  let := T.neZero
  have hmul :
      (T.letterRep n h).map f * T.substitutionOperator r ℓ n ψ =
        T.substitutionOperator r ℓ n (fun t d ↦
          let u := GeneralLinearGroup.map (f.comp (T.ι t)) h
          (u : Matrix (Fin k) (Fin k) S) * ψ t d * (↑u⁻¹ : Matrix (Fin k) (Fin k) S)) *
          (T.letterRep n h).map f := by
    simp only [← blockLetterRep_letterMatrix, blockLetterRep_map, substitutionOperator_def,
      ← blockLetterRep_mul]
    congr 1
    funext s
    exact T.letterMatrix_map_mul_substitutionLetterMatrix f hh s ψ
  rw [hmul, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul]
  simp

end Substitution

/-! ### Generic Frobenius factors and degree bounds -/

section DegreeBound

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k : ℕ}
  (T : FrobeniusCycle W R N)

/-- The generic matrix of the copy `s - d`, with entries `X (s - d, b, c) ^ T.P ^ d`. -/
def frobGenericMatrix (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) R) :=
  Matrix.of fun b c ↦ X (s - d, b, c) ^ T.P ^ d

/-- Entry formula for `T.frobGenericMatrix s d`. -/
@[simp]
theorem frobGenericMatrix_apply (s : ZMod N) (d : ℕ) (b c : Fin k) :
    T.frobGenericMatrix s d b c = X (s - d, b, c) ^ T.P ^ d :=
  (rfl)

/-- Every entry of `T.substitutionLetterMatrix r ℓ T.frobGenericMatrix s` has total degree at
most `k * (ℓ + 1) * T.P ^ ℓ`. -/
theorem totalDegree_substitutionLetterMatrix_frobGenericMatrix_le (r ℓ : ℕ) (s : ZMod N)
    (b c : Fin k) :
    (T.substitutionLetterMatrix r ℓ (T.frobGenericMatrix (k := k)) s b c).totalDegree ≤
      k * (ℓ + 1) * T.P ^ ℓ := by
  let m := ℓ + if T.IsDeep r (b, s) then 1 else 0
  let L := ((List.range m).map (T.frobGenericMatrix (k := k) s)).reverse
  have hL : ∀ M ∈ L, ∀ i j, (M i j).totalDegree ≤ T.P ^ ℓ := by
    intro M hM i j
    simp only [L, List.mem_reverse, List.mem_map, List.mem_range] at hM
    rcases hM with ⟨d, hd, rfl⟩
    have hd' : d ≤ ℓ := by dsimp only [m] at hd; split_ifs at hd <;> omega
    calc (T.frobGenericMatrix s d i j).totalDegree
        ≤ T.P ^ d * (X (s - d, i, j) : MvPolynomial _ R).totalDegree := by
          simpa [frobGenericMatrix_apply] using
            totalDegree_pow (X (s - d, i, j) : MvPolynomial _ R) _
      _ ≤ T.P ^ d * 1 := Nat.mul_le_mul_left _ (TauCeti.totalDegree_X_le _)
      _ = T.P ^ d := Nat.mul_one _
      _ ≤ T.P ^ ℓ := Nat.pow_le_pow_right T.P_pos hd'
  have hprod : ∀ i j, (L.prod i j).totalDegree ≤ (ℓ + 1) * T.P ^ ℓ := fun i j ↦
    (totalDegree_listProd_apply_le hL i j).trans <| Nat.mul_le_mul_right _ <| by
      simp only [L, List.length_reverse, List.length_map, List.length_range, m]
      split_ifs <;> omega
  rw [substitutionLetterMatrix_apply]
  dsimp only
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply]
    refine (totalDegree_adjugate_apply_le hprod c b).trans ?_
    rw [Fintype.card_fin, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le k 1)
  · simp only [↓reduceIte]
    exact (hprod b c).trans (by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Fin.pos b).ne'))

/-- Every entry of `T.substitutionOperator r ℓ n T.frobGenericMatrix` has total degree at most
`N * n * k * (ℓ + 1) * T.P ^ ℓ`. -/
theorem totalDegree_substitutionOperator_frobGenericMatrix_le (r ℓ n : ℕ)
    (α β : Exponent N k n) :
    (T.substitutionOperator r ℓ n (T.frobGenericMatrix (k := k)) α β).totalDegree ≤
      N * n * k * (ℓ + 1) * T.P ^ ℓ := by
  let := T.neZero
  rw [substitutionOperator_def]
  simpa only [Nat.mul_assoc] using totalDegree_blockLetterRep_le n
    (T.substitutionLetterMatrix r ℓ (T.frobGenericMatrix (k := k)))
    (T.totalDegree_substitutionLetterMatrix_frobGenericMatrix_le r ℓ) α β

/-- Every monomial `ν` occurring in an entry of `T.substitutionOperator r ℓ n T.frobGenericMatrix`
has degree at most `N * n * k * (ℓ + 2) * T.P ^ ℓ` in the variables of each copy `j`. -/
theorem sum_le_of_coeff_substitutionOperator_frobGenericMatrix_ne_zero {r ℓ n : ℕ}
    {α β : Exponent N k n} {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (hν : (T.substitutionOperator r ℓ n (T.frobGenericMatrix (k := k)) α β).coeff ν ≠ 0)
    (j : ZMod N) :
    ∑ p : Fin k × Fin k, ν (j, p) ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by
  let := T.neZero
  have hle : ∑ p : Fin k × Fin k, ν (j, p) ≤ ν.degree := by
    simpa only [Finsupp.degree_eq_sum, Finsupp.comapDomain_apply] using
      Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd (x := ν)
        (Prod.mk_right_injective j).injOn
  have htd : ν.degree ≤
      (T.substitutionOperator r ℓ n (T.frobGenericMatrix (k := k)) α β).totalDegree :=
    le_totalDegree (mem_support_iff.mpr hν)
  calc ∑ p : Fin k × Fin k, ν (j, p)
      ≤ N * n * k * (ℓ + 1) * T.P ^ ℓ :=
        (hle.trans htd).trans (T.totalDegree_substitutionOperator_frobGenericMatrix_le r ℓ n α β)
    _ ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by gcongr; omega

end DegreeBound

end TauCeti.FrobeniusCycle
