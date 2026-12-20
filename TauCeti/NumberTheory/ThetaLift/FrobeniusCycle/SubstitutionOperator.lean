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

## Main definitions

* `TauCeti.FrobeniusCycle.blockLetterRep`: the matrix on forms of degree `n` in each letter of
  acting by a family of `k × k` matrices `M : ZMod N → Matrix (Fin k) (Fin k) S`, one per letter.
* `TauCeti.FrobeniusCycle.substitutionLetterMatrix`: the letter matrix of `ψ` at `(r, ℓ, s)`.
* `TauCeti.FrobeniusCycle.substitutionOperator`: the operator `𝒯_{r,ℓ,n}(ψ)` on forms of degree
  `n` in each letter.
* `TauCeti.FrobeniusCycle.frobGenericMatrix`: the generic matrix `X_{s-d}^{∘ P^d}` of entrywise
  Frobenius powers.

## Main results

* `TauCeti.FrobeniusCycle.blockLetterRep_one`, `TauCeti.FrobeniusCycle.blockLetterRep_mul`,
  `TauCeti.FrobeniusCycle.blockLetterRep_map`,
  `TauCeti.FrobeniusCycle.blockLetterRep_letterMatrix`,
  `TauCeti.FrobeniusCycle.totalDegree_blockLetterRep_le`: monoid, base-change, compatibility,
  and degree-bound properties of `blockLetterRep`.
* `TauCeti.FrobeniusCycle.substitutionOperator_one`,
  `TauCeti.FrobeniusCycle.substitutionOperator_map`: identity and base-change properties.
* `TauCeti.FrobeniusCycle.substitutionOperator_conj`: conjugating each factor `ψ s d` by a
  two-block Levi element `h` through `T.ι s` conjugates `T.substitutionOperator r ℓ n ψ` by
  `T.letterRep n h`.
* `TauCeti.FrobeniusCycle.totalDegree_substitutionOperator_frobGenericMatrix_le` and
  `TauCeti.FrobeniusCycle.copyDegree_le_of_coeff_substitutionOperator`: every monomial occurring in
  an entry of `T.substitutionOperator r ℓ n T.frobGenericMatrix` has total degree at most
  `N * n * k * (ℓ + 1) * T.P ^ ℓ` (hence degree at most `N * n * k * (ℓ + 2) * T.P ^ ℓ` in each
  copy).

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

/-! ### Letterwise matrix action on forms -/

section BlockLetterRep

variable {N k : ℕ} [NeZero N] {S : Type*} [CommSemiring S]

/-- The matrix on forms of degree `n` in each letter of acting by a family of `k × k` matrices
`M : ZMod N → Matrix (Fin k) (Fin k) S`, one for each letter. Its `(α, β)` entry is the
coefficient of `x ^ α` in the image of `x ^ β` under `polynomialAction (blockDiagonal M)`. -/
def blockLetterRep (n : ℕ) (M : ZMod N → Matrix (Fin k) (Fin k) S) :
    Matrix (Exponent N k n) (Exponent N k n) S :=
  Matrix.of fun α β ↦ (polynomialAction (blockDiagonal M) (monomial β.val 1)).coeff α.val

/-- The `(α, β)` entry of `blockLetterRep n M` is the coefficient of `x ^ α` in the image of
`x ^ β`. -/
@[simp]
theorem blockLetterRep_apply (n : ℕ) (M : ZMod N → Matrix (Fin k) (Fin k) S)
    (α β : Exponent N k n) :
    blockLetterRep n M α β =
      (polynomialAction (blockDiagonal M) (monomial β.val 1)).coeff α.val :=
  (rfl)

/-- The identity family acts as the identity matrix on forms. -/
@[simp]
theorem blockLetterRep_one (n : ℕ) :
    blockLetterRep n (fun _ : ZMod N ↦ (1 : Matrix (Fin k) (Fin k) S)) = 1 := by
  classical
  ext α β
  rw [blockLetterRep_apply, ← Pi.one_def, blockDiagonal_one, polynomialAction_one]
  simp [coeff_monomial, Matrix.one_apply, Subtype.val_inj]

/-- `blockLetterRep` turns letterwise matrix multiplication into matrix multiplication on forms. -/
theorem blockLetterRep_mul (n : ℕ) (M M' : ZMod N → Matrix (Fin k) (Fin k) S) :
    blockLetterRep n (fun s ↦ M s * M' s) = blockLetterRep n M * blockLetterRep n M' := by
  classical
  have hX (x : Fin k × ZMod N) :
      IsWeightedHomogeneous letterDegree (polynomialAction (blockDiagonal M') (X x))
        (letterDegree x) := by
    rw [polynomialAction_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun y _ ↦ ?_
    by_cases hy : y.2 = x.2
    · have hld : letterDegree y = letterDegree x := by
        have h1 := weight_letterDegree (Finsupp.single y 1)
        have h2 := weight_letterDegree (Finsupp.single x 1)
        simp only [Finsupp.weight_single, one_smul] at h1 h2
        rw [h1, h2]
        ext s
        by_cases hs : s = x.2 <;> simp [Finsupp.single_apply, Prod.ext_iff, hy, hs]
      rw [← hld]; exact (isWeightedHomogeneous_X S letterDegree y).C_mul _
    · simp only [blockDiagonal_apply, hy, ↓reduceIte, map_zero, zero_mul]
      exact isWeightedHomogeneous_zero S _ _
  have hmon (β : Fin k × ZMod N →₀ ℕ) :
      IsWeightedHomogeneous letterDegree (polynomialAction (blockDiagonal M') (monomial β 1))
        (Finsupp.weight letterDegree β) := by
    induction β using Finsupp.induction with
    | zero => simpa using isWeightedHomogeneous_one S letterDegree
    | single_add x m β _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
      exact ((hX x).pow m).mul ih
  ext α γ
  rw [blockLetterRep_apply, blockDiagonal_mul, polynomialAction_mul_apply, Matrix.mul_apply]
  set p := polynomialAction (blockDiagonal M') (monomial γ.val 1)
  have hp_eq : p = ∑ β : Exponent N k n, p.coeff β.val • monomial β.val (1 : S) := by
    conv_lhs => rw [p.as_sum]
    rw [Finset.sum_subset (s₂ := Finset.univ.image (fun β : Exponent N k n ↦ β.val))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
    · intro δ hδ
      have hdeg := hmon γ.val (mem_support_iff.mp hδ)
      rw [weight_letterDegree, weight_letterDegree] at hdeg
      exact Finset.mem_image.mpr ⟨⟨δ, fun s ↦ (congrFun hdeg s).trans (γ.property s)⟩,
        Finset.mem_univ _, rfl⟩
    · intro δ _ hδ
      rw [notMem_support_iff.mp hδ, map_zero]
  rw [hp_eq, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, smul_eq_C_mul, coeff_C_mul, mul_comm, blockLetterRep_apply, blockLetterRep_apply]

/-- Applying a ring homomorphism commutes with `blockLetterRep`. -/
theorem blockLetterRep_map {S' : Type*} [CommSemiring S'] (f : S →+* S') (n : ℕ)
    (M : ZMod N → Matrix (Fin k) (Fin k) S) :
    (blockLetterRep n M).map f = blockLetterRep n (fun s ↦ (M s).map f) := by
  ext α β
  have hbd : (blockDiagonal M).map f = blockDiagonal (fun s ↦ (M s).map f) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases hst : s = t <;> simp [blockDiagonal_apply, hst]
  rw [Matrix.map_apply, blockLetterRep_apply, blockLetterRep_apply, ← coeff_map,
    map_polynomialAction, map_monomial, map_one, hbd]

/-- If every entry of each `M s` is a polynomial of total degree at most `D`, then every entry of
`blockLetterRep n M` has total degree at most `N * n * D`. -/
theorem totalDegree_blockLetterRep_le {σ : Type*} {D : ℕ} (n : ℕ)
    (M : ZMod N → Matrix (Fin k) (Fin k) (MvPolynomial σ S))
    (hM : ∀ s b c, (M s b c).totalDegree ≤ D) (α β : Exponent N k n) :
    (blockLetterRep n M α β).totalDegree ≤ N * n * D := by
  have haux (γ : Fin k × ZMod N →₀ ℕ) :
      ∀ δ, ((polynomialAction (blockDiagonal M) (monomial γ 1)).coeff δ).totalDegree ≤
        γ.sum (fun _ e ↦ e) * D := by
    induction γ using Finsupp.induction with
    | zero => intro δ; by_cases hδ : δ = 0 <;> simp [hδ, coeff_one]
    | single_add x e γ _ _ ih =>
      intro δ
      rw [monomial_single_add, map_mul, map_pow,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Nat.add_mul]
      have hX (η : Fin k × ZMod N →₀ ℕ) :
          ((polynomialAction (blockDiagonal M) (X x)).coeff η).totalDegree ≤ D := by
        rw [polynomialAction_X, coeff_sum]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun y _ ↦ ?_)
        rw [coeff_C_mul, X, coeff_monomial]
        split_ifs
        · rcases y with ⟨yb, ys⟩; rcases x with ⟨xb, xs⟩
          by_cases hy : ys = xs
          · subst hy; simpa [blockDiagonal_apply] using hM ys yb xb
          · simp [blockDiagonal_apply, hy]
        · simp
      have hpow : ∀ m : ℕ, ∀ η,
          ((polynomialAction (blockDiagonal M) (X x) ^ m).coeff η).totalDegree ≤ m * D := by
        intro m
        induction m with
        | zero => intro η; by_cases hη : η = 0 <;> simp [hη, coeff_one]
        | succ m ihm =>
          intro η
          rw [pow_succ, coeff_mul, Nat.succ_mul]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ ↦ ?_)
          exact (totalDegree_mul _ _).trans (Nat.add_le_add (ihm p.1) (hX p.2))
      rw [coeff_mul]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ ↦ ?_)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hpow e p.1) (ih p.2))
  have hsum : β.val.sum (fun _ e ↦ e) = N * n := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
    simp [β.property, ZMod.card]
  simpa only [blockLetterRep_apply, hsum] using haux β.val α.val

end BlockLetterRep

/-! ### The substitution operator and Levi conjugation -/

section Substitution

variable {W R S : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing S]
  {N k : ℕ} (T : FrobeniusCycle W R N)

/-- `blockLetterRep` of the letter matrices of `g` is `T.letterRep n g`. -/
@[simp]
theorem blockLetterRep_letterMatrix (n : ℕ) (g : GL (Fin k) W) :
    letI := T.neZero
    blockLetterRep n (fun s ↦ T.letterMatrix s g) = T.letterRep n g := by
  let := T.neZero
  ext α β
  rw [blockLetterRep_apply, T.letterRep_apply, T.twistedAction_apply]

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
  have hletter (s : ZMod N) :
      T.substitutionLetterMatrix (k := k) (S := S) r ℓ (fun _ _ ↦ 1) s = 1 := by
    ext b c
    have hone (m : ℕ) : (((List.range m).map fun _ ↦ (1 : Matrix (Fin k) (Fin k) S)).reverse).prod =
        1 := by
      simp [List.prod_eq_one]
    simp only [substitutionLetterMatrix_apply, hone]
    split_ifs <;> simp [Matrix.adjugate_one, Matrix.one_apply, eq_comm]
  rw [substitutionOperator_def, funext hletter, blockLetterRep_one]

/-- Applying a ring homomorphism commutes with `substitutionOperator`. -/
theorem substitutionOperator_map {S' : Type*} [CommRing S'] (f : S →+* S') (r ℓ n : ℕ)
    (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) S) :
    (T.substitutionOperator r ℓ n ψ).map f =
      T.substitutionOperator r ℓ n (fun s d ↦ (ψ s d).map f) := by
  let := T.neZero
  rw [substitutionOperator_def, blockLetterRep_map, substitutionOperator_def]
  congr 1
  funext s
  ext b c
  have hprod (m : ℕ) :
      (((List.range m).map (ψ s)).reverse.prod).map f =
        ((List.range m).map fun d ↦ (ψ s d).map f).reverse.prod := by
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_reverse, List.map_map]
    rfl
  simp only [Matrix.map_apply, substitutionLetterMatrix_apply]
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply]
    rw [← Matrix.map_apply (f := f), ← RingHom.mapMatrix_apply, f.map_adjugate,
      RingHom.mapMatrix_apply, hprod]
  · simp only [↓reduceIte]
    rw [← Matrix.map_apply (f := f), hprod]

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

/-- **Levi conjugation of the substitution operator.** For `h` in the two-block Levi subgroup at
`r`, conjugating each factor `ψ s d` by `ι_s(h)` conjugates `𝒯_{r,ℓ,n}(ψ)` by `ρ_n(h)`. -/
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
  rw [hmul, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.mul_one]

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
  have hlist : ∀ L' : List (Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) R)),
      (∀ M ∈ L', ∀ i j, (M i j).totalDegree ≤ T.P ^ ℓ) →
      ∀ i j, (L'.prod i j).totalDegree ≤ L'.length * T.P ^ ℓ := by
    intro L'
    induction L' with
    | nil => intro _ i j; by_cases hij : i = j <;> simp [hij]
    | cons M L' ih =>
      intro hM i j
      rw [List.prod_cons, Matrix.mul_apply, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ ↦ ?_)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hM M (List.mem_cons_self ..) i x)
        (ih (fun M' hM' ↦ hM M' (List.mem_cons_of_mem _ hM')) x j))
  have hprod : ∀ i j, (L.prod i j).totalDegree ≤ (ℓ + 1) * T.P ^ ℓ := fun i j ↦
    (hlist L hL i j).trans <| Nat.mul_le_mul_right _ <| by
      simp only [L, List.length_reverse, List.length_map, List.length_range, m]
      split_ifs <;> omega
  rw [substitutionLetterMatrix_apply]
  dsimp only
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply, Matrix.adjugate_apply]
    have hupd :
        ∀ i j, (L.prod.updateRow b (Pi.single c 1) i j).totalDegree ≤ (ℓ + 1) * T.P ^ ℓ := by
      intro i j
      by_cases hi : i = b
      · subst hi; rw [Matrix.updateRow_self]; by_cases hj : j = c <;> simp [hj]
      · rw [Matrix.updateRow_ne hi]; exact hprod i j
    simpa only [Fintype.card_fin, Nat.mul_assoc] using totalDegree_det_le hupd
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
theorem copyDegree_le_of_coeff_substitutionOperator {r ℓ n : ℕ} {α β : Exponent N k n}
    {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (hν : (T.substitutionOperator r ℓ n (T.frobGenericMatrix (k := k)) α β).coeff ν ≠ 0)
    (j : ZMod N) :
    ∑ p : Fin k × Fin k, ν (j, p) ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by
  let := T.neZero
  have hle : ∑ p : Fin k × Fin k, ν (j, p) ≤ ν.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hprod : ∑ x : ZMod N × Fin k × Fin k, ν x = ∑ i : ZMod N, ∑ p : Fin k × Fin k, ν (i, p) :=
      Fintype.sum_prod_type _
    rw [hprod]
    exact Finset.single_le_sum (f := fun i ↦ ∑ p : Fin k × Fin k, ν (i, p))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have htd : ν.sum (fun _ e ↦ e) ≤
      (T.substitutionOperator r ℓ n (T.frobGenericMatrix (k := k)) α β).totalDegree :=
    le_totalDegree (mem_support_iff.mpr hν)
  calc ∑ p : Fin k × Fin k, ν (j, p)
      ≤ N * n * k * (ℓ + 1) * T.P ^ ℓ :=
        (hle.trans htd).trans (T.totalDegree_substitutionOperator_frobGenericMatrix_le r ℓ n α β)
    _ ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by gcongr; omega

end DegreeBound

end TauCeti.FrobeniusCycle
