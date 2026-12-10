/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.PolynomialLattice.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Strict-ball point counts, adjoint minima, and shrinking for polynomial lattices

Over a finite or general base field `k`, let `A = k[T]` and `K_∞ = RatFunc.CompletionAtInfty k`.
Building on the orthogonal factorization and successive minima of polynomial lattices from
`TauCeti.NumberTheory.CircleMethod.PolynomialLattice.Basic`, this file proves:

* **Finiteness and exact strict-ball point counts.** Over a finite field `𝔽_q`, every ball meets
  a polynomial lattice `Λ_M` in a finite set (`TauCeti.finite_coefficientLattice_inftyVecVal_lt`),
  and for every integer `s`,
  `#{v ∈ Λ_M : |v| < exp (-s)} = ∏ i, q ^ (-s - log R̂_i).toNat`
  (`TauCeti.card_coefficientLattice_inftyVecVal_lt_exp_neg`).
* **Adjoint minima reciprocity.** The successive minima of the dual lattice `Λ_M* = M⁻ᵀ · A^N`
  satisfy `R̂_i(Λ_M*) = R̂_{N - 1 - i}(Λ_M)⁻¹`
  (`TauCeti.successiveMinimum_adjointCoefficientLattice`).
* **Shrinking for symmetric lattices.** For a symmetric `n × n` matrix `γ` over `K_∞` and
  integers `a, c`, put `N_{γ, a, c} = #{x ∈ 𝔽_q[T]^n : |x| < exp a, ‖γ x‖ < exp (-c)}`
  (`TauCeti.symmLatticeCount`). Whenever `c ≥ 0` and `s : ℕ`,
  `N_{γ, a, c} ≤ q ^ (n * s + n * ⌊(a - c) / 2⌋₊) * N_{γ, a - s, c + s}`
  (`TauCeti.symmLatticeCount_le_mul_symmLatticeCount`).

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §6, Lemma 6.4 and its proof (pp. 937–938), and Lemma 3.3.5 of Lee's thesis
  cited therein.
-/

public section

open Matrix Matrix.GeneralLinearGroup RatFunc.CompletionAtInfty
open scoped Polynomial WithZero

namespace TauCeti

section BallCounts

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

private noncomputable def polyBallEquivFin [DecidableEq k] (m : ℕ) :
    {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp (m : ℤ)} ≃
      (Fin m → k) where
  toFun p := Polynomial.toFn m p.val
  invFun v := ⟨Polynomial.ofFn m v, by
    rw [valuation_algebraMap_polynomial_lt_exp_iff]
    exact Polynomial.ofFn_degree_lt v⟩
  left_inv p := Subtype.ext <| by
    rcases eq_or_ne p.val 0 with h0 | hp0
    · change Polynomial.ofFn m (Polynomial.toFn m p.val) = p.val
      rw [h0, Polynomial.toFn_zero, Polynomial.ofFn_zero]
    · have hdeg := valuation_algebraMap_polynomial_lt_exp_iff.mp p.property
      exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hdeg)
  right_inv v := Polynomial.toFn_comp_ofFn_eq_id m v

private theorem finite_polynomial_valuation_lt_exp [Finite k] (m : ℤ) :
    Finite {p : k[X] //
      Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} := by
  classical
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact Finite.of_equiv (Fin n → k) (polyBallEquivFin n).symm
  · have huniv : Subsingleton {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have hle : WithZero.exp m ≤ (1 : ℤᵐ⁰) := by
        simpa [← WithZero.exp_zero, WithZero.exp_le_exp] using le_of_not_ge hm
      rw [valuation_algebraMap_polynomial_lt_one_iff.mp (a.property.trans_le hle),
        valuation_algebraMap_polynomial_lt_one_iff.mp (b.property.trans_le hle)]
    exact Finite.of_subsingleton

private theorem card_polynomial_valuation_lt_exp (m : ℤ) :
    Nat.card {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} =
      Nat.card k ^ m.toNat := by
  classical
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.toNat_natCast, Nat.card_congr (polyBallEquivFin n), Nat.card_fun, Nat.card_fin]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hm), pow_zero]
    have huniv : Subsingleton {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have hle : WithZero.exp m ≤ (1 : ℤᵐ⁰) := by
        simpa [← WithZero.exp_zero, WithZero.exp_le_exp] using le_of_not_ge hm
      rw [valuation_algebraMap_polynomial_lt_one_iff.mp (a.property.trans_le hle),
        valuation_algebraMap_polynomial_lt_one_iff.mp (b.property.trans_le hle)]
    exact @Nat.card_unique _ ⟨⟨(0 : k[X]), by simp [WithZero.exp_pos]⟩⟩ huniv

private theorem factorization_mulVec_ball_iff
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (c : Fin N → k[X]) (s : ℤ) :
    inftyVecVal (((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U *
        diagGL (fun j => unitX k ^ e j) : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ (algebraMap k[X] _ ∘ c)) <
      WithZero.exp (-s) ↔
      ∀ i, Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c i)) <
        WithZero.exp (-s - e i) := by
  rw [inftyVecVal_map_mulVec_of_factorization, Finset.sup_lt_iff (α := ℤᵐ⁰) WithZero.exp_pos]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have hi := mul_lt_mul_of_pos_left (h i (Finset.mem_univ i)) (WithZero.exp_pos (a := -e i))
    rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
      ← WithZero.exp_add, neg_add_eq_sub] at hi
  · have hi := mul_lt_mul_of_pos_left (h i) (WithZero.exp_pos (a := e i))
    rwa [← WithZero.exp_add, add_sub_cancel] at hi

private theorem mulVec_algebraMap_injective
    (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    Function.Injective fun c : Fin N → k[X] =>
      (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ (algebraMap k[X] _ ∘ c) := by
  intro c₁ c₂ h
  have hinv := congrArg ((↑D⁻¹ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at hinv
  funext i
  exact algebraMap_polynomial_injective (congrFun hinv i)

private noncomputable def latticeBallEquivProd
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (s : ℤ) :
    (∀ i : Fin N, {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp (-s - e i)}) ≃
      {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} :=
  let D : GL (Fin N) (RatFunc.CompletionAtInfty k) :=
    GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)
  have hmem (v : Fin N → RatFunc.CompletionAtInfty k) :
      v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ↔
        ∃ c : Fin N → k[X],
          (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
            (algebraMap k[X] _ ∘ c) = v := by
    rw [hM, coefficientLattice_mul_map, mem_coefficientLattice_iff]
  { toFun := fun c =>
      ⟨(D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
          (algebraMap k[X] _ ∘ fun i => (c i).val),
        ⟨(hmem _).mpr ⟨fun i => (c i).val, rfl⟩,
          (factorization_mulVec_ball_iff (fun i => (c i).val) s).mpr fun i => (c i).property⟩⟩
    invFun := fun v => fun i =>
      ⟨((hmem v.val).mp v.property.1).choose i, by
        have hv_eq := ((hmem v.val).mp v.property.1).choose_spec
        have hv_lt : inftyVecVal
            ((D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
              (algebraMap k[X] _ ∘ ((hmem v.val).mp v.property.1).choose)) <
            WithZero.exp (-s) := by
          rw [hv_eq]
          exact v.property.2
        exact (factorization_mulVec_ball_iff _ s).mp hv_lt i⟩
    left_inv := fun c => by
      funext i
      apply Subtype.ext
      have hspec : (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
          (algebraMap k[X] _ ∘
            ((hmem ((D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
              (algebraMap k[X] _ ∘ fun j => (c j).val))).mp
              ((hmem _).mpr ⟨fun j => (c j).val, rfl⟩)).choose) =
          (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
            (algebraMap k[X] _ ∘ fun j => (c j).val) :=
        ((hmem _).mp ((hmem _).mpr ⟨fun j => (c j).val, rfl⟩)).choose_spec
      exact congrFun (mulVec_algebraMap_injective D hspec) i
    right_inv := fun v => Subtype.ext
      ((hmem v.val).mp v.property.1).choose_spec }

/-- Over a finite field, every open ball `{v | inftyVecVal v < r}` meets `Λ_M` in a finite
set. -/
theorem finite_coefficientLattice_inftyVecVal_lt [Finite k]
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (r : ℤᵐ⁰) :
    Set.Finite {v : Fin N → RatFunc.CompletionAtInfty k |
      v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧ inftyVecVal v < r} := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_eq : r = WithZero.exp (-(-WithZero.log r)) := by
      rw [neg_neg, WithZero.exp_log hr]
    rw [hr_eq]
    obtain ⟨U, e, γ, _, hM⟩ := exists_orthogonal_factorization M
    exact Set.finite_coe_iff.mp (@Finite.of_equiv _ _
      (@Pi.finite _ _ _ (fun i => finite_polynomial_valuation_lt_exp (-(-WithZero.log r) - e i)))
      (latticeBallEquivProd hM (-WithZero.log r)))

/-- **Strict-ball point count from a factorization.** For any factorization
`M = U · diag(T^e) · γ` and integer `s`,
`Nat.card {v ∈ Λ_M | |v| < exp (-s)} = ∏ i, Nat.card k ^ (-s - e i).toNat`. -/
theorem card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (s : ℤ) :
    Nat.card {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} =
      ∏ i : Fin N, Nat.card k ^ (-s - e i).toNat := by
  rw [Nat.card_congr (latticeBallEquivProd hM s).symm, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_polynomial_valuation_lt_exp (-s - e i)

/-- **Strict-ball point count (Lee's thesis, Lemma 3.3.5; Browning–Sawin, Lemma 6.4).**
For every integer `s`,
`Nat.card {v ∈ Λ_M | |v| < exp (-s)} = ∏ i, Nat.card k ^ (-s - log R̂_i(Λ_M)).toNat`. -/
theorem card_coefficientLattice_inftyVecVal_lt_exp_neg
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (s : ℤ) :
    Nat.card {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} =
      ∏ i : Fin N, Nat.card k ^
        (-s - WithZero.log (successiveMinimum (coefficientLattice (R := k[X]) M) i)).toNat := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM s]
  exact Finset.prod_congr rfl fun i _ => by
    rw [successiveMinimum_eq_exp_of_factorization he hM i, WithZero.log_exp]

end BallCounts

section AdjointMinima

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

private theorem inverseTranspose_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ) :
    M.inverseTranspose =
      GeneralLinearGroup.map (algebraMap _ _) (U.inverseTranspose * permutationGL Fin.revPerm) *
        diagGL (fun j => unitX k ^ (-e (Fin.rev j))) *
        GeneralLinearGroup.map (algebraMap k[X] _)
          ((permutationGL Fin.revPerm)⁻¹ * γ.inverseTranspose) := by
  have hconj : diagGL (fun j => (unitX k ^ e j)⁻¹) =
      permutationGL Fin.revPerm * diagGL (fun j => unitX k ^ (-e (Fin.rev j))) *
        (permutationGL Fin.revPerm)⁻¹ := by
    rw [permutationGL_mul_diagGL_mul_inv]
    congr 1
    funext j
    simp [Fin.revPerm_symm, Fin.revPerm_apply, _root_.zpow_neg]
  have hinvU : (GeneralLinearGroup.map (algebraMap
        (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
        (RatFunc.CompletionAtInfty k)) U).inverseTranspose =
      GeneralLinearGroup.map (algebraMap _ _) U.inverseTranspose := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv, Matrix.transpose_map]
  have hinvγ : (GeneralLinearGroup.map (algebraMap k[X]
        (RatFunc.CompletionAtInfty k)) γ).inverseTranspose =
      GeneralLinearGroup.map (algebraMap k[X] _) γ.inverseTranspose := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv, Matrix.transpose_map]
  calc M.inverseTranspose
      = GeneralLinearGroup.map (algebraMap _ _) U.inverseTranspose *
          diagGL (fun j => (unitX k ^ e j)⁻¹) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ.inverseTranspose := by
        rw [hM, map_mul, map_mul, hinvU, hinvγ, inverseTranspose_diagGL]
    _ = GeneralLinearGroup.map (algebraMap _ _) U.inverseTranspose *
          (permutationGL Fin.revPerm * diagGL (fun j => unitX k ^ (-e (Fin.rev j))) *
            (permutationGL Fin.revPerm)⁻¹) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ.inverseTranspose := by
        rw [hconj]
    _ = GeneralLinearGroup.map (algebraMap _ _) (U.inverseTranspose * permutationGL Fin.revPerm) *
          diagGL (fun j => unitX k ^ (-e (Fin.rev j))) *
          GeneralLinearGroup.map (algebraMap k[X] _)
            ((permutationGL Fin.revPerm)⁻¹ * γ.inverseTranspose) := by
        rw [map_mul, map_mul, map_inv, map_permutationGL, map_permutationGL]
        simp only [mul_assoc]

/-- **Adjoint minima reciprocity.** The `i`-th successive minimum of the adjoint lattice
`Λ_M* = M⁻ᵀ · A^N` equals `R̂_{N - 1 - i}(Λ_M)⁻¹`. -/
theorem successiveMinimum_adjointCoefficientLattice
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      (successiveMinimum (coefficientLattice (R := k[X]) M) (Fin.rev i))⁻¹ := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have he' : Monotone (fun j => -e (Fin.rev j)) :=
    fun a b hab => neg_le_neg (he (Fin.rev_le_rev.mpr hab))
  rw [← coefficientLattice_inverseTranspose,
    successiveMinimum_eq_exp_of_factorization he' (inverseTranspose_factorization hM) i,
    successiveMinimum_eq_exp_of_factorization he hM (Fin.rev i), WithZero.exp_neg]

end AdjointMinima

section SymmetricLatticeShrinking

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {n : ℕ}

/-- For a matrix `γ` over `RatFunc.CompletionAtInfty k` and integers `a, c`,
`symmLatticeCount γ a c` is `#{x ∈ k[T]^n : |x| < exp a, ‖γ x‖ < exp (-c)}`. -/
noncomputable def symmLatticeCount (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))
    (a c : ℤ) : ℕ :=
  Nat.card {x : Fin n → k[X] //
    inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
    inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) < WithZero.exp (-c)}

/-- When `a ≤ 0`, only `x = 0` satisfies `|x| < exp a`, so `symmLatticeCount γ a c = 1`. -/
theorem symmLatticeCount_eq_one_of_le_zero
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) {a : ℤ} (ha : a ≤ 0) (c : ℤ) :
    symmLatticeCount γ a c = 1 := by
  have huniv : Subsingleton {x : Fin n → k[X] //
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
      inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
        WithZero.exp (-c)} := by
    refine ⟨fun x y => Subtype.ext (funext fun i => ?_)⟩
    have hle : WithZero.exp a ≤ (1 : ℤᵐ⁰) := by
      simpa [← WithZero.exp_zero, WithZero.exp_le_exp] using ha
    have hx : Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (x.val i)) < 1 :=
      (inftyVecVal_lt_exp_iff.mp x.property.1 i).trans_le hle
    have hy : Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (y.val i)) < 1 :=
      (inftyVecVal_lt_exp_iff.mp y.property.1 i).trans_le hle
    rw [valuation_algebraMap_polynomial_lt_one_iff.mp hx,
      valuation_algebraMap_polynomial_lt_one_iff.mp hy]
  have h0_mem : (0 : Fin n → k[X]) ∈ {x : Fin n → k[X] |
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
      inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
        WithZero.exp (-c)} := by
    have hcomp0 : (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ (0 : Fin n → k[X])) = 0 := by
      funext i
      simp
    refine ⟨?_, ?_⟩
    · rw [hcomp0, inftyVecVal_zero]
      exact WithZero.exp_pos
    · rw [hcomp0, Matrix.mulVec_zero, inftyNegVecVal_zero]
      exact WithZero.exp_pos
  exact @Nat.card_unique _ ⟨⟨0, h0_mem⟩⟩ huniv

private noncomputable def blockMatrix
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    GL (Fin (n + n)) (RatFunc.CompletionAtInfty k) :=
  let tNegA : RatFunc.CompletionAtInfty k := (unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ)
  let tA : RatFunc.CompletionAtInfty k := (unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ)
  let tC : RatFunc.CompletionAtInfty k := (unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ)
  let tNegC : RatFunc.CompletionAtInfty k := (unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ)
  let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (RatFunc.CompletionAtInfty k) :=
    Matrix.fromBlocks (tNegA • (1 : Matrix (Fin n) (Fin n) _)) 0 (tC • γ) (tC • 1)
  let N₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (RatFunc.CompletionAtInfty k) :=
    Matrix.fromBlocks (tA • (1 : Matrix (Fin n) (Fin n) _)) 0 ((-tA) • γ) (tNegC • 1)
  have hta1 : tNegA * tA = 1 := by
    simp only [tNegA, tA, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one]
  have hta2 : tA * tNegA = 1 := by rw [mul_comm, hta1]
  have htc1 : tC * tNegC = 1 := by
    simp only [tC, tNegC, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one]
  have htc2 : tNegC * tC = 1 := by rw [mul_comm, htc1]
  have hMN : M₀ * N₀ = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add, hta2, htc2, one_smul,
      smul_neg, neg_smul, mul_comm tC tA, add_neg_cancel]
  have hNM : N₀ * M₀ = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add, hta1, htc1, one_smul,
      smul_neg, neg_smul, neg_add_cancel]
  { val := Matrix.reindex finSumFinEquiv finSumFinEquiv M₀
    inv := Matrix.reindex finSumFinEquiv finSumFinEquiv N₀
    val_inv := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hMN,
        Matrix.submatrix_one_equiv]
    inv_val := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hNM,
        Matrix.submatrix_one_equiv] }

private def symplecticJ (R : Type*) [CommRing R] (n : ℕ) : GL (Fin (n + n)) R :=
  { val := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) (-1) 1 0)
    inv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0)
    val_inv := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp
    inv_val := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp }

private theorem map_symplecticJ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    GeneralLinearGroup.map f (symplecticJ R n) = symplecticJ S n := by
  apply Units.ext
  ext i j
  simp only [GeneralLinearGroup.map_apply, symplecticJ, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.fromBlocks]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [Matrix.one_apply, apply_ite f]

private theorem symplecticJ_fromBlocks_mul
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))
        (-1 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) 1 0 *
      Matrix.fromBlocks
        (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
        0
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1) *
      Matrix.fromBlocks 0 1 (-1) 0 =
    Matrix.fromBlocks
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
      (-(((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ))
      0
      (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private theorem coe_blockMatrix
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    ((blockMatrix γ a c : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))
          0
          (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
          (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))) := rfl

private theorem coe_blockMatrix_inv
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    (((blockMatrix γ a c)⁻¹ : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))
          0
          ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
          (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))) := rfl

private theorem coe_symplecticJ (R : Type*) [CommRing R] (n : ℕ) :
    ((symplecticJ R n : GL (Fin (n + n)) R) : Matrix (Fin (n + n)) (Fin (n + n)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (-1) 1 0) := rfl

private theorem coe_symplecticJ_inv (R : Type*) [CommRing R] (n : ℕ) :
    (((symplecticJ R n)⁻¹ : GL (Fin (n + n)) R) : Matrix (Fin (n + n)) (Fin (n + n)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 (-1) 0) := rfl

private theorem inverseTranspose_blockMatrix
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm) (a c : ℤ) :
    (blockMatrix γ a c).inverseTranspose =
      GeneralLinearGroup.scalar (Fin (n + n)) (unitX k ^ (a - c)) *
        GeneralLinearGroup.map (algebraMap _ _)
          (symplecticJ (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
            n) *
        blockMatrix γ a c *
        GeneralLinearGroup.map (algebraMap k[X] _) (symplecticJ k[X] n)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, map_symplecticJ, map_inv, map_symplecticJ,
    GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    scalar_apply, ← Matrix.smul_one_eq_diagonal,
    coe_blockMatrix_inv, coe_blockMatrix, coe_symplecticJ, coe_symplecticJ_inv]
  have hL : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (1 : Matrix (Fin n) (Fin n) _))
        0
        ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
        (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (1 : Matrix (Fin n) (Fin n) _))))ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
          ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
          0
          (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) :
            RatFunc.CompletionAtInfty k) • 1)) := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv _ᵀ = _
    congr 1
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, hγ.eq]
  rw [hL]
  simp only [mul_assoc, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← mul_assoc (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) _) (-1) 1 0),
    symplecticJ_fromBlocks_mul, ← Matrix.reindex_apply, Matrix.smul_mul, Matrix.one_mul]
  have hx1 : (unitX k ^ (a - c) : (RatFunc.CompletionAtInfty k)ˣ) * unitX k ^ c =
      unitX k ^ a := by rw [← _root_.zpow_add, sub_add_cancel]
  have hx2 : (unitX k ^ (a - c) : (RatFunc.CompletionAtInfty k)ˣ) * unitX k ^ (-a) =
      unitX k ^ (-c) := by rw [← _root_.zpow_add]; congr 1; omega
  ext i j
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
  rcases finSumFinEquiv.symm i with p | p <;> rcases finSumFinEquiv.symm j with q | q <;>
    simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      neg_mul, mul_neg, mul_zero, ← mul_assoc, ← Units.val_mul, hx1, hx2]

private theorem blockMatrix_exponent_add_rev
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm) (a c : ℤ)
    {U : GL (Fin (n + n)) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin (n + n) → ℤ} {δ : GL (Fin (n + n)) k[X]} (he : Monotone e)
    (hM : blockMatrix γ a c = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) δ)
    (i : Fin (n + n)) :
    e i + e (Fin.rev i) = c - a := by
  let M := blockMatrix γ a c
  have h1 : successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      WithZero.exp (-e (Fin.rev i)) := by
    rw [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM (Fin.rev i), WithZero.exp_neg]
  have h2 : successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      WithZero.exp (a - c + e i) := by
    rw [← coefficientLattice_inverseTranspose, inverseTranspose_blockMatrix hγ a c,
      coefficientLattice_mul_map, mul_assoc,
      successiveMinimum_scalar_unitX_zpow_mul, successiveMinimum_map_valuationSubring_mul,
      successiveMinimum_eq_exp_of_factorization he hM i, WithZero.exp_add]
  have heq := WithZero.exp_injective (h1.symm.trans h2)
  omega

private theorem blockMatrix_mulVec_ball_iff
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c t : ℤ)
    (x y : Fin n → k[X]) :
    inftyVecVal ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ (Sum.elim x y ∘ finSumFinEquiv.symm))) < WithZero.exp (-t) ↔
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
      inftyVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) +
        algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) < WithZero.exp (-(c + t)) := by
  have hmv : (blockMatrix γ a c :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ (Sum.elim x y ∘ finSumFinEquiv.symm)) =
      Sum.elim
        (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (algebraMap k[X] _ ∘ x))
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (γ *ᵥ (algebraMap k[X] _ ∘ x) + algebraMap k[X] _ ∘ y)) ∘
        finSumFinEquiv.symm := by
    rw [coe_blockMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    congr 1
    have hcomp : (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘
        (Sum.elim x y ∘ finSumFinEquiv.symm)) ∘ finSumFinEquiv =
        Sum.elim (algebraMap k[X] _ ∘ x) (algebraMap k[X] _ ∘ y) := by
      funext j
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      cases j <;> rfl
    rw [Equiv.symm_symm, hcomp, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, ← smul_add]
    rfl
  rw [hmv, inftyVecVal_lt_exp_iff]
  simp only [Function.comp_apply]
  rw [finSumFinEquiv.symm.forall_congr_left, Sum.forall]
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply]
  rw [inftyVecVal_lt_exp_iff, inftyVecVal_lt_exp_iff]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [map_mul, valuation_unitX_zpow]
    constructor <;> intro h
    · have h' := mul_lt_mul_of_pos_left h (WithZero.exp_pos (a := a))
      rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add, ← sub_eq_add_neg] at h'
    · have h' := mul_lt_mul_of_pos_left h (WithZero.exp_pos (a := -a))
      rwa [← WithZero.exp_add, ← add_sub_assoc, neg_add_cancel, zero_sub] at h'
  · rw [map_mul, valuation_unitX_zpow]
    constructor <;> intro h
    · have h' := mul_lt_mul_of_pos_left h (WithZero.exp_pos (a := -c))
      rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add, ← neg_add] at h'
    · have h' := mul_lt_mul_of_pos_left h (WithZero.exp_pos (a := c))
      rwa [← WithZero.exp_add, neg_add, ← add_assoc, add_neg_cancel, zero_add] at h'

private theorem finSumFinEquiv_elim_comp {α : Type*} (n : ℕ) (c₀ : Fin (n + n) → α) :
    c₀ = Sum.elim (c₀ ∘ finSumFinEquiv ∘ Sum.inl) (c₀ ∘ finSumFinEquiv ∘ Sum.inr) ∘
      finSumFinEquiv.symm := by
  funext j
  rw [← finSumFinEquiv.apply_symm_apply j, Function.comp_apply, Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm j <;> rfl

private theorem blockMatrix_mulVec_elim_lt
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) {a c t : ℤ} (hct : 0 ≤ c + t)
    {x : Fin n → k[X]}
    (hx1 : inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t))
    (hx2 : inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
      WithZero.exp (-(c + t))) :
    inftyVecVal ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          (Sum.elim x (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x)) i)) ∘
            finSumFinEquiv.symm))) < WithZero.exp (-t) := by
  rw [blockMatrix_mulVec_ball_iff]
  refine ⟨hx1, ?_⟩
  obtain ⟨y, hy⟩ := (inftyNegVecVal_lt_exp_iff hct).mp hx2
  rwa [← eq_neg_polyPart_of_inftyVecVal_add_lt hct hy]

private theorem blockMatrix_decomp_spec
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} {a c t : ℤ}
    {v : Fin (n + n) → RatFunc.CompletionAtInfty k}
    (hv : v ∈ (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) ∧
      inftyVecVal v < WithZero.exp (-t)) :
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose
    let x := c₀ ∘ finSumFinEquiv ∘ Sum.inl
    let y := c₀ ∘ finSumFinEquiv ∘ Sum.inr
    inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
      inftyVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) +
        algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) < WithZero.exp (-(c + t)) := by
  let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose
  have hv' : inftyVecVal ((blockMatrix γ a c :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
      (algebraMap k[X] _ ∘ (Sum.elim (c₀ ∘ finSumFinEquiv ∘ Sum.inl)
        (c₀ ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv.symm))) < WithZero.exp (-t) := by
    rw [← finSumFinEquiv_elim_comp n c₀,
      ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose_spec]
    exact hv.2
  exact (blockMatrix_mulVec_ball_iff γ a c t _ _).mp hv'

private noncomputable def symmLatticeEquivBall
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c t : ℤ) (hct : 0 ≤ c + t) :
    {x : Fin n → k[X] //
        inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
        inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
          WithZero.exp (-(c + t))} ≃
      {v : Fin (n + n) → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-t)} where
  toFun x :=
    ⟨(blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          (Sum.elim x.val (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x.val)) i)) ∘
            finSumFinEquiv.symm)),
      ⟨(mem_coefficientLattice_iff (blockMatrix γ a c)).mpr ⟨_, rfl⟩,
        blockMatrix_mulVec_elim_lt γ hct x.property.1 x.property.2⟩⟩
  invFun v :=
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose
    ⟨c₀ ∘ finSumFinEquiv ∘ Sum.inl,
      ⟨(blockMatrix_decomp_spec v.property).1,
        (inftyNegVecVal_lt_exp_iff hct).mpr ⟨_, (blockMatrix_decomp_spec v.property).2⟩⟩⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    have hmem : ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          (Sum.elim x.val (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x.val)) i)) ∘
            finSumFinEquiv.symm))) ∈
        (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) :=
      (mem_coefficientLattice_iff (blockMatrix γ a c)).mpr ⟨_, rfl⟩
    have hspec := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hmem).choose_spec
    have hinj := mulVec_algebraMap_injective (blockMatrix γ a c) hspec
    funext i
    simpa [Function.comp_apply] using congrFun hinj (finSumFinEquiv (Sum.inl i))
  right_inv v := Subtype.ext <| by
    have hspec := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose_spec
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose
    let x := c₀ ∘ finSumFinEquiv ∘ Sum.inl
    let y := c₀ ∘ finSumFinEquiv ∘ Sum.inr
    have hy_eq : y = fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x)) i) :=
      eq_neg_polyPart_of_inftyVecVal_add_lt hct (blockMatrix_decomp_spec v.property).2
    have hc₀ : Sum.elim x (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x)) i)) ∘
        finSumFinEquiv.symm = c₀ := by
      rw [← hy_eq, ← finSumFinEquiv_elim_comp n c₀]
    dsimp only
    rw [hc₀, hspec]

private theorem sum_toNat_shrinking_bound
    (e : Fin (n + n) → ℤ) (he : Monotone e) (a c : ℤ)
    (hrev : ∀ i : Fin (n + n), e i + e (Fin.rev i) = c - a) (s : ℕ) :
    ∑ i : Fin (n + n), (-e i).toNat ≤
      (n * s + n * ((a - c) / 2).toNat) + ∑ i : Fin (n + n), (-(s : ℤ) - e i).toNat := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hleft : ∑ j : Fin n, (-e (Fin.castAdd n j)).toNat ≤
      n * s + ∑ j : Fin n, (-(s : ℤ) - e (Fin.castAdd n j)).toNat := by
    calc ∑ j : Fin n, (-e (Fin.castAdd n j)).toNat
        ≤ ∑ j : Fin n, (s + (-(s : ℤ) - e (Fin.castAdd n j)).toNat) :=
          Finset.sum_le_sum fun j _ => by omega
      _ = n * s + ∑ j : Fin n, (-(s : ℤ) - e (Fin.castAdd n j)).toNat := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hright : ∑ j : Fin n, (-e (Fin.natAdd n j)).toNat ≤
      n * ((a - c) / 2).toNat + ∑ j : Fin n, (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
    have hterm (j : Fin n) : (-e (Fin.natAdd n j)).toNat ≤
        ((a - c) / 2).toNat + (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
      have hle_rev : Fin.rev (Fin.natAdd n j) ≤ Fin.natAdd n j := by
        rw [Fin.le_def, Fin.val_rev, Fin.val_natAdd]
        omega
      have he_le := he hle_rev
      have hsum := hrev (Fin.natAdd n j)
      have hbound : -e (Fin.natAdd n j) ≤ (a - c) / 2 := by omega
      omega
    calc ∑ j : Fin n, (-e (Fin.natAdd n j)).toNat
        ≤ ∑ j : Fin n, (((a - c) / 2).toNat + (-(s : ℤ) - e (Fin.natAdd n j)).toNat) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = n * ((a - c) / 2).toNat + ∑ j : Fin n, (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  omega

/-- **Shrinking inequality for symmetric polynomial lattices (Browning–Sawin, Lemma 6.4).**
Over a finite field `𝔽_q`, for a symmetric `n × n` matrix `γ` over `RatFunc.CompletionAtInfty k`,
integers `a, c` with `0 ≤ c`, and `s : ℕ`,
`N_{γ, a, c} ≤ q ^ (n * s + n * ⌊(a - c) / 2⌋₊) * N_{γ, a - s, c + s}`. -/
theorem symmLatticeCount_le_mul_symmLatticeCount [Finite k]
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm)
    (a c : ℤ) (hc : 0 ≤ c) (s : ℕ) :
    symmLatticeCount γ a c ≤
      Nat.card k ^ (n * s + n * ((a - c) / 2).toNat) *
        symmLatticeCount γ (a - s) (c + s) := by
  obtain ⟨U, e, δ, he, hM⟩ := exists_orthogonal_factorization (blockMatrix γ a c)
  have hrev : ∀ i, e i + e (Fin.rev i) = c - a :=
    fun i => blockMatrix_exponent_add_rev hγ a c he hM i
  have hL : symmLatticeCount γ a c = Nat.card k ^ ∑ i : Fin (n + n), (-e i).toNat := by
    simpa [symmLatticeCount] using
      (Nat.card_congr (symmLatticeEquivBall γ a c 0 (by omega))).trans
        ((card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM 0).trans
          (by simp [Finset.prod_pow_eq_pow_sum]))
  have hR : symmLatticeCount γ (a - s) (c + s) =
      Nat.card k ^ ∑ i : Fin (n + n), (-(s : ℤ) - e i).toNat := by
    have h1 := Nat.card_congr (symmLatticeEquivBall γ a c s (by omega))
    have h2 := card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM s
    simpa [symmLatticeCount] using
      h1.trans (h2.trans (by rw [Finset.prod_pow_eq_pow_sum]))
  rw [hL, hR, ← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (sum_toNat_shrinking_bound e he a c hrev s)

end SymmetricLatticeShrinking

section Checks

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)]

example {N : ℕ} (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
      (1 : GL (Fin N) (RatFunc.CompletionAtInfty k))) i = 1 := by
  have h1 : (1 : GL (Fin N) (RatFunc.CompletionAtInfty k)) =
      GeneralLinearGroup.map
          (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
            (RatFunc.CompletionAtInfty k)) 1 *
        diagGL (fun _ => unitX k ^ (0 : ℤ)) * GeneralLinearGroup.map (algebraMap k[X] _) 1 := by
    apply Units.ext; ext a b; simp [Matrix.one_apply]
  simpa using successiveMinimum_eq_exp_of_factorization monotone_const h1 i

example :
    let M : GL (Fin 2) (RatFunc.CompletionAtInfty k) :=
      diagGL ![unitX k ^ (-2 : ℤ), unitX k ^ (1 : ℤ)]
    successiveMinimum (coefficientLattice (R := k[X]) M) 0 = WithZero.exp (-2) ∧
    successiveMinimum (coefficientLattice (R := k[X]) M) 1 = WithZero.exp 1 ∧
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) 0 = WithZero.exp (-1) ∧
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) 1 = WithZero.exp 2 ∧
    (Finite k →
      Nat.card {v : Fin 2 → RatFunc.CompletionAtInfty k //
          v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
          inftyVecVal v < WithZero.exp (-(-1 : ℤ))} =
        Nat.card k ^ 3) := by
  intro M
  let e : Fin 2 → ℤ := ![-2, 1]
  have he : Monotone e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hM : M = GeneralLinearGroup.map
      (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
        (RatFunc.CompletionAtInfty k)) 1 *
      diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) 1 := by
    apply Units.ext; ext a b
    fin_cases a <;> fin_cases b <;> simp [M, e]
  refine ⟨successiveMinimum_eq_exp_of_factorization he hM 0,
    successiveMinimum_eq_exp_of_factorization he hM 1, ?_, ?_, fun _ => ?_⟩
  · simp [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM 1, e]
  · simp [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM 0, e]
  · rw [card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM (-1), Fin.prod_univ_two]
    simp [e]

example [Finite k] :
    symmLatticeCount (0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) 1 1 =
      Nat.card k ∧
    symmLatticeCount (0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) 0 2 = 1 := by
  classical
  refine ⟨?_, symmLatticeCount_eq_one_of_le_zero _ le_rfl 2⟩
  have heq : {x : Fin 1 → k[X] //
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp 1 ∧
      inftyNegVecVal ((0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ x)) < WithZero.exp (-1)} ≃
      {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp ((1 : ℕ) : ℤ)} :=
    { toFun := fun x => ⟨x.val 0, by
        simpa only [Function.comp_apply, Nat.cast_one] using
          inftyVecVal_lt_exp_iff.mp x.property.1 0⟩
      invFun := fun p => ⟨fun _ => p.val,
        ⟨inftyVecVal_lt_exp_iff.mpr fun _ => by
          simpa only [Function.comp_apply, Nat.cast_one] using p.property,
          by simp [WithZero.exp_pos]⟩⟩
      left_inv := fun x => Subtype.ext (funext fun i => by fin_cases i; rfl)
      right_inv := fun p => Subtype.ext rfl }
  rw [symmLatticeCount, Nat.card_congr heq, Nat.card_congr (polyBallEquivFin 1), Nat.card_fun,
    Nat.card_fin, pow_one]

end Checks

end TauCeti
