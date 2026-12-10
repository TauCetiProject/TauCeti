/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Examples.SomosFour.Basic
public import TauCeti.Algebra.Cluster.Examples.SomosFour.Recurrence
public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.Cluster.YSeed.Points
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Subgroup.Ordered
public import TauCeti.Algebra.MvPolynomial.Laurent.FractionRing

import TauCeti.Algebra.Cluster.Seed.CommonLaurent
import TauCeti.Algebra.Cluster.Laurent.Specialization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integrality of the Somos–4 sequence via the Laurent phenomenon

The rational Somos–4 sequence `rational n` starting from four ones is realized as the sequence
of mutable coordinates along cyclic mutations `0, 1, 2, 3, …` of a rank-four coefficient-free
cluster seed.

Specifically:
* In the universal coefficient semifield `Qsf (Fin 4)`, cyclic Y-seed point mutation satisfies
  the Somos–4 recurrence `qsfCoord (n + 1) (n : Fin 4) * qsfCoord n (n : Fin 4) = …`, so
  specializing every initial variable to `1` in the positive rational semifield evaluates
  `qsfCoord n (n : Fin 4)` to `rational n`.
* In the fraction field `FractionRing (MvPolynomial (Fin 4) ℤ)`, mutating the canonical binary
  Laurent seed `initialSeed` along the same cyclic word produces coordinates equal to the images of
  `qsfCoord n i` under `QsfZero.toFractionRing (Fin 4)`.
* By the common Laurent phenomenon (`Seed.exists_laurentExpansion`), every reached coordinate has a
  finite integral Laurent expansion in `LaurentRing ℤ (Fin 4)`. Applying
  `Qsf.aeval_eq_eval` at `1` inside `Units.posSubgroup ℚ` identifies `rational n` with the integer
  evaluation of that Laurent polynomial, proving that `rational n` (and hence any rational sequence
  satisfying the same recurrence and initial values) is a positive integer.

## References

* S. Fomin and A. Zelevinsky, *The Laurent phenomenon*, Adv. in Appl. Math. 28 (2002),
  Theorem 1.8 and Example 3.3.
-/

public section

namespace TauCeti

open scoped Fin.NatCast

namespace SomosFour

/-! ### Cyclic mutation word and initial exchange matrix -/

/-- The cyclic mutation word `[0, 1, …, n - 1]` in `Fin 4`. -/
def cyclicWord (n : ℕ) : List (Fin 4) :=
  (List.range n).map (fun k : ℕ ↦ (k : Fin 4))

@[simp]
theorem cyclicWord_zero : cyclicWord 0 = [] := (rfl)

/-- Extending the cyclic word by one step appends `(n : Fin 4)`. -/
theorem cyclicWord_succ (n : ℕ) : cyclicWord (n + 1) = cyclicWord n ++ [(n : Fin 4)] := by
  simp [cyclicWord, List.range_succ]

/-- The bundled square exchange matrix for Somos–4 with constant symmetrizer `1`. -/
def initialExchangeMatrix : ExchangeMatrix (Function.Embedding.refl (Fin 4)) where
  matrix := initialMatrix
  symmetrizer _ := 1
  isSkewSymmetrizer := by
    have hsub :
        initialMatrix.submatrix (Function.Embedding.refl (Fin 4)) id = exchangeMatrix 0 := by
      ext i j
      simp
    rw [hsub]
    exact isSkewSymmetrizer_exchangeMatrix 0

@[simp]
theorem initialExchangeMatrix_matrix : initialExchangeMatrix.matrix = initialMatrix := (rfl)

@[simp]
theorem initialExchangeMatrix_symmetrizer (i : Fin 4) :
    initialExchangeMatrix.symmetrizer i = 1 := (rfl)

/-- Mutating `initialMatrix` along `cyclicWord n` gives `exchangeMatrix n`. -/
@[simp]
theorem matrixMutationWord_initialMatrix_cyclicWord (n : ℕ) :
    matrixMutationWord (Function.Embedding.refl (Fin 4)) initialMatrix (cyclicWord n) =
      exchangeMatrix n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cyclicWord_succ, matrixMutationWord_append, ih, exchangeMatrix_succ]
    simp

/-- Mutating `initialExchangeMatrix` along `cyclicWord n` has underlying matrix
`exchangeMatrix n`. -/
theorem exchangeMatrix_mutationWord_cyclicWord (n : ℕ) :
    (initialExchangeMatrix.mutationWord (cyclicWord n)).matrix = exchangeMatrix n := by
  simp

/-! ### Subtraction-free Somos–4 coordinates in `Qsf (Fin 4)` -/

/-- The trivial-coefficient Y-seed over `Unit` with exchange matrix `initialExchangeMatrix`. -/
def initialYSeed : YSeed (Fin 4) Unit where
  coefficient _ := ()
  exchangeMatrix := initialExchangeMatrix

@[simp]
theorem initialYSeed_coefficient (i : Fin 4) : initialYSeed.coefficient i = () := (rfl)

@[simp]
theorem initialYSeed_exchangeMatrix : initialYSeed.exchangeMatrix = initialExchangeMatrix := (rfl)

/-- The exchange matrix of `initialYSeed` after `n` cyclic mutations is `exchangeMatrix n`. -/
theorem initialYSeed_mutationWord_exchangeMatrix_matrix (n : ℕ) :
    (initialYSeed.mutationWord (cyclicWord n)).exchangeMatrix.matrix = exchangeMatrix n := by
  simp

/-- The subtraction-free Somos–4 coordinate at index `i` after `n` cyclic mutations. -/
noncomputable def qsfCoord (n : ℕ) (i : Fin 4) : Qsf (Fin 4) :=
  initialYSeed.pointMutationWordEquiv (1 : Unit →* Qsf (Fin 4)) (cyclicWord n) Qsf.X i

@[simp]
theorem qsfCoord_zero (i : Fin 4) : qsfCoord 0 i = Qsf.X i := by
  simp [qsfCoord]

/-- Cyclic mutation at step `n` leaves coordinates outside `(n : Fin 4)` unchanged. -/
theorem qsfCoord_succ_of_ne (n : ℕ) {i : Fin 4} (hi : i ≠ (n : Fin 4)) :
    qsfCoord (n + 1) i = qsfCoord n i := by
  simp [qsfCoord, cyclicWord_succ, YSeed.pointMutationWordEquiv_append, hi]

/-- In `Qsf (Fin 4)`, the coordinate updated at step `n` satisfies the Somos–4 division rule. -/
theorem qsfCoord_succ_self (n : ℕ) :
    qsfCoord (n + 1) (n : Fin 4) =
      (qsfCoord n ((n : Fin 4) + 1) * qsfCoord n ((n : Fin 4) + 3) +
        qsfCoord n ((n : Fin 4) + 2) ^ 2) / qsfCoord n (n : Fin 4) := by
  simp only [qsfCoord, cyclicWord_succ, YSeed.pointMutationWordEquiv_append, Equiv.trans_apply,
    YSeed.pointMutationWordEquiv_cons, YSeed.pointMutationEquiv_apply,
    YSeed.pointMutationWordEquiv_nil, Equiv.refl_apply, YSeed.pointMutation_self,
    YSeed.pointExchange_def, ← YSeed.mutationWord_eq_foldl,
    initialYSeed_mutationWord_exchangeMatrix_matrix, MonoidHom.one_apply, one_mul, div_one]
  simp_rw [posPart_def, ← Int.ofNat_toNat, zpow_natCast]
  rw [prod_pow_toNat_exchangeMatrix, prod_pow_toNat_neg_exchangeMatrix]

/-- Cleared-denominator Somos–4 recurrence for `qsfCoord` in `Qsf (Fin 4)`. -/
theorem qsfCoord_succ_mul (n : ℕ) :
    qsfCoord (n + 1) (n : Fin 4) * qsfCoord n (n : Fin 4) =
      qsfCoord n ((n : Fin 4) + 1) * qsfCoord n ((n : Fin 4) + 3) +
        qsfCoord n ((n : Fin 4) + 2) ^ 2 := by
  rw [qsfCoord_succ_self, div_mul_cancel]

/-- Evaluating `qsfCoord n ((n : Fin 4) + r)` at `1` inside `Units.posSubgroup ℚ` recovers
`rational (n + r.val)`. -/
theorem eval_one_qsfCoord (n : ℕ) (r : Fin 4) :
    ((Qsf.eval (P := Units.posSubgroup ℚ) (fun _ ↦ 1)
        (qsfCoord n ((n : Fin 4) + r)) : ℚˣ) : ℚ) = rational (n + r.val) := by
  induction n generalizing r with
  | zero =>
    fin_cases r <;> simp
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : Fin 4) = (n : Fin 4) + 1 := by push_cast; rfl
    have hne (k : Fin 4) (hk : k ≠ 3) : (n : Fin 4) + 1 + k ≠ (n : Fin 4) := by
      rw [add_assoc]
      intro h
      have : (1 + k : Fin 4) = 0 := add_left_cancel (a := (n : Fin 4)) (by simpa using h)
      fin_cases k <;> simp_all
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hsucc, qsfCoord_succ_of_ne n (hne 0 (by decide))]
      simpa using ih 1
    · have hidx : (n : Fin 4) + 1 + 1 = (n : Fin 4) + 2 := by rw [add_assoc]; norm_num
      rw [hsucc, hidx, qsfCoord_succ_of_ne n (by rw [← hidx]; exact hne 1 (by decide))]
      simpa [add_assoc] using ih 2
    · have hidx : (n : Fin 4) + 1 + 2 = (n : Fin 4) + 3 := by rw [add_assoc]; norm_num
      rw [hsucc, hidx, qsfCoord_succ_of_ne n (by rw [← hidx]; exact hne 2 (by decide))]
      simpa [add_assoc] using ih 3
    · have hidx : (n : Fin 4) + 1 + 3 = (n : Fin 4) := by rw [add_assoc]; simp
      have h0 := ih 0
      have h1 := ih 1
      have h2 := ih 2
      have h3 := ih 3
      simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3
      rw [hsucc, hidx, qsfCoord_succ_self, map_div, map_add, map_mul, map_pow,
        Subgroup.coe_div, Units.val_div_eq_div_val, Subgroup.val_add, Subgroup.coe_mul,
        Units.val_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, h0, h1, h2, h3]
      simpa [add_assoc] using (rational_add_four n).symm

/-- Evaluating the `n`-th mutated coordinate `qsfCoord n (n : Fin 4)` at `1` equals `rational n`. -/
theorem eval_one_qsfCoord_self (n : ℕ) :
    ((Qsf.eval (P := Units.posSubgroup ℚ) (fun _ ↦ 1)
        (qsfCoord n (n : Fin 4)) : ℚˣ) : ℚ) = rational n := by
  simpa using eval_one_qsfCoord n 0

/-! ### Binary cluster seed in `FractionRing (MvPolynomial (Fin 4) ℤ)` -/

/-- The initial coefficient-free binary seed for Somos–4 in
`FractionRing (MvPolynomial (Fin 4) ℤ)`. -/
noncomputable def initialSeed :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.refl (Fin 4)) 1
      (FractionRing (MvPolynomial (Fin 4) ℤ)) :=
  Seed.ofLaurentChart (ExchangeData.binary initialExchangeMatrix)
    (ExchangeData.isNormalized_trivial _)
    LaurentRing.toPolynomialFractionRing LaurentRing.toPolynomialFractionRing_injective

/-- The initial binary Somos–4 seed is admissible in `FractionRing (MvPolynomial (Fin 4) ℤ)`. -/
theorem admissible_initialSeed : initialSeed.Admissible := by
  rw [Seed.admissible_iff]
  intro k _
  rw [initialSeed, Seed.ofLaurentChart_state, (ExchangeData.isBinary_binary _).valueAtOne]
  rw [IsScalarTower.algebraMap_apply ℤ (MvPolynomial (Fin 4) ℤ)
    (FractionRing (MvPolynomial (Fin 4) ℤ)) 2]
  exact isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp
    (by rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_zero]; decide))

/-- The seed obtained from `initialSeed` by `n` cyclic mutations. -/
noncomputable def seed (n : ℕ) :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.refl (Fin 4)) 1
      (FractionRing (MvPolynomial (Fin 4) ℤ)) :=
  (Seed.isTotal_admissible.mutationWord ⟨initialSeed, admissible_initialSeed⟩ (cyclicWord n)).val

@[simp]
theorem seed_zero : seed 0 = initialSeed := by
  simp [seed]

/-- Mutating `seed n` in direction `(n : Fin 4)` gives `seed (n + 1)`. -/
theorem isMutation_seed_succ (n : ℕ) : (seed n).IsMutation (n : Fin 4) (seed (n + 1)) := by
  have hs := Seed.isTotal_admissible.isMutation_mutation
    (Seed.isTotal_admissible.mutationWord ⟨initialSeed, admissible_initialSeed⟩ (cyclicWord n))
    (n : Fin 4)
  simpa [seed, cyclicWord_succ, Seed.IsTotal.mutationWord_append] using hs

/-- `seed n` is reached from `initialSeed` along `cyclicWord n`. -/
theorem isMutationWord_seed (n : ℕ) : initialSeed.IsMutationWord (cyclicWord n) (seed n) :=
  Seed.isTotal_admissible.isMutationWord_mutationWord ⟨initialSeed, admissible_initialSeed⟩
    (cyclicWord n)

/-- `seed n` is reachable from `initialSeed`. -/
theorem reachable_seed (n : ℕ) : initialSeed.Reachable (seed n) :=
  (isMutationWord_seed n).reachable

/-- The exchange data of `seed n` remain binary with exchange matrix `initialExchangeMatrix`
mutated along `cyclicWord n`. -/
theorem seed_state (n : ℕ) :
    (seed n).state = ExchangeData.binary (initialExchangeMatrix.mutationWord (cyclicWord n)) := by
  have hst : (seed n).state =
      initialSeed.state.mutationWord (CoefficientSystem.trivial ℤ) (cyclicWord n) :=
    (isMutationWord_seed n).state_eq
  rw [hst, initialSeed, Seed.ofLaurentChart_state]
  have hbin (B : ExchangeMatrix (Function.Embedding.refl (Fin 4))) (w : List (Fin 4)) :
      (ExchangeData.binary B).mutationWord (CoefficientSystem.trivial ℤ) w =
        ExchangeData.binary (B.mutationWord w) := by
    induction w generalizing B with
    | nil => simp
    | cons k w ih =>
      rw [ExchangeData.mutationWord_cons,
        ExchangeData.mutation_binary (CoefficientSystem.isNormalized_trivial _) B k,
        ExchangeMatrix.mutationWord_cons, ih]
  exact hbin initialExchangeMatrix (cyclicWord n)

/-- The exchange matrix of `seed n` is `exchangeMatrix n`. -/
@[simp]
theorem seed_matrix (n : ℕ) : (seed n).state.exchange.matrix = exchangeMatrix n := by
  simp [seed_state]

private theorem exchangeExponent_zero_add_single (n : ℕ) :
    (seed n).state.exchangeExponent (n : Fin 4) 0 + Finsupp.single (n : Fin 4) 1 =
      Finsupp.single ((n : Fin 4) + 2) 2 := by
  ext i
  have hpoly : (seed n).state.polynomial (n : Fin 4) = ExchangePolynomial.binary := by
    simp [seed_state]
  simp only [ExchangeData.exchangeExponent_apply, hpoly, ExchangePolynomial.degree_binary,
    ExchangeData.dividedColumn_def, seed_matrix, exchangeMatrix_apply_col,
    Function.Embedding.refl_apply, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add,
    Finsupp.add_apply, Finsupp.single_apply]
  obtain ⟨r, rfl⟩ := (Equiv.addLeft (n : Fin 4)).surjective i
  fin_cases r <;> simp [Fin.ext_iff]

private theorem exchangeExponent_one_add_single (n : ℕ) :
    (seed n).state.exchangeExponent (n : Fin 4) 1 + Finsupp.single (n : Fin 4) 1 =
      Finsupp.single ((n : Fin 4) + 1) 1 + Finsupp.single ((n : Fin 4) + 3) 1 := by
  ext i
  have hpoly : (seed n).state.polynomial (n : Fin 4) = ExchangePolynomial.binary := by
    simp [seed_state]
  simp only [ExchangeData.exchangeExponent_apply, hpoly, ExchangePolynomial.degree_binary,
    ExchangeData.dividedColumn_def, seed_matrix, exchangeMatrix_apply_col,
    Function.Embedding.refl_apply, Nat.cast_one, one_mul, Finsupp.add_apply, Finsupp.single_apply]
  obtain ⟨r, rfl⟩ := (Equiv.addLeft (n : Fin 4)).surjective i
  fin_cases r <;> simp [Fin.ext_iff]

/-- The `n`-th exchange relation of `seed` is the Somos–4 relation. -/
theorem seed_exchange_relation (n : ℕ) :
    ((seed (n + 1)).chart.monomial (Finsupp.single (n : Fin 4) 1) :
        FractionRing (MvPolynomial (Fin 4) ℤ)) *
      ((seed n).chart.monomial (Finsupp.single (n : Fin 4) 1) :
        FractionRing (MvPolynomial (Fin 4) ℤ)) =
      ((seed n).chart.monomial (Finsupp.single ((n : Fin 4) + 1) 1) :
        FractionRing (MvPolynomial (Fin 4) ℤ)) *
        ((seed n).chart.monomial (Finsupp.single ((n : Fin 4) + 3) 1) :
          FractionRing (MvPolynomial (Fin 4) ℤ)) +
      ((seed n).chart.monomial (Finsupp.single ((n : Fin 4) + 2) 1) :
        FractionRing (MvPolynomial (Fin 4) ℤ)) ^ 2 := by
  have hpoly : (seed n).state.polynomial (n : Fin 4) = ExchangePolynomial.binary := by
    simp [seed_state]
  have hcoord := (isMutation_seed_succ n).coordinate_eq
  simp only [Function.Embedding.refl_apply] at hcoord
  rw [hcoord, (seed n).exchangeElement_of_binary (n : Fin 4) hpoly, add_mul]
  simp only [BasedChart.val_monomial_mul, Algebra.smul_def, one_zpow, Units.val_one, map_one,
    one_mul, exchangeExponent_zero_add_single, exchangeExponent_one_add_single]
  have hsq : ((seed n).chart.monomial (Finsupp.single ((n : Fin 4) + 2) 2) :
      FractionRing (MvPolynomial (Fin 4) ℤ)) =
      ((seed n).chart.monomial (Finsupp.single ((n : Fin 4) + 2) 1) :
        FractionRing (MvPolynomial (Fin 4) ℤ)) ^ 2 := by
    rw [pow_two, BasedChart.val_monomial_mul, Algebra.smul_def]
    simp [← Finsupp.single_add]
  rw [hsq, add_comm]

/-- Every coordinate of `seed n` agrees with the image of `qsfCoord n i` in
`FractionRing (MvPolynomial (Fin 4) ℤ)`. -/
theorem seed_coordinate_eq_toFractionRing_qsfCoord (n : ℕ) (i : Fin 4) :
    ((seed n).chart.monomial (Finsupp.single i 1) : FractionRing (MvPolynomial (Fin 4) ℤ)) =
      QsfZero.toFractionRing (Fin 4) (qsfCoord n i) := by
  induction n generalizing i with
  | zero =>
    rw [seed_zero, qsfCoord_zero, Qsf.val_X, QsfZero.toFractionRing_X,
      ← LaurentRing.toPolynomialFractionRing_X,
      ← Seed.laurentChart_ofLaurentChart (ExchangeData.binary initialExchangeMatrix)
        (ExchangeData.isNormalized_trivial _) LaurentRing.toPolynomialFractionRing
        LaurentRing.toPolynomialFractionRing_injective]
    exact (Seed.laurentChart_X initialSeed i).symm
  | succ n ih =>
    by_cases hi : i = (n : Fin 4)
    · subst hi
      have hunit :
          ((seed n).chart.monomial (Finsupp.single (n : Fin 4) 1) :
            FractionRing (MvPolynomial (Fin 4) ℤ)) ≠ 0 :=
        ((seed n).chart.monomial (Finsupp.single (n : Fin 4) 1)).ne_zero
      apply mul_right_cancel₀ hunit
      rw [seed_exchange_relation n, ih ((n : Fin 4) + 1), ih ((n : Fin 4) + 3),
        ih ((n : Fin 4) + 2), ih (n : Fin 4)]
      have hq := congrArg (fun a : Qsf (Fin 4) ↦ QsfZero.toFractionRing (Fin 4) a)
        (qsfCoord_succ_mul n)
      simpa only [Units.val_mul, map_mul, map_add, map_pow, Units.val_pow_eq_pow_val,
        Units.val_add_of_subsingleton_addUnits] using hq.symm
    · rw [qsfCoord_succ_of_ne n hi, (isMutation_seed_succ n).coordinate_eq_of_ne i hi, ih i]

/-! ### Laurent expansions and integrality -/

/-- Every coordinate of `seed n` is represented by an integral Laurent polynomial in
`LaurentRing ℤ (Fin 4)`. -/
theorem exists_laurentRing_eq_seed_coordinate (n : ℕ) (i : Fin 4) :
    ∃ p : LaurentRing ℤ (Fin 4),
      LaurentRing.toPolynomialFractionRing p =
        ((seed n).chart.monomial (Finsupp.single i 1) : FractionRing (MvPolynomial (Fin 4) ℤ)) := by
  obtain ⟨q, hq⟩ := initialSeed.exists_laurentExpansion (reachable_seed n) i
  have hcomp :
      initialSeed.laurentChart.comp
        (QuantumTorus.untwistedEquiv (1 : ℤˣ) initialSeed.form
          (fun _ _ ↦ one_zpow _)).toAlgHom =
        initialSeed.chart.eval := by
    apply QuantumTorus.algHom_ext
    intro a
    simp
  refine ⟨QuantumTorus.untwistedEquiv (1 : ℤˣ) initialSeed.form (fun _ _ ↦ one_zpow _) q, ?_⟩
  rw [← Seed.laurentChart_ofLaurentChart (ExchangeData.binary initialExchangeMatrix)
    (ExchangeData.isNormalized_trivial _) LaurentRing.toPolynomialFractionRing
    LaurentRing.toPolynomialFractionRing_injective]
  exact (AlgHom.congr_fun hcomp q).trans hq

/-- For every `n`, `rational n` equals the integer evaluation at `1` of a Laurent polynomial in
`LaurentRing ℤ (Fin 4)`. -/
theorem exists_laurentRing_aeval_one_eq_rational (n : ℕ) :
    ∃ p : LaurentRing ℤ (Fin 4), (LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℤˣ)) p : ℚ) =
      rational n := by
  obtain ⟨p, hp⟩ := exists_laurentRing_eq_seed_coordinate n (n : Fin 4)
  rw [seed_coordinate_eq_toFractionRing_qsfCoord] at hp
  refine ⟨p, ?_⟩
  have heval := Qsf.aeval_eq_eval (R := ℚ) (G := Units.posSubgroup ℚ) (fun _ ↦ 1) hp
  rw [eval_one_qsfCoord_self] at heval
  have hcomp : ((LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℤˣ)) p : ℤ) : ℚ) =
      LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℚˣ)) p := by
    have h := AlgHom.congr_fun
      (LaurentRing.comp_aeval (Int.castRingHom ℚ).toIntAlgHom (fun _ : Fin 4 ↦ (1 : ℤˣ))) p
    simpa using h
  exact hcomp.trans (by simpa using heval)

/-- Every term of `rational` is a positive natural number. -/
theorem exists_pos_nat_rational (n : ℕ) : ∃ m : ℕ, 0 < m ∧ rational n = m := by
  obtain ⟨p, hp⟩ := exists_laurentRing_aeval_one_eq_rational n
  have hpos : 0 < LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℤˣ)) p := by
    exact_mod_cast hp.symm ▸ rational_pos n
  refine ⟨(LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℤˣ)) p).toNat,
    Int.pos_iff_toNat_pos.mp hpos, ?_⟩
  exact hp.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm)

end SomosFour

/-- **Integrality of the Somos–4 sequence**: every rational sequence starting from four ones and
satisfying `b (n + 4) * b n = b (n + 1) * b (n + 3) + b (n + 2) ^ 2` consists of positive
integers. -/
theorem somos4_exists_pos_nat (b : ℕ → ℚ) (h₀ : b 0 = 1) (h₁ : b 1 = 1) (h₂ : b 2 = 1)
    (h₃ : b 3 = 1) (hrec : ∀ n, b (n + 4) * b n = b (n + 1) * b (n + 3) + b (n + 2) ^ 2)
    (n : ℕ) : ∃ m : ℕ, 0 < m ∧ b n = m := by
  rw [SomosFour.eq_rational_of_recurrence b h₀ h₁ h₂ h₃ hrec]
  exact SomosFour.exists_pos_nat_rational n

/-! ### Checks -/

section Checks

open SomosFour

example : rational 0 = 1 ∧ rational 1 = 1 ∧ rational 2 = 1 ∧ rational 3 = 1 ∧ rational 4 = 2 := by
  simp only [rational_zero, rational_one, rational_two, rational_three, rational_add_four 0]
  norm_num

example : exchangeMatrix 1 = initialMatrix.submatrix (· - 1) (· - 1) ∧
    (fun i : Fin 4 ↦ exchangeMatrix 1 i 1) = ![1, 0, 1, -2] := by
  refine ⟨by simpa using exchangeMatrix_eq_submatrix 1, ?_⟩
  have hcol (i : Fin 4) : exchangeMatrix 1 i 1 = exchangeMatrix 1 i ((1 : ℕ) : Fin 4) := rfl
  ext i
  rw [hcol, exchangeMatrix_apply_col 1]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> simp

example : rational 5 = 3 ∧ rational 6 = 7 ∧ rational 7 = 23 ∧ rational 8 = 59 := by
  have h4 : rational 4 = 2 := by simp [rational_add_four 0]; norm_num
  have h5 : rational 5 = 3 := by simp [rational_add_four 1, h4]; norm_num
  have h6 : rational 6 = 7 := by simp [rational_add_four 2, h4, h5]; norm_num
  have h7 : rational 7 = 23 := by simp [rational_add_four 3, h4, h5, h6]; norm_num
  have h8 : rational 8 = 59 := by simp [rational_add_four 4, h4, h5, h6, h7]; norm_num
  exact ⟨h5, h6, h7, h8⟩

end Checks

end TauCeti
