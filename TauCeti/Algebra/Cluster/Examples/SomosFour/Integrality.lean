/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Examples.SomosFour.Basic
public import TauCeti.Algebra.Cluster.Examples.SomosFour.Recurrence
public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Subgroup.Ordered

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
* The geometric binary seed has empty frozen index. Its cyclic mutations realize the
  subtraction-free coordinates by
  `Seed.IsMutationWord.coordinate_classicalBinary_eq_toFractionRing`. The equivalence
  `Fin 4 ⊕ Empty ≃ Fin 4` identifies its variable indices with `Fin 4`.
* `Seed.existsUnique_laurent_eq_subtractionFreeCoordinate` supplies an integral Laurent
  representative. Applying `Qsf.aeval_eq_eval` at `1` inside `Units.posSubgroup ℚ` and renaming
  the variables identifies `rational n` with the integer evaluation of a Laurent polynomial in
  `LaurentRing ℤ (Fin 4)`, proving integrality.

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
theorem initialExchangeMatrix_mutationWord_cyclicWord_matrix (n : ℕ) :
    (initialExchangeMatrix.mutationWord (cyclicWord n)).matrix = exchangeMatrix n := by
  simp

/-! ### Subtraction-free Somos–4 coordinates in `Qsf (Fin 4)` -/

private def emptyFrozenExchangeMatrix :
    ExchangeMatrix (Function.Embedding.inl : Fin 4 ↪ Fin 4 ⊕ Empty) :=
  ExchangeMatrix.reindex (row' := Function.Embedding.inl)
    (Equiv.sumEmpty (Fin 4) Empty).symm (Equiv.refl _) (fun _ ↦ rfl) initialExchangeMatrix

private noncomputable def initialYSeed : YSeed (Fin 4) (Trop Empty) :=
  emptyFrozenExchangeMatrix.toTropicalYSeed
    emptyFrozenExchangeMatrix.hasFiniteFrozenColumnSupport_of_finite

private theorem initialYSeed_exchangeMatrix :
    initialYSeed.exchangeMatrix = initialExchangeMatrix := by
  rw [initialYSeed, ExchangeMatrix.toTropicalYSeed_exchangeMatrix, emptyFrozenExchangeMatrix]
  simpa only [ExchangeMatrix.principal_eq_self, ExchangeMatrix.reindex_refl, Equiv.refl_apply]
    using initialExchangeMatrix.principal_reindex (row' := Function.Embedding.inl)
      (Equiv.sumEmpty (Fin 4) Empty).symm (Equiv.refl _) (fun _ ↦ rfl)

/-- The subtraction-free Somos–4 coordinate at index `i` after `n` cyclic mutations. -/
noncomputable def qsfCoord (n : ℕ) (i : Fin 4) : Qsf (Fin 4) :=
  Qsf.rename (Equiv.sumEmpty (Fin 4) Empty)
    (initialYSeed.subtractionFreeCoordinate (cyclicWord n) i)

private theorem qsfCoord_eq_pointMutationWordEquiv (n : ℕ) (i : Fin 4) :
    qsfCoord n i = initialYSeed.pointMutationWordEquiv (1 : Trop Empty →* Qsf (Fin 4))
      (cyclicWord n) Qsf.X i := by
  rw [qsfCoord, YSeed.subtractionFreeCoordinate_def]
  have h := congrFun (YSeed.map_pointMutationWordEquiv initialYSeed
    (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) (Qsf.rename (Equiv.sumEmpty (Fin 4) Empty))
    (cyclicWord n) (fun j ↦ Qsf.X (Sum.inl j))) i
  have hφ : (Qsf.rename (Equiv.sumEmpty (Fin 4) Empty)).toMonoidHom.comp
      (Trop.eval fun j : Empty ↦ Qsf.X (Sum.inr j)) = 1 := Subsingleton.elim _ _
  have hx : ⇑(Qsf.rename (Equiv.sumEmpty (Fin 4) Empty)) ∘ (fun j ↦ Qsf.X (Sum.inl j)) =
      Qsf.X := funext fun j ↦ by simp
  simpa only [Function.comp_apply, hφ, hx] using h

@[simp]
theorem qsfCoord_zero (i : Fin 4) : qsfCoord 0 i = Qsf.X i := by
  simp [qsfCoord_eq_pointMutationWordEquiv]

/-- Cyclic mutation at step `n` leaves coordinates outside `(n : Fin 4)` unchanged. -/
theorem qsfCoord_succ_of_ne (n : ℕ) {i : Fin 4} (hi : i ≠ (n : Fin 4)) :
    qsfCoord (n + 1) i = qsfCoord n i := by
  simp [qsfCoord_eq_pointMutationWordEquiv, cyclicWord_succ,
    YSeed.pointMutationWordEquiv_append, hi]

/-- In `Qsf (Fin 4)`, the coordinate updated at step `n` satisfies the Somos–4 division rule. -/
theorem qsfCoord_succ_self (n : ℕ) :
    qsfCoord (n + 1) (n : Fin 4) =
      (qsfCoord n ((n : Fin 4) + 1) * qsfCoord n ((n : Fin 4) + 3) +
        qsfCoord n ((n : Fin 4) + 2) ^ 2) / qsfCoord n (n : Fin 4) := by
  rw [qsfCoord_eq_pointMutationWordEquiv (n + 1)]
  simp only [cyclicWord_succ, YSeed.pointMutationWordEquiv_append, Equiv.trans_apply,
    YSeed.pointMutationWordEquiv_cons, YSeed.pointMutationEquiv_apply,
    YSeed.pointMutationWordEquiv_nil, Equiv.refl_apply, YSeed.pointMutation_self,
    YSeed.pointExchange_def, ← YSeed.mutationWord_eq_foldl,
    YSeed.mutationWord_exchangeMatrix, initialYSeed_exchangeMatrix,
    initialExchangeMatrix_mutationWord_cyclicWord_matrix, MonoidHom.one_apply, one_mul, div_one,
    ← qsfCoord_eq_pointMutationWordEquiv]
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
    rw [Nat.cast_succ, add_assoc]
    by_cases hr : r = 3
    · subst r
      have hidx : (1 : Fin 4) + 3 = 0 := by decide
      have h0 := ih 0
      have h1 := ih 1
      have h2 := ih 2
      have h3 := ih 3
      simp only [add_zero] at h0
      simp [hidx, qsfCoord_succ_self, h0, h1, h2, h3, add_assoc, rational_add_four n]
    · have hnext : (1 + r).val = 1 + r.val ∧ (1 + r : Fin 4) ≠ 0 := by
        fin_cases r <;> simp_all
      have hne : (n : Fin 4) + (1 + r) ≠ (n : Fin 4) :=
        fun h ↦ hnext.2 (add_left_cancel (h.trans (add_zero _).symm))
      rw [qsfCoord_succ_of_ne n hne]
      simpa only [hnext.1, add_assoc] using ih (1 + r)

/-- Evaluating the `n`-th mutated coordinate `qsfCoord n (n : Fin 4)` at `1` equals `rational n`. -/
theorem eval_one_qsfCoord_self (n : ℕ) :
    ((Qsf.eval (P := Units.posSubgroup ℚ) (fun _ ↦ 1)
        (qsfCoord n (n : Fin 4)) : ℚˣ) : ℚ) = rational n := by
  simpa using eval_one_qsfCoord n 0

/-! ### Binary cluster seed and its exchange relation -/

/-- The initial Somos–4 seed in the polynomial fraction field, with no frozen variables. -/
noncomputable def initialSeed :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : Fin 4 ↪ Fin 4 ⊕ Empty) 1
      (FractionRing (MvPolynomial (Fin 4 ⊕ Empty) ℤ)) :=
  Seed.classicalBinary emptyFrozenExchangeMatrix

/-- The exchange matrix of `initialSeed` is `initialExchangeMatrix` with empty frozen index. -/
@[simp]
theorem initialSeed_exchange : initialSeed.state.exchange =
    initialExchangeMatrix.reindex (row' := Function.Embedding.inl)
      (Equiv.sumEmpty (Fin 4) Empty).symm (Equiv.refl _) (fun _ ↦ rfl) := by
  simp only [initialSeed, Seed.classicalBinary_state, ExchangeData.binary_exchange,
    emptyFrozenExchangeMatrix]

/-- The seed obtained from `initialSeed` by `n` cyclic mutations. -/
noncomputable def seed (n : ℕ) :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : Fin 4 ↪ Fin 4 ⊕ Empty) 1
      (FractionRing (MvPolynomial (Fin 4 ⊕ Empty) ℤ)) :=
  (Seed.isTotal_admissible.mutationWord
    ⟨initialSeed, Seed.admissible_classicalBinary emptyFrozenExchangeMatrix⟩ (cyclicWord n)).val

/-- The seed `seed n` is reached from `initialSeed` along `cyclicWord n`. -/
theorem isMutationWord_seed (n : ℕ) :
    initialSeed.IsMutationWord (cyclicWord n) (seed n) :=
  Seed.isTotal_admissible.isMutationWord_mutationWord
    ⟨initialSeed, Seed.admissible_classicalBinary emptyFrozenExchangeMatrix⟩
    (cyclicWord n)

/-- The mutable coordinate at index `i` of the Somos–4 seed after `n` cyclic mutations. -/
noncomputable def seedCoordinate (n : ℕ) (i : Fin 4) :
    FractionRing (MvPolynomial (Fin 4 ⊕ Empty) ℤ) :=
  (seed n).chart.monomial (Finsupp.single (Sum.inl i) 1)

/-- The mutable coordinate `seedCoordinate n i` is the monomial of `seed n` at `Sum.inl i`. -/
theorem seedCoordinate_def (n : ℕ) (i : Fin 4) :
    seedCoordinate n i = (seed n).chart.monomial (Finsupp.single (Sum.inl i) 1) := (rfl)

private theorem rename_qsfCoord (n : ℕ) (i : Fin 4) :
    Qsf.rename Sum.inl (qsfCoord n i) =
      initialYSeed.subtractionFreeCoordinate (cyclicWord n) i := by
  rw [qsfCoord, Qsf.rename_rename]
  have h : Sum.inl ∘ Equiv.sumEmpty (Fin 4) Empty = id := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => exact j.elim
  rw [h, Qsf.rename_id, CoefficientSemifieldHom.id_apply]

/-- The mutable coordinate `seedCoordinate n i` is the polynomial fraction-field image of
`qsfCoord n i`, with its variables renamed along `Sum.inl`. -/
theorem seedCoordinate_eq_toFractionRing (n : ℕ) (i : Fin 4) :
    seedCoordinate n i =
      QsfZero.toFractionRing (Fin 4 ⊕ Empty)
        (Qsf.rename (Sum.inl : Fin 4 → Fin 4 ⊕ Empty) (qsfCoord n i)) := by
  rw [seedCoordinate_def, rename_qsfCoord]
  exact (isMutationWord_seed n).coordinate_classicalBinary_eq_toFractionRing i

/-- Before any mutation, the mutable coordinate at `i` is the initial variable `X (Sum.inl i)`. -/
@[simp]
theorem seedCoordinate_zero (i : Fin 4) :
    seedCoordinate 0 i =
      algebraMap (MvPolynomial (Fin 4 ⊕ Empty) ℤ) _ (MvPolynomial.X (Sum.inl i)) := by
  simp [seedCoordinate_eq_toFractionRing]

/-- Cyclic mutation at step `n` leaves the seed coordinates outside `(n : Fin 4)` unchanged. -/
theorem seedCoordinate_succ_of_ne (n : ℕ) {i : Fin 4} (hi : i ≠ (n : Fin 4)) :
    seedCoordinate (n + 1) i = seedCoordinate n i := by
  rw [seedCoordinate_eq_toFractionRing, qsfCoord_succ_of_ne n hi,
    seedCoordinate_eq_toFractionRing]

/-- The `n`-th exchange relation of the geometric seed is the Somos–4 relation. -/
theorem seed_exchange_relation (n : ℕ) :
    seedCoordinate (n + 1) n * seedCoordinate n n =
      seedCoordinate n ((n : Fin 4) + 1) * seedCoordinate n ((n : Fin 4) + 3) +
        seedCoordinate n ((n : Fin 4) + 2) ^ 2 := by
  simp_rw [seedCoordinate_eq_toFractionRing]
  have h := congrArg (Qsf.rename (Sum.inl : Fin 4 → Fin 4 ⊕ Empty)) (qsfCoord_succ_mul n)
  simp only [map_mul, map_add, map_pow] at h
  have h' := congrArg (fun a : Qsf (Fin 4 ⊕ Empty) ↦ QsfZero.toFractionRing (Fin 4 ⊕ Empty) a) h
  simpa only [Units.val_mul, map_mul, map_add, map_pow, Units.val_pow_eq_pow_val,
    Units.val_add_of_subsingleton_addUnits] using h'

/-! ### Laurent expansion and integrality -/

/-- For every `n`, `rational n` equals the integer evaluation at `1` of a Laurent polynomial in
`LaurentRing ℤ (Fin 4)`. -/
theorem exists_laurentRing_aeval_one_eq_rational (n : ℕ) :
    ∃ p : LaurentRing ℤ (Fin 4), (LaurentRing.aeval (fun _ : Fin 4 ↦ (1 : ℤˣ)) p : ℚ) =
      rational n := by
  obtain ⟨p, hp, _⟩ :=
    (Seed.existsUnique_laurent_eq_subtractionFreeCoordinate emptyFrozenExchangeMatrix
      (cyclicWord n) (n : Fin 4)).exists
  refine ⟨LaurentRing.rename (Equiv.sumEmpty (Fin 4) Empty) p, ?_⟩
  rw [LaurentRing.aeval_rename]
  have hq := rename_qsfCoord n (n : Fin 4)
  rw [initialYSeed] at hq
  rw [← hq] at hp
  have heval := Qsf.aeval_eq_eval (R := ℚ) (G := Units.posSubgroup ℚ) (fun _ ↦ 1) hp
  rw [Qsf.eval_rename, Function.comp_def, eval_one_qsfCoord_self] at heval
  have hcomp : ((LaurentRing.aeval (fun _ : Fin 4 ⊕ Empty ↦ (1 : ℤˣ)) p : ℤ) : ℚ) =
      LaurentRing.aeval (fun _ : Fin 4 ⊕ Empty ↦ (1 : ℚˣ)) p := by
    have h := AlgHom.congr_fun
      (LaurentRing.comp_aeval (Int.castRingHom ℚ).toIntAlgHom (fun _ : Fin 4 ⊕ Empty ↦ (1 : ℤˣ))) p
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
  ext i
  have hcol : exchangeMatrix 1 i 1 = exchangeMatrix 1 i ((1 : ℕ) : Fin 4) :=
    congrArg (exchangeMatrix 1 i) Nat.cast_one.symm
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
