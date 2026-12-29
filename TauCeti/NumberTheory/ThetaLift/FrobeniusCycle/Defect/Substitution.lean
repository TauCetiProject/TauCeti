/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.CopyWeight
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.FactorFiltration
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.SubstitutionOperator
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Matrix.EntryFiltration

/-!
# Weight against defect in the Frobenius substitution of generic matrices

Let `T` be a Frobenius cycle with `N` letters, `P = T.P`, `q = P ^ N` and `w = T.w`, `w ^ 2 = p`.
Take one generic `k × k` matrix for each copy `j : ZMod N`, with entries `X (j, b, c)`. For a
change of frame `h ∈ GL_k(W)`, the factor `T.conjFrobGenericMatrix h s d` is the copy `s - d`
conjugated by `h⁻¹` at the letter `s - d`, raised entrywise to the power `P ^ d` and conjugated
back by `h` at the letter `s`. These factors enter the substitution operator
`T.substitutionOperator a' ℓ n`, whose rows `β` are the monomials of degree `n` in each letter.

Fix indices `a < a'` and the charges `ρ = e_{a'} - e_a`. The weight at the copy `i` of a variable
`X (j, b, c)` (`T.copyWeight a a' i ℓ`) is `ρ b / P ^ ℓ` for `j = i` and
`P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ` otherwise. The main result,
`TauCeti.FrobeniusCycle.abs_defect_sub_weight_copyWeight_le`, says that a monomial whose
coefficient in an entry of row `β` of the operator is not divisible by `w ^ c` has weight within
`2 c` of the defect of `β` at the letter `i + ℓ`, provided `ℓ < N` and `N n k (ℓ + 2) ≤ P ^ ℓ`.
This is the comparison of weight and defect that lets an average over the copies, which kills
monomials of large row weight, also kill the terms of large defect.

The proof bounds levels in Gauss filtrations instead of following terms. Each factor lies, entry
by entry, in a shifted filtration whose row and column shifts are potentials: multiples of `ρ`
that telescope along the product (`TauCeti.FrobeniusCycle.pow_mul_copyEntryWeight_eq`), and the
frame changes only cost what the Gauss level of the factor absorbs
(`TauCeti.FrobeniusCycle.conjFrobFactor_mem_gaussFiltration`). Levels add along the ordered product
and pass to its cofactors (`Matrix.mul_mem_entryFiltration`, `Matrix.adjugate_mem_entryFiltration`);
the final potential is `(q - 1) / q` times the defect weight
(`TauCeti.FrobeniusCycle.ite_mul_ite_eq_div_mul_defectWeight`), and symmetric powers add the row
levels (`TauCeti.FrobeniusCycle.blockLetterRep_mem`). Bounds for the weights and their negatives
then confine the weight of a coefficient not divisible by `w ^ c`
(`TauCeti.abs_weight_sub_le_of_not_dvd_coeff`).

## Main definitions

* `TauCeti.FrobeniusCycle.conjFrobGenericMatrix`: the generic factors after a change of frame.
* `TauCeti.FrobeniusCycle.copyWeight`: the weight at a copy of an entry of the generic matrices.

## Main results

* `TauCeti.FrobeniusCycle.substitutionOperator_conjFrobGenericMatrix_mem_gaussFiltration`: for
  `|ε| ≤ 1 / 2`, the entries of row `β` lie at level
  `ε (1 - 1 / q) defect(β) - N n k (ℓ + 2) / (10 P ^ ℓ)` of the Gauss filtration for the weights
  `ε • copyWeight`.
* `TauCeti.FrobeniusCycle.abs_defect_sub_weight_copyWeight_le`: weight against defect.

## References

This is the weight estimate `New.FrobeniusCycle.abs_defect_sub_copyWeight_le`, with
`New.FrobeniusCycle.conjFrobGenericMatrix` and `New.FrobeniusCycle.substitutionOperator_mem`, of
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean`][short-proof]
(commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), reorganised around the entry
filtrations and the copy weights of Tau Ceti.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public noncomputable section

open Matrix MvPolynomial

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k : ℕ}
  (T : FrobeniusCycle W R N)

/-! ### The factors and the weights -/

/-- The factor at `(s, d)` of the Frobenius substitution after a change of frame by `h`: the
generic matrix of the copy `s - d` is conjugated by `h⁻¹` at the letter `s - d`, its entries are
raised to the power `P ^ d`, and the result is conjugated by `h` at the letter `s`. -/
def conjFrobGenericMatrix (h : GL (Fin k) W) (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) R) :=
  T.conjFrobFactor s d h (Matrix.of fun b c ↦ X (s - (d : ZMod N), b, c))

/-- The generic factor after a change of frame is the conjugated Frobenius factor of the copy
`s - d`. -/
theorem conjFrobGenericMatrix_def (h : GL (Fin k) W) (s : ZMod N) (d : ℕ) :
    T.conjFrobGenericMatrix h s d =
      T.conjFrobFactor s d h (Matrix.of fun b c ↦ X (s - (d : ZMod N), b, c)) :=
  (rfl)

/-- Without a change of frame the factors are the entrywise Frobenius powers of the copies. -/
@[simp]
theorem conjFrobGenericMatrix_one :
    T.conjFrobGenericMatrix (1 : GL (Fin k) W) = T.frobGenericMatrix := by
  funext s d
  ext b c
  simp [conjFrobGenericMatrix_def, conjFrobFactor_def]

/-- The weight at the copy `i` of the entry `X (j, b, c)` of the generic matrices, for the root
`(a, a')` and the normalisation `P ^ ℓ`: `T.copyEntryWeight` with the charges `ρ = e_{a'} - e_a`.
It is `ρ b / P ^ ℓ` if `j = i` and `P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ` otherwise. -/
def copyWeight (a a' : Fin k) (i : ZMod N) (ℓ : ℕ) (v : ZMod N × Fin k × Fin k) : ℝ :=
  T.copyEntryWeight (Pi.single a' 1 - Pi.single a 1) i ℓ v.1 v.2.1 v.2.2

/-- Unfolding `copyWeight` at a variable. -/
theorem copyWeight_apply (a a' : Fin k) (i : ZMod N) (ℓ : ℕ) (j : ZMod N) (b c : Fin k) :
    T.copyWeight a a' i ℓ (j, b, c) =
      T.copyEntryWeight (Pi.single a' 1 - Pi.single a 1) i ℓ j b c :=
  (rfl)

/-! ### Potentials -/

/-- The potential of the index `x` after `m` factors at the letter `s`: the charge `ρ x` times
`H = P ^ t / P ^ ℓ` if the product has reached the copy `i` (`t = (s - i).val < m`), and times
`H / q` otherwise. -/
private def potential (a a' : Fin k) (i s : ZMod N) (ℓ m : ℕ) (x : Fin k) : ℝ :=
  (if (s - i).val < m then (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ
    else (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q) *
    (Pi.single a' 1 - Pi.single a 1 : Fin k → ℝ) x

/-- The coefficient `H / q` of the potential before the copy `i` is reached is small. -/
private theorem div_q_mem_Icc (i s : ZMod N) (ℓ : ℕ) :
    (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q ∈ Set.Icc 0 (1 / (5 * (T.P : ℝ) ^ ℓ)) := by
  have := T.neZero
  have hP : (0 : ℝ) < T.P := T.cast_P_pos
  have hq : (0 : ℝ) < T.q := T.cast_q_pos
  refine ⟨by positivity, ?_⟩
  have hb : (5 : ℝ) * (T.P : ℝ) ^ (s - i).val ≤ T.q := by
    exact_mod_cast T.five_mul_P_pow_le_q (s - i)
  rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hP _) hq) (by positivity)]
  nlinarith [pow_pos hP ℓ]

/-- The coefficient `H / q` times a charge, scaled by `|ε| ≤ 1 / 2`, is at most
`1 / (10 P ^ ℓ)` in absolute value. -/
private theorem abs_mul_div_q_mul_le (a a' : Fin k) (i s : ZMod N) (ℓ : ℕ) {ε : ℝ}
    (hε : |ε| ≤ 2⁻¹) (x : Fin k) :
    |ε * ((T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q *
      (Pi.single a' 1 - Pi.single a 1 : Fin k → ℝ) x)| ≤ 1 / (10 * (T.P : ℝ) ^ ℓ) := by
  obtain ⟨hL₀, hL⟩ := T.div_q_mem_Icc i s ℓ
  rw [abs_mul, abs_mul, abs_of_nonneg hL₀]
  calc |ε| * ((T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q *
        |(Pi.single a' 1 - Pi.single a 1 : Fin k → ℝ) x|)
      ≤ 2⁻¹ * (1 / (5 * (T.P : ℝ) ^ ℓ) * 1) := by
        gcongr
        simp only [Pi.sub_apply, Pi.single_apply]
        split_ifs <;> norm_num
    _ = 1 / (10 * (T.P : ℝ) ^ ℓ) := by ring

/-- The potentials before the first factor are at most `1 / (10 P ^ ℓ)` after scaling by
`|ε| ≤ 1 / 2`. -/
private theorem abs_mul_potential_zero_le (a a' : Fin k) (i s : ZMod N) (ℓ : ℕ) {ε : ℝ}
    (hε : |ε| ≤ 2⁻¹) (x : Fin k) :
    |ε * T.potential a a' i s ℓ 0 x| ≤ 1 / (10 * (T.P : ℝ) ^ ℓ) := by
  simpa [potential] using T.abs_mul_div_q_mul_le a a' i s ℓ hε x

/-- The potentials sum to zero over the indices, as the charges do. -/
private theorem sum_potential (a a' : Fin k) (i s : ZMod N) (ℓ m : ℕ) :
    ∑ x, T.potential a a' i s ℓ m x = 0 := by
  simp [potential, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- One factor moves the potentials: `P ^ d` times the weight of the entry `(b, c)` of the copy
`s - d` is the potential of `b` after `d + 1` factors less that of `c` after `d` factors, plus
the correction `H / q * ρ c` when `d = (s - i).val`. -/
private theorem pow_mul_copyWeight_eq (a a' : Fin k) (i s : ZMod N) (ℓ : ℕ) {d : ℕ} (hd : d < N)
    (b c : Fin k) :
    (T.P : ℝ) ^ d * T.copyWeight a a' i ℓ (s - (d : ZMod N), b, c) =
      T.potential a a' i s ℓ (d + 1) b - T.potential a a' i s ℓ d c +
        if d = (s - i).val then (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q *
          (Pi.single a' 1 - Pi.single a 1 : Fin k → ℝ) c else 0 :=
  T.pow_mul_copyEntryWeight_eq _ i s ℓ hd b c

/-! ### Levels of the factors, of their products and of the letter matrices -/

variable {a a' : Fin k} {i : ZMod N} {ℓ : ℕ}

/-- The generic factor at `(s, d)`, `d ≤ ℓ < N`, lies entrywise in the shifted Gauss filtration for
the weights `ε • copyWeight` with row shifts the potentials after `d + 1` factors and column
shifts the potentials after `d` factors, at the base level `-1 / (10 P ^ ℓ)`. -/
private theorem conjFrobGenericMatrix_mem_entryFiltration (hℓ : ℓ < N) (h : GL (Fin k) W)
    {ε : ℝ} (hε : |ε| ≤ 2⁻¹) (s : ZMod N) {d : ℕ} (hd : d ≤ ℓ) :
    T.conjFrobGenericMatrix h s d ∈
      entryFiltration (gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ))
        (ε • T.potential a a' i s ℓ (d + 1)) (ε • T.potential a a' i s ℓ d)
        (-(1 / (10 * (T.P : ℝ) ^ ℓ))) := by
  have hP : (0 : ℝ) < (T.P : ℝ) ^ ℓ := pow_pos T.cast_P_pos ℓ
  have hPd : ((T.P ^ d : ℕ) : ℝ) ≤ (T.P : ℝ) ^ ℓ := by
    push_cast
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr T.P_pos) hd
  -- Every scaled weight is at most `1 / P ^ ℓ` in absolute value.
  have h_small (v : ZMod N × Fin k × Fin k) :
      |(ε • T.copyWeight a a' i ℓ) v| ≤ 1 / (T.P : ℝ) ^ ℓ := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    calc |ε| * |T.copyWeight a a' i ℓ v| ≤ 2⁻¹ * (2 / (T.P : ℝ) ^ ℓ) :=
          mul_le_mul hε (T.abs_copyEntryWeight_le _ (fun j ↦ by
            simp only [Pi.sub_apply, Pi.single_apply]
            split_ifs <;> norm_num) _ _ _ _ _) (abs_nonneg _) (by norm_num)
      _ = 1 / (T.P : ℝ) ^ ℓ := by ring
  rw [mem_entryFiltration_iff]
  intro b c
  have hfac := T.conjFrobFactor_mem_gaussFiltration s d h (fun x y ↦ (s - (d : ZMod N), x, y)) b c
    (c := ε • T.copyWeight a a' i ℓ) (b := -(1 / (T.P : ℝ) ^ ℓ))
    (fun x y ↦ neg_le_of_abs_le (h_small _)) (by
      obtain ⟨h_lo, h_hi⟩ := abs_le.1 (h_small (s - (d : ZMod N), b, c))
      have h_two : (2 : ℝ) / (T.P : ℝ) ^ ℓ = 1 / (T.P : ℝ) ^ ℓ + 1 / (T.P : ℝ) ^ ℓ := by ring
      calc ((T.P ^ d : ℕ) : ℝ) * ((ε • T.copyWeight a a' i ℓ) (s - (d : ZMod N), b, c) -
            -(1 / (T.P : ℝ) ^ ℓ)) ≤ (T.P : ℝ) ^ ℓ * (2 / (T.P : ℝ) ^ ℓ) := by
            gcongr
            linarith
        _ = 2 := by field_simp)
  refine antitone_gaussFiltration (antitone_adicFiltration _) ?_ hfac
  -- One step of the product moves the potentials, up to one correction of size `H / q`.
  have h_level : ((T.P ^ d : ℕ) : ℝ) * (ε * T.copyWeight a a' i ℓ (s - (d : ZMod N), b, c)) =
      ε * ((T.P : ℝ) ^ d * T.copyWeight a a' i ℓ (s - (d : ZMod N), b, c)) := by
    push_cast
    ring
  have hδ : (0 : ℝ) ≤ 1 / (10 * (T.P : ℝ) ^ ℓ) := by positivity
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h_level, T.pow_mul_copyWeight_eq a a' i s ℓ (hd.trans_lt hℓ) b c]
  split_ifs
  · linarith [(abs_le.1 (T.abs_mul_div_q_mul_le a a' i s ℓ hε c)).1]
  · linarith

/-- The product `ψ (m - 1) ⋯ ψ 0` of the first `m ≤ ℓ + 1` generic factors at the letter `s` has
row shifts the potentials after `m` factors, column shifts the initial potentials, and base level
`-m / (10 P ^ ℓ)`. -/
private theorem prod_conjFrobGenericMatrix_mem_entryFiltration (hℓ : ℓ < N) (h : GL (Fin k) W)
    {ε : ℝ} (hε : |ε| ≤ 2⁻¹) (s : ZMod N) {m : ℕ} (hm : m ≤ ℓ + 1) :
    ((List.range m).map (T.conjFrobGenericMatrix h s)).reverse.prod ∈
      entryFiltration (gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ))
        (ε • T.potential a a' i s ℓ m) (ε • T.potential a a' i s ℓ 0)
        (-(m * (1 / (10 * (T.P : ℝ) ^ ℓ)))) := by
  induction m with
  | zero =>
    simpa using one_mem_entryFiltration
      (F := gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ))
      (ε • T.potential a a' i s ℓ 0)
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append]
    have h_mul := mul_mem_entryFiltration
      (T.conjFrobGenericMatrix_mem_entryFiltration hℓ h hε s (Nat.lt_succ_iff.1 hm))
      (ih (by omega))
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one]
    convert h_mul using 2
    push_cast
    ring

/-- Every entry in row `b` of the letter matrix at `s` of the substitution with the generic
factors after a change of frame lies at level `ε (1 - 1 / q)` times the defect weight of
`(b, s)` at `i + ℓ`, less `k (ℓ + 2) / (10 P ^ ℓ)`. -/
private theorem substitutionLetterMatrix_mem (haa' : a < a') (hℓ : ℓ < N) (h : GL (Fin k) W)
    {ε : ℝ} (hε : |ε| ≤ 2⁻¹) (s : ZMod N) (b c : Fin k) :
    T.substitutionLetterMatrix a'.val ℓ (T.conjFrobGenericMatrix h) s b c ∈
      gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ)
        (ε * (((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s)) -
          k * (ℓ + 2) * (1 / (10 * (T.P : ℝ) ^ ℓ))) := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Fin.pos b)
  set m := ℓ + if T.IsDeep a'.val (b, s) then 1 else 0 with hm_def
  have hm : m ≤ ℓ + 1 := by grind
  have hmR : (m : ℝ) ≤ ℓ + 1 := by exact_mod_cast hm
  have hprod := T.prod_conjFrobGenericMatrix_mem_entryFiltration (a := a) (a' := a') (i := i) hℓ h
    hε s hm
  -- The potential after the last factor is `± (1 - 1 / q)` times the defect weight.
  have he := T.ite_mul_ite_eq_div_mul_defectWeight haa' i s hℓ b
  simp only [← hm_def] at he
  obtain ⟨h_init₁, h_init₂⟩ := abs_le.1 (T.abs_mul_potential_zero_le a a' i s ℓ hε c)
  have hδ : (0 : ℝ) ≤ 1 / (10 * (T.P : ℝ) ^ ℓ) := by positivity
  rw [substitutionLetterMatrix_apply]
  simp only [← hm_def]
  cases hs : T.isEven s
  · -- At an odd letter the entry is a cofactor, and the potentials sum to zero.
    simp only [hs, Bool.false_eq_true, ite_false] at he ⊢
    have he' : ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s) =
        -T.potential a a' i s ℓ m b := by
      rw [← he, potential]
      ring
    have hadj := mem_entryFiltration_iff.1 (adjugate_mem_entryFiltration hprod) c b
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_potential, mul_zero, sub_zero,
      add_zero, Fintype.card_fin, nsmul_eq_mul] at hadj
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Fin.pos b).ne'), Nat.cast_one] at hadj
    rw [transpose_apply]
    refine antitone_gaussFiltration (antitone_adicFiltration _) ?_ hadj
    rw [he']
    generalize 1 / (10 * (T.P : ℝ) ^ ℓ) = δ at *
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmR hδ)
      (sub_nonneg.2 hk), mul_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) hδ,
      mul_nonneg (zero_le_one.trans hk) hδ]
  · simp only [hs, ite_true] at he ⊢
    have he' : ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s) =
        T.potential a a' i s ℓ m b := by
      rw [← he, potential]
    have hent := mem_entryFiltration_iff.1 hprod b c
    simp only [Pi.smul_apply, smul_eq_mul] at hent
    refine antitone_gaussFiltration (antitone_adicFiltration _) ?_ hent
    rw [he']
    generalize 1 / (10 * (T.P : ℝ) ^ ℓ) = δ at *
    nlinarith [mul_le_mul_of_nonneg_right hmR hδ,
      mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ (ℓ + 2) * δ)]

/-! ### The substitution operator -/

/-- Let `ℓ < N`, `a < a'` and `|ε| ≤ 1 / 2`. Every entry in row `β` of the substitution operator
with the generic factors after a change of frame by `h` lies at level
`ε (1 - 1 / q) defect(β) - N n k (ℓ + 2) / (10 P ^ ℓ)` of the Gauss filtration over the `w`-adic
filtration for the weights `ε • T.copyWeight a a' i ℓ`; the defect is taken at the letter
`i + ℓ`. -/
theorem substitutionOperator_conjFrobGenericMatrix_mem_gaussFiltration (haa' : a < a')
    (i : ZMod N) (hℓ : ℓ < N) (n : ℕ) (h : GL (Fin k) W) {ε : ℝ} (hε : |ε| ≤ 2⁻¹)
    (β γ : Exponent N k n) :
    T.substitutionOperator a'.val ℓ n (T.conjFrobGenericMatrix h) β γ ∈
      gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ)
        (ε * (((T.q : ℝ) - 1) / T.q * T.defect a a' (i + (ℓ : ZMod N)) β.val) -
          N * n * k * (ℓ + 2) / (10 * (T.P : ℝ) ^ ℓ)) := by
  have := T.neZero
  have hrow := blockLetterRep_mem
    (gaussFiltration (adicFiltration T.w) (ε • T.copyWeight a a' i ℓ))
    (x := fun y ↦ ε * (((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) y) -
      k * (ℓ + 2) * (1 / (10 * (T.P : ℝ) ^ ℓ)))
    (fun s b c ↦ T.substitutionLetterMatrix_mem haa' hℓ h hε s b c) β γ
  -- The rows have degree `n` in each of the `N` letters.
  have hdeg : ∑ y, (β.val y : ℝ) = N * n := by
    rw [Fintype.sum_prod_type_right]
    simp [← Nat.cast_sum, β.property, ZMod.card]
  have hsplit : Finsupp.weight (fun y ↦ ε * (((T.q : ℝ) - 1) / T.q *
      T.defectWeight a a' (i + (ℓ : ZMod N)) y) - k * (ℓ + 2) * (1 / (10 * (T.P : ℝ) ^ ℓ))) β.val =
      ε * (((T.q : ℝ) - 1) / T.q * T.defect a a' (i + (ℓ : ZMod N)) β.val) -
        (N * n) * (k * (ℓ + 2) * (1 / (10 * (T.P : ℝ) ^ ℓ))) := by
    rw [Finsupp.weight_eq_sum, coe_defect, Finsupp.weight_eq_sum, ← hdeg]
    simp only [nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [substitutionOperator_def]
  convert hrow using 2
  rw [hsplit]
  ring

/-- **Weight against defect.** Let `T` be a Frobenius cycle with `N` letters (`P = T.P`,
`q = P ^ N`, `w = T.w`, `w ^ 2 = p`), let `a < a'`, `ℓ < N` and `N n k (ℓ + 2) ≤ P ^ ℓ`, and let
`h ∈ GL_k(W)`. In the substitution operator with the generic factors after a change of frame by
`h`, let the coefficient of the monomial `ν` in the entry `(β, γ)` not be divisible by `w ^ c`.
Then the weight of `ν` at the copy `i`, for the weights `T.copyWeight a a' i ℓ`, is within `2 c`
of the defect of `β` at the letter `i + ℓ`. -/
theorem abs_defect_sub_weight_copyWeight_le (haa' : a < a') (i : ZMod N) {n : ℕ} (hℓ : ℓ < N)
    (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (h : GL (Fin k) W) {c : ℕ} {β γ : Exponent N k n}
    {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.w ^ c ∣
      (T.substitutionOperator a'.val ℓ n (T.conjFrobGenericMatrix h) β γ).coeff ν) :
    |T.defect a a' (i + (ℓ : ZMod N)) β.val - Finsupp.weight (T.copyWeight a a' i ℓ) ν| ≤
      2 * c := by
  have := T.neZero
  set Δ := T.defect a a' (i + (ℓ : ZMod N)) β.val
  set E := ((T.q : ℝ) - 1) / T.q * Δ
  set D := Finsupp.weight (T.copyWeight a a' i ℓ) ν
  set e : ℝ := N * n * k * (ℓ + 2) / (10 * (T.P : ℝ) ^ ℓ)
  have he : e ≤ 10⁻¹ := by
    have hP : (0 : ℝ) < (T.P : ℝ) ^ ℓ := pow_pos T.cast_P_pos ℓ
    have h_cast : (N * n * k * (ℓ + 2) : ℝ) ≤ (T.P : ℝ) ^ ℓ := by exact_mod_cast h_size
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- The bounds for the weights `± copyWeight / 2` confine `D / 2` to within `e + c - 1` of
  -- `E / 2`.
  have hpos := T.substitutionOperator_conjFrobGenericMatrix_mem_gaussFiltration haa' i hℓ n h
    (ε := 2⁻¹) (by norm_num [abs_of_pos]) β γ
  have hneg := T.substitutionOperator_conjFrobGenericMatrix_mem_gaussFiltration haa' i hℓ n h
    (ε := -2⁻¹) (by norm_num [abs_of_pos]) β γ
  rw [neg_smul] at hneg
  have h_bound := abs_weight_sub_le_of_not_dvd_coeff (t := 2⁻¹ * E) (e := e) hpos
    (by convert hneg using 2; ring) h_coeff
  rw [Finsupp.weight_smul_left, smul_eq_mul] at h_bound
  -- The defect and `(1 - 1 / q)` times it differ by `|Δ| / q ≤ 2 n / q ≤ 1`.
  have hq : (0 : ℝ) < T.q := T.cast_q_pos
  have hn_le_q : (2 * n : ℝ) ≤ T.q := by
    have h1 : 2 * n ≤ N * n * k * (ℓ + 2) := by
      calc 2 * n = 1 * n * 1 * 2 := by ring
        _ ≤ N * n * k * (ℓ + 2) := by
          gcongr
          exacts [NeZero.pos N, Fin.pos a, Nat.le_add_left 2 ℓ]
    have h2 : T.P ^ ℓ ≤ T.q := by
      rw [T.q_def]
      exact Nat.pow_le_pow_right T.P_pos hℓ.le
    exact_mod_cast h1.trans (h_size.trans h2)
  have hΔ : |Δ| ≤ 2 * n := T.abs_defect_le a a' _ fun s ↦ (β.property s).le
  have h_rest : |Δ - E| ≤ 1 := by
    rw [show Δ - E = Δ / T.q by simp only [E]; field_simp; ring, abs_div, abs_of_pos hq,
      div_le_one hq]
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 h_bound
  obtain ⟨h₃, h₄⟩ := abs_le.1 h_rest
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TauCeti.FrobeniusCycle
