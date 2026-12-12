/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Basic
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Vertex.Reconstruction

/-!
# The polynomial beta-gamma vertex algebra

The carrier is the polynomial algebra on two countable families of variables. Beta modes
create at negative indices and gamma modes create at nonpositive indices; the physical
gamma index is shifted by one from the normalized state-field index.

The modes satisfy the Weyl relations. Their fields are local and translation covariant,
and, when the polynomial carrier has torsion-free additive group (`HasUniqueDiv`),
reconstruct the full formal vertex algebra `TauCeti.BetaGamma.formalVertexAxioms` with vacuum 1.
The translation derivation raises each creation level with its natural multiplicity.

## References

* Fedor K. Popov, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
  faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/BetaGammaField.lean`,
  for the formalization, with Leonardo Rastelli's informal mathematical contribution.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.BetaGamma

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- The beta mode: creation at negative indices, differentiation at nonnegative indices. -/
def betaMode {R : Type*} [CommSemiring R] (n : ℤ) : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  oscLower R (fun i : ℕ ⊕ ℕ ↦ i.isRight)
    (if 0 ≤ n then Sum.inr n.toNat else Sum.inl (-n - 1).toNat)

/-- The gamma mode in physical indexing: creation for indices at most zero. -/
def gammaMode (n : ℤ) : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  oscRaise R (fun i : ℕ ⊕ ℕ ↦ i.isRight)
    (if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat)

/-- Nonnegative beta modes act by partial differentiation. -/
@[simp]
theorem betaMode_apply_of_nonneg {R : Type*} [CommSemiring R] {n : ℤ} (hn : 0 ≤ n)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) : betaMode n p = pderiv (Sum.inr n.toNat) p := by
  simp only [betaMode, ite_eq_left hn]
  exact oscLower_apply_of_pos (p := fun i : ℕ ⊕ ℕ ↦ i.isRight) (by rfl) p

/-- Negative beta modes act by multiplication by a creation variable. -/
@[simp]
theorem betaMode_apply_of_neg {R : Type*} [CommSemiring R] {n : ℤ} (hn : n < 0)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) : betaMode n p = X (Sum.inl (-n - 1).toNat) * p := by
  simp only [betaMode, ite_eq_right (not_le.mpr hn)]
  exact oscLower_apply_of_neg (p := fun i : ℕ ⊕ ℕ ↦ i.isRight) (by simp) p

/-- Positive gamma modes act by the negative partial derivative. -/
@[simp]
theorem gammaMode_apply_of_pos {n : ℤ} (hn : 0 < n)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) : gammaMode n p = -pderiv (Sum.inl (n - 1).toNat) p := by
  simp only [gammaMode, ite_eq_left hn]
  exact oscRaise_apply_of_neg (by simp) p

/-- Nonpositive gamma modes act by multiplication by a creation variable. -/
@[simp]
theorem gammaMode_apply_of_nonpos {n : ℤ} (hn : n ≤ 0)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) : gammaMode n p = X (Sum.inr (-n).toNat) * p := by
  simp only [gammaMode, ite_eq_right (not_lt.mpr hn)]
  exact oscRaise_apply_of_pos (p := fun i : ℕ ⊕ ℕ ↦ i.isRight) (by simp) p

/-- Every nonnegative beta mode annihilates the vacuum. -/
@[simp 1100]
theorem betaMode_apply_one_of_nonneg {R : Type*} [CommSemiring R] {n : ℤ} (hn : 0 ≤ n) :
    betaMode n (1 : MvPolynomial (ℕ ⊕ ℕ) R) = 0 := by
  simp [hn]

/-- Every positive gamma mode annihilates the vacuum. -/
@[simp 1100]
theorem gammaMode_apply_one_of_pos {n : ℤ} (hn : 0 < n) :
    gammaMode n (1 : MvPolynomial (ℕ ⊕ ℕ) R) = 0 := by
  simp [hn]

/-- The beta and gamma modes satisfy the Weyl commutation relation on every polynomial. -/
theorem betaMode_gammaMode_sub_gammaMode_betaMode (m n : ℤ) (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    betaMode m (gammaMode n p) - gammaMode n (betaMode m p) =
      if m + n = 0 then p else 0 := by
  classical
  let i : ℕ ⊕ ℕ := if 0 ≤ m then Sum.inr m.toNat else Sum.inl (-m - 1).toNat
  let j : ℕ ⊕ ℕ := if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat
  have hij : i = j ↔ m + n = 0 := by
    by_cases hm : 0 ≤ m <;> by_cases hn : 0 < n <;> simp [i, j, hm, hn] <;> omega
  have h := congrArg (fun f : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) ↦ f p)
    (oscLower_mul_oscRaise (K := R) (p := fun i : ℕ ⊕ ℕ ↦ i.isRight) i j)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h
  have hid : (if i = j then (1 : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R)) else 0) p =
      if i = j then p else 0 := by
    split_ifs <;> simp only [one_apply_eq_self, LinearMap.zero_apply]
  rw [hid] at h
  simp only [betaMode, gammaMode]
  rw [h, add_sub_cancel_left]
  simp only [hij]

/-- The beta modes commute on every polynomial. -/
theorem betaMode_comm {R : Type*} [CommSemiring R] (m n : ℤ) (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    betaMode m (betaMode n p) = betaMode n (betaMode m p) := by
  simp only [betaMode]
  exact congrArg (fun f : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) ↦ f p)
    (commute_oscLower (K := R) (p := fun i : ℕ ⊕ ℕ ↦ i.isRight)
      (if 0 ≤ m then Sum.inr m.toNat else Sum.inl (-m - 1).toNat)
      (if 0 ≤ n then Sum.inr n.toNat else Sum.inl (-n - 1).toNat)).eq

/-- The gamma modes commute on every polynomial. -/
theorem gammaMode_comm (m n : ℤ) (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    gammaMode m (gammaMode n p) = gammaMode n (gammaMode m p) := by
  simp only [gammaMode]
  exact congrArg (fun f : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) ↦ f p)
    (commute_oscRaise (K := R) (p := fun i : ℕ ⊕ ℕ ↦ i.isRight)
      (if 0 < m then Sum.inl (m - 1).toNat else Sum.inr (-m).toNat)
      (if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat)).eq

/-- Both mode families truncate on each polynomial, with the same finite-variable bound. -/
theorem exists_forall_mode_apply_eq_zero (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → betaMode n p = 0 ∧ gammaMode n p = 0 := by
  obtain ⟨N, hN⟩ := MvPolynomial.exists_forall_pderiv_eq_zero p (Sum.elim id id)
  refine ⟨N + 1, fun n hn ↦ ⟨?_, ?_⟩⟩
  · rw [betaMode_apply_of_nonneg (by omega), hN (Sum.inr n.toNat) (by simp; omega)]
  · rw [gammaMode_apply_of_pos (by omega),
      hN (Sum.inl (n - 1).toNat) (by simp; omega), neg_zero]

/-- The beta field, with normalized modes equal to the physical beta modes. -/
def betaField : VertexOperator R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  VertexOperator.of_coeff (fun j ↦ betaMode (-j - 1)) fun p ↦ by
    obtain ⟨N, hN⟩ := exists_forall_mode_apply_eq_zero p
    refine ⟨-(N : ℤ), fun j hj ↦ ?_⟩
    by_contra h
    exact hj (hN (-j - 1) (by omega)).1

/-- The gamma field; its normalized mode n is the physical gamma mode n + 1. -/
def gammaField : VertexOperator R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  VertexOperator.of_coeff (fun j ↦ gammaMode (-j)) fun p ↦ by
    obtain ⟨N, hN⟩ := exists_forall_mode_apply_eq_zero p
    refine ⟨-(N : ℤ), fun j hj ↦ ?_⟩
    by_contra h
    exact hj (hN (-j) (by omega)).2

/-- The normalized beta-field coefficients are the physical beta modes. -/
@[simp]
theorem ncoeff_betaField (n : ℤ) : (betaField (R := R))[[n]] = betaMode n := by
  rw [betaField, VertexOperator.ncoeff_of_coeff]
  congr 1
  omega

/-- The gamma field's normalized index differs by one from its physical index. -/
@[simp]
theorem ncoeff_gammaField (n : ℤ) : (gammaField (R := R))[[n]] = gammaMode (n + 1) := by
  rw [gammaField, VertexOperator.ncoeff_of_coeff]
  congr 1
  omega

/-- A submodule containing the vacuum and stable under both mode families is the whole Fock
space. -/
theorem eq_top_of_vacuum_mem (W : Submodule R (MvPolynomial (ℕ ⊕ ℕ) R)) (hvac : 1 ∈ W)
    (hbeta : ∀ n p, p ∈ W → betaMode n p ∈ W)
    (hgamma : ∀ n p, p ∈ W → gammaMode n p ∈ W) : W = ⊤ := by
  suffices hall : ∀ p : MvPolynomial (ℕ ⊕ ℕ) R, p ∈ W by
    exact top_unique (fun p _ ↦ hall p)
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [C_eq_smul_one] using W.smul_mem r hvac
  | add p q hp hq => exact W.add_mem hp hq
  | mul_X p i hp =>
    cases i with
    | inl k =>
      have h := hbeta (-(k : ℤ) - 1) p hp
      rw [betaMode_apply_of_neg (by omega)] at h
      simpa [mul_comm] using h
    | inr k =>
      have h := hgamma (-(k : ℤ)) p hp
      rw [gammaMode_apply_of_nonpos (by omega)] at h
      simpa [mul_comm] using h

/-- The beta-zero mode contracts the gamma-zero creation on the vacuum. -/
theorem betaMode_zero_gammaMode_zero_one :
    betaMode 0 (gammaMode 0 (1 : MvPolynomial (ℕ ⊕ ℕ) R)) = 1 := by
  rw [gammaMode_apply_of_nonpos (n := 0) (by omega),
    betaMode_apply_of_nonneg (n := 0) (by omega)]
  simp

/-- The gamma-one mode contracts beta-minus-one creation with the opposite sign. -/
theorem gammaMode_one_betaMode_neg_one_one :
    gammaMode 1 (betaMode (-1) (1 : MvPolynomial (ℕ ⊕ ℕ) R)) = -1 := by
  rw [betaMode_apply_of_neg (n := -1) (by omega),
    gammaMode_apply_of_pos (n := 1) (by omega)]
  simp

/-- Beta-beta contraction vanishes on the first beta creation. -/
theorem betaMode_zero_betaMode_neg_one_one_eq_zero {R : Type*} [CommSemiring R] :
    betaMode 0 (betaMode (-1) (1 : MvPolynomial (ℕ ⊕ ℕ) R)) = 0 := by
  rw [betaMode_apply_of_neg (n := -1) (by omega),
    betaMode_apply_of_nonneg (n := 0) (by omega)]
  simp

/-- Gamma-gamma contraction vanishes on the first gamma creation. -/
theorem gammaMode_one_gammaMode_zero_one_eq_zero :
    gammaMode 1 (gammaMode 0 (1 : MvPolynomial (ℕ ⊕ ℕ) R)) = 0 := by
  rw [gammaMode_apply_of_nonpos (n := 0) (by omega),
    gammaMode_apply_of_pos (n := 1) (by omega)]
  simp

/-- The beta field is local of order zero with itself. -/
theorem isLocalOfOrder_betaField_self :
    (betaField (R := R)).IsLocalOfOrder betaField 0 := by
  apply VertexOperator.isLocalOfOrder_zero_iff.mpr
  intro m n
  rw [ncoeff_betaField, ncoeff_betaField]
  apply LinearMap.ext
  intro p
  exact betaMode_comm m n p

/-- The gamma field is local of order zero with itself. -/
theorem isLocalOfOrder_gammaField_self :
    (gammaField (R := R)).IsLocalOfOrder gammaField 0 := by
  apply VertexOperator.isLocalOfOrder_zero_iff.mpr
  intro m n
  rw [ncoeff_gammaField, ncoeff_gammaField]
  apply LinearMap.ext
  intro p
  exact gammaMode_comm (m + 1) (n + 1) p

/-- The derivation sending each creation variable `X i` to
`(level i + 1) • X (successor i)`, used as translation by the reconstructed vertex algebra. -/
def translation {R : Type*} [CommSemiring R] :
    Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) :=
  mkDerivation R fun i ↦ (Sum.elim id id i + 1) • X (Sum.map Nat.succ Nat.succ i)

/-- Translation on a creation variable. -/
@[simp]
theorem translation_X {R : Type*} [CommSemiring R] (i : ℕ ⊕ ℕ) :
    translation (X i : MvPolynomial (ℕ ⊕ ℕ) R) =
      (Sum.elim id id i + 1) • X (Sum.map Nat.succ Nat.succ i) := by
  exact mkDerivation_X R _ i

/-- The beta and gamma fields are mutually local of order at most one. -/
theorem isLocalOfOrder_betaField_gammaField :
    (betaField (R := R)).IsLocalOfOrder gammaField 1 := by
  classical
  apply VertexOperator.isLocalOfOrder_iff.mpr
  intro m n
  rw [Finset.sum_antidiagonal_choose_succ_nsmul
    (fun i j ↦ (-1 : ℤ) ^ j • ((betaField (R := R))[[m + i]] * gammaField[[n + j]] -
      gammaField[[n + j]] * betaField[[m + i]])) 0]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Nat.choose_zero_right, one_smul, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
    zero_add, add_zero]
  apply LinearMap.ext
  intro p
  simp only [ncoeff_betaField, ncoeff_gammaField, LinearMap.add_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, neg_smul, one_smul,
    LinearMap.neg_apply, LinearMap.zero_apply]
  rw [betaMode_gammaMode_sub_gammaMode_betaMode, betaMode_gammaMode_sub_gammaMode_betaMode]
  have h : m + (n + 1 + 1) = (m + 1) + (n + 1) := by omega
  rw [h, neg_add_cancel]

private theorem pderiv_successor_translation_X (i j : ℕ ⊕ ℕ) :
    pderiv (Sum.map Nat.succ Nat.succ i)
        (translation (X j : MvPolynomial (ℕ ⊕ ℕ) R)) =
      (Sum.elim id id i + 1) • pderiv i (X j) := by
  classical
  have h := translation_X (R := R) j
  rw [h, map_nsmul, pderiv_X, pderiv_X]
  have hi : Sum.map Nat.succ Nat.succ j = Sum.map Nat.succ Nat.succ i ↔ j = i := by
    cases i <;> cases j <;> simp
  simp only [Pi.single_apply, hi]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

private theorem pderiv_successor_translation (i : ℕ ⊕ ℕ) :
    ⁅pderiv (R := R) (σ := ℕ ⊕ ℕ) (Sum.map Nat.succ Nat.succ i),
      translation (R := R)⁆ =
      (Sum.elim id id i + 1) • pderiv i := by
  apply MvPolynomial.derivation_ext
  intro j
  classical
  rw [Derivation.commutator_apply, pderiv_successor_translation_X]
  have hz : translation
      (pderiv (Sum.map Nat.succ Nat.succ i) (X j : MvPolynomial (ℕ ⊕ ℕ) R)) = 0 := by
    simp [pderiv_X, Pi.single_apply, apply_ite, Derivation.map_one_eq_zero]
  rw [hz, sub_zero]
  simp only [smul_apply]

private theorem pderiv_zero_translation (i : ℕ ⊕ ℕ) (hi : Sum.elim id id i = 0) :
    ⁅pderiv (R := R) (σ := ℕ ⊕ ℕ) i, translation (R := R)⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro j
  classical
  rw [Derivation.commutator_apply]
  have hz : translation (pderiv i (X j : MvPolynomial (ℕ ⊕ ℕ) R)) = 0 := by
    simp [pderiv_X, Pi.single_apply, apply_ite, Derivation.map_one_eq_zero]
  rw [hz, sub_zero]
  have h := translation_X (R := R) j
  rw [h, map_nsmul, pderiv_X]
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;>
    subst hi <;> cases j <;> simp

/-- Translation commuted with multiplication by one creation variable. -/
theorem translation_X_mul_sub_X_mul_translation (i : ℕ ⊕ ℕ)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    translation (X i * p) - X i * translation p =
      ((Sum.elim id id i + 1 : ℕ) : ℤ) •
        (X (Sum.map Nat.succ Nat.succ i) * p) := by
  rw [natCast_zsmul, translation.leibniz, translation_X]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private theorem translation_pderiv_successor (i : ℕ ⊕ ℕ)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    translation (pderiv (Sum.map Nat.succ Nat.succ i) p) -
        pderiv (Sum.map Nat.succ Nat.succ i) (translation p) =
      -(((Sum.elim id id i + 1 : ℕ) : ℤ) • pderiv i p) := by
  rw [natCast_zsmul]
  have h := DFunLike.congr_fun (pderiv_successor_translation (R := R) i) p
  rw [Derivation.commutator_apply, smul_apply] at h
  simpa only [neg_sub] using congrArg Neg.neg h

private theorem translation_pderiv_of_level_zero (i : ℕ ⊕ ℕ)
    (hi : Sum.elim id id i = 0) (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    translation (pderiv i p) = pderiv i (translation p) := by
  have h := DFunLike.congr_fun (pderiv_zero_translation (R := R) i hi) p
  rw [Derivation.commutator_apply, zero_apply] at h
  exact (sub_eq_zero.mp h).symm

/-- The normalized beta modes satisfy translation covariance at every signed index. -/
theorem translation_betaMode_sub_betaMode_translation (n : ℤ)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    translation (betaMode n p) - betaMode n (translation p) =
      (-n) • betaMode (n - 1) p := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hindex : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
    have hnext : (-((-(k : ℤ) - 1) - 1) - 1).toNat = k + 1 := by omega
    have hcoeff : -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [betaMode_apply_of_neg (by omega), betaMode_apply_of_neg (by omega),
      betaMode_apply_of_neg (by omega), hindex, hnext, hcoeff]
    exact translation_X_mul_sub_X_mul_translation (Sum.inl k) p
  · rw [neg_zero, zero_smul, betaMode_apply_of_nonneg (by omega),
      betaMode_apply_of_nonneg (by omega), Int.toNat_zero,
      translation_pderiv_of_level_zero (Sum.inr 0) rfl, sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hindex : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
    rw [betaMode_apply_of_nonneg (by omega), betaMode_apply_of_nonneg (by omega),
      betaMode_apply_of_nonneg (by omega), Int.toNat_natCast, hindex, neg_smul]
    exact translation_pderiv_successor (Sum.inr k) p

/-- The physical gamma modes have the shifted translation coefficient 1-n. -/
theorem translation_gammaMode_sub_gammaMode_translation (n : ℤ)
    (p : MvPolynomial (ℕ ⊕ ℕ) R) :
    translation (gammaMode n p) - gammaMode n (translation p) =
      (1 - n) • gammaMode (n - 1) p := by
  by_cases hn : n ≤ 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hnext : (-(-(k : ℤ) - 1)).toNat = k + 1 := by omega
    have hcoeff : 1 - -(k : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [gammaMode_apply_of_nonpos (by omega), gammaMode_apply_of_nonpos (by omega),
      gammaMode_apply_of_nonpos (by omega), Int.neg_neg, Int.toNat_natCast, hnext, hcoeff]
    exact translation_X_mul_sub_X_mul_translation (Sum.inr k) p
  · by_cases h1 : n = 1
    · subst n
      rw [sub_self, zero_smul, gammaMode_apply_of_pos (by omega),
        gammaMode_apply_of_pos (by omega), map_neg, sub_self, Int.toNat_zero,
        translation_pderiv_of_level_zero (Sum.inl 0) rfl, sub_self]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 + 1 : ℕ) : ℤ) :=
        ⟨(n - 2).toNat, by omega⟩
      have hindex : (((k + 1 + 1 : ℕ) : ℤ) - 1).toNat = k + 1 := by omega
      have hprev : ((((k + 1 + 1 : ℕ) : ℤ) - 1) - 1).toNat = k := by omega
      have hcoeff : 1 - ((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
      rw [gammaMode_apply_of_pos (by omega), gammaMode_apply_of_pos (by omega),
        gammaMode_apply_of_pos (by omega), map_neg, hindex, hprev, hcoeff]
      have h := translation_pderiv_successor (Sum.inl k) p
      simp only [Sum.map_inl, Sum.elim_inl, id_eq, Nat.succ_eq_add_one,
        zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at h ⊢
      linear_combination (exp := 1) -h

/-- Translation covariance of the full beta field. -/
theorem lie_translation_ncoeff_betaField (n : ℤ) :
    ⁅(translation (R := R)).toLinearMap, (betaField (R := R))[[n]]⁆ =
      (VertexOperator.derivative betaField)[[n]] := by
  rw [ncoeff_betaField, VertexOperator.ncoeff_derivative, ncoeff_betaField]
  apply LinearMap.ext
  intro p
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, Derivation.coeFn_coe]
    using translation_betaMode_sub_betaMode_translation n p

/-- Translation covariance of the gamma field in normalized state-field indexing. -/
theorem lie_translation_ncoeff_gammaField (n : ℤ) :
    ⁅(translation (R := R)).toLinearMap, (gammaField (R := R))[[n]]⁆ =
      (VertexOperator.derivative gammaField)[[n]] := by
  rw [ncoeff_gammaField, VertexOperator.ncoeff_derivative, ncoeff_gammaField]
  apply LinearMap.ext
  intro p
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, Derivation.coeFn_coe, show 1 - (n + 1) = -n by omega,
    show n + 1 - 1 = n by omega, show n - 1 + 1 = n by omega]
    using translation_gammaMode_sub_gammaMode_translation (n + 1) p

/-- The full beta-gamma formal vertex algebra, reconstructed from its two fields.
The polynomial carrier must have torsion-free additive group, expressed by `HasUniqueDiv`,
as required by the canonical reconstruction constructor. For example, a ℚ-algebra satisfies
this condition, so the complex polynomial carrier gives the original specialization. -/
def formalVertexAxioms [HasUniqueDiv (MvPolynomial (ℕ ⊕ ℕ) R)] :
    TauCeti.FormalVertexAxioms R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  TauCeti.FormalVertexAxioms.ofGeneratingFields
    (F := fun b : Bool ↦ if b then gammaField else betaField)
    (vac := 1) (T := translation.toLinearMap) (translation.map_one_eq_zero)
    (by
      intro b n
      cases b with
      | false => exact lie_translation_ncoeff_betaField n
      | true => exact lie_translation_ncoeff_gammaField n)
    (by
      intro b c
      cases b <;> cases c
      · exact ⟨0, isLocalOfOrder_betaField_self⟩
      · exact ⟨1, isLocalOfOrder_betaField_gammaField⟩
      · exact ⟨1, isLocalOfOrder_betaField_gammaField.symm⟩
      · exact ⟨0, isLocalOfOrder_gammaField_self⟩)
    (by
      intro W hvac hstable
      apply eq_top_of_vacuum_mem W hvac
      · intro n p hp
        simpa only [Bool.false_eq_true, ite_false, ncoeff_betaField] using hstable false n p hp
      · intro n p hp
        simpa only [ite_true, ncoeff_gammaField, sub_add_cancel] using
          hstable true (n - 1) p hp)

/-- The reconstructed vacuum is the constant polynomial one. -/
@[simp]
theorem formalVertexAxioms_vacuum [HasUniqueDiv (MvPolynomial (ℕ ⊕ ℕ) R)] :
    (formalVertexAxioms (R := R)).vacuum = 1 := by
  unfold formalVertexAxioms
  exact TauCeti.FormalVertexAxioms.ofGeneratingFields_vacuum _ _ _ _

/-- The reconstructed translation is the polynomial translation derivation. -/
@[simp]
theorem formalVertexAxioms_translation [HasUniqueDiv (MvPolynomial (ℕ ⊕ ℕ) R)] :
    (formalVertexAxioms (R := R)).translation = translation.toLinearMap := by
  unfold formalVertexAxioms
  exact TauCeti.FormalVertexAxioms.ofGeneratingFields_translation _ _ _ _

/-- The field of the beta creation state is the complete beta field. -/
@[simp]
theorem formalVertexAxioms_field_X_inl_zero [HasUniqueDiv (MvPolynomial (ℕ ⊕ ℕ) R)] :
    (formalVertexAxioms (R := R)).field (X (Sum.inl 0)) = betaField := by
  have h : ((betaField (R := R))[[-1]]) 1 = X (Sum.inl 0) := by
    rw [ncoeff_betaField, betaMode_apply_of_neg (by omega)]
    simp
  unfold formalVertexAxioms
  rw [← h]
  exact TauCeti.FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    _ _ _ _ false

/-- The field of the gamma creation state is the complete gamma field. -/
@[simp]
theorem formalVertexAxioms_field_X_inr_zero [HasUniqueDiv (MvPolynomial (ℕ ⊕ ℕ) R)] :
    (formalVertexAxioms (R := R)).field (X (Sum.inr 0)) = gammaField := by
  have h : ((gammaField (R := R))[[-1]]) 1 = X (Sum.inr 0) := by
    rw [ncoeff_gammaField, gammaMode_apply_of_nonpos (by omega)]
    simp
  unfold formalVertexAxioms
  rw [← h]
  exact TauCeti.FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    _ _ _ _ true

end TauCeti.BetaGamma
