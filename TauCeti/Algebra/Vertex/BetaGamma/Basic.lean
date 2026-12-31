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
import TauCeti.Algebra.MvPolynomial.EulerOperator
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# The polynomial beta-gamma vertex algebra

Fix a type `ι` of beta-gamma pairs; in the free-field realization of an affine algebra these
are the positive roots. The carrier is the polynomial algebra on the variables
`(a, Sum.inl k)` and `(a, Sum.inr k)` for `a : ι` and `k : ℕ`: the beta and gamma creation
variables of the pair `a` at creation level `k`. Beta modes create at negative indices and gamma
modes create at nonpositive indices; the physical gamma index is shifted by one from the
normalized state-field index.

The modes satisfy the Weyl relations `[β_(a,m), γ_(b,n)] = δ_(a,b) δ_(m+n,0)`, all other modes
commuting. The fields are local and translation covariant, and, when the polynomial carrier has
torsion-free additive group (`HasUniqueDiv`), reconstruct the full formal vertex algebra
`TauCeti.BetaGamma.formalVertexAxioms` with vacuum 1. The translation derivation raises each
creation level with its natural multiplicity. The products of the generating states are the
ordered singular parts

`β_a(z) γ_b(w) ∼ δ_(a,b) / (z - w)`, `γ_b(z) β_a(w) ∼ -δ_(a,b) / (z - w)`,

with beta-beta and gamma-gamma products regular
(`TauCeti.BetaGamma.ncoeff_natCast_betaField_X_inr_zero` and its three companions).

## Main definitions

* `TauCeti.BetaGamma.betaMode`, `TauCeti.BetaGamma.gammaMode`: the physical modes of one pair.
* `TauCeti.BetaGamma.betaField`, `TauCeti.BetaGamma.gammaField`: the fields of one pair.
* `TauCeti.BetaGamma.translation`: the translation derivation.
* `TauCeti.BetaGamma.formalVertexAxioms`: the beta-gamma vertex algebra.

## Main results

* `TauCeti.BetaGamma.pderiv_inr_rename_inr_zero` and
  `TauCeti.BetaGamma.pderiv_inl_rename_inr_zero`: derivatives of polynomials in the gamma
  variables of level zero.
* `TauCeti.BetaGamma.betaMode_gammaMode_sub_gammaMode_betaMode`: the Weyl relations.
* `TauCeti.BetaGamma.ncoeff_natCast_betaField_apply`,
  `TauCeti.BetaGamma.ncoeff_natCast_gammaField_apply` and their negative-mode companions: the
  modes of the fields as derivations and multiplications.
* `TauCeti.BetaGamma.ncoeff_normalOrder_gammaField_apply`: the modes of a normal-ordered product
  with the gamma field.
* `TauCeti.BetaGamma.ncoeff_natCast_normalOrder_gammaField_betaField_apply`: the nonnegative
  modes of the current `:γ_a β_b:`.
* `TauCeti.BetaGamma.exists_eq_C_iff_forall_ncoeff_apply_eq_zero`: over a ring with torsion-free
  additive group, the scalar multiples of the vacuum are the states killed by the nonnegative beta
  modes and by the zero modes of the currents `:γ_a β_a:`.
* `TauCeti.BetaGamma.formalVertexAxioms_field_X_inl_zero`,
  `TauCeti.BetaGamma.formalVertexAxioms_field_X_inr_zero`: the creation states of a pair have
  the beta and gamma fields of that pair.
* `TauCeti.BetaGamma.formalVertexAxioms_field_X_inl_mul`,
  `TauCeti.BetaGamma.formalVertexAxioms_field_X_inr_mul`: multiplying by a creation variable is
  an `n`-th product with the beta or gamma field.
* `TauCeti.BetaGamma.formalVertexAxioms_field_X_inr_zero_mul`: multiplying by `γ_(a,0)` is the
  normal-ordered product with the gamma field.
* `TauCeti.BetaGamma.ncoeff_field_rename_inr_zero_of_nonneg`,
  `TauCeti.BetaGamma.ncoeff_neg_one_field_rename_inr_zero`: the products of a function of the gamma
  variables of level zero with a state which does not involve the beta variables.
* `TauCeti.BetaGamma.formalVertexAxioms_field_X_inr_zero_mul_X_inl_zero`,
  `TauCeti.BetaGamma.formalVertexAxioms_field_X_inr_one`: the states with fields `:γ_a β_b:` and
  `∂γ_a`.
* `TauCeti.BetaGamma.eq_formalVertexAxioms`: uniqueness of the beta-gamma vertex algebra.

## References

* Fedor K. Popov, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
  faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/BetaGammaField.lean`,
  for the one-pair formalization, with Leonardo Rastelli's informal mathematical contribution.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.3.3 and §5.4.1, for the Weyl algebra of the positive roots and its Fock module.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.BetaGamma

open MvPolynomial

section Functions

variable {ι R : Type*} [CommSemiring R]

local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))

/-- Only gamma variables of level zero contribute to the derivative of a function. -/
@[simp] theorem pderiv_inr_rename_inr_zero (a : ι) (q : MvPolynomial ι R) (n : ℕ) :
    pderiv (a, Sum.inr n) (γ q) = if n = 0 then γ (pderiv a q) else 0 := by
  split_ifs with h
  · subst n
    exact pderiv_rename (f := fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
      (fun _ _ h ↦ (Prod.mk.inj h).1) _ _
  · exact pderiv_rename_eq_zero_of_notMem_range (by simp [Ne.symm h]) _

/-- A function of the level-zero gamma variables is independent of every beta variable. -/
@[simp] theorem pderiv_inl_rename_inr_zero (a : ι) (q : MvPolynomial ι R) (n : ℕ) :
    pderiv (a, Sum.inl n) (γ q) = 0 :=
  pderiv_rename_eq_zero_of_notMem_range (by simp) _

end Functions

variable {ι R : Type*} [CommRing R]

/-- The beta mode of the pair `a`: creation at negative indices, differentiation at nonnegative
indices. -/
def betaMode {R : Type*} [CommSemiring R] (a : ι) (n : ℤ) :
    Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  oscLower R (fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight)
    (a, if 0 ≤ n then Sum.inr n.toNat else Sum.inl (-n - 1).toNat)

/-- The gamma mode of the pair `a` in physical indexing: creation for indices at most zero. -/
def gammaMode (a : ι) (n : ℤ) : Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  oscRaise R (fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight)
    (a, if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat)

/-- Nonnegative beta modes act by partial differentiation. -/
@[simp]
theorem betaMode_apply_of_nonneg {R : Type*} [CommSemiring R] (a : ι) {n : ℤ} (hn : 0 ≤ n)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) : betaMode a n p = pderiv (a, Sum.inr n.toNat) p := by
  simp only [betaMode, ite_eq_left hn]
  exact oscLower_apply_of_pos (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight) (by rfl) p

/-- Negative beta modes act by multiplication by a creation variable. -/
@[simp]
theorem betaMode_apply_of_neg {R : Type*} [CommSemiring R] (a : ι) {n : ℤ} (hn : n < 0)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    betaMode a n p = X (a, Sum.inl (-n - 1).toNat) * p := by
  simp only [betaMode, ite_eq_right (not_le.mpr hn)]
  exact oscLower_apply_of_neg (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight) (by simp) p

/-- Positive gamma modes act by the negative partial derivative. -/
@[simp]
theorem gammaMode_apply_of_pos (a : ι) {n : ℤ} (hn : 0 < n)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    gammaMode a n p = -pderiv (a, Sum.inl (n - 1).toNat) p := by
  simp only [gammaMode, ite_eq_left hn]
  exact oscRaise_apply_of_neg (by simp) p

/-- Nonpositive gamma modes act by multiplication by a creation variable. -/
@[simp]
theorem gammaMode_apply_of_nonpos (a : ι) {n : ℤ} (hn : n ≤ 0)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) : gammaMode a n p = X (a, Sum.inr (-n).toNat) * p := by
  simp only [gammaMode, ite_eq_right (not_lt.mpr hn)]
  exact oscRaise_apply_of_pos (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight) (by simp) p

/-- Every nonnegative beta mode annihilates the vacuum. -/
@[simp 1100]
theorem betaMode_apply_one_of_nonneg {R : Type*} [CommSemiring R] (a : ι) {n : ℤ}
    (hn : 0 ≤ n) : betaMode a n (1 : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) = 0 := by
  simp [hn]

/-- Every positive gamma mode annihilates the vacuum. -/
@[simp 1100]
theorem gammaMode_apply_one_of_pos (a : ι) {n : ℤ} (hn : 0 < n) :
    gammaMode a n (1 : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) = 0 := by
  simp [hn]

/-- The beta and gamma modes satisfy the Weyl commutation relations on every polynomial:
`[β_(a,m), γ_(b,n)] = δ_(a,b) δ_(m+n,0)`. -/
theorem betaMode_gammaMode_sub_gammaMode_betaMode [DecidableEq ι] (a b : ι) (m n : ℤ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    betaMode a m (gammaMode b n p) - gammaMode b n (betaMode a m p) =
      if a = b ∧ m + n = 0 then p else 0 := by
  let i : ι × (ℕ ⊕ ℕ) := (a, if 0 ≤ m then Sum.inr m.toNat else Sum.inl (-m - 1).toNat)
  let j : ι × (ℕ ⊕ ℕ) := (b, if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat)
  have hij : i = j ↔ a = b ∧ m + n = 0 := by
    simp only [i, j, Prod.mk.injEq, and_congr_right_iff]
    intro _
    by_cases hm : 0 ≤ m <;> by_cases hn : 0 < n <;> simp [hm, hn] <;> omega
  have h := congrArg (fun f : Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) ↦ f p)
    (oscLower_mul_oscRaise (K := R) (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight) i j)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h
  have hid : (if i = j then (1 : Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) else 0) p =
      if i = j then p else 0 := by
    split_ifs <;> simp only [one_apply_eq_self, LinearMap.zero_apply]
  rw [hid] at h
  simp only [betaMode, gammaMode]
  rw [h, add_sub_cancel_left]
  simp only [hij]

/-- The beta modes commute on every polynomial. -/
theorem betaMode_comm {R : Type*} [CommSemiring R] (a b : ι) (m n : ℤ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    betaMode a m (betaMode b n p) = betaMode b n (betaMode a m p) := by
  simp only [betaMode]
  exact congrArg (fun f : Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) ↦ f p)
    (commute_oscLower (K := R) (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight)
      (a, if 0 ≤ m then Sum.inr m.toNat else Sum.inl (-m - 1).toNat)
      (b, if 0 ≤ n then Sum.inr n.toNat else Sum.inl (-n - 1).toNat)).eq

/-- The gamma modes commute on every polynomial. -/
theorem gammaMode_comm (a b : ι) (m n : ℤ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    gammaMode a m (gammaMode b n p) = gammaMode b n (gammaMode a m p) := by
  simp only [gammaMode]
  exact congrArg (fun f : Module.End R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) ↦ f p)
    (commute_oscRaise (K := R) (p := fun i : ι × (ℕ ⊕ ℕ) ↦ i.2.isRight)
      (a, if 0 < m then Sum.inl (m - 1).toNat else Sum.inr (-m).toNat)
      (b, if 0 < n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat)).eq

/-- All mode families truncate on each polynomial, with one bound for every pair. -/
theorem exists_forall_mode_apply_eq_zero (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ∃ N : ℕ, ∀ (a : ι) (n : ℤ), (N : ℤ) ≤ n → betaMode a n p = 0 ∧ gammaMode a n p = 0 := by
  obtain ⟨N, hN⟩ := MvPolynomial.exists_forall_pderiv_eq_zero p (fun i ↦ Sum.elim id id i.2)
  refine ⟨N + 1, fun a n hn ↦ ⟨?_, ?_⟩⟩
  · rw [betaMode_apply_of_nonneg a (by omega), hN (a, Sum.inr n.toNat) (by simp; omega)]
  · rw [gammaMode_apply_of_pos a (by omega),
      hN (a, Sum.inl (n - 1).toNat) (by simp; omega), neg_zero]

/-- The beta field of the pair `a`, with normalized modes equal to the physical beta modes. -/
def betaField (a : ι) : VertexOperator R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  VertexOperator.of_coeff (fun j ↦ betaMode a (-j - 1)) fun p ↦ by
    obtain ⟨N, hN⟩ := exists_forall_mode_apply_eq_zero p
    refine ⟨-(N : ℤ), fun j hj ↦ ?_⟩
    by_contra h
    exact hj (hN a (-j - 1) (by omega)).1

/-- The gamma field of the pair `a`; its normalized mode `n` is the physical gamma mode
`n + 1`. -/
def gammaField (a : ι) : VertexOperator R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  VertexOperator.of_coeff (fun j ↦ gammaMode a (-j)) fun p ↦ by
    obtain ⟨N, hN⟩ := exists_forall_mode_apply_eq_zero p
    refine ⟨-(N : ℤ), fun j hj ↦ ?_⟩
    by_contra h
    exact hj (hN a (-j) (by omega)).2

/-- The normalized beta-field coefficients are the physical beta modes. -/
@[simp]
theorem ncoeff_betaField (a : ι) (n : ℤ) : (betaField (R := R) a)[[n]] = betaMode a n := by
  rw [betaField, VertexOperator.ncoeff_of_coeff]
  congr 1
  omega

/-- The gamma field's normalized index differs by one from its physical index. -/
@[simp]
theorem ncoeff_gammaField (a : ι) (n : ℤ) :
    (gammaField (R := R) a)[[n]] = gammaMode a (n + 1) := by
  rw [gammaField, VertexOperator.ncoeff_of_coeff]
  congr 1
  omega

/-- The negative beta mode `β_(a,-k-1)` multiplies by the creation variable of level `k`. -/
theorem betaMode_neg_natCast_sub_one {R : Type*} [CommSemiring R] (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    betaMode a (-(k : ℤ) - 1) p = X (a, Sum.inl k) * p := by
  rw [betaMode_apply_of_neg a (by omega), neg_sub, sub_neg_eq_add, add_sub_cancel_left,
    Int.toNat_natCast]

/-- The nonpositive gamma mode `γ_(a,-k)` multiplies by the creation variable of level `k`. -/
theorem gammaMode_neg_natCast (a : ι) (k : ℕ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    gammaMode a (-(k : ℤ)) p = X (a, Sum.inr k) * p := by
  rw [gammaMode_apply_of_nonpos a (by omega), neg_neg, Int.toNat_natCast]

/-- The nonnegative beta-field mode `n` is the derivative in the gamma variable of level `n`. -/
theorem ncoeff_natCast_betaField_apply (a : ι) (n : ℕ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ((betaField (R := R) a)[[(n : ℤ)]]) p = pderiv (a, Sum.inr n) p := by
  rw [ncoeff_betaField, betaMode_apply_of_nonneg a (by omega), Int.toNat_natCast]

/-- The beta-field mode `-k - 1` multiplies by the beta creation variable of level `k`. -/
theorem ncoeff_neg_natCast_sub_one_betaField_apply (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ((betaField (R := R) a)[[-(k : ℤ) - 1]]) p = X (a, Sum.inl k) * p := by
  rw [ncoeff_betaField, betaMode_neg_natCast_sub_one]

/-- The nonnegative normalized gamma-field mode `n` is minus the derivative in the beta variable
of level `n`. -/
theorem ncoeff_natCast_gammaField_apply (a : ι) (n : ℕ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ((gammaField (R := R) a)[[(n : ℤ)]]) p = -pderiv (a, Sum.inl n) p := by
  rw [ncoeff_gammaField, gammaMode_apply_of_pos a (by omega), add_sub_cancel_right,
    Int.toNat_natCast]

/-- The normalized gamma-field mode `-k - 1` multiplies by the gamma creation variable of
level `k`. -/
theorem ncoeff_neg_natCast_sub_one_gammaField_apply (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ((gammaField (R := R) a)[[-(k : ℤ) - 1]]) p = X (a, Sum.inr k) * p := by
  rw [ncoeff_gammaField, sub_add_cancel, gammaMode_neg_natCast]

/-- A submodule containing the vacuum and stable under all mode families is the whole Fock
space. -/
theorem eq_top_of_vacuum_mem (W : Submodule R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) (hvac : 1 ∈ W)
    (hbeta : ∀ a n p, p ∈ W → betaMode a n p ∈ W)
    (hgamma : ∀ a n p, p ∈ W → gammaMode a n p ∈ W) : W = ⊤ := by
  suffices hall : ∀ p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R, p ∈ W by
    exact top_unique (fun p _ ↦ hall p)
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [C_eq_smul_one] using W.smul_mem r hvac
  | add p q hp hq => exact W.add_mem hp hq
  | mul_X p i hp =>
    obtain ⟨a, i⟩ := i
    cases i with
    | inl k =>
      have h := hbeta a (-(k : ℤ) - 1) p hp
      rw [betaMode_apply_of_neg a (by omega)] at h
      simpa [mul_comm] using h
    | inr k =>
      have h := hgamma a (-(k : ℤ)) p hp
      rw [gammaMode_apply_of_nonpos a (by omega)] at h
      simpa [mul_comm] using h

/-- Beta fields are mutually local of order zero. -/
theorem isLocalOfOrder_betaField (a b : ι) :
    (betaField (R := R) a).IsLocalOfOrder (betaField b) 0 := by
  apply VertexOperator.isLocalOfOrder_zero_iff.mpr
  intro m n
  rw [ncoeff_betaField, ncoeff_betaField]
  apply LinearMap.ext
  intro p
  exact betaMode_comm a b m n p

/-- Gamma fields are mutually local of order zero. -/
theorem isLocalOfOrder_gammaField (a b : ι) :
    (gammaField (R := R) a).IsLocalOfOrder (gammaField b) 0 := by
  apply VertexOperator.isLocalOfOrder_zero_iff.mpr
  intro m n
  rw [ncoeff_gammaField, ncoeff_gammaField]
  apply LinearMap.ext
  intro p
  exact gammaMode_comm a b (m + 1) (n + 1) p

/-- The derivation sending each creation variable `X (a, i)` to
`(level i + 1) • X (a, successor i)`, used as translation by the reconstructed vertex
algebra. -/
def translation {R : Type*} [CommSemiring R] :
    Derivation R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  mkDerivation R fun i ↦ (Sum.elim id id i.2 + 1) • X (i.1, Sum.map Nat.succ Nat.succ i.2)

/-- Translation on a creation variable. -/
@[simp]
theorem translation_X {R : Type*} [CommSemiring R] (i : ι × (ℕ ⊕ ℕ)) :
    translation (X i : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) =
      (Sum.elim id id i.2 + 1) • X (i.1, Sum.map Nat.succ Nat.succ i.2) := by
  exact mkDerivation_X R _ i

/-- The beta and gamma fields are mutually local of order at most one. -/
theorem isLocalOfOrder_betaField_gammaField (a b : ι) :
    (betaField (R := R) a).IsLocalOfOrder (gammaField b) 1 := by
  classical
  apply VertexOperator.isLocalOfOrder_iff.mpr
  intro m n
  rw [Finset.sum_antidiagonal_choose_succ_nsmul
    (fun i j ↦ (-1 : ℤ) ^ j • ((betaField (R := R) a)[[m + i]] * (gammaField b)[[n + j]] -
      (gammaField b)[[n + j]] * (betaField a)[[m + i]])) 0]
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

private theorem pderiv_successor_translation_X (i j : ι × (ℕ ⊕ ℕ)) :
    pderiv (i.1, Sum.map Nat.succ Nat.succ i.2)
        (translation (X j : MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) =
      (Sum.elim id id i.2 + 1) • pderiv i (X j) := by
  classical
  have h := translation_X (R := R) j
  rw [h, map_nsmul, pderiv_X, pderiv_X]
  have hi : (j.1, Sum.map Nat.succ Nat.succ j.2) = (i.1, Sum.map Nat.succ Nat.succ i.2) ↔
      j = i := by
    obtain ⟨a, i⟩ := i
    obtain ⟨b, j⟩ := j
    cases i <;> cases j <;> simp
  simp only [Pi.single_apply, hi]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

private theorem pderiv_successor_translation (i : ι × (ℕ ⊕ ℕ)) :
    ⁅pderiv (R := R) (σ := ι × (ℕ ⊕ ℕ)) (i.1, Sum.map Nat.succ Nat.succ i.2),
      translation (R := R) (ι := ι)⁆ =
      (Sum.elim id id i.2 + 1) • pderiv i := by
  apply MvPolynomial.derivation_ext
  intro j
  classical
  rw [Derivation.commutator_apply, pderiv_successor_translation_X]
  have hz : translation
      (pderiv (i.1, Sum.map Nat.succ Nat.succ i.2)
        (X j : MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) = 0 := by
    simp [pderiv_X, Pi.single_apply, apply_ite, Derivation.map_one_eq_zero]
  rw [hz, sub_zero]
  simp only [smul_apply]

private theorem pderiv_zero_translation (i : ι × (ℕ ⊕ ℕ)) (hi : Sum.elim id id i.2 = 0) :
    ⁅pderiv (R := R) (σ := ι × (ℕ ⊕ ℕ)) i, translation (R := R) (ι := ι)⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro j
  classical
  rw [Derivation.commutator_apply]
  have hz : translation (pderiv i (X j : MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) = 0 := by
    simp [pderiv_X, Pi.single_apply, apply_ite, Derivation.map_one_eq_zero]
  rw [hz, sub_zero]
  have h := translation_X (R := R) j
  rw [h, map_nsmul, pderiv_X]
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;>
    subst hi <;> cases j <;> simp

/-- Translation commuted with multiplication by one creation variable. -/
theorem translation_X_mul_sub_X_mul_translation (i : ι × (ℕ ⊕ ℕ))
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    translation (X i * p) - X i * translation p =
      ((Sum.elim id id i.2 + 1 : ℕ) : ℤ) •
        (X (i.1, Sum.map Nat.succ Nat.succ i.2) * p) := by
  rw [natCast_zsmul, translation.leibniz, translation_X]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private theorem translation_pderiv_successor (i : ι × (ℕ ⊕ ℕ))
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    translation (pderiv (i.1, Sum.map Nat.succ Nat.succ i.2) p) -
        pderiv (i.1, Sum.map Nat.succ Nat.succ i.2) (translation p) =
      -(((Sum.elim id id i.2 + 1 : ℕ) : ℤ) • pderiv i p) := by
  rw [natCast_zsmul]
  have h := DFunLike.congr_fun (pderiv_successor_translation (R := R) i) p
  rw [Derivation.commutator_apply, smul_apply] at h
  simpa only [neg_sub] using congrArg Neg.neg h

private theorem translation_pderiv_of_level_zero (i : ι × (ℕ ⊕ ℕ))
    (hi : Sum.elim id id i.2 = 0) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    translation (pderiv i p) = pderiv i (translation p) := by
  have h := DFunLike.congr_fun (pderiv_zero_translation (R := R) i hi) p
  rw [Derivation.commutator_apply, zero_apply] at h
  exact (sub_eq_zero.mp h).symm

/-- The normalized beta modes satisfy translation covariance at every signed index. -/
theorem translation_betaMode_sub_betaMode_translation (a : ι) (n : ℤ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    translation (betaMode a n p) - betaMode a n (translation p) =
      (-n) • betaMode a (n - 1) p := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hindex : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
    have hnext : (-((-(k : ℤ) - 1) - 1) - 1).toNat = k + 1 := by omega
    have hcoeff : -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [betaMode_apply_of_neg a (by omega), betaMode_apply_of_neg a (by omega),
      betaMode_apply_of_neg a (by omega), hindex, hnext, hcoeff]
    exact translation_X_mul_sub_X_mul_translation (a, Sum.inl k) p
  · rw [neg_zero, zero_smul, betaMode_apply_of_nonneg a (by omega),
      betaMode_apply_of_nonneg a (by omega), Int.toNat_zero,
      translation_pderiv_of_level_zero (a, Sum.inr 0) rfl, sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hindex : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
    rw [betaMode_apply_of_nonneg a (by omega), betaMode_apply_of_nonneg a (by omega),
      betaMode_apply_of_nonneg a (by omega), Int.toNat_natCast, hindex, neg_smul]
    exact translation_pderiv_successor (a, Sum.inr k) p

/-- The physical gamma modes have the shifted translation coefficient 1-n. -/
theorem translation_gammaMode_sub_gammaMode_translation (a : ι) (n : ℤ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    translation (gammaMode a n p) - gammaMode a n (translation p) =
      (1 - n) • gammaMode a (n - 1) p := by
  by_cases hn : n ≤ 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hnext : (-(-(k : ℤ) - 1)).toNat = k + 1 := by omega
    have hcoeff : 1 - -(k : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [gammaMode_apply_of_nonpos a (by omega), gammaMode_apply_of_nonpos a (by omega),
      gammaMode_apply_of_nonpos a (by omega), Int.neg_neg, Int.toNat_natCast, hnext, hcoeff]
    exact translation_X_mul_sub_X_mul_translation (a, Sum.inr k) p
  · by_cases h1 : n = 1
    · subst n
      rw [sub_self, zero_smul, gammaMode_apply_of_pos a (by omega),
        gammaMode_apply_of_pos a (by omega), map_neg, sub_self, Int.toNat_zero,
        translation_pderiv_of_level_zero (a, Sum.inl 0) rfl, sub_self]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 + 1 : ℕ) : ℤ) :=
        ⟨(n - 2).toNat, by omega⟩
      have hindex : (((k + 1 + 1 : ℕ) : ℤ) - 1).toNat = k + 1 := by omega
      have hprev : ((((k + 1 + 1 : ℕ) : ℤ) - 1) - 1).toNat = k := by omega
      have hcoeff : 1 - ((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
      rw [gammaMode_apply_of_pos a (by omega), gammaMode_apply_of_pos a (by omega),
        gammaMode_apply_of_pos a (by omega), map_neg, hindex, hprev, hcoeff]
      have h := translation_pderiv_successor (a, Sum.inl k) p
      simp only [Sum.map_inl, Sum.elim_inl, id_eq, Nat.succ_eq_add_one,
        zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at h ⊢
      linear_combination (exp := 1) -h

/-- Translation covariance of the beta field. -/
theorem lie_translation_ncoeff_betaField (a : ι) (n : ℤ) :
    ⁅(translation (R := R) (ι := ι)).toLinearMap, (betaField (R := R) a)[[n]]⁆ =
      (VertexOperator.derivative (betaField a))[[n]] := by
  rw [ncoeff_betaField, VertexOperator.ncoeff_derivative, ncoeff_betaField]
  apply LinearMap.ext
  intro p
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, Derivation.coeFn_coe]
    using translation_betaMode_sub_betaMode_translation a n p

/-- Translation covariance of the gamma field in normalized state-field indexing. -/
theorem lie_translation_ncoeff_gammaField (a : ι) (n : ℤ) :
    ⁅(translation (R := R) (ι := ι)).toLinearMap, (gammaField (R := R) a)[[n]]⁆ =
      (VertexOperator.derivative (gammaField a))[[n]] := by
  rw [ncoeff_gammaField, VertexOperator.ncoeff_derivative, ncoeff_gammaField]
  apply LinearMap.ext
  intro p
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, Derivation.coeFn_coe, show 1 - (n + 1) = -n by omega,
    show n + 1 - 1 = n by omega, show n - 1 + 1 = n by omega]
    using translation_gammaMode_sub_gammaMode_translation a (n + 1) p

/-! ### Products of the generating states -/

/-- **The beta-gamma operator product expansion** `β_a(z) γ_b(w) ∼ δ_(a,b) / (z - w)`: for
`n ≥ 0`, the beta mode `n` sends the gamma creation state of `b` to the vacuum when `n = 0` and
`a = b`, and to zero otherwise. -/
theorem ncoeff_natCast_betaField_X_inr_zero [DecidableEq ι] (a b : ι) (n : ℕ) :
    ((betaField (R := R) a)[[(n : ℤ)]]) (X (b, Sum.inr 0)) =
      if a = b ∧ n = 0 then 1 else 0 := by
  rw [ncoeff_betaField, betaMode_apply_of_nonneg a (by omega), pderiv_X, Int.toNat_natCast]
  simp [Pi.single_apply, eq_comm]

/-- **The gamma-beta operator product expansion** `γ_b(z) β_a(w) ∼ -δ_(a,b) / (z - w)`: for
`n ≥ 0`, the normalized gamma mode `n` sends the beta creation state of `a` to minus the vacuum
when `n = 0` and `a = b`, and to zero otherwise. -/
theorem ncoeff_natCast_gammaField_X_inl_zero [DecidableEq ι] (a b : ι) (n : ℕ) :
    ((gammaField (R := R) b)[[(n : ℤ)]]) (X (a, Sum.inl 0)) =
      if a = b ∧ n = 0 then -1 else 0 := by
  rw [ncoeff_gammaField, gammaMode_apply_of_pos b (by omega), pderiv_X,
    show ((n : ℤ) + 1 - 1).toNat = n by omega]
  rcases eq_or_ne a b with rfl | h
  · rcases n with _ | n <;> simp
  · simp [h]

/-- Beta fields have regular operator product expansion: every nonnegative beta mode kills each
beta creation state. -/
theorem ncoeff_natCast_betaField_X_inl_zero (a b : ι) (n : ℕ) :
    ((betaField (R := R) a)[[(n : ℤ)]]) (X (b, Sum.inl 0)) = 0 := by
  classical
  rw [ncoeff_betaField, betaMode_apply_of_nonneg a (by omega), pderiv_X]
  simp

/-- Gamma fields have regular operator product expansion: every nonnegative normalized gamma
mode kills each gamma creation state. -/
theorem ncoeff_natCast_gammaField_X_inr_zero (a b : ι) (n : ℕ) :
    ((gammaField (R := R) a)[[(n : ℤ)]]) (X (b, Sum.inr 0)) = 0 := by
  classical
  rw [ncoeff_gammaField, gammaMode_apply_of_pos a (by omega), pderiv_X]
  simp

/-- The beta creation state of the pair `a` is `β_(a,-1)` applied to the vacuum. -/
theorem ncoeff_neg_one_betaField_one (a : ι) :
    ((betaField (R := R) a)[[-1]]) 1 = X (a, Sum.inl 0) := by
  rw [ncoeff_betaField, betaMode_apply_of_neg a (by omega)]
  simp

/-- The gamma creation state of the pair `a` is `γ_(a,0)` applied to the vacuum. -/
theorem ncoeff_neg_one_gammaField_one (a : ι) :
    ((gammaField (R := R) a)[[-1]]) 1 = X (a, Sum.inr 0) := by
  rw [ncoeff_gammaField, gammaMode_apply_of_nonpos a (by omega)]
  simp

/-! ### Modes of normal-ordered products with the gamma field -/

/-- The modes of the normal-ordered product `:γ_a(z) B(z):` on a state `v`, when the modes
`B_(m+i)` with `i ≥ P` kill `v` and `v` does not involve the beta variables of `a` of levels
`i ≥ Q`. -/
theorem ncoeff_normalOrder_gammaField_apply (a : ι)
    (B : VertexOperator R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)) (m : ℤ)
    (v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) {P Q : ℕ} (hP : ∀ i : ℕ, P ≤ i → (B[[m + i]]) v = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → pderiv (a, Sum.inl i) v = 0) :
    ((VertexOperator.normalOrder (gammaField a) B)[[m]]) v =
      ∑ i ∈ Finset.range P, X (a, Sum.inr i) * (B[[m + i]]) v -
        ∑ i ∈ Finset.range Q, (B[[m - i - 1]]) (pderiv (a, Sum.inl i) v) := by
  rw [VertexOperator.ncoeff_normalOrder, VertexOperator.normalOrderCoeff_eq_sum _ B m v hP
    (Q := Q) (fun i hi ↦ by rw [ncoeff_natCast_gammaField_apply, hQ i hi, neg_zero])]
  simp only [ncoeff_neg_natCast_sub_one_gammaField_apply]
  simp only [ncoeff_natCast_gammaField_apply, map_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The nonnegative modes of the normal-ordered product `:γ_a(z) β_b(z):` on a state `v` that
does not involve the gamma variables of `b` of levels `n + i` with `i ≥ P`, nor the beta
variables of `a` of levels `i ≥ Q`. -/
theorem ncoeff_natCast_normalOrder_gammaField_betaField_apply (a b : ι) (n : ℕ)
    (v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) {P Q : ℕ}
    (hP : ∀ i : ℕ, P ≤ i → pderiv (b, Sum.inr (n + i)) v = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → pderiv (a, Sum.inl i) v = 0) :
    ((VertexOperator.normalOrder (gammaField a) (betaField b))[[(n : ℤ)]]) v =
      ∑ i ∈ Finset.range P, X (a, Sum.inr i) * pderiv (b, Sum.inr (n + i)) v -
        ∑ i ∈ Finset.range Q,
          if i < n then pderiv (b, Sum.inr (n - 1 - i)) (pderiv (a, Sum.inl i) v)
          else X (b, Sum.inl (i - n)) * pderiv (a, Sum.inl i) v := by
  have hβ (i : ℕ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
      ((betaField (R := R) b)[[(n : ℤ) - i - 1]]) p =
        if i < n then pderiv (b, Sum.inr (n - 1 - i)) p else X (b, Sum.inl (i - n)) * p := by
    split_ifs with h
    · rw [show (n : ℤ) - i - 1 = ((n - 1 - i : ℕ) : ℤ) by omega, ncoeff_natCast_betaField_apply]
    · rw [show (n : ℤ) - i - 1 = -((i - n : ℕ) : ℤ) - 1 by omega,
        ncoeff_neg_natCast_sub_one_betaField_apply]
  rw [ncoeff_normalOrder_gammaField_apply a _ _ _
    (fun i hi ↦ by rw [← Nat.cast_add, ncoeff_natCast_betaField_apply, hP i hi]) hQ]
  simp only [← Nat.cast_add, ncoeff_natCast_betaField_apply, hβ]

/-- The nonnegative modes of the derivative of the gamma field: the mode `n` is `n` times the
derivative in the beta variable of level `n - 1`. -/
theorem ncoeff_natCast_derivative_gammaField_apply (a : ι) (n : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    ((VertexOperator.derivative (gammaField (R := R) a))[[(n : ℤ)]]) p =
      (n : R) • pderiv (a, Sum.inl (n - 1)) p := by
  rcases n with _ | n
  · simp [VertexOperator.ncoeff_derivative]
  · rw [VertexOperator.ncoeff_derivative, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      LinearMap.smul_apply, ncoeff_natCast_gammaField_apply, smul_neg, ← neg_smul,
      ← Int.cast_smul_eq_zsmul R]
    simp

/-! ### The vacuum line -/

/-- **The vacuum line of the beta-gamma system.** Over a ring with torsion-free additive group
(`HasUniqueDiv`), a state is a scalar multiple of the vacuum exactly when it is annihilated by the
nonnegative modes of every beta field and by the zero mode of every current `:γ_a(z) β_a(z):`.
The nonnegative beta modes differentiate in the gamma variables, and on a state without gamma
variables of the pair `a` the zero mode of `:γ_a β_a:` is minus the Euler operator of the beta
variables of `a`. -/
theorem exists_eq_C_iff_forall_ncoeff_apply_eq_zero [HasUniqueDiv R]
    {p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R} :
    (∃ c : R, p = C c) ↔
      (∀ (a : ι) (n : ℕ), ((betaField (R := R) a)[[(n : ℤ)]]) p = 0) ∧
        ∀ a : ι, ((VertexOperator.normalOrder (gammaField a) (betaField a))[[(0 : ℤ)]]) p = 0 := by
  simp only [ncoeff_natCast_betaField_apply]
  refine ⟨?_, fun ⟨hβ, hJ⟩ ↦ forall_pderiv_eq_zero_iff.mp ?_⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun a n ↦ pderiv_C, fun a ↦ ?_⟩
    rw [← Nat.cast_zero, ncoeff_natCast_normalOrder_gammaField_betaField_apply a a 0 _ (P := 0)
      (Q := 0) (fun i _ ↦ pderiv_C) (fun i _ ↦ pderiv_C)]
    simp
  · rintro ⟨a, k | k⟩
    swap
    · exact hβ a k
    -- Only the beta variables of `a` below some level `Q` occur in `p`, and the zero mode of
    -- `:γ_a β_a:` is minus their Euler operator, which kills no polynomial involving them.
    obtain ⟨Q, hQ⟩ := exists_forall_pderiv_eq_zero p fun i ↦ Sum.elim id (fun _ ↦ 0) i.2
    have hQ' (i : ℕ) (hi : Q ≤ i) : pderiv (a, Sum.inl i) p = 0 := hQ _ (by simpa using hi)
    by_cases hk : Q ≤ k
    · exact hQ' k hk
    have h := hJ a
    rw [← Nat.cast_zero, ncoeff_natCast_normalOrder_gammaField_betaField_apply a a 0 p (P := 0)
      (fun i _ ↦ hβ a _) hQ'] at h
    refine (sum_X_mul_pderiv_eq_zero_iff (s := (Finset.range Q).map
      (Function.Embedding.inl.trans (Function.Embedding.sectR a (ℕ ⊕ ℕ))))).mp ?_ _
        (by simpa using not_le.mp hk)
    rw [Finset.sum_map]
    simpa using h

/-! ### The beta-gamma vertex algebra -/

section VertexAlgebra

variable [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]

/-- The full beta-gamma formal vertex algebra, reconstructed from the beta and gamma fields of
all pairs. The polynomial carrier must have torsion-free additive group, expressed by
`HasUniqueDiv`, as required by the canonical reconstruction constructor. For example, a
ℚ-algebra satisfies this condition, so the complex polynomial carrier gives the original
specialization. -/
def formalVertexAxioms : FormalVertexAxioms R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :=
  FormalVertexAxioms.ofGeneratingFields
    (F := Sum.elim (betaField (R := R) (ι := ι)) gammaField)
    (vac := 1) (T := translation.toLinearMap) (translation.map_one_eq_zero)
    (by
      rintro (a | a) n
      · exact lie_translation_ncoeff_betaField a n
      · exact lie_translation_ncoeff_gammaField a n)
    (by
      rintro (a | a) (b | b)
      · exact ⟨0, isLocalOfOrder_betaField a b⟩
      · exact ⟨1, isLocalOfOrder_betaField_gammaField a b⟩
      · exact ⟨1, (isLocalOfOrder_betaField_gammaField b a).symm⟩
      · exact ⟨0, isLocalOfOrder_gammaField a b⟩)
    (by
      intro W hvac hstable
      apply eq_top_of_vacuum_mem W hvac
      · intro a n p hp
        simpa only [Sum.elim_inl, ncoeff_betaField] using hstable (Sum.inl a) n p hp
      · intro a n p hp
        simpa only [Sum.elim_inr, ncoeff_gammaField, sub_add_cancel] using
          hstable (Sum.inr a) (n - 1) p hp)

/-- The reconstructed vacuum is the constant polynomial one. -/
@[simp]
theorem formalVertexAxioms_vacuum : (formalVertexAxioms (R := R) (ι := ι)).vacuum = 1 :=
  FormalVertexAxioms.ofGeneratingFields_vacuum ..

/-- The reconstructed translation is the polynomial translation derivation. -/
@[simp]
theorem formalVertexAxioms_translation :
    (formalVertexAxioms (R := R) (ι := ι)).translation = translation.toLinearMap :=
  FormalVertexAxioms.ofGeneratingFields_translation ..

/-- The field of the beta creation state of the pair `a` is the beta field of `a`. -/
@[simp]
theorem formalVertexAxioms_field_X_inl_zero (a : ι) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inl 0)) = betaField a := by
  rw [← ncoeff_neg_one_betaField_one]
  exact FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum _ _ _ _
    (Sum.inl a)

/-- The field of the gamma creation state of the pair `a` is the gamma field of `a`. -/
@[simp]
theorem formalVertexAxioms_field_X_inr_zero (a : ι) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr 0)) = gammaField a := by
  rw [← ncoeff_neg_one_gammaField_one]
  exact FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum _ _ _ _
    (Sum.inr a)

/-- The fields of the beta-gamma vertex algebra are iterated products of the beta fields:
`Y(β_(a,n) b, z) = β_a(z)₍ₙ₎ Y(b, z)`. -/
theorem formalVertexAxioms_field_betaMode_apply (a : ι) (n : ℤ)
    (b : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (betaMode a n b) =
      VertexOperator.nthProduct n (betaField a) ((formalVertexAxioms (R := R)).field b) := by
  rw [← ncoeff_betaField]
  exact FormalVertexAxioms.ofGeneratingFields_field_ncoeff_apply _ _ _ _ (Sum.inl a) n b

/-- The fields of the beta-gamma vertex algebra are iterated products of the gamma fields, with
the physical gamma index shifted by one: `Y(γ_(a,n+1) b, z) = γ_a(z)₍ₙ₎ Y(b, z)`. -/
theorem formalVertexAxioms_field_gammaMode_apply (a : ι) (n : ℤ)
    (b : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (gammaMode a (n + 1) b) =
      VertexOperator.nthProduct n (gammaField a) ((formalVertexAxioms (R := R)).field b) := by
  rw [← ncoeff_gammaField]
  exact FormalVertexAxioms.ofGeneratingFields_field_ncoeff_apply _ _ _ _ (Sum.inr a) n b

/-- Multiplying by a beta creation variable is a negative beta mode, so its field is an
`n`-th product with the beta field. -/
theorem formalVertexAxioms_field_X_inl_mul (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inl k) * p) =
      VertexOperator.nthProduct (-(k : ℤ) - 1) (betaField a)
        ((formalVertexAxioms (R := R)).field p) := by
  rw [← formalVertexAxioms_field_betaMode_apply, betaMode_neg_natCast_sub_one]

/-- Multiplying by a gamma creation variable is a nonpositive gamma mode, so its field is an
`n`-th product with the gamma field. -/
theorem formalVertexAxioms_field_X_inr_mul (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr k) * p) =
      VertexOperator.nthProduct (-(k : ℤ) - 1) (gammaField a)
        ((formalVertexAxioms (R := R)).field p) := by
  rw [← formalVertexAxioms_field_gammaMode_apply, sub_add_cancel, gammaMode_neg_natCast]

/-- Multiplying a state by the gamma creation variable `γ_(a,0)` takes its field to the
normal-ordered product with the gamma field: `Y(γ_(a,0) p, z) = :γ_a(z) Y(p, z):`. -/
theorem formalVertexAxioms_field_X_inr_zero_mul (a : ι) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr 0) * p) =
      VertexOperator.normalOrder (gammaField a) ((formalVertexAxioms (R := R)).field p) := by
  rw [formalVertexAxioms_field_X_inr_mul, Nat.cast_zero, neg_zero, zero_sub,
    VertexOperator.nthProduct_neg_one, VertexOperator.normalOrderₗ_apply]

/-- A constant polynomial is a multiple of the vacuum. -/
theorem C_eq_smul_vacuum (r : R) :
    (C r : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) = r • (formalVertexAxioms (ι := ι)).vacuum := by
  rw [formalVertexAxioms_vacuum, C_eq_smul_one]

/-- The field of the constant state `1`, the vacuum, is the identity field. -/
@[simp]
theorem formalVertexAxioms_field_one :
    (formalVertexAxioms (R := R) (ι := ι)).field 1 = VertexOperator.idField := by
  rw [← formalVertexAxioms_vacuum, FormalVertexAxioms.field_vacuum]

local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))

/-- A function of the gamma variables of level zero has no singular products with a state which
does not involve the beta variables. -/
theorem ncoeff_field_rename_inr_zero_of_nonneg (p : MvPolynomial ι R)
    {v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R}
    (hv : ∀ (i : ι) (n : ℕ), pderiv (i, Sum.inl n) v = 0) {m : ℤ} (hm : 0 ≤ m) :
    (((formalVertexAxioms (R := R)).field (γ p))[[m]]) v = 0 := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C r =>
    rw [rename_C, ← mul_one (C r), ← smul_eq_C_mul, map_smul, formalVertexAxioms_field_one]
    simp [show m ≠ -1 by omega]
  | add p q hp hq => simp [hp hm, hq hm]
  | mul_X p i hp =>
    rw [mul_comm, map_mul, rename_X, formalVertexAxioms_field_X_inr_zero_mul,
      ncoeff_normalOrder_gammaField_apply i _ _ _ (P := 0) (Q := 0) (fun j _ ↦ hp (by omega))
        (fun j _ ↦ hv i j)]
    simp

/-- The `(-1)`-st product of a function of the gamma variables of level zero with a state which
does not involve the beta variables is their product as polynomials. -/
theorem ncoeff_neg_one_field_rename_inr_zero (p : MvPolynomial ι R)
    {v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R}
    (hv : ∀ (i : ι) (n : ℕ), pderiv (i, Sum.inl n) v = 0) :
    (((formalVertexAxioms (R := R)).field (γ p))[[-1]]) v = γ p * v := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [rename_C, ← mul_one (C r), ← smul_eq_C_mul, map_smul, formalVertexAxioms_field_one]
    simp [smul_eq_C_mul]
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
    rw [mul_comm, map_mul, rename_X, formalVertexAxioms_field_X_inr_zero_mul,
      ncoeff_normalOrder_gammaField_apply i _ _ _ (P := 1) (Q := 0)
        (fun j hj ↦ ncoeff_field_rename_inr_zero_of_nonneg p hv (by omega)) (fun j _ ↦ hv i j)]
    simp [hp, mul_assoc]

/-- The field of the state `γ_(a,0) β_(b,-1)|0⟩` is the current `:γ_a(z) β_b(z):`. -/
@[simp]
theorem formalVertexAxioms_field_X_inr_zero_mul_X_inl_zero (a b : ι) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr 0) * X (b, Sum.inl 0)) =
      VertexOperator.normalOrder (gammaField a) (betaField b) := by
  rw [formalVertexAxioms_field_X_inr_zero_mul, formalVertexAxioms_field_X_inl_zero]

/-- The gamma creation state of level one is the translate of the state of level zero, so its
field is the derivative of the gamma field. -/
@[simp]
theorem formalVertexAxioms_field_X_inr_one (a : ι) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr 1)) =
      VertexOperator.derivative (gammaField a) := by
  have h := (formalVertexAxioms (R := R) (ι := ι)).field_translation (X (a, Sum.inr 0))
  simp only [formalVertexAxioms_translation, Derivation.coeFn_coe, translation_X,
    formalVertexAxioms_field_X_inr_zero] at h
  simpa using h

/-- **Uniqueness of the beta-gamma vertex algebra.** A formal vertex algebra on the polynomial
carrier with vacuum `1`, the polynomial translation and the beta and gamma fields as the fields
of the creation states of every pair is `formalVertexAxioms`. -/
theorem eq_formalVertexAxioms {A : FormalVertexAxioms R (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)}
    (hvac : A.vacuum = 1) (htr : A.translation = translation.toLinearMap)
    (hbeta : ∀ a : ι, A.field (X (a, Sum.inl 0)) = betaField a)
    (hgamma : ∀ a : ι, A.field (X (a, Sum.inr 0)) = gammaField a) :
    A = formalVertexAxioms :=
  FormalVertexAxioms.eq_ofGeneratingFields _ _ _ _ hvac htr fun
    | Sum.inl a => by
      rw [Sum.elim_inl, ncoeff_neg_one_betaField_one, hbeta]
    | Sum.inr a => by
      rw [Sum.elim_inr, ncoeff_neg_one_gammaField_one, hgamma]

end VertexAlgebra

end TauCeti.BetaGamma
