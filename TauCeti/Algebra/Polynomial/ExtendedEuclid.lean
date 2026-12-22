/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.Algebra.Polynomial.PseudoDivision
import TauCeti.Algebra.Polynomial.FieldDivision

/-!
# The extended Euclidean algorithm for polynomials over a field

Let `F` be a field and `f, g ∈ F[X]`. The extended Euclidean algorithm, written with Mathlib's
Euclidean division, produces the remainders `r₀ = f`, `r₁ = g`, `rᵢ₊₂ = rᵢ % rᵢ₊₁`, and the
cofactors `s₀ = 1`, `s₁ = 0`, `t₀ = 0`, `t₁ = 1`, `sᵢ₊₂ = sᵢ - qᵢ₊₁ sᵢ₊₁`,
`tᵢ₊₂ = tᵢ - qᵢ₊₁ tᵢ₊₁` with the quotients `qᵢ₊₁ = rᵢ / rᵢ₊₁`. An index `ℓ` with
`r₀, …, r_ℓ ≠ 0` and `r_{ℓ+1} = 0` is a length of the remainder sequence. After the first zero
remainder the sequences continue with Lean's conventions `p / 0 = 0` and `p % 0 = p`
(`r_{ℓ+2} = r_ℓ`); the invariants hold at every index, and the degree statements are made for
indices up to `ℓ + 1`. Here `gcd` is the normalized (monic, or `0`) gcd of `F[X]`.

## Main definitions

* `Polynomial.xgcdRemainder f g i`, `Polynomial.xgcdCofactorLeft f g i`,
  `Polynomial.xgcdCofactorRight f g i`: the sequences `rᵢ`, `sᵢ`, `tᵢ`.
* `Polynomial.IsXgcdLength f g ℓ`: `rᵢ ≠ 0` for `i ≤ ℓ` and `r_{ℓ+1} = 0`.

## Main results

* `Polynomial.xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul`: `sᵢ f + tᵢ g = rᵢ`.
* `Polynomial.xgcdCofactor_det`: `sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ`, with the inverted forms
  `Polynomial.xgcdCofactorRight_succ_mul_sub_mul` and
  `Polynomial.xgcdCofactorLeft_succ_mul_sub_mul`:
  `tᵢ₊₁ rᵢ - tᵢ rᵢ₊₁ = (-1)ⁱ f` and `sᵢ₊₁ rᵢ - sᵢ rᵢ₊₁ = (-1)ⁱ⁺¹ g`.
* `Polynomial.gcd_xgcdRemainder`: `gcd(rᵢ, rᵢ₊₁) = gcd(f, g)`, and
  `Polynomial.gcd_xgcdRemainder_xgcdCofactorRight`: `gcd(rᵢ, tᵢ) = gcd(f, tᵢ)`.
* `Polynomial.natDegree_xgcdRemainder_lt`, `Polynomial.exists_isXgcdLength`,
  `Polynomial.IsXgcdLength.unique`, `Polynomial.IsXgcdLength.le`: for `i ≥ 1` the degrees of
  the nonzero remainders decrease; for `f ≠ 0` the length exists, is unique and is at most
  `deg g + 1`.
* `Polynomial.IsXgcdLength.xgcdRemainder_eq`: `r_ℓ = lc(r_ℓ) · gcd(f, g)`.
* `Polynomial.IsXgcdLength.xgcdAux_eq`, `Polynomial.IsXgcdLength.gcdA_eq`,
  `Polynomial.IsXgcdLength.gcdB_eq`, `Polynomial.IsXgcdLength.euclideanDomain_gcd_eq`: Mathlib's
  `EuclideanDomain.xgcdAux g 1 0 f 0 1` is `(r_ℓ, t_ℓ, s_ℓ)`, so `EuclideanDomain.gcdA g f = t_ℓ`,
  `EuclideanDomain.gcdB g f = s_ℓ` and `EuclideanDomain.gcd g f = r_ℓ`.
* `Polynomial.IsXgcdLength.degree_xgcdCofactorLeft`,
  `Polynomial.IsXgcdLength.degree_xgcdCofactorRight`: `deg sᵢ = deg g - deg rᵢ₋₁` for
  `2 ≤ i ≤ ℓ + 1`, and, if `deg g ≤ deg f`, `deg tᵢ = deg f - deg rᵢ₋₁` for `1 ≤ i ≤ ℓ + 1`.
* `Polynomial.IsXgcdLength.sum_natDegree_div_add_one`: if `deg g ≤ deg f`, then
  `∑_{1 ≤ i ≤ ℓ} (deg qᵢ + 1) = deg f - deg r_ℓ + ℓ ≤ deg f + deg g + 1`.
* `Polynomial.IsXgcdLength.exists_pseudoRemSeq_eq`: the pseudo-remainder sequence
  `Polynomial.pseudoRemSeq f g` is the Euclidean remainder sequence up to nonzero scalars,
  `pᵢ = cᵢ rᵢ` with `cᵢ ≠ 0` for `i ≤ ℓ + 1`; `Polynomial.IsXgcdLength.exists_map_pseudoRemSeq_eq`
  is the same statement for the image of a pseudo-remainder sequence over a subring of `F`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Algorithm 3.6, p. 48, Lemma 3.8, p. 49, p. 51, Lemma 3.10, p. 52.

The definitions and most proofs are adapted from B. Braams, `lean-POLY`,
`POLY/Division/ExtendedEuclid.lean` (<https://github.com/bjbraams/lean-POLY>). The comparison with
the pseudo-remainder sequence is not there; it is new, written with AI assistance (Claude).
-/

public section

open Polynomial

namespace Polynomial

variable {F : Type*} [Field F]

/-- The remainders of the Euclidean algorithm: `r₀ = f`, `r₁ = g`, `rᵢ₊₂ = rᵢ % rᵢ₊₁`. After the
first zero remainder `r_{ℓ+1} = 0` the values are those of `p % 0 = p` (`r_{ℓ+2} = r_ℓ`). -/
noncomputable def xgcdRemainder (f g : F[X]) : ℕ → F[X]
  | 0 => f
  | 1 => g
  | i + 2 => xgcdRemainder f g i % xgcdRemainder f g (i + 1)

/-- The cofactors of `f` in the extended Euclidean algorithm: `s₀ = 1`, `s₁ = 0`,
`sᵢ₊₂ = sᵢ - qᵢ₊₁ sᵢ₊₁` with `qᵢ₊₁ = rᵢ / rᵢ₊₁`. -/
noncomputable def xgcdCofactorLeft (f g : F[X]) : ℕ → F[X]
  | 0 => 1
  | 1 => 0
  | i + 2 => xgcdCofactorLeft f g i -
      xgcdRemainder f g i / xgcdRemainder f g (i + 1) * xgcdCofactorLeft f g (i + 1)

/-- The cofactors of `g` in the extended Euclidean algorithm: `t₀ = 0`, `t₁ = 1`,
`tᵢ₊₂ = tᵢ - qᵢ₊₁ tᵢ₊₁` with `qᵢ₊₁ = rᵢ / rᵢ₊₁`. -/
noncomputable def xgcdCofactorRight (f g : F[X]) : ℕ → F[X]
  | 0 => 0
  | 1 => 1
  | i + 2 => xgcdCofactorRight f g i -
      xgcdRemainder f g i / xgcdRemainder f g (i + 1) * xgcdCofactorRight f g (i + 1)

/-- `ℓ` is a length of the Euclidean remainder sequence of `f` and `g`: the remainders
`r₀, …, r_ℓ` are nonzero and `r_{ℓ+1} = 0`. -/
def IsXgcdLength (f g : F[X]) (ℓ : ℕ) : Prop :=
  (∀ i ≤ ℓ, xgcdRemainder f g i ≠ 0) ∧ xgcdRemainder f g (ℓ + 1) = 0

/-! ### Equations -/

/-- `r₀ = f`. -/
@[simp]
theorem xgcdRemainder_zero (f g : F[X]) : xgcdRemainder f g 0 = f := by
  rw [xgcdRemainder]

/-- `r₁ = g`. -/
@[simp]
theorem xgcdRemainder_one (f g : F[X]) : xgcdRemainder f g 1 = g := by
  rw [xgcdRemainder]

/-- The remainder recursion `rᵢ₊₂ = rᵢ % rᵢ₊₁`. -/
theorem xgcdRemainder_add_two (f g : F[X]) (i : ℕ) :
    xgcdRemainder f g (i + 2) = xgcdRemainder f g i % xgcdRemainder f g (i + 1) := by
  rw [xgcdRemainder]

/-- `s₀ = 1`. -/
@[simp]
theorem xgcdCofactorLeft_zero (f g : F[X]) : xgcdCofactorLeft f g 0 = 1 := by
  rw [xgcdCofactorLeft]

/-- `s₁ = 0`. -/
@[simp]
theorem xgcdCofactorLeft_one (f g : F[X]) : xgcdCofactorLeft f g 1 = 0 := by
  rw [xgcdCofactorLeft]

/-- The cofactor recursion `sᵢ₊₂ = sᵢ - (rᵢ / rᵢ₊₁) sᵢ₊₁`. -/
theorem xgcdCofactorLeft_add_two (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g (i + 2) = xgcdCofactorLeft f g i -
      xgcdRemainder f g i / xgcdRemainder f g (i + 1) * xgcdCofactorLeft f g (i + 1) := by
  rw [xgcdCofactorLeft]

/-- `t₀ = 0`. -/
@[simp]
theorem xgcdCofactorRight_zero (f g : F[X]) : xgcdCofactorRight f g 0 = 0 := by
  rw [xgcdCofactorRight]

/-- `t₁ = 1`. -/
@[simp]
theorem xgcdCofactorRight_one (f g : F[X]) : xgcdCofactorRight f g 1 = 1 := by
  rw [xgcdCofactorRight]

/-- The cofactor recursion `tᵢ₊₂ = tᵢ - (rᵢ / rᵢ₊₁) tᵢ₊₁`. -/
theorem xgcdCofactorRight_add_two (f g : F[X]) (i : ℕ) :
    xgcdCofactorRight f g (i + 2) = xgcdCofactorRight f g i -
      xgcdRemainder f g i / xgcdRemainder f g (i + 1) * xgcdCofactorRight f g (i + 1) := by
  rw [xgcdCofactorRight]

/-- Unfolding `IsXgcdLength`. -/
theorem isXgcdLength_iff {f g : F[X]} {ℓ : ℕ} :
    IsXgcdLength f g ℓ ↔ (∀ i ≤ ℓ, xgcdRemainder f g i ≠ 0) ∧ xgcdRemainder f g (ℓ + 1) = 0 :=
  Iff.rfl

/-- Along a length `ℓ`, the remainders `r₀, …, r_ℓ` are nonzero. -/
theorem IsXgcdLength.xgcdRemainder_ne_zero {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : i ≤ ℓ) : xgcdRemainder f g i ≠ 0 :=
  h.1 i hi

/-- At a length `ℓ`, the remainder `r_{ℓ+1}` vanishes. -/
theorem IsXgcdLength.xgcdRemainder_succ_eq_zero {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) : xgcdRemainder f g (ℓ + 1) = 0 :=
  h.2

/-- The remainder sequence of `0` and `g` has no length, since `r₀ = 0`. -/
theorem not_isXgcdLength_zero_left (g : F[X]) (ℓ : ℕ) : ¬ IsXgcdLength 0 g ℓ :=
  fun h ↦ h.xgcdRemainder_ne_zero (Nat.zero_le ℓ) (xgcdRemainder_zero 0 g)

/-- For `f ≠ 0`, the remainder sequence of `f` and `0` has length `0`. -/
theorem isXgcdLength_zero_right {f : F[X]} (hf : f ≠ 0) : IsXgcdLength f 0 0 :=
  ⟨fun i hi ↦ by rwa [Nat.le_zero.mp hi, xgcdRemainder_zero], xgcdRemainder_one f 0⟩

/-! ### Invariants -/

/-- **Bézout invariant.** For every index `i`, `sᵢ f + tᵢ g = rᵢ` (von zur Gathen–Gerhard,
Lemma 3.8 (iv), p. 49). -/
theorem xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g i * f + xgcdCofactorRight f g i * g = xgcdRemainder f g i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, ih =>
      rw [xgcdCofactorLeft_add_two, xgcdCofactorRight_add_two, xgcdRemainder_add_two,
        EuclideanDomain.mod_eq_sub_mul_div, ← ih i (by omega), ← ih (i + 1) (by omega)]
      ring

/-- **Determinant invariant.** For every index `i`, `sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ`
(von zur Gathen–Gerhard, Lemma 3.8 (v), p. 49). -/
theorem xgcdCofactor_det (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g i * xgcdCofactorRight f g (i + 1) -
      xgcdCofactorRight f g i * xgcdCofactorLeft f g (i + 1) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [xgcdCofactorLeft_add_two, xgcdCofactorRight_add_two, pow_succ, ← ih]
    ring

/-- For every index `i`, `tᵢ₊₁ rᵢ - tᵢ rᵢ₊₁ = (-1)ⁱ f` (von zur Gathen–Gerhard, Lemma 3.8 (vii),
p. 49). -/
theorem xgcdCofactorRight_succ_mul_sub_mul (f g : F[X]) (i : ℕ) :
    xgcdCofactorRight f g (i + 1) * xgcdRemainder f g i -
      xgcdCofactorRight f g i * xgcdRemainder f g (i + 1) = (-1) ^ i * f := by
  rw [← xgcdCofactor_det f g i, ← xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul f g i,
    ← xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul f g (i + 1)]
  ring

/-- For every index `i`, `sᵢ₊₁ rᵢ - sᵢ rᵢ₊₁ = (-1)ⁱ⁺¹ g` (von zur Gathen–Gerhard, Lemma 3.8 (vii),
p. 49). -/
theorem xgcdCofactorLeft_succ_mul_sub_mul (f g : F[X]) (i : ℕ) :
    xgcdCofactorLeft f g (i + 1) * xgcdRemainder f g i -
      xgcdCofactorLeft f g i * xgcdRemainder f g (i + 1) = (-1) ^ (i + 1) * g := by
  rw [pow_succ, ← xgcdCofactor_det f g i, ← xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul f g i,
    ← xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul f g (i + 1)]
  ring

/-- **Gcd invariant.** For every index `i`, `gcd(rᵢ, rᵢ₊₁) = gcd(f, g)`, with the normalized gcd
(von zur Gathen–Gerhard, Lemma 3.8 (iii), p. 49). -/
theorem gcd_xgcdRemainder [DecidableEq F] (f g : F[X]) (i : ℕ) :
    gcd (xgcdRemainder f g i) (xgcdRemainder f g (i + 1)) = gcd f g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih, xgcdRemainder_add_two, gcd_comm (xgcdRemainder f g i)]
    refine gcd_eq_of_dvd_sub_right ⟨-(xgcdRemainder f g i / xgcdRemainder f g (i + 1)), ?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring

/-- **Cofactor gcd.** For every index `i`, `gcd(rᵢ, tᵢ) = gcd(f, tᵢ)`, with the normalized gcd
(von zur Gathen–Gerhard, Lemma 3.8 (vi), p. 49). -/
theorem gcd_xgcdRemainder_xgcdCofactorRight [DecidableEq F] (f g : F[X]) (i : ℕ) :
    gcd (xgcdRemainder f g i) (xgcdCofactorRight f g i) = gcd f (xgcdCofactorRight f g i) := by
  refine dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
    (dvd_gcd ?_ (gcd_dvd_right _ _)) (dvd_gcd ?_ (gcd_dvd_right _ _))
  · -- A common divisor of `rᵢ` and `tᵢ` divides `(-1)ⁱ f = tᵢ₊₁ rᵢ - tᵢ rᵢ₊₁`.
    have hd : gcd (xgcdRemainder f g i) (xgcdCofactorRight f g i) ∣ (-1) ^ i * f := by
      rw [← xgcdCofactorRight_succ_mul_sub_mul]
      exact dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (gcd_dvd_right _ _) _)
    exact ((isUnit_neg_one.pow i).dvd_mul_left).mp hd
  · rw [← xgcdCofactorLeft_mul_add_xgcdCofactorRight_mul]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (gcd_dvd_right _ _) _)

/-! ### Degrees and length -/

/-- **Decreasing degrees.** For `i ≥ 1`, if `rᵢ` and `rᵢ₊₁` are nonzero then
`deg rᵢ₊₁ < deg rᵢ` (von zur Gathen–Gerhard, Algorithm 3.6, p. 48). -/
theorem natDegree_xgcdRemainder_lt (f g : F[X]) {i : ℕ} (hi : 1 ≤ i)
    (h : xgcdRemainder f g i ≠ 0) (h' : xgcdRemainder f g (i + 1) ≠ 0) :
    (xgcdRemainder f g (i + 1)).natDegree < (xgcdRemainder f g i).natDegree := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [xgcdRemainder_add_two] at h' ⊢
  exact natDegree_lt_natDegree h' (degree_mod_lt _ h)

/-- If the remainders `r₁, …, r_k` (with `k ≥ 1`) are nonzero, then
`deg r_k + (k - 1) ≤ deg g`. -/
private theorem natDegree_xgcdRemainder_add_le (f g : F[X]) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i ≤ k → xgcdRemainder f g i ≠ 0) :
    (xgcdRemainder f g k).natDegree + (k - 1) ≤ g.natDegree := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have h1 := ih hk0 fun i hi hik ↦ h i hi (by omega)
    have h2 := natDegree_xgcdRemainder_lt f g hk0 (h k hk0 (by omega)) (h (k + 1) hk le_rfl)
    omega

/-- **Existence of the length.** For `f ≠ 0` the Euclidean remainder sequence of `f` and `g`
has a length (von zur Gathen–Gerhard, p. 51). -/
theorem exists_isXgcdLength {f : F[X]} (hf : f ≠ 0) (g : F[X]) : ∃ ℓ, IsXgcdLength f g ℓ := by
  classical
  have hex : ∃ i, xgcdRemainder f g (i + 1) = 0 := by
    by_contra! hne
    have := natDegree_xgcdRemainder_add_le f g (k := g.natDegree + 2) (by omega)
      fun i hi _ ↦ by simpa [Nat.sub_add_cancel hi] using hne (i - 1)
    omega
  refine ⟨Nat.find hex, fun i hi ↦ ?_, Nat.find_spec hex⟩
  rcases i with _ | i
  · simpa using hf
  · exact Nat.find_min hex (by omega)

/-- The length of the Euclidean remainder sequence is unique. -/
theorem IsXgcdLength.unique {f g : F[X]} {ℓ ℓ' : ℕ} (h : IsXgcdLength f g ℓ)
    (h' : IsXgcdLength f g ℓ') : ℓ = ℓ' := by
  rcases lt_trichotomy ℓ ℓ' with hlt | heq | hlt
  · exact absurd h.2 (h'.1 (ℓ + 1) hlt)
  · exact heq
  · exact absurd h'.2 (h.1 (ℓ' + 1) hlt)

/-- **Length bound.** A length `ℓ` of the Euclidean remainder sequence of `f` and `g` satisfies
`ℓ ≤ deg g + 1` (von zur Gathen–Gerhard, p. 51). -/
theorem IsXgcdLength.le {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    ℓ ≤ g.natDegree + 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · omega
  have := natDegree_xgcdRemainder_add_le f g hℓ fun i _ hi ↦ h.1 i hi
  omega

/-- Along a length `ℓ`, `deg rᵢ ≤ deg g` for `1 ≤ i ≤ ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_le {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) : (xgcdRemainder f g i).natDegree ≤ g.natDegree := by
  have := natDegree_xgcdRemainder_add_le f g hi fun j _ hj ↦ h.1 j (by omega)
  omega

/-- Along a length `ℓ`, `deg rᵢ₊₁ < deg rᵢ` for `1 ≤ i < ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_lt {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 1 ≤ i) (hiℓ : i < ℓ) :
    (xgcdRemainder f g (i + 1)).natDegree < (xgcdRemainder f g i).natDegree :=
  Polynomial.natDegree_xgcdRemainder_lt f g hi (h.1 i hiℓ.le) (h.1 (i + 1) hiℓ)

/-- Along a length `ℓ`, if `deg g ≤ deg f`, then `deg rᵢ₊₁ ≤ deg rᵢ` for `i < ℓ`. -/
theorem IsXgcdLength.natDegree_xgcdRemainder_succ_le {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) (hfg : g.natDegree ≤ f.natDegree) {i : ℕ} (hiℓ : i + 1 ≤ ℓ) :
    (xgcdRemainder f g (i + 1)).natDegree ≤ (xgcdRemainder f g i).natDegree := by
  rcases i with _ | i
  · simpa using hfg
  exact (h.natDegree_xgcdRemainder_lt (by omega) (by omega)).le

/-- If `deg g ≤ deg f`, then `deg rᵢ ≤ deg f` for every index `i`, the junk indices beyond a
length included. -/
theorem natDegree_xgcdRemainder_le_left {f g : F[X]} (hfg : g.natDegree ≤ f.natDegree) (i : ℕ) :
    (xgcdRemainder f g i).natDegree ≤ f.natDegree := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => simp
    | 1, _ => simpa using hfg
    | i + 2, ih =>
      rw [xgcdRemainder_add_two]
      by_cases h0 : xgcdRemainder f g (i + 1) = 0
      · rw [h0, EuclideanDomain.mod_zero]
        exact ih i (by omega)
      · exact (natDegree_le_natDegree (degree_mod_lt _ h0).le).trans (ih (i + 1) (by omega))

/-- **The last remainder.** At a length `ℓ`, `r_ℓ` is the nonzero scalar `lc(r_ℓ)` times the
monic `gcd(f, g)` (von zur Gathen–Gerhard, Lemma 3.8 (iii), p. 49). -/
theorem IsXgcdLength.xgcdRemainder_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) :
    xgcdRemainder f g ℓ = C (xgcdRemainder f g ℓ).leadingCoeff * gcd f g := by
  rw [← gcd_xgcdRemainder f g ℓ, h.2, gcd_zero_right, leadingCoeff_mul_normalize]

/-- **Mathlib's extended gcd.** At a length `ℓ`,
`EuclideanDomain.xgcdAux g 1 0 f 0 1 = (r_ℓ, t_ℓ, s_ℓ)`: Mathlib's algorithm takes the arguments
in the order `g, f` and returns the cofactor of its first argument first. -/
theorem IsXgcdLength.xgcdAux_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    EuclideanDomain.xgcdAux g 1 0 f 0 1 =
      (xgcdRemainder f g ℓ, xgcdCofactorRight f g ℓ, xgcdCofactorLeft f g ℓ) := by
  have key : ∀ k ≤ ℓ, EuclideanDomain.xgcdAux g 1 0 f 0 1 =
      EuclideanDomain.xgcdAux (xgcdRemainder f g (k + 1)) (xgcdCofactorRight f g (k + 1))
        (xgcdCofactorLeft f g (k + 1)) (xgcdRemainder f g k) (xgcdCofactorRight f g k)
        (xgcdCofactorLeft f g k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [zero_add, xgcdRemainder_zero, xgcdRemainder_one, xgcdCofactorLeft_zero,
        xgcdCofactorLeft_one, xgcdCofactorRight_zero, xgcdCofactorRight_one]
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), EuclideanDomain.xgcdAux_rec (h.1 (k + 1) hk),
        xgcdRemainder_add_two, xgcdCofactorLeft_add_two, xgcdCofactorRight_add_two]
  rw [key ℓ le_rfl, h.2, EuclideanDomain.xgcd_zero_left]

/-- At a length `ℓ`, Mathlib's Bézout coefficient `EuclideanDomain.gcdA g f` is the cofactor
`t_ℓ`. -/
theorem IsXgcdLength.gcdA_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    EuclideanDomain.gcdA g f = xgcdCofactorRight f g ℓ := by
  rw [EuclideanDomain.gcdA, EuclideanDomain.xgcd, h.xgcdAux_eq]

/-- At a length `ℓ`, Mathlib's Bézout coefficient `EuclideanDomain.gcdB g f` is the cofactor
`s_ℓ`. -/
theorem IsXgcdLength.gcdB_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    EuclideanDomain.gcdB g f = xgcdCofactorLeft f g ℓ := by
  rw [EuclideanDomain.gcdB, EuclideanDomain.xgcd, h.xgcdAux_eq]

/-- At a length `ℓ`, the (not normalized) Euclidean-domain gcd `EuclideanDomain.gcd g f` is the
last remainder `r_ℓ`. -/
theorem IsXgcdLength.euclideanDomain_gcd_eq [DecidableEq F] {f g : F[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) : EuclideanDomain.gcd g f = xgcdRemainder f g ℓ := by
  rw [← EuclideanDomain.xgcdAux_fst g f 1 0 0 1, h.xgcdAux_eq]

/-- One step of the cofactor recursion: if `p, q ≠ 0` with `deg q ≤ deg p ≤ N`,
`deg v = N - deg p` and `deg u < N - deg q`, then `deg (u - (p / q) v) = N - deg q`. -/
private theorem degree_sub_div_mul_eq {u v p q : F[X]} {N : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hqp : q.natDegree ≤ p.natDegree) (hpN : p.natDegree ≤ N)
    (hv : v.degree = ((N - p.natDegree : ℕ) : WithBot ℕ))
    (hu : u.degree < ((N - q.natDegree : ℕ) : WithBot ℕ)) :
    (u - p / q * v).degree = ((N - q.natDegree : ℕ) : WithBot ℕ) := by
  have hpq : p / q ≠ 0 := fun h0 ↦ ((Polynomial.div_eq_zero_iff hq).mp h0).not_ge
    ((degree_le_of_natDegree_le hqp).trans_eq (degree_eq_natDegree hp).symm)
  have hqv : (p / q * v).degree = ((N - q.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, hv, degree_eq_natDegree hpq, natDegree_div p hq, ← Nat.cast_add]
    congr 1
    omega
  rw [degree_sub_eq_right_of_degree_lt (hqv ▸ hu), hqv]

/-- **Degrees of the cofactors `sᵢ`.** At a length `ℓ`, `deg sᵢ = deg g - deg rᵢ₋₁` for
`2 ≤ i ≤ ℓ + 1` (in particular `sᵢ ≠ 0`); no hypothesis on `deg f` is needed
(von zur Gathen–Gerhard, Lemma 3.10, p. 52). -/
theorem IsXgcdLength.degree_xgcdCofactorLeft {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : 2 ≤ i) (hiℓ : i ≤ ℓ + 1) :
    (xgcdCofactorLeft f g i).degree =
      ((g.natDegree - (xgcdRemainder f g (i - 1)).natDegree : ℕ) : WithBot ℕ) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ | 1, _ => omega
    | 2, _ => simp [xgcdCofactorLeft_add_two f g 0]
    | k + 3, ih =>
      have hlt := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have hle := h.natDegree_xgcdRemainder_le (i := k + 1) (by omega) (by omega)
      rw [xgcdCofactorLeft_add_two]
      refine degree_sub_div_mul_eq (h.1 (k + 1) (by omega)) (h.1 (k + 2) (by omega)) hlt.le hle
        (ih (k + 2) (by omega) (by omega) (by omega)) ?_
      rcases k with _ | k
      · simp
      have a1 := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have a2 := h.natDegree_xgcdRemainder_le (i := k + 1) (by omega) (by omega)
      rw [ih (k + 2) (by omega) (by omega) (by omega), show k + 2 - 1 = k + 1 by omega]
      exact_mod_cast (by omega : g.natDegree - (xgcdRemainder f g (k + 1)).natDegree <
        g.natDegree - (xgcdRemainder f g (k + 1 + 1 + 1)).natDegree)

/-- **Degrees of the cofactors `tᵢ`.** If `deg g ≤ deg f`, then at a length `ℓ`,
`deg tᵢ = deg f - deg rᵢ₋₁` for `1 ≤ i ≤ ℓ + 1` (in particular `tᵢ ≠ 0`)
(von zur Gathen–Gerhard, Lemma 3.10, p. 52). -/
theorem IsXgcdLength.degree_xgcdCofactorRight {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    (hfg : g.natDegree ≤ f.natDegree) {i : ℕ} (hi : 1 ≤ i) (hiℓ : i ≤ ℓ + 1) :
    (xgcdCofactorRight f g i).degree =
      ((f.natDegree - (xgcdRemainder f g (i - 1)).natDegree : ℕ) : WithBot ℕ) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => omega
    | 1, _ => simp
    | k + 2, ih =>
      have hdec := h.natDegree_xgcdRemainder_succ_le hfg (i := k) (by omega)
      have hkf := natDegree_xgcdRemainder_le_left hfg k
      rw [xgcdCofactorRight_add_two]
      refine degree_sub_div_mul_eq (h.1 k (by omega)) (h.1 (k + 1) (by omega)) hdec hkf
        (ih (k + 1) (by omega) (by omega) (by omega)) ?_
      rcases k with _ | k
      · simp
      have a1 := h.natDegree_xgcdRemainder_lt (i := k + 1) (by omega) (by omega)
      have a2 := h.natDegree_xgcdRemainder_succ_le hfg (i := k) (by omega)
      have a3 := natDegree_xgcdRemainder_le_left hfg k
      rw [ih (k + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
      exact_mod_cast (by omega : f.natDegree - (xgcdRemainder f g k).natDegree <
        f.natDegree - (xgcdRemainder f g (k + 1 + 1)).natDegree)

/-- **Sum of the quotient degrees.** If `deg g ≤ deg f`, then at a length `ℓ` the quotients
`qᵢ = rᵢ₋₁ / rᵢ`, `1 ≤ i ≤ ℓ`, satisfy `∑ (deg qᵢ + 1) = deg f - deg r_ℓ + ℓ`, and this is at
most `deg f + deg g + 1` (von zur Gathen–Gerhard, p. 51). -/
theorem IsXgcdLength.sum_natDegree_div_add_one {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    (hfg : g.natDegree ≤ f.natDegree) :
    ∑ i ∈ Finset.Icc 1 ℓ,
        ((xgcdRemainder f g (i - 1) / xgcdRemainder f g i).natDegree + 1) =
        f.natDegree - (xgcdRemainder f g ℓ).natDegree + ℓ ∧
      f.natDegree - (xgcdRemainder f g ℓ).natDegree + ℓ ≤ f.natDegree + g.natDegree + 1 := by
  refine ⟨?_, by have := h.le; omega⟩
  suffices ∀ L ≤ ℓ, ∑ i ∈ Finset.Icc 1 L,
      ((xgcdRemainder f g (i - 1) / xgcdRemainder f g i).natDegree + 1) =
      f.natDegree - (xgcdRemainder f g L).natDegree + L from this ℓ le_rfl
  intro L hL
  induction L with
  | zero => simp
  | succ L ih =>
    have hdec := h.natDegree_xgcdRemainder_succ_le hfg (i := L) hL
    have hLf := natDegree_xgcdRemainder_le_left hfg L
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel,
      natDegree_div _ (h.1 (L + 1) hL)]
    omega

/-! ### The pseudo-remainder sequence -/

/-- Over a field, the pseudo-remainder sequence `pᵢ` of `f` and `g` agrees with the Euclidean
remainder sequence up to a nonzero scalar at every index `i` such that `r₁, …, rᵢ₋₁` are
nonzero: by `Polynomial.pseudoRem_eq_C_mul_mod`, the pseudo-remainder of `a p` by `b q` is a
nonzero multiple of `p % q` for `a, b ≠ 0` and `q ≠ 0`. -/
theorem exists_pseudoRemSeq_eq_C_mul_xgcdRemainder {f g : F[X]} :
    ∀ {i : ℕ}, (∀ j, 0 < j → j < i → xgcdRemainder f g j ≠ 0) →
      ∃ c : F, c ≠ 0 ∧ pseudoRemSeq f g i = C c * xgcdRemainder f g i
  | 0, _ => ⟨1, one_ne_zero, by simp⟩
  | 1, _ => ⟨1, one_ne_zero, by simp⟩
  | i + 2, h => by
    obtain ⟨a, ha, hpa⟩ :=
      exists_pseudoRemSeq_eq_C_mul_xgcdRemainder (i := i) fun j hj hji ↦ h j hj (by omega)
    obtain ⟨b, hb, hpb⟩ :=
      exists_pseudoRemSeq_eq_C_mul_xgcdRemainder (i := i + 1) fun j hj hji ↦ h j hj (by omega)
    have hp : pseudoRemSeq f g (i + 1) ≠ 0 := by
      rw [hpb]
      exact mul_ne_zero (C_ne_zero.mpr hb) (h (i + 1) (by omega) (by omega))
    refine ⟨(pseudoRemSeq f g (i + 1)).leadingCoeff ^ ((pseudoRemSeq f g i).natDegree + 1 -
      (pseudoRemSeq f g (i + 1)).natDegree) * a,
      mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)) ha, ?_⟩
    rw [pseudoRemSeq_add_two, pseudoRem_eq_C_mul_mod, C_mul, mul_assoc, xgcdRemainder_add_two]
    congr 1
    rw [hpa, hpb, mod_C_mul hb, C_mul_mod]

/-- **The pseudo-remainder sequence.** Over a field, at a length `ℓ` of the Euclidean remainder
sequence, the pseudo-remainder sequence is the Euclidean remainder sequence up to nonzero scalars,
`pᵢ = cᵢ rᵢ` with `cᵢ ≠ 0`, for `i ≤ ℓ + 1`. The bound cannot be raised: `p_{ℓ+2}` is the
pseudo-remainder by `p_{ℓ+1} = 0`, hence `0`, while `r_{ℓ+2} = r_ℓ % 0 = r_ℓ ≠ 0`. -/
theorem IsXgcdLength.exists_pseudoRemSeq_eq {f g : F[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ)
    {i : ℕ} (hi : i ≤ ℓ + 1) :
    ∃ c : F, c ≠ 0 ∧ pseudoRemSeq f g i = C c * xgcdRemainder f g i :=
  exists_pseudoRemSeq_eq_C_mul_xgcdRemainder fun _ _ hj ↦ h.xgcdRemainder_ne_zero (by omega)

/-- **The pseudo-remainder sequence over a subring of a field.** If `φ : R →+* F` is injective
(for instance the inclusion of a domain into its fraction field) and `ℓ` is a length of the
Euclidean remainder sequence of the images of `f` and `g` over `F`, then for `i ≤ ℓ + 1` the image
of the pseudo-remainder sequence of `f` and `g` over `R` is that Euclidean remainder sequence up to
nonzero scalars. -/
theorem IsXgcdLength.exists_map_pseudoRemSeq_eq {R : Type*} [Ring R] {φ : R →+* F}
    (hφ : Function.Injective φ) {f g : R[X]} {ℓ : ℕ} (h : IsXgcdLength (f.map φ) (g.map φ) ℓ)
    {i : ℕ} (hi : i ≤ ℓ + 1) :
    ∃ c : F, c ≠ 0 ∧ (pseudoRemSeq f g i).map φ = C c * xgcdRemainder (f.map φ) (g.map φ) i := by
  rw [map_pseudoRemSeq φ hφ]
  exact h.exists_pseudoRemSeq_eq hi

end Polynomial
