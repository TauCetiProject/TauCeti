/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Bailey
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.QPochhammer.Saalschutz

/-!
# The finite Bailey transformation

The finite two-parameter Bailey step preserves the graph of the Bailey transform.
The two parameters and the denominator products are supplied as units. The base `q`
can be zero. The step is a linear endomorphism, so steps with different parameter
choices can be composed.

## Main results

* `TauCeti.mem_baileyPair_baileyStepAlpha_baileyStepBeta`: the two explicit output sequences
  satisfy the Bailey relation.
* `TauCeti.baileyStep`: the bundled linear endomorphism.
* `TauCeti.baileyStep_pow_fst_apply`: the first sequence after iterating a step.

## References

* G. E. Andrews, *q-Series: Their Development and Application in Analysis, Number Theory,
  Combinatorics, Physics, and Computer Algebra*, Theorem 3.3.
-/

public section

namespace TauCeti

open Finset

/-- The argument `aq/(ρ₁ρ₂)` of the finite Bailey transformation. -/
def baileyStepRatio {M : Type*} [Monoid M] (a q : M) (ρ₁ ρ₂ : Mˣ) : M :=
  a * q * ↑((ρ₁ * ρ₂)⁻¹)

/-- The argument of the Bailey step in terms of its chosen parameter units. -/
theorem baileyStepRatio_def {M : Type*} [Monoid M] (a q : M) (ρ₁ ρ₂ : Mˣ) :
    baileyStepRatio a q ρ₁ ρ₂ = a * q * ↑((ρ₁ * ρ₂)⁻¹) :=
  (rfl)

private theorem baileyStepRatio_mul {M : Type*} [CommMonoid M] {a q : M} (ρ₁ ρ₂ : Mˣ) (r : ℕ) :
    ((ρ₁ : M) * q ^ r) * ((ρ₂ : M) * q ^ r) * baileyStepRatio a q ρ₁ ρ₂ =
      (a * q) * q ^ (r + r) := by
  calc
    _ = (a * q) * (q ^ (r + r)) * (↑(ρ₁ * ρ₂) * ↑((ρ₁ * ρ₂)⁻¹) : M) := by
      simp only [baileyStepRatio, pow_add, Units.val_mul]
      ac_rfl
    _ = _ := by rw [Units.mul_inv, mul_one]

private theorem baileyStepRatio_mul_left {M : Type*} [CommMonoid M] {a q : M} (ρ₁ ρ₂ : Mˣ) (r : ℕ) :
    ((ρ₁ : M) * q ^ r) * baileyStepRatio a q ρ₁ ρ₂ =
      (a * q * ↑(ρ₂⁻¹)) * q ^ r := by
  simp only [baileyStepRatio, mul_inv_rev, Units.val_mul]
  calc
    _ = (a * q * ↑(ρ₂⁻¹)) * q ^ r * ((ρ₁ : M) * ↑(ρ₁⁻¹)) := by ac_rfl
    _ = _ := by simp

private theorem baileyStepRatio_comm {M : Type*} [CommMonoid M] {a q : M} (ρ₁ ρ₂ : Mˣ) :
    baileyStepRatio a q ρ₁ ρ₂ = baileyStepRatio a q ρ₂ ρ₁ := by
  rw [baileyStepRatio, baileyStepRatio, mul_comm ρ₁ ρ₂]

variable {R : Type*} [CommRing R]

/-- The extra denominator products for one finite Bailey step at the units `ρ₁` and `ρ₂`. -/
structure BaileyStepUnits (a q : R) (ρ₁ ρ₂ : Rˣ) where
  /-- The product of the two new denominators at each length, as a unit. -/
  denom : ℕ → Rˣ
  /-- The given units are the two shifted q-Pochhammer products. -/
  coe_denom : ∀ n, (denom n : R) =
    qPochhammer (a * q * ↑(ρ₁⁻¹)) q n * qPochhammer (a * q * ↑(ρ₂⁻¹)) q n

namespace BaileyStepUnits

variable {a q : R} {ρ₁ ρ₂ : Rˣ}

/-- Construct the combined denominator unit from the two families of unit proofs. -/
noncomputable def ofIsUnit
    (h₁ : ∀ n, IsUnit (qPochhammer (a * q * ↑(ρ₁⁻¹)) q n))
    (h₂ : ∀ n, IsUnit (qPochhammer (a * q * ↑(ρ₂⁻¹)) q n)) : BaileyStepUnits a q ρ₁ ρ₂ where
  denom n := (h₁ n).unit * (h₂ n).unit
  coe_denom n := by simp only [Units.val_mul, IsUnit.unit_spec]

/-- The selected denominator is the product of the two supplied units. -/
@[simp]
theorem ofIsUnit_denom
    (h₁ : ∀ n, IsUnit (qPochhammer (a * q * ↑(ρ₁⁻¹)) q n))
    (h₂ : ∀ n, IsUnit (qPochhammer (a * q * ↑(ρ₂⁻¹)) q n)) (n : ℕ) :
    (ofIsUnit h₁ h₂).denom n = (h₁ n).unit * (h₂ n).unit :=
  (rfl)

/-- The denominator products uniquely determine the chosen units. -/
instance : Subsingleton (BaileyStepUnits a q ρ₁ ρ₂) where
  allEq u v := by
    have hdenom : u.denom = v.denom :=
      funext fun n ↦ Units.ext ((u.coe_denom n).trans (v.coe_denom n).symm)
    cases u
    cases v
    cases hdenom
    rfl

/-- At zero length the denominator of a Bailey step is the identity unit. -/
@[simp]
theorem denom_zero (v : BaileyStepUnits a q ρ₁ ρ₂) : v.denom 0 = 1 :=
  Units.ext (by rw [v.coe_denom, qPochhammer_zero, qPochhammer_zero, mul_one, Units.val_one])

end BaileyStepUnits

/-- The first sequence of the finite Bailey transformation. -/
def baileyStepAlpha {a q : R} {ρ₁ ρ₂ : Rˣ} (v : BaileyStepUnits a q ρ₁ ρ₂)
    (α : ℕ → R) (n : ℕ) : R :=
  α n * (qPochhammer (ρ₁ : R) q n * qPochhammer (ρ₂ : R) q n *
    baileyStepRatio a q ρ₁ ρ₂ ^ n) * ↑((v.denom n)⁻¹)

/-- The second sequence of the finite Bailey transformation. -/
def baileyStepBeta {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (β : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), β j * (qPochhammer (ρ₁ : R) q j * qPochhammer (ρ₂ : R) q j *
    baileyStepRatio a q ρ₁ ρ₂ ^ j) *
    qPochhammer (baileyStepRatio a q ρ₁ ρ₂) q (n - j) *
    ↑((v.denom n * u.base (n - j))⁻¹)

/-- The first Bailey-step coefficient is multiplied by the prescribed product and reciprocal. -/
theorem baileyStepAlpha_apply {a q : R} {ρ₁ ρ₂ : Rˣ} (v : BaileyStepUnits a q ρ₁ ρ₂)
    (α : ℕ → R) (n : ℕ) :
    baileyStepAlpha v α n =
      α n * (qPochhammer (ρ₁ : R) q n * qPochhammer (ρ₂ : R) q n *
        baileyStepRatio a q ρ₁ ρ₂ ^ n) * ↑((v.denom n)⁻¹) :=
  (rfl)

/-- The second Bailey-step coefficient is a finite triangular sum. -/
theorem baileyStepBeta_apply {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (β : ℕ → R) (n : ℕ) :
    baileyStepBeta u v β n =
      ∑ j ∈ range (n + 1), β j * (qPochhammer (ρ₁ : R) q j * qPochhammer (ρ₂ : R) q j *
        baileyStepRatio a q ρ₁ ρ₂ ^ j) *
        qPochhammer (baileyStepRatio a q ρ₁ ρ₂) q (n - j) *
        ↑((v.denom n * u.base (n - j))⁻¹) :=
  (rfl)

/-- A finite Bailey step preserves the first sequence at index zero. -/
@[simp]
theorem baileyStepAlpha_zero {a q : R} {ρ₁ ρ₂ : Rˣ} (v : BaileyStepUnits a q ρ₁ ρ₂)
    (α : ℕ → R) :
    baileyStepAlpha v α 0 = α 0 := by
  simp [baileyStepAlpha_apply]

/-- A finite Bailey step preserves the second sequence at index zero. -/
@[simp]
theorem baileyStepBeta_zero {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (β : ℕ → R) :
    baileyStepBeta u v β 0 = β 0 := by
  simp [baileyStepBeta_apply]

private theorem baileyBase_mul_inv (q : R) (base : ℕ → Rˣ)
    (hbase : ∀ i, (base i : R) = qPochhammer q q i) {m j : ℕ} (hj : j ≤ m) :
    (base m : R) * ↑((base j * base (m - j))⁻¹) = gaussianBinomial q m j := by
  rw [Units.mul_inv_eq_iff_eq_mul, hbase, Units.val_mul, hbase, hbase]
  linear_combination -(gaussianBinomial_mul_qPochhammer_mul_qPochhammer q hj)

private theorem baileyShifted_mul_inv (x q : R) (shifted : ℕ → Rˣ)
    (hshifted : ∀ i, (shifted i : R) = qPochhammer x q i) (s : ℕ)
    {m j : ℕ} (hj : j ≤ m) :
    (shifted (s + m) : R) * ↑((shifted (s + j))⁻¹) =
      qPochhammer (x * q ^ s * q ^ j) q (m - j) := by
  rw [Units.mul_inv_eq_iff_eq_mul, hshifted, hshifted]
  rw [show s + m = (s + j) + (m - j) by omega, qPochhammer_add, pow_add]
  rw [← mul_assoc, mul_comm]

private theorem baileyStepDenom_mul_inv {a q : R} {ρ₁ ρ₂ : Rˣ}
    (v : BaileyStepUnits a q ρ₁ ρ₂) (r m : ℕ) :
    (v.denom (r + m) : R) * ↑((v.denom r)⁻¹) =
      qPochhammer ((a * q * ↑(ρ₁⁻¹)) * q ^ r) q m *
        qPochhammer ((a * q * ↑(ρ₂⁻¹)) * q ^ r) q m := by
  rw [Units.mul_inv_eq_iff_eq_mul, v.coe_denom, v.coe_denom,
    qPochhammer_add _ q r m, qPochhammer_add _ q r m]
  ring

private def baileyStepWeight (a q : R) (ρ₁ ρ₂ : Rˣ) (j : ℕ) : R :=
  qPochhammer (ρ₁ : R) q j * qPochhammer (ρ₂ : R) q j * baileyStepRatio a q ρ₁ ρ₂ ^ j

private theorem baileyStep_inner {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (r m : ℕ) :
    ∑ j ∈ range (m + 1), baileyStepWeight a q ρ₁ ρ₂ (r + j) *
      qPochhammer (baileyStepRatio a q ρ₁ ρ₂) q (m - j) *
      ↑((v.denom (r + m) * u.base (m - j))⁻¹) *
      ↑((u.base j * u.shifted (r + r + j))⁻¹) =
        baileyStepWeight a q ρ₁ ρ₂ r * ↑((v.denom r)⁻¹) *
          ↑((u.base m * u.shifted (r + r + m))⁻¹) := by
  set t := baileyStepRatio a q ρ₁ ρ₂
  set A := (ρ₁ : R) * q ^ r
  set B := (ρ₂ : R) * q ^ r
  set W := baileyStepWeight a q ρ₁ ρ₂ r
  have ht := baileyStepRatio_mul (a := a) (q := q) ρ₁ ρ₂ r
  have hA := baileyStepRatio_mul_left (a := a) (q := q) ρ₁ ρ₂ r
  have hB := baileyStepRatio_mul_left (a := a) (q := q) ρ₂ ρ₁ r
  rw [← baileyStepRatio_comm (a := a) (q := q) ρ₁ ρ₂] at hB
  have hD : (v.denom (r + m) : R) * ↑((v.denom r)⁻¹) =
      qPochhammer (A * t) q m * qPochhammer (B * t) q m := by
    dsimp only [A, B, t]
    rw [hA, hB]
    exact (baileyStepDenom_mul_inv v r m).trans (mul_comm _ _)
  -- Clearing the three unit denominators leaves the q-Pfaff–Saalschütz summand.
  apply (v.denom (r + m) * u.base m * u.shifted (r + r + m)).mul_right_inj.mp
  simp only [Units.val_mul]
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (m + 1), W *
        (gaussianBinomial q m j * qPochhammer A q j * qPochhammer B q j * t ^ j *
          qPochhammer t q (m - j) * qPochhammer (A * B * t * q ^ j) q (m - j)) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [baileyStepWeight, qPochhammer_add _ q r j, qPochhammer_add _ q r j, pow_add]
      have hShift := baileyShifted_mul_inv (a * q) q u.shifted u.coe_shifted (r + r) hj'
      rw [← ht] at hShift
      calc
        _ = ((v.denom (r + m) : R) * ↑((v.denom (r + m))⁻¹)) *
            ((u.base m : R) * ↑((u.base j * u.base (m - j))⁻¹)) *
            ((u.shifted (r + r + m) : R) * ↑((u.shifted (r + r + j))⁻¹)) *
            (W * qPochhammer A q j * qPochhammer B q j * t ^ j * qPochhammer t q (m - j)) := by
          simp only [mul_inv_rev, Units.val_mul, W, baileyStepWeight, t]
          ring
        _ = _ := by
          rw [Units.mul_inv, one_mul, baileyBase_mul_inv q u.base u.coe_base hj', hShift]
          ring
    _ = W * (qPochhammer (A * t) q m * qPochhammer (B * t) q m) := by
      rw [← mul_sum, sum_gaussianBinomial_mul_qPochhammer_eq]
    _ = _ := by
      rw [← hD]
      symm
      calc
        _ = W * ((v.denom (r + m) : R) * ↑((v.denom r)⁻¹)) *
            ((u.base m : R) * ↑((u.base m)⁻¹)) *
            ((u.shifted (r + r + m) : R) * ↑((u.shifted (r + r + m))⁻¹)) := by
          simp only [mul_inv_rev, Units.val_mul]
          ring
        _ = _ := by simp only [Units.mul_inv, mul_one]

/-- The finite two-parameter Bailey transformation preserves the native Bailey relation. -/
theorem mem_baileyPair_baileyStepAlpha_baileyStepBeta {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) {α β : ℕ → R} (h : (α, β) ∈ baileyPair u) :
    (baileyStepAlpha v α, baileyStepBeta u v β) ∈ baileyPair u := by
  rw [mem_baileyPair_iff_forall] at h ⊢
  intro n
  let f := fun r j ↦ α r * (baileyStepWeight a q ρ₁ ρ₂ (r + j) *
    qPochhammer (baileyStepRatio a q ρ₁ ρ₂) q (n - (r + j)) *
    ↑((v.denom n * u.base (n - (r + j)))⁻¹) * ↑((u.base j * u.shifted (r + r + j))⁻¹))
  calc
    _ = ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1), f r (j - r) := by
      rw [baileyStepBeta_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [h j, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      dsimp only [f]
      rw [Nat.add_sub_cancel' hr', show r + r + (j - r) = j + r by omega]
      rw [← baileyStepWeight]
      ring
    _ = ∑ r ∈ range (n + 1), ∑ j ∈ range (n + 1 - r), f r j := sum_range_diag_flip _ _
    _ = _ := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr'
      dsimp only [f]
      simp only [show r + m + 1 - r = m + 1 by omega, Nat.add_sub_add_left,
        show r + m + r = r + r + m by omega, show r + m - r = m by omega]
      rw [← mul_sum, baileyStep_inner, baileyStepAlpha_apply, ← baileyStepWeight]
      ring

/-- The finite Bailey step as a linear endomorphism of the native Bailey-pair module.
Different parameter choices can be composed on the same pair module. -/
def baileyStep {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) : baileyPair u →ₗ[R] baileyPair u where
  toFun x := ⟨(baileyStepAlpha v x.val.1, baileyStepBeta u v x.val.2),
    mem_baileyPair_baileyStepAlpha_baileyStepBeta u v x.property⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> funext n
    · simp [baileyStepAlpha, add_mul]
    · simp [baileyStepBeta, add_mul, sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    apply Prod.ext <;> funext n
    · simp [baileyStepAlpha, mul_assoc]
    · simp [baileyStepBeta, mul_assoc, mul_sum]

/-- The first sequence of the bundled finite Bailey transformation. -/
@[simp]
theorem baileyStep_fst {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (x : baileyPair u) :
    (baileyStep u v x).val.1 = baileyStepAlpha v x.val.1 :=
  (rfl)

/-- The second sequence of the bundled finite Bailey transformation. -/
@[simp]
theorem baileyStep_snd {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (x : baileyPair u) :
    (baileyStep u v x).val.2 = baileyStepBeta u v x.val.2 :=
  (rfl)

/-- After `k` applications of one finite Bailey step, each first-sequence coefficient is
multiplied by the `k`th power of its one-step factor. -/
theorem baileyStep_pow_fst_apply {a q : R} {ρ₁ ρ₂ : Rˣ} (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (x : baileyPair u) (k n : ℕ) :
    (((baileyStep u v) ^ k) x).val.1 n =
      x.val.1 n * (baileyStepAlpha v (fun _ ↦ 1) n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, baileyStep_fst]
    rw [baileyStepAlpha, ih, pow_succ]
    simp only [baileyStepAlpha, one_mul]
    ring

end TauCeti
