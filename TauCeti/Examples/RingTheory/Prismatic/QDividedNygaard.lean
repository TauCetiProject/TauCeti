/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Prismatic.QDividedObstruction

/-!
# Examples of the q-divided Nygaard calculation

At the exponent `2/3` the coefficient `1 + q` is already visible in the reduction.
For the crystalline specialization `q = 1` over the p-adic integers, the normalized
monomial `Y^p/p!` survives in the completed algebra outside the square of the first step.
-/

public section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys rootExponents Nygaard Ideal

section Three

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]
  {q : A} {φ : A ≃+* A} {f : K →+* K}
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))
  (hn : ∀ i : rootExponents 3, qFactorial q (weight i) ≠ 0)
  (hq : φ q = q ^ 3) (hu : ∀ k : ℕ, ¬3 ∣ k → IsUnit (qInteger q k))

local notation "σ₃" => scale (p := 3) (by decide)
local notation "j" => ((2 : ℕ) : rootExponents 3)
local notation "b" => generator K q (weight (p := 3))
local notation "Φ" => QDividedAlgebra.frobenius (φ := φ.toRingHom) (σ := AddEquiv.toAddMonoidHom σ₃)
  hf (fun i ↦ hn (σ₃ i)) hq hu (weight_scale_div _)

example : (((σ₃).symm j : rootExponents 3) : ℚ≥0) = 2 / 3 := by
  rw [coe_scale_symm, Subsemiring.coe_natCast]
  simp

/-- The lowest block at the exponent `2/3` retains its factorial coefficient. -/
theorem frobenius_two_thirds : Φ (b ((σ₃).symm j)) = (1 + q) • b j := by
  have h : weight ((σ₃).symm j) = 0 := by rw [weight_scale_symm, weight_natCast]
  refine (frobenius_generator_of_weight_zero (φ := φ.toRingHom) (σ := (σ₃).toAddMonoidHom)
    hf (fun i ↦ hn (σ₃ i)) hq hu (weight_scale_div _) h).trans ?_
  change qFactorial q (weight (σ₃ ((σ₃).symm j))) • b (σ₃ ((σ₃).symm j)) = _
  rw [AddEquiv.apply_symm_apply, weight_natCast]
  rw [qFactorial_succ]
  simp [Finset.sum_range_succ]

local notation "B" => QDividedAlgebra.algebra K q (weight (p := 3))
local notation "π" => Ideal.Quotient.mk (Ideal.span {algebraMap A B (qInteger q 3)})

example (h : ¬ IsUnit (qInteger q 3)) :
    π (Φ (b ((σ₃).symm j))) ≠ π (b j) := by
  rw [frobenius_two_thirds hf hn hq hu, add_smul, one_smul, Ne, Ideal.Quotient.eq,
    add_sub_cancel_left, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  rw [← Algebra.smul_def, ← basis_apply K add_weight_le hn] at hy
  have e := congrArg ((QDividedAlgebra.basis K add_weight_le hn).coord j) hy
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at e
  have hd : qInteger q 3 ∣ q := ⟨_, e⟩
  have hsub : qInteger q 3 ∣ q ^ 3 - 1 := ⟨q - 1, (qInteger_mul_sub_one q 3).symm⟩
  exact h (isUnit_of_dvd_one ((dvd_sub_right (dvd_pow hd (by decide))).mp hsub))

end Three

section Polynomial

open Polynomial

local notation "A" => Polynomial ℤ
local notation "K" => FractionRing A
local notation "q" => (X : A)
local notation "σ₃" => scale (p := 3) (by decide)
local notation "b" => generator K q (weight (p := 3))
local notation "r₂" => AddEquiv.symm σ₃ ((2 : ℕ) : rootExponents 3)
local notation "r₄" => AddEquiv.symm σ₃ ((4 : ℕ) : rootExponents 3)

/-- In the root algebra over ℤ[X] the product at exponents 2/3 and 4/3 has the
expected nonconstant structure coefficient. -/
example : b (r₂) * b (r₄) = (1 + q) • b ((2 : ℕ) : rootExponents 3) := by
  have hs : r₂ + r₄ = ((2 : ℕ) : rootExponents 3) := by
    apply (σ₃).injective
    rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, scale_apply,
      nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add]
  conv_rhs => rw [← hs]
  apply generator_mul K (qFactorial_X_ne_zero _)
  rw [hs, weight_natCast, weight_scale_symm, weight_scale_symm, weight_natCast, weight_natCast]
  change qFactorial q 2 = qFactorial q 0 * qFactorial q 1 * (1 + q)
  rw [qFactorial_succ]
  simp [Finset.sum_range_succ]

end Polynomial

section Crystalline

variable (p : ℕ) [hp : Fact p.Prime]

local notation "A" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "δ" => qInteger (1 : A) p
local notation "I" => span {(p : A), δ}
local notation "B" => algebra K (1 : A) (@weight p)
local notation "C" => AdicCompletion (Ideal.map (algebraMap A B) I) B
local notation "J" => span {algebraMap A C δ}

private theorem regular : IsLeftRegular δ := by
  rw [qInteger_one_left]
  exact (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)).left

private theorem continuous_division (k : ℕ) :
    ∃ l : ℕ, ∀ a, δ * a ∈ I ^ l → a ∈ I ^ k := by
  refine ⟨k + 1, fun a ha ↦ ?_⟩
  have hd := regular p
  rw [qInteger_one_left] at hd
  rw [qInteger_one_left, Set.pair_eq_singleton, span_singleton_pow, mem_span_singleton,
    pow_succ', hd.dvd_cancel_left] at ha
  rwa [qInteger_one_left, Set.pair_eq_singleton, span_singleton_pow, mem_span_singleton]

local instance complete : IsAdicComplete I A := by
  rw [qInteger_one_left, Set.pair_eq_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

local notation "Ψ" => completedFrobenius (φ := RingEquiv.refl A) (f := RingHom.id K)
  hp.out (by simp) (regular p) (fun _ ↦ rfl)

example : fil Ψ J p ≠ fil Ψ J 1 ^ p :=
  fil_ne_pow_fil_one_completed (φ := RingEquiv.refl A) (f := RingHom.id K) hp.out
    (by simp) (regular p) (fun _ ↦ rfl) (continuous_division p)

end Crystalline

end TauCeti.Prismatic.QDividedAlgebra
