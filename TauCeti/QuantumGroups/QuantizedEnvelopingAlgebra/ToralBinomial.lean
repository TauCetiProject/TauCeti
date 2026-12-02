/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Toral binomials of the quantized enveloping algebra

For a parameter `u` in a field `K`, an integer `c` and `m : ℕ`, the toral binomial
`[K_y; c choose m]_u` of Lusztig's integral form is

`[K_y; c choose m]_u = ∏_{s=1}^m (K_y u^(c-s+1) - K_y⁻¹ u^(-c+s-1)) / (u^s - u^(-s))`.

This file defines it in `TauCeti.QuantizedEnvelopingAlgebra D q` as the value at the unit `K_y` of
the Laurent polynomial `TauCeti.toralBinomialPolynomial u c m` in `K[T;T⁻¹]` given by the same
product with `T` in place of `K_y`. Two families enter the integral form: the simple-coroot
binomials `[Kᵢ; 0 choose m]` in the parameter `qᵢ = q^(dᵢ)`, with `Kᵢ = K_(dᵢhᵢ)`
(`simpleToralBinomial`), and the full-lattice binomials `[K_y; c choose m]` in the parameter `q`
itself, for every `y ∈ Y` and `c ∈ ℤ` (`toralBinomial D q q y c m`).

## Main definitions

* `TauCeti.toralBinomialPolynomial u c m`: the Laurent polynomial
  `∏_{s=1}^m (u^(c-s+1) T - u^(-c+s-1) T⁻¹) / (u^s - u^(-s))`.
* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial D q u y c m`: its value at `T = K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial D q i m`: `[Kᵢ; 0 choose m]` in `qᵢ`.

## Main results

* `toralBinomial_succ`: the product formula, one factor at a time.
* `simpleToralBinomial_one`, `e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial`:
  `[Kᵢ; 0 choose 1] = (Kᵢ - Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹) = EᵢFᵢ - FᵢEᵢ`.
* `toralBinomial_add_one`: the shift `[K; c+1 choose t+1] = u^(t+1) [K; c choose t+1] +
  u^(t-c) K⁻¹ [K; c choose t]`.
* `toralBinomial_neg_zero`: `[K⁻¹; 0 choose m] = (-1)^m [K; m-1 choose m]`.
* `antipodeLinearEquiv_toralBinomial`, `chevalleyInvolution_toralBinomial`: both send
  `[K_y; c choose m]` to `[K_(-y); c choose m]`.
* `counitAlgHom_toralBinomial`: the counit value
  `∏_{s=1}^m (u^(c-s+1) - u^(-c+s-1))/(u^s - u^(-s))`.
* `toralBinomial_smul_of_k_smul`: on a vector on which `K_y` acts by a unit `a`, the binomial acts
  by the value of `toralBinomialPolynomial u c m` at `a`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §2.3.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), Definition 3.6.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

section Polynomial

variable {K : Type*} [Field K]

/-- The Laurent polynomial
`∏_{s=1}^m (u^(c-s+1) T - u^(-c+s-1) T⁻¹) / (u^s - u^(-s))` in `K[T;T⁻¹]`, written with the index
`s + 1` for `s ∈ range m`. Its value at a unit `K_y` is the toral binomial `[K_y; c choose m]_u`. -/
noncomputable def toralBinomialPolynomial (u : K) (c : ℤ) (m : ℕ) : K[T;T⁻¹] :=
  ∏ s ∈ range m, C (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
    (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1))

@[simp] theorem toralBinomialPolynomial_zero (u : K) (c : ℤ) :
    toralBinomialPolynomial u c 0 = 1 := by
  simp [toralBinomialPolynomial]

theorem toralBinomialPolynomial_succ (u : K) (c : ℤ) (m : ℕ) :
    toralBinomialPolynomial u c (m + 1) = toralBinomialPolynomial u c m *
      (C (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ *
        (C (u ^ (c - m)) * T 1 - C (u ^ ((m : ℤ) - c)) * T (-1))) :=
  prod_range_succ _ _

/-- The toral binomial polynomial as a constant times the product of its numerators. -/
theorem toralBinomialPolynomial_eq_C_mul_prod (u : K) (c : ℤ) (m : ℕ) :
    toralBinomialPolynomial u c m =
      C (∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
        ∏ s ∈ range m, (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1)) := by
  rw [toralBinomialPolynomial, prod_mul_distrib, map_prod]

/-- The toral binomial polynomial vanishes as soon as one of its denominators does, by the
convention `0⁻¹ = 0`. -/
theorem toralBinomialPolynomial_eq_zero_of_lt {u : K} {s m : ℕ} (hs : s < m)
    (h : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) = 0) (c : ℤ) :
    toralBinomialPolynomial u c m = 0 :=
  prod_eq_zero (mem_range.mpr hs) (by rw [h, inv_zero, map_zero, zero_mul])

/-- The reflection `T ↦ T⁻¹` sends `[T; 0 choose m]` to `(-1)^m [T; m-1 choose m]`. -/
theorem invert_toralBinomialPolynomial_zero (u : K) (m : ℕ) :
    invert (toralBinomialPolynomial u 0 m) = (-1) ^ m * toralBinomialPolynomial u (m - 1) m := by
  rw [toralBinomialPolynomial_eq_C_mul_prod, toralBinomialPolynomial_eq_C_mul_prod, map_mul,
    invert_C, map_prod invert, mul_left_comm]
  congr 1
  have hm : (-1 : K[T;T⁻¹]) ^ m = (-1) ^ #(range m) := by rw [card_range]
  rw [← prod_range_reflect (fun s : ℕ =>
      C (u ^ ((m : ℤ) - 1 - s)) * T 1 - C (u ^ ((s : ℤ) - (m - 1))) * T (-1)) m, hm, ← prod_neg]
  refine prod_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  have h₁ : (m : ℤ) - 1 - ((m - 1 - s : ℕ) : ℤ) = s := by omega
  have h₂ : ((m - 1 - s : ℕ) : ℤ) - (m - 1) = -s := by omega
  simp only [h₁, h₂, zero_sub, sub_zero, map_sub, map_mul, invert_C, invert_T, neg_neg]
  ring

/-- The shift of the toral binomial polynomial in its integer argument:
`[T; c+1 choose t+1] = u^(t+1) [T; c choose t+1] + u^(t-c) T⁻¹ [T; c choose t]`, provided
`u^(t+1) ≠ u^(-(t+1))`. -/
theorem toralBinomialPolynomial_add_one {u : K} {t : ℕ}
    (ht : u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)) ≠ 0) (c : ℤ) :
    toralBinomialPolynomial u (c + 1) (t + 1) =
      C (u ^ ((t : ℤ) + 1)) * toralBinomialPolynomial u c (t + 1) +
        C (u ^ ((t : ℤ) - c)) * T (-1) * toralBinomialPolynomial u c t := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact ht (by rw [zero_zpow _ (by omega), zero_zpow _ (by omega), sub_zero])
  set N : ℤ → ℕ → K[T;T⁻¹] := fun c s => C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1)
  have hshift : ∀ s : ℕ, N (c + 1) (s + 1) = N c s := fun s => by
    simp only [N, Nat.cast_add_one, add_sub_add_right_eq_sub]
  have e₁ : C (u ^ ((t : ℤ) + 1)) * C (u ^ (c - t)) = C (u ^ (c + 1)) := by
    rw [← map_mul, ← zpow_add₀ hu]; ring_nf
  have e₂ : C (u ^ (-((t : ℤ) + 1))) * C (u ^ ((t : ℤ) - c)) = C (u ^ (-(c + 1))) := by
    rw [← map_mul, ← zpow_add₀ hu]; ring_nf
  -- The one-factor relation: the new first numerator `N (c + 1) 0` is `u^(t+1)` times the old last
  -- numerator `N c t` plus `(u^(t+1) - u^(-(t+1))) u^(t-c) T⁻¹`.
  have hone : N (c + 1) 0 = C (u ^ ((t : ℤ) + 1)) * N c t +
      (C (u ^ ((t : ℤ) + 1)) - C (u ^ (-((t : ℤ) + 1)))) * C (u ^ ((t : ℤ) - c)) * T (-1) := by
    simp only [N, Nat.cast_zero, sub_zero, zero_sub]
    linear_combination -(e₁ * T 1) + e₂ * T (-1)
  have hinv : C (u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)))⁻¹ *
      (C (u ^ ((t : ℤ) + 1)) - C (u ^ (-((t : ℤ) + 1)))) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ ht, map_one]
  rw [toralBinomialPolynomial_eq_C_mul_prod, toralBinomialPolynomial_eq_C_mul_prod,
    toralBinomialPolynomial_eq_C_mul_prod, prod_range_succ' (fun s => N (c + 1) s),
    prod_range_succ (fun s => N c s), prod_range_succ _ t, map_mul]
  simp only [hshift]
  -- Multiply the one-factor relation by the common factor `C (∏ s < t, dₛ⁻¹) · ∏ s < t, N c s`.
  linear_combination (C (∏ s ∈ range t, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
      C (u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)))⁻¹ * ∏ s ∈ range t, N c s) * hone +
    (C (u ^ ((t : ℤ) - c)) * T (-1) *
      C (∏ s ∈ range t, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
      ∏ s ∈ range t, N c s) * hinv

/-- The value of the toral binomial polynomial at a unit `a`. -/
@[simp] theorem laurentEval_toralBinomialPolynomial (u : K) (c : ℤ) (m : ℕ) (a : Kˣ) :
    laurentEval a (toralBinomialPolynomial u c m) =
      ∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (u ^ (c - s) * a - u ^ ((s : ℤ) - c) * (a : K)⁻¹) := by
  simp [toralBinomialPolynomial, map_prod, Units.val_inv_eq_inv_val]

end Polynomial

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-- The toral binomial `[K_y; c choose m]_u = ∏_{s=1}^m (K_y u^(c-s+1) - K_y⁻¹ u^(-c+s-1)) /
(u^s - u^(-s))` in `QuantizedEnvelopingAlgebra D q`, the value of `toralBinomialPolynomial u c m`
at the unit `K_y`. Lusztig's full-lattice binomials are the case `u = q`; the simple-coroot
binomials `simpleToralBinomial` use `u = qᵢ`. -/
noncomputable def toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m)

theorem toralBinomial_def (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m =
      laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m) := (rfl)

/-- The simple-coroot toral binomial `[Kᵢ; 0 choose m] = ∏_{s=1}^m (Kᵢ qᵢ^(-s+1) - Kᵢ⁻¹ qᵢ^(s-1)) /
(qᵢ^s - qᵢ^(-s))`, with `qᵢ = q^(dᵢ)` and `Kᵢ = K_(dᵢhᵢ)`. -/
noncomputable def simpleToralBinomial (i : ι) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m

theorem simpleToralBinomial_def (i : ι) (m : ℕ) :
    simpleToralBinomial D q i m = toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m :=
  (rfl)

@[simp] theorem toralBinomial_zero (u : K) (y : Y) (c : ℤ) : toralBinomial D q u y c 0 = 1 := by
  simp [toralBinomial]

@[simp] theorem simpleToralBinomial_zero (i : ι) : simpleToralBinomial D q i 0 = 1 :=
  toralBinomial_zero D q _ _ _

/-- The product formula for `[K_y; c choose m]_u`, one factor at a time. -/
theorem toralBinomial_succ (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c (m + 1) = toralBinomial D q u y c m *
      ((u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
        (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y))) := by
  rw [toralBinomial_def, toralBinomialPolynomial_succ, map_mul, ← toralBinomial_def]
  simp [Algebra.smul_def]

theorem toralBinomial_one (u : K) (y : Y) (c : ℤ) :
    toralBinomial D q u y c 1 = (u - u⁻¹)⁻¹ • (u ^ c • k D q y - u ^ (-c) • k D q (-y)) := by
  simp [toralBinomial_succ]

/-- `[Kᵢ; 0 choose 1] = (Kᵢ - Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹)`. -/
theorem simpleToralBinomial_one (i : ι) :
    simpleToralBinomial D q i 1 =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (simpleK D q i - simpleKInv D q i) := by
  simp [simpleToralBinomial_def, toralBinomial_one, simpleK_def, simpleKInv_def]

/-- The commutator `EᵢFᵢ - FᵢEᵢ` is the simple-coroot binomial `[Kᵢ; 0 choose 1]`. -/
theorem e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial (i : ι) :
    e D q i * f D q i - f D q i * e D q i = simpleToralBinomial D q i 1 := by
  rw [e_mul_f_sub_f_mul_e_self, simpleToralBinomial_one]

/-- The toral binomial vanishes as soon as one of its denominators does. -/
theorem toralBinomial_eq_zero_of_lt {u : K} {s m : ℕ} (hs : s < m)
    (h : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) = 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y c m = 0 := by
  rw [toralBinomial_def, toralBinomialPolynomial_eq_zero_of_lt hs h, map_zero]

/-- The values of Laurent polynomials at toral units commute. -/
theorem commute_laurentEval_kUnitsHom (y z : Y) (p p' : K[T;T⁻¹]) :
    Commute (laurentEval (kUnitsHom D q (.ofAdd y)) p)
      (laurentEval (kUnitsHom D q (.ofAdd z)) p') := by
  have key (n m : ℤ) (a b : K) : Commute (laurentEval (kUnitsHom D q (.ofAdd y)) (C a * T n))
      (laurentEval (kUnitsHom D q (.ofAdd z)) (C b * T m)) := by
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom]
    exact (Algebra.commute_algebraMap_left a _).mul_left
      ((Algebra.commute_algebraMap_left b _).symm.mul_right (commute_k_k D q _ _))
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | C_mul_T n a =>
    induction p' using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | C_mul_T m b => exact key n m a b

theorem commute_k_toralBinomial (z : Y) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    Commute (k D q z) (toralBinomial D q u y c m) := by
  simpa [toralBinomial] using commute_laurentEval_kUnitsHom D q z y (T 1) _

theorem commute_toralBinomial_toralBinomial (u u' : K) (y y' : Y) (c c' : ℤ) (m m' : ℕ) :
    Commute (toralBinomial D q u y c m) (toralBinomial D q u' y' c' m') :=
  commute_laurentEval_kUnitsHom D q y y' _ _

/-- `[K_y; c+1 choose t+1]_u = u^(t+1) [K_y; c choose t+1]_u + u^(t-c) K_(-y) [K_y; c choose t]_u`,
provided `u^(t+1) ≠ u^(-(t+1))`. -/
theorem toralBinomial_add_one {u : K} {t : ℕ}
    (ht : u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y (c + 1) (t + 1) =
      u ^ ((t : ℤ) + 1) • toralBinomial D q u y c (t + 1) +
        u ^ ((t : ℤ) - c) • (k D q (-y) * toralBinomial D q u y c t) := by
  rw [toralBinomial_def, toralBinomialPolynomial_add_one ht]
  simp only [map_add, map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, zpow_neg_one,
    val_inv_kUnitsHom, Algebra.smul_def, mul_assoc, ← toralBinomial_def]

/-- `[K_(-y); 0 choose m]_u = (-1)^m [K_y; m-1 choose m]_u`. -/
theorem toralBinomial_neg_zero (u : K) (y : Y) (m : ℕ) :
    toralBinomial D q u (-y) 0 m = (-1) ^ m * toralBinomial D q u y (m - 1) m := by
  have hx : kUnitsHom D q (.ofAdd (-y)) = (kUnitsHom D q (.ofAdd y))⁻¹ := by
    rw [ofAdd_neg, map_inv]
  rw [toralBinomial_def, hx, ← laurentEval_invert, invert_toralBinomialPolynomial_zero, map_mul,
    ← toralBinomial_def]
  simp

/-- The Chevalley involution sends `[K_y; c choose m]_u` to `[K_(-y); c choose m]_u`. -/
@[simp] theorem chevalleyInvolution_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    chevalleyInvolution D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  have hu : Units.map ((chevalleyInvolution D q).toAlgHom : _ →* _) (kUnitsHom D q (.ofAdd y)) =
      kUnitsHom D q (.ofAdd (-y)) := Units.ext (by simp)
  rw [toralBinomial_def, toralBinomial_def, ← hu, ← comp_laurentEval, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

/-- The antipode sends `[K_y; c choose m]_u` to `[K_(-y); c choose m]_u`. -/
@[simp] theorem antipodeLinearEquiv_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    antipodeLinearEquiv D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  have h : (antipodeOp D q).comp (laurentEval (kUnitsHom D q (.ofAdd y))) =
      (laurentEval (kUnitsHom D q (.ofAdd (-y)))).toOpposite
        (commute_laurentEval_kUnitsHom D q _ _) := by
    rw [comp_laurentEval]
    exact (laurentEval_unique _ _ (by simp)).symm
  rw [antipodeLinearEquiv_apply, toralBinomial_def, ← AlgHom.comp_apply, h,
    AlgHom.toOpposite_apply, Function.comp_apply, MulOpposite.unop_op, toralBinomial_def]

/-- The counit of `[K_y; c choose m]_u` is
`∏_{s=1}^m (u^(c-s+1) - u^(-c+s-1)) / (u^s - u^(-s))`. -/
@[simp] theorem counitAlgHom_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    counitAlgHom D q (toralBinomial D q u y c m) =
      ∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (u ^ (c - s) - u ^ ((s : ℤ) - c)) := by
  have hu : Units.map ((counitAlgHom D q : _ →ₐ[K] K) : _ →* K) (kUnitsHom D q (.ofAdd y)) = 1 :=
    Units.ext (by simp)
  rw [toralBinomial_def, ← AlgHom.comp_apply, comp_laurentEval, hu,
    laurentEval_toralBinomialPolynomial]
  simp

/-- On a vector `w` of a module on which `K_y` acts by a unit `a`, the toral binomial
`[K_y; c choose m]_u` acts by the value of `toralBinomialPolynomial u c m` at `a`. -/
theorem toralBinomial_smul_of_k_smul {M : Type*} [AddCommMonoid M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
    {y : Y} {a : Kˣ} {w : M} (hw : k D q y • w = (a : K) • w) (u : K) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m • w = laurentEval a (toralBinomialPolynomial u c m) • w := by
  have hneg : k D q (-y) • w = ((a⁻¹ : Kˣ) : K) • w := by
    have h : (a : K) • (k D q (-y) • w) = w := by
      rw [smul_comm, ← hw, smul_smul, k_neg_mul_k, one_smul]
    rw [← h, smul_smul, Units.inv_mul, one_smul, h]
  have hpow (n : ℤ) : k D q (n • y) • w = ((a ^ n : Kˣ) : K) • w := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, k_add, mul_smul, hw, smul_comm, ih, smul_smul,
        ← Units.val_mul, mul_comm, ← zpow_add_one]
    | pred n ih => rw [sub_smul, one_smul, sub_eq_neg_add, k_add, mul_smul, ih, smul_comm, hneg,
        smul_smul, ← Units.val_mul, zpow_sub_one, mul_comm]
  rw [toralBinomial_def]
  induction toralBinomialPolynomial u c m using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, add_smul, add_smul, hp, hr]
  | C_mul_T n b =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom, Algebra.algebraMap_self_apply, mul_smul, algebraMap_smul, hpow]

end QuantizedEnvelopingAlgebra

end TauCeti
