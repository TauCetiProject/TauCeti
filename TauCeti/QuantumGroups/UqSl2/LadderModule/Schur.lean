/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.RingTheory.Semisimple.Schur

import TauCeti.Algebra.Field.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Schur scalars for signed ladder modules

For a signed ladder module `L_m^ε`, nonvanishing of the quantum integers from `1` through `m`
ensures simplicity. At a generic parameter, the signed ladders are also pairwise non-isomorphic
for distinct labels `(m, ε)`.

This file extracts `LadderModule.schurScalar` from the highest coordinate of an arbitrary
`UqSl2 q`-linear map. Under the finite nonvanishing conditions for its source and target,
`apply_vec_eq_schurScalar_smul` sends each normalized ladder vector to its Schur scalar multiple.
The scalar formula `apply_eq_schurScalar_smul` only needs the source degree's condition, and
`schurScalar_comp` only needs the middle degree’s finite condition.

For endomorphisms of a simple signed ladder module `L_m^ε`, the scalar agrees with
`TauCeti.endAlgEquivSelfOfIsSimpleModule`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section VI.3.
-/

public noncomputable section

open Module

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

/-- At a generic parameter, any `UqSl2 q`-linear map between signed ladder modules with different
highest weights or signs vanishes. -/
theorem hom_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : f = 0 := by
  have := isSimpleModule (m := m) (ε := ε)
    (quantumFactorial_ne_zero hq m)
  have := isSimpleModule (m := n) (ε := δ)
    (quantumFactorial_ne_zero hq n)
  exact hom_eq_zero_of_isEmpty_linearEquiv (isEmpty_linearEquiv_of_ne hq h) f

/-- The scalar attached to a `UqSl2 q`-linear map `L_m^ε → L_n^δ`, extracted as the `v₀`
coordinate of the image of `v₀`. -/
def schurScalar (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : ℂ :=
  (basis q n δ).repr (f (vec q m ε 0)) 0

/-- If `quantumFactorial q n ≠ 0`, then `f v₀ = schurScalar f • v₀` for every
`UqSl2 q`-linear map `f : L_m^ε → L_n^δ`. -/
theorem apply_vec_zero_eq_schurScalar_smul
    (hqn : quantumFactorial q n ≠ 0)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    f (vec q m ε 0) = schurScalar f • vec q n δ 0 := by
  have h0 := (e_smul_eq_zero_iff hqn (f (vec q m ε 0))).mp (by rw [← f.map_smul]; simp)
  simpa only [schurScalar] using h0

/-- The zero intertwiner has Schur scalar zero. -/
@[simp] theorem schurScalar_zero :
    schurScalar (0 : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) = 0 := by
  simp [schurScalar]

/-- `schurScalar` is additive. -/
@[simp] theorem schurScalar_add (f g : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (f + g) = schurScalar f + schurScalar g := by simp [schurScalar]

/-- `schurScalar` commutes with negation. -/
@[simp] theorem schurScalar_neg (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (-f) = -schurScalar f := by simp [schurScalar]

/-- `schurScalar` commutes with subtraction. -/
@[simp] theorem schurScalar_sub (f g : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (f - g) = schurScalar f - schurScalar g := by simp [schurScalar]

/-- `schurScalar` is `ℂ`-linear. -/
@[simp] theorem schurScalar_smul (c : ℂ) (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (c • f) = c * schurScalar f := by simp [schurScalar]

/-- `schurScalar` commutes with finite sums. -/
theorem schurScalar_sum {ι : Type*} (s : Finset ι)
    (f : ι → LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (∑ i ∈ s, f i) = ∑ i ∈ s, schurScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- If `f` sends `v₀` to `c • v₀`, then `schurScalar f = c`. -/
theorem schurScalar_eq_of_apply_vec_zero
    {f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ} {c : ℂ}
    (hf : f (vec q m ε 0) = c • vec q n δ 0) : schurScalar f = c := by
  simp [schurScalar, hf]

/-- The identity endomorphism has Schur scalar `1`. -/
@[simp] theorem schurScalar_id :
    schurScalar (LinearMap.id : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q m ε) = 1 :=
  schurScalar_eq_of_apply_vec_zero (by simp)

/-- On a simple signed ladder module, `TauCeti.endAlgEquivSelfOfIsSimpleModule` evaluates to
`schurScalar`. -/
@[simp] theorem endAlgEquivSelfOfIsSimpleModule_eq_schurScalar
    [IsSimpleModule (UqSl2 q) (LadderModule q m ε)]
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) :
    endAlgEquivSelfOfIsSimpleModule (k := ℂ) f = schurScalar f :=
  (schurScalar_eq_of_apply_vec_zero
    ((endAlgEquivSelfOfIsSimpleModule_smul f (vec q m ε 0)).symm)).symm

/-- With a nonzero quantum factorial through the degree, every endomorphism acts by its
Schur scalar. -/
theorem apply_eq_schurScalar_smul
    (hq : quantumFactorial q m ≠ 0)
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) (x : LadderModule q m ε) :
    f x = schurScalar f • x := by
  have := isSimpleModule (m := m) (ε := ε) hq
  rw [← endAlgEquivSelfOfIsSimpleModule_eq_schurScalar, endAlgEquivSelfOfIsSimpleModule_smul]

/-- At a generic parameter, `schurScalar` vanishes between inequivalent signed ladder modules. -/
theorem schurScalar_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : schurScalar f = 0 := by
  rw [hom_eq_zero_of_ne hq h f, schurScalar_zero]

/-- With nonzero quantum factorials through both degrees, an intertwiner preserves every
normalized ladder vector up to its Schur scalar. -/
theorem apply_vec_eq_schurScalar_smul
    (hqm : quantumFactorial q m ≠ 0)
    (hqn : quantumFactorial q n ≠ 0)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) (j : ℤ) :
    f (vec q m ε j) = schurScalar f • vec q n δ j := by
  have h0 := apply_vec_zero_eq_schurScalar_smul hqn f
  cases j with
  | negSucc j =>
      rw [vec_eq_zero_of_neg (q := q) (m := m) (ε := ε) (j := Int.negSucc j) (by omega),
        f.map_zero,
        vec_eq_zero_of_neg (q := q) (m := n) (ε := δ) (j := Int.negSucc j) (by omega),
        smul_zero]
  | ofNat j =>
      simp only [Int.ofNat_eq_natCast]
      by_cases hj : j ≤ max m n
      · have hP : quantumFactorial q j ≠ 0 :=
          (le_max_iff.mp hj).elim (fun h => quantumFactorial_ne_zero_of_le h hqm)
            (fun h => quantumFactorial_ne_zero_of_le h hqn)
        have h := f.map_smul (TauCeti.UqSl2.f q ^ j) (vec q m ε 0)
        rw [f_pow_smul_vec_zero, f.map_smul_of_tower, h0,
          smul_comm (TauCeti.UqSl2.f q ^ j), f_pow_smul_vec_zero,
          smul_comm (schurScalar f)] at h
        exact smul_right_injective _ hP h
      · have hjm : m < j := lt_of_le_of_lt (le_max_left m n) (Nat.lt_of_not_ge hj)
        have hjn : n < j := lt_of_le_of_lt (le_max_right m n) (Nat.lt_of_not_ge hj)
        rw [vec_eq_zero_of_lt (q := q) (m := m) (ε := ε) (j := (j : ℤ))
            (by exact_mod_cast hjm), f.map_zero,
          vec_eq_zero_of_lt (q := q) (m := n) (ε := δ) (j := (j : ℤ))
            (by exact_mod_cast hjn), smul_zero]

-- Generic hypotheses discharge the finite-factorial side condition of scalar simplification.
attribute [simp] quantumFactorial_ne_zero

/-- With a nonzero quantum factorial through the middle degree, `schurScalar` is
multiplicative under composition of signed ladder intertwiners. -/
@[simp] theorem schurScalar_comp {p : ℕ} {ζ : ℤˣ}
    (hqn : quantumFactorial q n ≠ 0)
    (g : LadderModule q n δ →ₗ[UqSl2 q] LadderModule q p ζ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (g.comp f) = schurScalar g * schurScalar f := by
  have hcomp : (g.comp f) (vec q m ε 0) = (schurScalar f • g) (vec q n δ 0) := by
    rw [LinearMap.comp_apply, apply_vec_zero_eq_schurScalar_smul hqn f,
      g.map_smul_of_tower, LinearMap.smul_apply]
  calc
    schurScalar (g.comp f) = schurScalar (schurScalar f • g) := by
      -- Compare the zero coordinates explicitly, then use the scalar API below.
      change (basis q p ζ).repr ((g.comp f) (vec q m ε 0)) 0 =
        (basis q p ζ).repr ((schurScalar f • g) (vec q n δ 0)) 0
      exact congrArg (fun x => (basis q p ζ).repr x 0) hcomp
    _ = schurScalar f * schurScalar g := schurScalar_smul _ _
    _ = schurScalar g * schurScalar f := mul_comm _ _

end TauCeti.UqSl2.LadderModule
