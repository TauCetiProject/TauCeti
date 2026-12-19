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

The opposite-sign theorem `hom_eq_zero_of_sign_ne` uses the finite condition at every degree.
At `q² = 1`, `hom_eq_zero_of_sign_ne_of_sq_eq_one` needs no finite condition. In degree one,
`hom_eq_zero_of_sign_ne_degreeOne` combines the two cases for every nonzero parameter,
including `q = ±1` and the primitive fourth roots `q = ±i`. On simple endomorphism modules, the
scalar agrees with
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
    (hq.quantumInteger_ne_zero_of_le m)
  have := isSimpleModule (m := n) (ε := δ)
    (hq.quantumInteger_ne_zero_of_le n)
  exact hom_eq_zero_of_isEmpty_linearEquiv (isEmpty_linearEquiv_of_ne hq h) f

/-- Each positive coordinate is read from the preceding coordinate after applying E. -/
private theorem e_coordinate (x : LadderModule q n δ) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (basis q n δ).repr (e q • x) ⟨(i : ℕ) - 1, by omega⟩ =
      (basis q n δ).repr x i * ((δ : ℂ) * quantumInteger q (n - (i : ℤ) + 1)) := by
  have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  conv_lhs => rw [← (basis q n δ).sum_repr x, Finset.smul_sum]
  simp only [smul_comm (e q), e_smul_basis, smul_smul, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, basis_repr_vec, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have h : (((i : ℕ) - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rw [h, ite_eq_left rfl, mul_one]
  · intro j _ hji
    have h : (((i : ℕ) - 1 : ℕ) : ℤ) ≠ (j : ℤ) - 1 := by
      intro h
      apply hji
      apply Fin.ext
      omega
    simp only [ite_eq_right h, mul_zero]
  · simp

/-- Nonvanishing finite quantum integers make the highest line the kernel of E. -/
private theorem highest_line
    (hq : ∀ r : ℤ, 0 < r → r ≤ n → quantumInteger q r ≠ 0)
    (x : LadderModule q n δ) (he : e q • x = 0) :
    x = (basis q n δ).repr x 0 • basis q n δ 0 := by
  have hz (i : Fin (n + 1)) (hi : i ≠ 0) : (basis q n δ).repr x i = 0 := by
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h := e_coordinate x i hi
    rw [he, map_zero] at h
    simp only [FunLike.coe_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_right
      (mul_ne_zero (by exact_mod_cast δ.ne_zero) (hq _ (by omega) (by omega)))
  apply (basis q n δ).repr.injective
  ext i
  by_cases hi : i = 0
  · subst i
    simp
  · simp [hi, hz i hi]


private theorem apply_basis_zero_eq_zero_of_sign_ne
    (hq : ∀ r : ℤ, 0 < r → r ≤ m → quantumInteger q r ≠ 0) (hε : ε ≠ δ)
    (φ : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q m δ) :
    φ (basis q m ε 0) = 0 := by
  have hex := highest_line hq (φ (basis q m ε 0)) (by
    rw [← φ.map_smul]
    simp)
  have hk := φ.map_smul (k q) (basis q m ε 0)
  rw [k_smul_basis, φ.map_smul_of_tower, hex, smul_comm (k q), k_smul_basis,
    smul_smul] at hk
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, zpow_natCast] at hk
  have hc := congrArg (fun v => (basis q m δ).repr v 0) hk
  simp only [map_smul, smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hc
  rw [mul_comm ((basis q m δ).repr (φ (basis q m ε 0)) 0)] at hc
  have ha : (basis q m δ).repr (φ (basis q m ε 0)) 0 = 0 := by
    by_contra ha
    have hs := mul_right_cancel₀ (pow_ne_zero m (Fact.out : q ≠ 0)) (mul_right_cancel₀ ha hc)
    exact hε (Units.ext (by exact_mod_cast hs))
  simpa only [ha, zero_smul] using hex

/-- Finite quantum-integer nonvanishing makes opposite signed ladders of any equal degree
have no intertwiners. -/
theorem hom_eq_zero_of_sign_ne
    (hq : ∀ r : ℤ, 0 < r → r ≤ m → quantumInteger q r ≠ 0) (hε : ε ≠ δ)
    (φ : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q m δ) : φ = 0 := by
  apply hom_ext hq
  have hv := vec_coe (q := q) (ε := ε) (0 : Fin (m + 1))
  simp only [Fin.val_zero, Nat.cast_zero] at hv
  simpa only [hv, LinearMap.zero_apply] using
    apply_basis_zero_eq_zero_of_sign_ne hq hε φ

/-- At q² = 1, opposite signed ladders of every degree have no intertwiners,
without quantum-integer nonvanishing conditions. -/
theorem hom_eq_zero_of_sign_ne_of_sq_eq_one (hq : q ^ 2 = 1) (hε : ε ≠ δ)
    (φ : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q m δ) : φ = 0 := by
  ext x
  have h := φ.map_smul (k q) x
  rw [k_smul_of_sq_eq_one q m ε hq, φ.map_smul_of_tower,
    k_smul_of_sq_eq_one q m δ hq] at h
  have hc : (((ε : ℂ) - (δ : ℂ)) * q ^ m) • φ x = 0 := by
    rw [sub_mul, sub_smul, h, sub_self]
  have hs : (ε : ℂ) ≠ (δ : ℂ) := fun h => hε (Units.ext (by exact_mod_cast h))
  exact (smul_eq_zero.mp hc).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hs) (pow_ne_zero m (Fact.out : q ≠ 0)))

/-- Every actual intertwiner between different signed degree-one ladders vanishes for all
nonzero parameters, including q = ±1 and the coincident-spectrum parameters q² = −1. -/
theorem hom_eq_zero_of_sign_ne_degreeOne (hε : ε ≠ δ)
    (φ : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) : φ = 0 := by
  by_cases hq : q ^ 2 = 1
  · exact hom_eq_zero_of_sign_ne_of_sq_eq_one hq hε φ
  · exact hom_eq_zero_of_sign_ne
      (quantumInteger_ne_zero_of_le_one_of_sq_ne_one hq) hε φ

/-- The scalar attached to a `UqSl2 q`-linear map `L_m^ε → L_n^δ`, extracted as the `v₀`
coordinate of the image of `v₀`. -/
def schurScalar (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : ℂ :=
  (basis q n δ).repr (f (vec q m ε 0)) 0

/-- The Schur scalar is the highest coordinate of the image of the highest vector. -/
theorem schurScalar_eq_repr_apply_vec_zero
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar f = (basis q n δ).repr (f (vec q m ε 0)) 0 :=
  (rfl)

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

/-- With nonvanishing quantum integers through the degree, every endomorphism acts by its
Schur scalar. -/
theorem apply_eq_schurScalar_smul
    (hq : ∀ r : ℤ, 0 < r → r ≤ m → quantumInteger q r ≠ 0)
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) (x : LadderModule q m ε) :
    f x = schurScalar f • x := by
  have := isSimpleModule (m := m) (ε := ε) hq
  rw [← endAlgEquivSelfOfIsSimpleModule_eq_schurScalar, endAlgEquivSelfOfIsSimpleModule_smul]

/-- At a generic parameter, `schurScalar` vanishes between inequivalent signed ladder modules. -/
theorem schurScalar_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : schurScalar f = 0 := by
  rw [hom_eq_zero_of_ne hq h f, schurScalar_zero]

/-- With nonvanishing quantum integers through both degrees, an intertwiner preserves every
normalized ladder vector up to its Schur scalar. -/
theorem apply_vec_eq_schurScalar_smul
    (hqm : ∀ r : ℤ, 0 < r → r ≤ m → quantumInteger q r ≠ 0)
    (hqn : ∀ r : ℤ, 0 < r → r ≤ n → quantumInteger q r ≠ 0)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) (j : ℤ) :
    f (vec q m ε j) = schurScalar f • vec q n δ j := by
  dsimp only [schurScalar]
  have h0 := highest_line hqn (f (vec q m ε 0)) (by
    rw [← f.map_smul]
    simp)
  rw [← vec_coe (0 : Fin (n + 1))] at h0
  simp only [Fin.val_zero, Nat.cast_zero] at h0
  cases j with
  | negSucc j =>
      rw [vec_eq_zero_of_neg (q := q) (m := m) (ε := ε) (j := Int.negSucc j) (by omega),
        f.map_zero,
        vec_eq_zero_of_neg (q := q) (m := n) (ε := δ) (j := Int.negSucc j) (by omega),
        smul_zero]
  | ofNat j =>
      simp only [Int.ofNat_eq_natCast]
      by_cases hj : j ≤ max m n
      · have hP : (∏ i ∈ Finset.range j, quantumInteger q ((i : ℤ) + 1)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro i hi
          have hi' := Finset.mem_range.mp hi
          by_cases him : (i : ℤ) + 1 ≤ m
          · exact hqm _ (by omega) him
          · exact hqn _ (by omega) (by omega)
        have h := f.map_smul (TauCeti.UqSl2.f q ^ j) (vec q m ε 0)
        rw [f_pow_smul_vec, zero_add, f.map_smul_of_tower, h0,
          smul_comm (TauCeti.UqSl2.f q ^ j), f_pow_smul_vec, zero_add,
          smul_smul, mul_comm, ← smul_smul] at h
        simp only [zero_add] at h
        have h' := congrArg
          (fun x : LadderModule q n δ =>
            (∏ i ∈ Finset.range j, quantumInteger q ((i : ℤ) + 1))⁻¹ • x) h
        simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hP, one_mul, one_smul] using h'
      · have hjm : m < j := lt_of_le_of_lt (le_max_left m n) (Nat.lt_of_not_ge hj)
        have hjn : n < j := lt_of_le_of_lt (le_max_right m n) (Nat.lt_of_not_ge hj)
        rw [vec_eq_zero_of_lt (q := q) (m := m) (ε := ε) (j := (j : ℤ))
            (by exact_mod_cast hjm), f.map_zero,
          vec_eq_zero_of_lt (q := q) (m := n) (ε := δ) (j := (j : ℤ))
            (by exact_mod_cast hjn), smul_zero]

/-- With nonvanishing quantum integers through the middle degree, `schurScalar` is
multiplicative under composition of signed ladder intertwiners. -/
@[simp] theorem schurScalar_comp {p : ℕ} {ζ : ℤˣ}
    (hqn : ∀ r : ℤ, 0 < r → r ≤ n → quantumInteger q r ≠ 0)
    (g : LadderModule q n δ →ₗ[UqSl2 q] LadderModule q p ζ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (g.comp f) = schurScalar g * schurScalar f := by
  have h0 := highest_line hqn (f (vec q m ε 0)) (by rw [← f.map_smul]; simp)
  rw [← vec_coe (0 : Fin (n + 1))] at h0
  simp only [Fin.val_zero, Nat.cast_zero] at h0
  dsimp only [schurScalar, LinearMap.comp_apply]
  conv_lhs => rw [h0, g.map_smul_of_tower, map_smul]
  exact mul_comm _ _

end TauCeti.UqSl2.LadderModule
