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

At a generic parameter `q`, the signed ladder modules `L_m^ε` of `U_q(sl₂)` are simple, pairwise
non-isomorphic for distinct `(m, ε)`, and have one-dimensional endomorphism algebras over `ℂ`.
This file packages Schur's lemma into a uniform scalar extraction `LadderModule.schurScalar` on
arbitrary `UqSl2 q`-linear maps `L_m^ε →ₗ[UqSl2 q] L_n^δ` as the `v₀`-coordinate of `f v₀`.

Every intertwiner `f : L_m^ε →ₗ[UqSl2 q] L_n^δ` satisfies
`f (vec q m ε j) = schurScalar f • vec q n δ j` for every `j : ℤ` (`apply_vec_eq_schurScalar_smul`),
so `schurScalar` is multiplicative under composition (`schurScalar_comp`) and agrees on
endomorphisms with `TauCeti.endAlgEquivSelfOfIsSimpleModule`
(`endAlgEquivSelfOfIsSimpleModule_eq_schurScalar`).

The degree-one formula `apply_eq_schurScalar_smul_one` only requires `q² ≠ 1`,
including the fourth roots of unity.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section VI.3.
-/

public noncomputable section

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

/-- At a generic parameter, any `UqSl2 q`-linear map between signed ladder modules with different
highest weights or signs vanishes. -/
theorem hom_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : f = 0 := by
  have := isSimpleModule (m := m) (ε := ε) hq
  have := isSimpleModule (m := n) (ε := δ) hq
  exact hom_eq_zero_of_isEmpty_linearEquiv (isEmpty_linearEquiv_of_ne hq h) f

private theorem apply_basis_zero_eq_zero_of_sign_ne (hd : q - q⁻¹ ≠ 0) (hε : ε ≠ δ)
    (φ : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) :
    φ (basis q 1 ε 0) = 0 := by
  let a := (basis q 1 δ).repr (φ (basis q 1 ε 0)) 0
  let b := (basis q 1 δ).repr (φ (basis q 1 ε 0)) 1
  have hex : φ (basis q 1 ε 0) = a • basis q 1 δ 0 + b • basis q 1 δ 1 := by
    exact ((Fin.sum_univ_two (fun i : Fin 2 =>
      (basis q 1 δ).repr (φ (basis q 1 ε 0)) i • basis q 1 δ i)).symm.trans
      ((basis q 1 δ).sum_repr (φ (basis q 1 ε 0)))).symm
  have he : e q • φ (basis q 1 ε 0) = 0 := by
    rw [← φ.map_smul]
    simp
  have hc := congrArg (fun v => (basis q 1 δ).repr v 0) he
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast δ.ne_zero
  have hb : b = 0 := by
    simpa [hex, smul_add, smul_comm (e q), e_smul_basis, quantumInteger_one hd,
      (show vec q 1 δ 0 = basis q 1 δ 0 from vec_coe (0 : Fin 2)), smul_smul,
      mul_eq_zero, hδ] using hc
  have hk := φ.map_smul (k q) (basis q 1 ε 0)
  rw [k_smul_basis] at hk
  norm_num only [Fin.val_zero, Int.mul_zero, sub_zero, zpow_one] at hk
  rw [φ.map_smul_of_tower, hex, hb, zero_smul, add_zero] at hk
  have hc := congrArg (fun v => (basis q 1 δ).repr v 0) hk
  have ha : a = 0 := by
    by_contra ha
    have hc' : (ε : ℂ) * q * a = (δ : ℂ) * q * a := by
      simpa [k_smul_basis, smul_comm (k q), smul_smul, mul_comm, mul_left_comm,
        mul_assoc] using hc
    have hs := mul_right_cancel₀ (Fact.out : q ≠ 0) (mul_right_cancel₀ ha hc')
    exact hε (Units.ext (by exact_mod_cast hs))
  simpa only [ha, hb, zero_smul, add_zero] using hex

/-- Away from q² = 1, every actual intertwiner between different signed degree-one ladders
vanishes, including the coincident-spectrum parameters q² = −1. -/
private theorem hom_eq_zero_of_sign_ne_of_degree_one_of_sq_ne (hq : q ^ 2 ≠ 1) (hε : ε ≠ δ)
    (φ : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) : φ = 0 := by
  have hd : q - q⁻¹ ≠ 0 := fun h =>
    hq ((sub_inv_eq_zero_iff (Fact.out : q ≠ 0)).mp h)
  have h0 := apply_basis_zero_eq_zero_of_sign_ne hd hε φ
  have hf : f q • basis q 1 ε 0 = basis q 1 ε 1 := by
    simp [quantumInteger_one hd,
      (show vec q 1 ε 1 = basis q 1 ε 1 from vec_coe (1 : Fin 2))]
  have h1 := φ.map_smul (f q) (basis q 1 ε 0)
  rw [hf, h0, smul_zero] at h1
  have h : φ.restrictScalars ℂ = (0 : LadderModule q 1 ε →ₗ[ℂ] LadderModule q 1 δ) := by
    apply (basis q 1 ε).ext
    intro i
    fin_cases i <;> simp [h0, h1]
  ext x
  exact LinearMap.congr_fun h x

private theorem k_smul_scalar_of_sq_eq_one (hq : q ^ 2 = 1)
    (x : LadderModule q 1 ε) : k q • x = ((ε : ℂ) * q) • x := by
  have hi : q⁻¹ = q := (sub_eq_zero.mp ((sub_inv_eq_zero_iff (Fact.out : q ≠ 0)).mpr hq)).symm
  have h : Algebra.lsmul ℂ ℂ (LadderModule q 1 ε) (k q) =
      ((ε : ℂ) * q) • (LinearMap.id : Module.End ℂ (LadderModule q 1 ε)) := by
    apply (basis q 1 ε).ext
    intro i
    fin_cases i <;> simp [k_smul_basis, hi]
  exact LinearMap.congr_fun h x

/-- Every actual intertwiner between different signed degree-one ladders vanishes for all
nonzero parameters, including q = ±1 and the coincident-spectrum parameters q² = −1. -/
theorem hom_eq_zero_of_sign_ne_of_degree_one (hε : ε ≠ δ)
    (φ : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) : φ = 0 := by
  by_cases hq : q ^ 2 = 1
  · ext x
    have h := φ.map_smul (k q) x
    rw [k_smul_scalar_of_sq_eq_one hq, φ.map_smul_of_tower,
      k_smul_scalar_of_sq_eq_one hq] at h
    have hc : (((ε : ℂ) - (δ : ℂ)) * q) • φ x = 0 := by
      rw [sub_mul, sub_smul, h, sub_self]
    have hs : (ε : ℂ) ≠ (δ : ℂ) := fun h => hε (Units.ext (by exact_mod_cast h))
    exact (smul_eq_zero.mp hc).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hs) (Fact.out : q ≠ 0))
  · exact hom_eq_zero_of_sign_ne_of_degree_one_of_sq_ne hq hε φ

/-- The scalar attached to a `UqSl2 q`-linear map `L_m^ε → L_n^δ`, extracted as the `v₀`
coordinate of the image of `v₀`. -/
def schurScalar (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : ℂ :=
  (basis q n δ).repr (f (vec q m ε 0)) 0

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

/-- At a generic parameter, every `UqSl2 q`-endomorphism of `L_m^ε` acts as scalar multiplication
by its `schurScalar`. -/
theorem apply_eq_schurScalar_smul (hq : IsGenericQuantumParameter q)
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) (x : LadderModule q m ε) :
    f x = schurScalar f • x := by
  have := isSimpleModule (m := m) (ε := ε) hq
  rw [← endAlgEquivSelfOfIsSimpleModule_eq_schurScalar, endAlgEquivSelfOfIsSimpleModule_smul]

/-- Away from q² = 1, every signed degree-one endomorphism acts by its Schur scalar. -/
theorem apply_eq_schurScalar_smul_one (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 1 ε)) (x : LadderModule q 1 ε) :
    φ x = schurScalar φ • x := by
  have := (isSimpleModule_one_iff q ε).mpr hq
  rw [← endAlgEquivSelfOfIsSimpleModule_eq_schurScalar, endAlgEquivSelfOfIsSimpleModule_smul]

/-- At a generic parameter, `schurScalar` vanishes between inequivalent signed ladder modules. -/
theorem schurScalar_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : schurScalar f = 0 := by
  rw [hom_eq_zero_of_ne hq h f, schurScalar_zero]

/-- At a generic parameter, any `UqSl2 q`-linear map `L_m^ε → L_n^δ` sends every ladder vector
`v_j` to `schurScalar f • v_j`. -/
theorem apply_vec_eq_schurScalar_smul (hq : IsGenericQuantumParameter q)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) (j : ℤ) :
    f (vec q m ε j) = schurScalar f • vec q n δ j := by
  by_cases hmn : m = n ∧ ε = δ
  · rcases hmn with ⟨rfl, rfl⟩; exact apply_eq_schurScalar_smul hq f (vec q m ε j)
  · rw [hom_eq_zero_of_ne hq (by tauto) f, schurScalar_zero, LinearMap.zero_apply, zero_smul]

/-- Away from q² = 1, an intertwiner between signed degree-one ladders sends every ladder
vector to its Schur scalar multiple, including parameters q² = −1. -/
theorem apply_vec_eq_schurScalar_smul_one (hq : q ^ 2 ≠ 1)
    (f : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) (j : ℤ) :
    f (vec q 1 ε j) = schurScalar f • vec q 1 δ j := by
  by_cases h : ε = δ
  · subst δ
    exact apply_eq_schurScalar_smul_one hq f (vec q 1 ε j)
  · rw [hom_eq_zero_of_sign_ne_of_degree_one h f, schurScalar_zero,
      LinearMap.zero_apply, zero_smul]

/-- Away from q² = 1, Schur scalars compose multiplicatively between arbitrary signed
degree-one ladders. -/
theorem schurScalar_comp_one (hq : q ^ 2 ≠ 1) {ζ : ℤˣ}
    (g : LadderModule q 1 δ →ₗ[UqSl2 q] LadderModule q 1 ζ)
    (f : LadderModule q 1 ε →ₗ[UqSl2 q] LadderModule q 1 δ) :
    schurScalar (g.comp f) = schurScalar g * schurScalar f := by
  refine schurScalar_eq_of_apply_vec_zero ?_
  rw [LinearMap.comp_apply, apply_vec_eq_schurScalar_smul_one hq f 0,
    LinearMap.map_smul_of_tower, apply_vec_eq_schurScalar_smul_one hq g 0,
    smul_smul, mul_comm]

/-- `schurScalar` is multiplicative under composition of `UqSl2 q`-linear maps between arbitrary
signed ladder modules. -/
@[simp] theorem schurScalar_comp (hq : IsGenericQuantumParameter q) {p : ℕ} {ζ : ℤˣ}
    (g : LadderModule q n δ →ₗ[UqSl2 q] LadderModule q p ζ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (g.comp f) = schurScalar g * schurScalar f := by
  refine schurScalar_eq_of_apply_vec_zero ?_
  rw [LinearMap.comp_apply, apply_vec_eq_schurScalar_smul hq f 0, LinearMap.map_smul_of_tower,
    apply_vec_eq_schurScalar_smul hq g 0, smul_smul, mul_comm]

end TauCeti.UqSl2.LadderModule
