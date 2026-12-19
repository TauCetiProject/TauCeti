/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.TensorProduct
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

import Mathlib.Tactic

/-! # Tensor products of the signed weight-one ladders

For nonzero q, the explicit channel map gives the Uq-module equivalence
L₂^(εδ) × L₀^(εδ) ≃ L₁^ε ⊗ L₁^δ exactly when q² ≠ −1. It sends the degree-two
highest vector to v₀⊗v₀ and the degree-zero vector to the cup v₀⊗v₁ − δq v₁⊗v₀.
Both directions have separate formulas in the native tensor-product basis.
The first image agrees with `clebschGordanVector q 1 ε 1 δ 0`; the cup agrees with
`clebschGordanVector q 1 ε 1 δ 1` when q² ≠ 1. At q = ±1, the latter normalization
is different for the totalized ladder actions.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII.
* A. Virelizier, *Quantum groups*, §4.1 (the Clebsch–Gordan formula).
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)

omit [Fact (q ≠ 0)] in
/-- Numeral ladder vectors are the corresponding basis elements within the ladder range. -/
private theorem vec_natCast_eq_basis (m : ℕ) (γ : ℤˣ) (i : ℕ) (hi : i ≤ m) :
    vec q m γ (i : ℤ) = basis q m γ ⟨i, Nat.lt_succ_of_le hi⟩ :=
  vec_coe (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1))

omit [Fact (q ≠ 0)] in
private theorem vec_zero_basis (m : ℕ) (γ : ℤˣ) :
    vec q m γ 0 = basis q m γ 0 :=
  vec_natCast_eq_basis q m γ 0 (Nat.zero_le m)

omit [Fact (q ≠ 0)] in
private theorem vec_one_one_basis (γ : ℤˣ) : vec q 1 γ 1 = basis q 1 γ 1 :=
  vec_natCast_eq_basis q 1 γ 1 (by decide)

omit [Fact (q ≠ 0)] in
private theorem vec_two_one_basis (γ : ℤˣ) : vec q 2 γ 1 = basis q 2 γ 1 :=
  vec_natCast_eq_basis q 2 γ 1 (by decide)

omit [Fact (q ≠ 0)] in
private theorem vec_two_two_basis (γ : ℤˣ) : vec q 2 γ 2 = basis q 2 γ 2 :=
  vec_natCast_eq_basis q 2 γ 2 (by decide)

attribute [local simp] vec_zero_basis vec_one_one_basis vec_two_one_basis vec_two_two_basis

private theorem unit_coe_ne_zero (γ : ℤˣ) : (γ : ℂ) ≠ 0 := by
  exact_mod_cast γ.ne_zero

private theorem unit_coe_sq (γ : ℤˣ) : (γ : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or γ with rfl | rfl <;> norm_num

private theorem sub_inv_ne_zero_of_sq_ne_one (hq : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  have hh := congrArg (fun t : ℂ => q * t) (sub_eq_zero.mp h)
  rw [mul_inv_cancel₀ (Fact.out : q ≠ 0)] at hh
  exact hq (by simpa only [pow_two] using hh)

private abbrev SignedBinaryTensor := Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)

/-- The pure tensor basis used to test the finite channel maps. -/
private def signedBinaryTensorBasis (i j : Fin 2) : SignedBinaryTensor q ε δ :=
  tmul ℂ (UqSl2 q) (basis q 1 ε i) (basis q 1 δ j)

/-- The middle image of the highest-weight-two channel includes the inverse-q coefficient. -/
private def signedBinaryMiddle : SignedBinaryTensor q ε δ :=
  signedBinaryTensorBasis q ε δ 0 1 + ((δ : ℂ) * q⁻¹) • signedBinaryTensorBasis q ε δ 1 0

/-- The highest-weight-zero channel uses the actual raw cup vector. -/
private def signedBinaryCup : SignedBinaryTensor q ε δ :=
  signedBinaryTensorBasis q ε δ 0 1 - ((δ : ℂ) * q) • signedBinaryTensorBasis q ε δ 1 0

private theorem signedBinaryCup_e (hd : q - q⁻¹ ≠ 0) : e q • signedBinaryCup q ε δ = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    simp [signedBinaryCup, signedBinaryTensorBasis, smul_sub, smul_comm (e q),
      quantumInteger_one hd, smul_tmul']

/-- The raw cup is killed by F when q − q⁻¹ ≠ 0. -/
private theorem signedBinaryCup_f (hd : q - q⁻¹ ≠ 0) : f q • signedBinaryCup q ε δ = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    simp [signedBinaryCup, signedBinaryTensorBasis, smul_sub, smul_comm (f q),
      quantumInteger_one hd,
      smul_tmul', tmul_smul]

/-- The raw cup is a K-eigenvector with eigenvalue εδ (weight zero). -/
private theorem signedBinaryCup_k :
    k q • signedBinaryCup q ε δ = ((ε * δ : ℤˣ) : ℂ) • signedBinaryCup q ε δ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    simp [signedBinaryCup, signedBinaryTensorBasis, smul_sub, smul_comm (k q), zpow_neg,
      smul_tmul', tmul_smul, smul_smul, Fact.out (p := q ≠ 0)]

/-- The Uq-linear zero-weight channel when q − q⁻¹ ≠ 0. -/
private def signedBinaryCupHom (hd : q - q⁻¹ ≠ 0) :
    LadderModule q 0 (ε * δ) →ₗ[UqSl2 q] SignedBinaryTensor q ε δ :=
  let φ : LadderModule q 0 (ε * δ) →ₗ[ℂ] SignedBinaryTensor q ε δ :=
    ((basis q 0 (ε * δ)).coord 0).smulRight (signedBinaryCup q ε δ)
  homOfVec φ
    (by
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      rw [Nat.cast_zero, e_smul_vec, vec_eq_zero_of_neg (by norm_num)]
      simp [φ, signedBinaryCup_e q ε δ hd])
    (by
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      rw [Nat.cast_zero, f_smul_vec, vec_eq_zero_of_lt (by norm_num)]
      simp [φ, signedBinaryCup_f q ε δ hd])
    (by
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simp [φ, signedBinaryCup_k q ε δ])

/-- The three prescribed images of the highest-weight-two channel. -/
private def signedBinaryTwoLinear : LadderModule q 2 (ε * δ) →ₗ[ℂ] SignedBinaryTensor q ε δ :=
  (basis q 2 (ε * δ)).constr ℂ ![signedBinaryTensorBasis q ε δ 0 0, signedBinaryMiddle q ε δ,
    (δ : ℂ) • signedBinaryTensorBasis q ε δ 1 1]

/-- The signed channel map commutes with the actual E generator on every ladder vector. -/
private theorem signedBinaryTwoLinear_e (hd : q - q⁻¹ ≠ 0) :
    ∀ j : ℕ, j ≤ 2 → signedBinaryTwoLinear q ε δ (e q • vec q 2 (ε * δ) j) =
      e q • signedBinaryTwoLinear q ε δ (vec q 2 (ε * δ) j) := by
  have h1 := quantumInteger_one hd
  have h2 : quantumInteger q 2 = q⁻¹ + q := by
    simpa [h1] using quantumInteger_natCast_succ hd 1
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    intro j hj
    interval_cases j <;> simp only [e_smul_vec, map_smul] <;>
      simp [signedBinaryTwoLinear, signedBinaryMiddle, signedBinaryTensorBasis, smul_add,
        smul_comm (e q), h1, h2,
        smul_tmul', add_smul, zpow_neg] <;> abel

/-- The signed channel map commutes with the actual F generator on every ladder vector. -/
private theorem signedBinaryTwoLinear_f (hd : q - q⁻¹ ≠ 0) :
    ∀ j : ℕ, j ≤ 2 → signedBinaryTwoLinear q ε δ (f q • vec q 2 (ε * δ) j) =
      f q • signedBinaryTwoLinear q ε δ (vec q 2 (ε * δ) j) := by
  have h1 := quantumInteger_one hd
  have h2 : quantumInteger q 2 = q⁻¹ + q := by
    simpa [h1] using quantumInteger_natCast_succ hd 1
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    intro j hj
    interval_cases j <;> simp only [f_smul_vec, map_smul] <;>
      simp [signedBinaryTwoLinear, signedBinaryMiddle, signedBinaryTensorBasis, smul_add,
        smul_comm (f q), h1, h2,
        smul_tmul', tmul_smul, add_smul, zpow_neg] <;> abel

/-- The signed channel map commutes with the actual K generator on every ladder vector. -/
private theorem signedBinaryTwoLinear_k :
    ∀ j : ℕ, j ≤ 2 → signedBinaryTwoLinear q ε δ (k q • vec q 2 (ε * δ) j) =
      k q • signedBinaryTwoLinear q ε δ (vec q 2 (ε * δ) j) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl
  all_goals
    intro j hj
    interval_cases j <;> simp only [k_smul_vec, map_smul] <;>
      simp [signedBinaryTwoLinear, signedBinaryMiddle, signedBinaryTensorBasis, smul_add,
        smul_comm (k q),
        smul_tmul', tmul_smul, smul_smul, zpow_neg, pow_two,
        Fact.out (p := q ≠ 0)]
  

/-- The signed highest-weight-two inclusion is genuinely Uq-linear. -/
private def signedBinaryTwoHom (hd : q - q⁻¹ ≠ 0) :
    LadderModule q 2 (ε * δ) →ₗ[UqSl2 q] SignedBinaryTensor q ε δ :=
  homOfVec (signedBinaryTwoLinear q ε δ) (signedBinaryTwoLinear_e q ε δ hd)
    (signedBinaryTwoLinear_f q ε δ hd) (signedBinaryTwoLinear_k q ε δ)


private theorem endpoint_ladder_actions (q : ℂ) [Fact (q ≠ 0)] (hq : q ^ 2 = 1)
    (n : ℕ) (hn : n ≤ 2) (ε : ℤˣ)
    (x : LadderModule q n ε) :
    e q • x = 0 ∧ f q • x = 0 ∧ k q • x = ((ε : ℂ) * q ^ n) • x := by
  have hcases : q = 1 ∨ q = -1 := sq_eq_one_iff.mp hq
  have hqi : ∀ r : ℤ, quantumInteger q r = 0 := by
    intro r
    rcases hcases with rfl | rfl <;> simp [quantumInteger_def]
  have he : Algebra.lsmul ℂ ℂ (LadderModule q n ε) (e q) = 0 := by
    apply (basis q n ε).ext
    intro i
    simp [hqi]
  have hf : Algebra.lsmul ℂ ℂ (LadderModule q n ε) (f q) = 0 := by
    apply (basis q n ε).ext
    intro i
    simp [hqi]
  have hk : Algebra.lsmul ℂ ℂ (LadderModule q n ε) (k q) =
      ((ε : ℂ) * q ^ n) • LinearMap.id := by
    apply (basis q n ε).ext
    intro i
    interval_cases n <;> fin_cases i <;>
      rcases hcases with rfl | rfl <;> norm_num
  exact ⟨LinearMap.congr_fun he x, LinearMap.congr_fun hf x,
    LinearMap.congr_fun hk x⟩

private theorem endpoint_tensor_actions (q : ℂ) [Fact (q ≠ 0)] (hq : q ^ 2 = 1) (ε δ : ℤˣ)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    e q • x = 0 ∧ f q • x = 0 ∧ k q • x = ((ε * δ : ℤˣ) : ℂ) • x := by
  induction x using Tensor.inductionOn with
  | htmul u v =>
    obtain ⟨he, hf, hk⟩ := endpoint_ladder_actions q hq 1 (by decide) ε u
    obtain ⟨he', hf', hk'⟩ := endpoint_ladder_actions q hq 1 (by decide) δ v
    have hc : (δ : ℂ) * q * ((ε : ℂ) * q) = ((ε * δ : ℤˣ) : ℂ) := by
      push_cast
      linear_combination (ε : ℂ) * (δ : ℂ) * hq
    simp [e_smul_tmul, f_smul_tmul, k_smul_tmul, he, he', hf, hf', hk, hk',
      smul_tmul', tmul_smul, smul_smul, hc]
  | hadd u v hu hv =>
    rcases hu with ⟨he, hf, hk⟩
    rcases hv with ⟨he', hf', hk'⟩
    simp [smul_add, he, he', hf, hf', hk, hk']


/-- The four-coordinate raw complex-linear map, for every nonzero q. -/
private def rawBinaryChannelLinear :
    (LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) →ₗ[ℂ]
      Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ) :=
  (signedBinaryTwoLinear q ε δ).coprod
    ((basis q 0 (ε * δ)).constr ℂ (fun _ => signedBinaryCup q ε δ))

private theorem rawBinaryChannelLinear_map_smul (a : UqSl2 q)
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    rawBinaryChannelLinear q ε δ (a • x) = a • rawBinaryChannelLinear q ε δ x := by
  by_cases hq : q ^ 2 = 1
  · have ha (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
        e q • y = 0 ∧ f q • y = 0 ∧ k q • y = ((ε * δ : ℤˣ) : ℂ) • y := by
      obtain ⟨he, hf, hk⟩ := endpoint_ladder_actions q hq 2 (by decide) (ε * δ) y.1
      obtain ⟨he', hf', hk'⟩ := endpoint_ladder_actions q hq 0 (by decide) (ε * δ) y.2
      have hk0 : k q • y.1 = ((ε * δ : ℤˣ) : ℂ) • y.1 := by simpa [hq] using hk
      have hk1 : k q • y.2 = ((ε * δ : ℤˣ) : ℂ) • y.2 := by simpa using hk'
      exact ⟨Prod.ext he he', Prod.ext hf hf', Prod.ext hk0 hk1⟩
    exact (rawBinaryChannelLinear q ε δ).map_smul_of_commute_uqSl2
      (fun y => by
        rw [(ha y).1, map_zero]
        exact (endpoint_tensor_actions q hq ε δ _).1.symm)
      (fun y => by
        rw [(ha y).2.1, map_zero]
        exact (endpoint_tensor_actions q hq ε δ _).2.1.symm)
      (fun y => by
        rw [(ha y).2.2, map_smul]
        exact (endpoint_tensor_actions q hq ε δ _).2.2.symm) a x
  · have hd := sub_inv_ne_zero_of_sq_ne_one q hq
    let φ := (signedBinaryTwoHom q ε δ hd).coprod (signedBinaryCupHom q ε δ hd)
    have hφ (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
        φ y = rawBinaryChannelLinear q ε δ y := by
      simp [φ, rawBinaryChannelLinear, signedBinaryTwoHom, signedBinaryCupHom]
    simpa only [hφ] using φ.map_smul a x

/-- The raw four-coordinate channel map is genuinely Uq-linear for every nonzero q. -/
private def rawBinaryChannelMap :
    (LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) →ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ) :=
  { toFun := rawBinaryChannelLinear q ε δ
    map_add' := (rawBinaryChannelLinear q ε δ).map_add
    map_smul' := rawBinaryChannelLinear_map_smul q ε δ }

/-- The module homomorphism retains exactly the raw complex-linear coordinate map. -/
private theorem rawBinaryChannelMap_apply
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    rawBinaryChannelMap q ε δ x = rawBinaryChannelLinear q ε δ x := (rfl)

/-- The four raw channel images for every nonzero q. -/
private theorem rawBinaryChannelMap_images :
    rawBinaryChannelMap q ε δ (basis q 2 (ε * δ) 0, 0) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0) ∧
    rawBinaryChannelMap q ε δ (basis q 2 (ε * δ) 1, 0) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
          ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) ∧
    rawBinaryChannelMap q ε δ (basis q 2 (ε * δ) 2, 0) =
        (δ : ℂ) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1) ∧
    rawBinaryChannelMap q ε δ (0, basis q 0 (ε * δ) 0) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) -
          ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) := by
  simp [rawBinaryChannelMap, rawBinaryChannelLinear, signedBinaryTwoLinear,
    signedBinaryMiddle, signedBinaryCup, signedBinaryTensorBasis]

open BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (hq : q ^ 2 = -1)

include hq in
private theorem fourth_inv : q⁻¹ = -q := by
  apply mul_left_cancel₀ (Fact.out : q ≠ 0)
  rw [mul_inv_cancel₀ (Fact.out : q ≠ 0)]
  linear_combination hq

include hq in
/-- The second totalized quantum integer vanishes at the fourth root of unity. -/
private theorem fourth_quantumInteger_two : quantumInteger q 2 = 0 := by
  simp [quantumInteger_def, zpow_neg, fourth_inv q hq, hq]

include hq in
private theorem fourth_ladder_two_kfixed_ezero (γ : ℤˣ) (x : LadderModule q 2 γ)
    (h : k q • x = (γ : ℂ) • x) : e q • x = 0 := by
  have hx : (basis q 2 γ).repr x 0 • basis q 2 γ 0 +
      (basis q 2 γ).repr x 1 • basis q 2 γ 1 +
      (basis q 2 γ).repr x 2 • basis q 2 γ 2 = x := by
    exact (Fin.sum_univ_three
      (fun i : Fin 3 => (basis q 2 γ).repr x i • basis q 2 γ i)).symm.trans
        ((basis q 2 γ).sum_repr x)
  have hk : k q • ((basis q 2 γ).repr x 0 • basis q 2 γ 0 +
      (basis q 2 γ).repr x 1 • basis q 2 γ 1 +
      (basis q 2 γ).repr x 2 • basis q 2 γ 2) = (γ : ℂ) • x := by
    rw [hx]
    exact h
  simp only [smul_add, smul_comm (k q), k_smul_basis] at hk
  have h0 := congrArg (fun y => (basis q 2 γ).repr y 0) hk
  have h2 := congrArg (fun y => (basis q 2 γ).repr y 2) hk
  norm_num [zpow_neg, fourth_inv q hq, hq] at h0 h2
  have hγ := unit_coe_ne_zero γ
  have hc0 : (basis q 2 γ).repr x 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hγ
    linear_combination -h0 / 2
  have hc2 : (basis q 2 γ).repr x 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hγ
    linear_combination -h2 / 2
  calc
    e q • x = e q •
        ((basis q 2 γ).repr x 0 • basis q 2 γ 0 +
          (basis q 2 γ).repr x 1 • basis q 2 γ 1 +
          (basis q 2 γ).repr x 2 • basis q 2 γ 2) := congrArg _ hx.symm
    _ = 0 := by simp [hc0, hc2, smul_comm (e q), e_smul_basis,
      fourth_quantumInteger_two q hq]

private theorem fourth_ladder_zero_ezero (γ : ℤˣ) (x : LadderModule q 0 γ) :
    e q • x = 0 := by
  conv_lhs => rw [← (basis q 0 γ).sum_repr x]
  simp [smul_comm (e q), e_smul_basis]

variable (ε δ : ℤˣ)

/-- The actual tensor of the two signed highest-weight-one ladders. -/
private abbrev FourthTensor :=
  Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)

/-- The pure tensor v₀⊗v₁, whose K weight is εδ at q² = −1. -/
private def fourthB01 : FourthTensor q ε δ :=
  tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1)

/-- The nonzero pure tensor v₀⊗v₀ appearing in the E image. -/
private def fourthB00 : FourthTensor q ε δ :=
  tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0)

include hq in
/-- A tensor of K-weight εδ has a nonzero E image at the fourth root of unity. -/
private theorem fourth_tensor_weight_witness :
    k q • (fourthB01 q ε δ) = ((ε * δ : ℤˣ) : ℂ) • (fourthB01 q ε δ) ∧
    e q • (fourthB01 q ε δ) = (((ε * δ : ℤˣ) : ℂ) * q) • (fourthB00 q ε δ) := by
  constructor
  · have hc : (ε : ℂ) * q * ((δ : ℂ) * q) = -((ε * δ : ℤˣ) : ℂ) := by
      push_cast
      linear_combination (ε : ℂ) * (δ : ℂ) * hq
    norm_num [fourthB01, k_smul_tmul, k_smul_basis, zpow_neg, fourth_inv q hq,
      ← smul_tmul', ← tmul_smul, smul_smul, ← pow_two, hq, hc]
  · have hd : q - q⁻¹ ≠ 0 := by
      rw [fourth_inv q hq]
      intro h
      have hz : q = 0 := by linear_combination h / 2
      exact (Fact.out : q ≠ 0) hz
    norm_num [fourthB01, fourthB00, e_smul_tmul, e_smul_basis, k_smul_basis,
      quantumInteger_one hd, zpow_neg, fourth_inv q hq, ← smul_tmul',
      smul_smul, mul_comm, mul_left_comm, mul_assoc]

private theorem fourthB00_ne_zero : (fourthB00 q ε δ) ≠ 0 := by
  intro h
  have hh := congrArg
    (fun z => TensorProduct.lid ℂ (LadderModule q 1 δ)
      (TensorProduct.map ((basis q 1 ε).coord 0) LinearMap.id
        (tensorEquiv ℂ (UqSl2 q) _ _ z))) h
  have hz : basis q 1 δ 0 = 0 := by
    simpa [fourthB00, tensorEquiv_tmul] using hh
  exact (basis q 1 δ).ne_zero 0 hz

include hq in
/-- The E image in the K-weight-εδ tensor space is actually nonzero. -/
private theorem fourth_tensor_e_ne_zero : e q • (fourthB01 q ε δ) ≠ 0 := by
  rw [(fourth_tensor_weight_witness q hq ε δ).2]
  have hγ := unit_coe_ne_zero (ε * δ)
  exact smul_ne_zero (mul_ne_zero hγ (Fact.out : q ≠ 0))
    (fourthB00_ne_zero q ε δ)

include hq in
/-- There is no actual Uq-linear equivalence from the nominal two CG summands to the tensor. -/
private theorem binarySignedFourthRoot_no_equiv :
    IsEmpty ((LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) := by
  refine ⟨fun f => ?_⟩
  let x := f.symm (fourthB01 q ε δ)
  have hk : k q • x = ((ε * δ : ℤˣ) : ℂ) • x := by
    dsimp only [x]
    rw [← f.symm.map_smul, (fourth_tensor_weight_witness q hq ε δ).1,
      LinearMapClass.map_smul_of_tower]
  have he : e q • x = 0 := by
    apply Prod.ext
    · exact fourth_ladder_two_kfixed_ezero q hq (ε * δ) x.1 (congrArg Prod.fst hk)
    · exact fourth_ladder_zero_ezero q (ε * δ) x.2
  have hz : e q • (fourthB01 q ε δ) = 0 := by
    have hh := congrArg f he
    simpa only [map_smul, map_zero, x, LinearEquiv.apply_symm_apply] using hh
  exact fourth_tensor_e_ne_zero q hq ε δ hz

open BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)

private def tensorCoordinate (i j : Fin 2) :
    Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    ((TensorProduct.map ((basis q 1 ε).coord i) ((basis q 1 δ).coord j)).comp
      (tensorEquiv ℂ (UqSl2 q) _ _).toLinearMap)

private theorem channel_expansion
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    rawBinaryChannelMap q ε δ x =
      (basis q 2 (ε * δ)).repr x.1 0 •
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0) +
      (basis q 2 (ε * δ)).repr x.1 1 •
        (tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
          ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0)) +
      (basis q 2 (ε * δ)).repr x.1 2 •
        ((δ : ℂ) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1)) +
      (basis q 0 (ε * δ)).repr x.2 0 •
        (tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) -
          ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0)) := by
  let f := (rawBinaryChannelMap q ε δ).restrictScalars ℂ
  have hl : (x.1, (0 : LadderModule q 0 (ε * δ))) =
      (basis q 2 (ε * δ)).repr x.1 0 • (basis q 2 (ε * δ) 0, 0) +
      (basis q 2 (ε * δ)).repr x.1 1 • (basis q 2 (ε * δ) 1, 0) +
      (basis q 2 (ε * δ)).repr x.1 2 • (basis q 2 (ε * δ) 2, 0) := by
    apply Prod.ext
    · exact ((Fin.sum_univ_three _).symm.trans ((basis q 2 (ε * δ)).sum_repr x.1)).symm
    · simp
  have hr : ((0 : LadderModule q 2 (ε * δ)), x.2) =
      (basis q 0 (ε * δ)).repr x.2 0 • (0, basis q 0 (ε * δ) 0) := by
    apply Prod.ext
    · simp
    · simpa using ((basis q 0 (ε * δ)).sum_repr x.2).symm
  have hs : x = (x.1, 0) + (0, x.2) := by ext <;> simp
  -- Restricting scalars preserves the underlying function; use complex linearity to expand x.
  change f x = _
  conv_lhs =>
    rw [hs, map_add, hl, hr, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  have h := rawBinaryChannelMap_images q ε δ
  simp only [f, LinearMap.restrictScalars_apply, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem sum_inv_ne_zero (hq : q ^ 2 ≠ -1) : q + q⁻¹ ≠ 0 := by
  intro h
  have hh := congrArg (q * ·) h
  simp only [mul_add, mul_inv_cancel₀ (Fact.out : q ≠ 0), mul_zero, ← pow_two] at hh
  apply hq
  linear_combination hh

private theorem channel_coordinates
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    let y := rawBinaryChannelMap q ε δ x
    let a := (basis q 2 (ε * δ)).repr x.1
    let b := (basis q 0 (ε * δ)).repr x.2 0
    tensorCoordinate q ε δ 0 0 y = a 0 ∧
    tensorCoordinate q ε δ 0 1 y = a 1 + b ∧
    tensorCoordinate q ε δ 1 0 y = (δ : ℂ) * (q⁻¹ * a 1 - q * b) ∧
    tensorCoordinate q ε δ 1 1 y = (δ : ℂ) * a 2 := by
  dsimp only
  rw [channel_expansion]
  simp [tensorCoordinate, tensorEquiv_tmul, map_smul, mul_comm, mul_assoc, sub_eq_add_neg]
  ring

private theorem channel_kernel (hq : q ^ 2 ≠ -1)
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ))
    (hx : rawBinaryChannelMap q ε δ x = 0) : x = 0 := by
  have hδ := unit_coe_ne_zero δ
  obtain ⟨h00, h01, h10, h11⟩ := channel_coordinates q ε δ x
  rw [hx, map_zero] at h00 h01 h10 h11
  let b := (basis q 2 (ε * δ)).repr x.1 1
  let d := (basis q 0 (ε * δ)).repr x.2 0
  have hm : q⁻¹ * b - q * d = 0 := by
    exact (mul_eq_zero.mp h10.symm).resolve_left hδ
  have hb : b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sum_inv_ne_zero q hq)
    linear_combination hm + q * h01.symm
  have hd : d = 0 := by linear_combination h01.symm - hb
  have h2 : (basis q 2 (ε * δ)).repr x.1 2 = 0 :=
    (mul_eq_zero.mp h11.symm).resolve_left hδ
  apply Prod.ext
  · apply (basis q 2 (ε * δ)).repr.injective
    ext i
    fin_cases i
    · simpa using h00.symm
    · simpa [b] using hb
    · simpa using h2
  · apply (basis q 0 (ε * δ)).repr.injective
    ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    simpa [d] using hd

private theorem rawBinaryChannelMap_injective (hq : q ^ 2 ≠ -1) :
    Function.Injective (rawBinaryChannelMap q ε δ) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply channel_kernel q ε δ hq (x - y)
  rw [map_sub, hxy, sub_self]

private theorem rawBinaryChannelMap_surjective (hq : q ^ 2 ≠ -1) :
    Function.Surjective (rawBinaryChannelMap q ε δ) := by
  have hd : Module.finrank ℂ (LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) =
      Module.finrank ℂ (Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) := by
    rw [Module.finrank_prod, finrank_eq, finrank_eq,
      (tensorEquiv ℂ (UqSl2 q) _ _).finrank_eq, Module.finrank_tensorProduct,
      finrank_eq, finrank_eq]
  -- Scalar restriction preserves the underlying function of this Uq-linear map.
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (rawBinaryChannelMap_injective q ε δ hq)

/-- The Uq-module equivalence L₂^(εδ) × L₀^(εδ) ≃ L₁^ε ⊗ L₁^δ, for q² ≠ −1.
The highest vectors map to v₀⊗v₀ and the cup v₀⊗v₁ − δq v₁⊗v₀. -/
def ladderOneTensorEquiv (hq : q ^ 2 ≠ -1) :
    (LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ) :=
  LinearEquiv.ofBijective (rawBinaryChannelMap q ε δ)
    ⟨rawBinaryChannelMap_injective q ε δ hq, rawBinaryChannelMap_surjective q ε δ hq⟩

private theorem ladderOneTensorEquiv_eq_raw (hq : q ^ 2 ≠ -1)
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ladderOneTensorEquiv q ε δ hq x = rawBinaryChannelMap q ε δ x := by
  exact LinearEquiv.ofBijective_apply _ _

/-- The channel equivalence expands in the four ladder basis vectors. -/
theorem ladderOneTensorEquiv_apply (hq : q ^ 2 ≠ -1)
    (x : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ladderOneTensorEquiv q ε δ hq x =
      (basis q 2 (ε * δ)).repr x.1 0 •
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0) +
      (basis q 2 (ε * δ)).repr x.1 1 •
        (tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
          ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0)) +
      (basis q 2 (ε * δ)).repr x.1 2 •
        ((δ : ℂ) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1)) +
      (basis q 0 (ε * δ)).repr x.2 0 •
        (tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) -
          ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0)) := by
  rw [ladderOneTensorEquiv_eq_raw]
  exact channel_expansion q ε δ x

/-- An actual signed weight-one ladder tensor decomposition exists exactly when q² ≠ −1. -/
theorem nonempty_linearEquiv_prod_ladderModule_tensor_iff :
    Nonempty ((LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) ↔ q ^ 2 ≠ -1 := by
  constructor
  · rintro ⟨f⟩ hq
    rcases binarySignedFourthRoot_no_equiv q hq ε δ with ⟨h⟩
    exact h f
  · intro hq
    exact ⟨ladderOneTensorEquiv q ε δ hq⟩

private theorem tensorCoordinate_eq_repr (i j : Fin 2)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    tensorCoordinate q ε δ i j x =
      ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (i, j) := by
  have h (y : TensorProduct ℂ (LadderModule q 1 ε) (LadderModule q 1 δ)) :
      tensorCoordinate q ε δ i j ((tensorEquiv ℂ (UqSl2 q) _ _).symm y) =
        ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr y (i, j) := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp [tensorCoordinate, mul_comm]
    | add a b ha hb => simpa [tensorCoordinate] using congrArg₂ (· + ·) ha hb
  simpa using h (tensorEquiv ℂ (UqSl2 q) _ _ x)

/-- The image of the degree-two basis vector v₀ in the first summand. -/
@[simp] theorem ladderOneTensorEquiv_apply_basis_two_zero (hq : q ^ 2 ≠ -1) :
    ladderOneTensorEquiv q ε δ hq (basis q 2 (ε * δ) 0, 0) =
      tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0) := by
  rw [ladderOneTensorEquiv_eq_raw]
  exact (rawBinaryChannelMap_images q ε δ).1

/-- The image of the degree-two basis vector v₁ in the first summand. -/
@[simp] theorem ladderOneTensorEquiv_apply_basis_two_one (hq : q ^ 2 ≠ -1) :
    ladderOneTensorEquiv q ε δ hq (basis q 2 (ε * δ) 1, 0) =
      tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
        ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) := by
  rw [ladderOneTensorEquiv_eq_raw]
  exact (rawBinaryChannelMap_images q ε δ).2.1

/-- The image of the degree-two basis vector v₂ in the first summand. -/
@[simp] theorem ladderOneTensorEquiv_apply_basis_two_two (hq : q ^ 2 ≠ -1) :
    ladderOneTensorEquiv q ε δ hq (basis q 2 (ε * δ) 2, 0) =
      (δ : ℂ) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1) := by
  rw [ladderOneTensorEquiv_eq_raw]
  exact (rawBinaryChannelMap_images q ε δ).2.2.1

/-- The image of the degree-zero basis vector in the second summand. -/
@[simp] theorem ladderOneTensorEquiv_apply_basis_zero (hq : q ^ 2 ≠ -1) :
    ladderOneTensorEquiv q ε δ hq (0, basis q 0 (ε * δ) 0) =
      tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) -
        ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) := by
  rw [ladderOneTensorEquiv_eq_raw]
  exact (rawBinaryChannelMap_images q ε δ).2.2.2

/-- The (0, 0) tensor-basis coordinate of the channel equivalence. -/
@[simp] theorem ladderOneTensorEquiv_repr_zero_zero (hq : q ^ 2 ≠ -1)
    (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
      (tensorEquiv ℂ (UqSl2 q) _ _ (ladderOneTensorEquiv q ε δ hq y)) (0, 0) =
      (basis q 2 (ε * δ)).repr y.1 0 := by
  rw [ladderOneTensorEquiv_eq_raw, ← tensorCoordinate_eq_repr]
  exact (channel_coordinates q ε δ y).1

/-- The (0, 1) tensor-basis coordinate of the channel equivalence. -/
@[simp] theorem ladderOneTensorEquiv_repr_zero_one (hq : q ^ 2 ≠ -1)
    (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
      (tensorEquiv ℂ (UqSl2 q) _ _ (ladderOneTensorEquiv q ε δ hq y)) (0, 1) =
      (basis q 2 (ε * δ)).repr y.1 1 + (basis q 0 (ε * δ)).repr y.2 0 := by
  rw [ladderOneTensorEquiv_eq_raw, ← tensorCoordinate_eq_repr]
  exact (channel_coordinates q ε δ y).2.1

/-- The (1, 0) tensor-basis coordinate of the channel equivalence. -/
@[simp] theorem ladderOneTensorEquiv_repr_one_zero (hq : q ^ 2 ≠ -1)
    (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
      (tensorEquiv ℂ (UqSl2 q) _ _ (ladderOneTensorEquiv q ε δ hq y)) (1, 0) =
      (δ : ℂ) * (q⁻¹ * (basis q 2 (ε * δ)).repr y.1 1 -
        q * (basis q 0 (ε * δ)).repr y.2 0) := by
  rw [ladderOneTensorEquiv_eq_raw, ← tensorCoordinate_eq_repr]
  exact (channel_coordinates q ε δ y).2.2.1

/-- The (1, 1) tensor-basis coordinate of the channel equivalence. -/
@[simp] theorem ladderOneTensorEquiv_repr_one_one (hq : q ^ 2 ≠ -1)
    (y : LadderModule q 2 (ε * δ) × LadderModule q 0 (ε * δ)) :
    ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
      (tensorEquiv ℂ (UqSl2 q) _ _ (ladderOneTensorEquiv q ε δ hq y)) (1, 1) =
      (δ : ℂ) * (basis q 2 (ε * δ)).repr y.1 2 := by
  rw [ladderOneTensorEquiv_eq_raw, ← tensorCoordinate_eq_repr]
  exact (channel_coordinates q ε δ y).2.2.2

/-- The highest basis vector of the degree-two channel maps to `clebschGordanVector` at zero. -/
theorem ladderOneTensorEquiv_inl_basis_zero_eq_clebschGordanVector (hq : q ^ 2 ≠ -1) :
    ladderOneTensorEquiv q ε δ hq (basis q 2 (ε * δ) 0, 0) =
      clebschGordanVector q 1 ε 1 δ 0 := by
  rw [ladderOneTensorEquiv_apply_basis_two_zero, clebschGordanVector_zero]
  simp

/-- For q² ≠ 1, the degree-zero channel maps to `clebschGordanVector` at one. -/
theorem ladderOneTensorEquiv_inr_basis_zero_eq_clebschGordanVector
    (hq : q ^ 2 ≠ -1) (h1 : q ^ 2 ≠ 1) :
    ladderOneTensorEquiv q ε δ hq (0, basis q 0 (ε * δ) 0) =
      clebschGordanVector q 1 ε 1 δ 1 := by
  have hd := sub_inv_ne_zero_of_sq_ne_one q h1
  rw [ladderOneTensorEquiv_apply_basis_zero, clebschGordanVector_one]
  simp [quantumInteger_one hd, sub_eq_add_neg]

/-- The four inverse ladder coordinates follow from the raw channel equations. -/
private theorem ladderOneTensorEquiv_inverse_coordinates (hq : q ^ 2 ≠ -1)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    let y := (ladderOneTensorEquiv q ε δ hq).symm x
    let c := ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
      (tensorEquiv ℂ (UqSl2 q) _ _ x)
    (basis q 2 (ε * δ)).repr y.1 0 = c (0, 0) ∧
    (basis q 2 (ε * δ)).repr y.1 1 =
      (q * c (0, 1) + (δ : ℂ) * c (1, 0)) / (q + q⁻¹) ∧
    (basis q 2 (ε * δ)).repr y.1 2 = (δ : ℂ) * c (1, 1) ∧
    (basis q 0 (ε * δ)).repr y.2 0 =
      (q⁻¹ * c (0, 1) - (δ : ℂ) * c (1, 0)) / (q + q⁻¹) := by
  dsimp only
  let y := (ladderOneTensorEquiv q ε δ hq).symm x
  have hm := channel_coordinates q ε δ y
  dsimp only at hm
  rw [← ladderOneTensorEquiv_eq_raw q ε δ hq y] at hm
  simp only [tensorCoordinate_eq_repr, y, LinearEquiv.apply_symm_apply] at hm
  rcases hm with ⟨h00, h01, h10, h11⟩
  have hδ : (δ : ℂ) * (δ : ℂ) = 1 := by
    simpa only [pow_two] using unit_coe_sq δ
  refine ⟨h00.symm, ?_, ?_, ?_⟩
  · apply (eq_div_iff (sum_inv_ne_zero q hq)).mpr
    linear_combination -q * h01 - (δ : ℂ) * h10 -
      (q⁻¹ * (basis q 2 (ε * δ)).repr y.1 1 -
        q * (basis q 0 (ε * δ)).repr y.2 0) * hδ
  · linear_combination -(δ : ℂ) * h11 - (basis q 2 (ε * δ)).repr y.1 2 * hδ
  · apply (eq_div_iff (sum_inv_ne_zero q hq)).mpr
    linear_combination -q⁻¹ * h01 + (δ : ℂ) * h10 +
      (q⁻¹ * (basis q 2 (ε * δ)).repr y.1 1 -
        q * (basis q 0 (ε * δ)).repr y.2 0) * hδ

/-- The inverse highest-weight-two coordinate at zero is the zero-zero tensor coordinate. -/
@[simp] theorem ladderOneTensorEquiv_symm_repr_basis_two_zero (hq : q ^ 2 ≠ -1)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr ((ladderOneTensorEquiv q ε δ hq).symm x).1 0 =
      ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 0) :=
  (ladderOneTensorEquiv_inverse_coordinates q ε δ hq x).1

/-- The middle inverse highest-weight-two coordinate resolves the two middle tensor coordinates. -/
@[simp] theorem ladderOneTensorEquiv_symm_repr_basis_two_one (hq : q ^ 2 ≠ -1)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr ((ladderOneTensorEquiv q ε δ hq).symm x).1 1 =
      (q * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 1) +
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 0)) / (q + q⁻¹) :=
  (ladderOneTensorEquiv_inverse_coordinates q ε δ hq x).2.1

/-- The last inverse highest-weight-two coordinate is the signed one-one tensor coordinate. -/
@[simp] theorem ladderOneTensorEquiv_symm_repr_basis_two_two (hq : q ^ 2 ≠ -1)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr ((ladderOneTensorEquiv q ε δ hq).symm x).1 2 =
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 1) :=
  (ladderOneTensorEquiv_inverse_coordinates q ε δ hq x).2.2.1

/-- The inverse highest-weight-zero coordinate resolves the two middle tensor coordinates. -/
@[simp] theorem ladderOneTensorEquiv_symm_repr_basis_zero (hq : q ^ 2 ≠ -1)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 0 (ε * δ)).repr ((ladderOneTensorEquiv q ε δ hq).symm x).2 0 =
      (q⁻¹ * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 1) -
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 0)) / (q + q⁻¹) :=
  (ladderOneTensorEquiv_inverse_coordinates q ε δ hq x).2.2.2


end TauCeti.UqSl2
