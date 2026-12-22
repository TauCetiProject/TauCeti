/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

import Mathlib.Tactic
import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# When identities between the generators of a quantized enveloping algebra hold

Let `U = U_q(D)` be the quantized enveloping algebra of a Cartan datum over a field, for any
parameter `q`. The generators `Eᵢ` and `Fᵢ` are nonzero exactly when `q ≠ 0`, by the triangular
decomposition. This file uses that fact, and the linear independence of the toral generators `K_y`,
to decide when some identities between generators hold.

It also contains the coproducts of the powers of `Eᵢ` and `Fᵢ`, for every parameter,
and the multiple of the quantum Serre sum by the quantum factorial of its length, when that
factorial is nonzero.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_eq_zero_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_eq_zero_iff`: `Eᵢ = 0`, and `Fᵢ = 0`, exactly at `q = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.k_mul_e_mul_k_neg_eq_smul_iff`: for `q ≠ 0`,
  `K_y Eᵢ K_(-y) = c Eᵢ` if and only if `c = q^⟨αᵢ, y⟩`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_mul_f_sub_f_mul_e_self_eq_iff`: if
  `qᵢ - qᵢ⁻¹` is nonzero, then `EᵢFᵢ - FᵢEᵢ = (K_(hᵢ) - K_(-hᵢ))/(q - q⁻¹)` if and only if
  `dᵢ = 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.involutive_antipodeLinearEquiv_iff`: for `q ≠ 0`, the antipode
  is an involution if and only if `qᵢ² = 1` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.mul'_rTensor_antipodeLinearEquiv_symm_comulAlgHom_e`: the
  inverse of the antipode sends `Δ(Eᵢ)` to `(1 - qᵢ²) Kᵢ⁻¹ Eᵢ` in place of the antipode in
  `m (S ⊗ id) Δ(Eᵢ) = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_e_pow`,
  `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_f_pow`: the coproducts of `Eᵢⁿ` and `Fᵢⁿ`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumFactorial_smul_serreSum`: the quantum Serre sum of
  length `m`, multiplied by `[m]_(qᵢ)!`, has the quantum binomials as coefficients.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti

open Finset TensorProduct

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

section SerreSum

variable {A : Type*} [Semiring A] [Algebra K A]

/-- If the quantum factorial `[m]_(qᵢ)!` of the Serre length `m = 1 - aᵢⱼ` is nonzero, then
`[m]_(qᵢ)!` times the quantum Serre sum is `∑_(r ≤ m) (-1)^r [m choose r]_(qᵢ) xᵢ^r xⱼ xᵢ^(m-r)`. -/
theorem quantumFactorial_smul_serreSum (D : CartanDatum ι X Y) (q : K) (x : ι → A) {i j : ι}
    (h : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) • serreSum D q x i j =
      ∑ r ∈ range (D.serreLength i j + 1),
        ((-1) ^ r * quantumBinomial (q ^ D.symmetrizer i) (D.serreLength i j) r) •
          (x i ^ r * x j * x i ^ (D.serreLength i j - r)) := by
  rw [serreSum_def, smul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [quantumBinomial_eq_div h (Nat.lt_succ_iff.1 (mem_range.1 hr))]
  simp only [quantumDividedPower_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  ring

end SerreSum

variable [DecidableEq ι] (D : CartanDatum ι X Y) (q : K)

/-! ### The generators `Eᵢ` and `Fᵢ` -/

/-- The generator `Eᵢ` vanishes exactly at the parameter `q = 0`. -/
theorem e_eq_zero_iff (i : ι) : e D q i = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ by_contra fun hq ↦ ?_, by rintro rfl; exact e_zero D i⟩
  exact halfGenerator_ne_zero _ (cartanBraiding_symm D q) i
    (positiveHalf_injective hq (by rw [positiveHalf_generator, h, map_zero]))

/-- The generator `Fᵢ` vanishes exactly at the parameter `q = 0`. -/
theorem f_eq_zero_iff (i : ι) : f D q i = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ by_contra fun hq ↦ ?_, by rintro rfl; exact f_zero D i⟩
  exact halfGenerator_ne_zero _ (cartanBraiding_symm D q) i
    (negativeHalf_injective hq (by rw [negativeHalf_generator, h, map_zero]))

variable {q}

/-- For `q ≠ 0`, `K_y Eᵢ K_(-y) = c Eᵢ` if and only if `c = q^⟨αᵢ, y⟩`. -/
theorem k_mul_e_mul_k_neg_eq_smul_iff (hq : q ≠ 0) (y : Y) (i : ι) (c : K) :
    k D q y * e D q i * k D q (-y) = c • e D q i ↔ c = q ^ D.pairing (D.root i) y := by
  rw [k_mul_e_mul_k_neg, smul_left_inj ((e_eq_zero_iff D q i).not.2 hq), eq_comm]

/-- For `q ≠ 0`, `K_y Fᵢ K_(-y) = c Fᵢ` if and only if `c = q^(-⟨αᵢ, y⟩)`. -/
theorem k_mul_f_mul_k_neg_eq_smul_iff (hq : q ≠ 0) (y : Y) (i : ι) (c : K) :
    k D q y * f D q i * k D q (-y) = c • f D q i ↔ c = q ^ (-D.pairing (D.root i) y) := by
  rw [k_mul_f_mul_k_neg, smul_left_inj ((f_eq_zero_iff D q i).not.2 hq), eq_comm]

/-! ### The commutator of `Eᵢ` and `Fᵢ` -/

/-- Suppose that `qᵢ - qᵢ⁻¹` is nonzero, where `qᵢ = q^(dᵢ)`. Then the commutator
`EᵢFᵢ - FᵢEᵢ = (K_(dᵢhᵢ) - K_(-dᵢhᵢ))/(qᵢ - qᵢ⁻¹)` equals `(K_(hᵢ) - K_(-hᵢ))/(q - q⁻¹)` if and
only if `dᵢ = 1`. -/
theorem e_mul_f_sub_f_mul_e_self_eq_iff {i : ι}
    (hqi : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    e D q i * f D q i - f D q i * e D q i =
        (q - q⁻¹)⁻¹ • (k D q (D.coroot i) - k D q (-D.coroot i)) ↔ D.symmetrizer i = 1 := by
  rw [e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def]
  constructor
  · intro h
    by_contra hd
    have hinj : ∀ m n : ℤ, m • D.coroot i = n • D.coroot i → m = n := fun m n hmn ↦ by
      have := congrArg (D.pairing (D.root i)) hmn
      simpa using this
    have hpos := D.symmetrizer_pos i
    have hS : D.simpleTorus i = (D.symmetrizer i : ℤ) • D.coroot i := by
      rw [D.simpleTorus_def, natCast_zsmul]
    have h₁ : -D.simpleTorus i ≠ D.simpleTorus i := fun h ↦ by
      have := hinj (-D.symmetrizer i) (D.symmetrizer i) (by rw [neg_smul, ← hS, h])
      omega
    have h₂ : D.coroot i ≠ D.simpleTorus i := fun h ↦ by
      have := hinj 1 (D.symmetrizer i) (by rw [one_smul, ← hS, h])
      omega
    have h₃ : -D.coroot i ≠ D.simpleTorus i := fun h ↦ by
      have := hinj (-1) (D.symmetrizer i) (by rw [neg_one_smul, ← hS, h])
      omega
    -- Otherwise `K_(dᵢhᵢ)` is a combination of the toral generators at `-dᵢhᵢ`, `hᵢ` and `-hᵢ`.
    have hk : k D q (D.simpleTorus i) = k D q (-D.simpleTorus i) +
        ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) * (q - q⁻¹)⁻¹) •
          (k D q (D.coroot i) - k D q (-D.coroot i)) := by
      rw [mul_smul, ← h, smul_inv_smul₀ hqi, add_sub_cancel]
    refine (linearIndependent_k D q).notMem_span_image
      (s := {-D.simpleTorus i, D.coroot i, -D.coroot i}) (x := D.simpleTorus i)
      (by simp [h₁.symm, h₂.symm, h₃.symm]) ?_
    rw [hk]
    exact add_mem (Submodule.subset_span ⟨_, by simp, rfl⟩) (Submodule.smul_mem _ _
      (sub_mem (Submodule.subset_span ⟨_, by simp, rfl⟩) (Submodule.subset_span ⟨_, by simp, rfl⟩)))
  · intro hd
    simp [D.simpleTorus_def, hd]

/-! ### The Hopf structure on `Eᵢ` -/

/-- For `q ≠ 0`, the antipode of the quantized enveloping algebra is an involution if and only if
`qᵢ² = 1` for all `i`, where `qᵢ = q^(dᵢ)`. -/
theorem involutive_antipodeLinearEquiv_iff (hq : q ≠ 0) :
    Function.Involutive (antipodeLinearEquiv D q) ↔ ∀ i, (q ^ D.symmetrizer i) ^ 2 = 1 := by
  constructor
  · intro h i
    have hi := h (f D q i)
    rw [antipodeLinearEquiv_antipodeLinearEquiv_f] at hi
    exact smul_left_injective K ((f_eq_zero_iff D q i).not.2 hq) (by simpa using hi)
  · intro h x
    have hS : (antipodeSqEquiv D q).toAlgHom = AlgHom.id K _ := by
      apply hom_ext <;> intro a <;> simp [h, inv_pow]
    rw [antipodeLinearEquiv_antipodeLinearEquiv]
    exact AlgHom.congr_fun hS x

variable (q)

/-- The inverse antipode, with `S⁻¹(Eᵢ) = -EᵢKᵢ⁻¹`, is not a left antipode in general: in place of
`m (S ⊗ id) Δ(Eᵢ) = 0` it gives `m (S⁻¹ ⊗ id) Δ(Eᵢ) = (1 - qᵢ²) Kᵢ⁻¹ Eᵢ`. -/
theorem mul'_rTensor_antipodeLinearEquiv_symm_comulAlgHom_e (i : ι) :
    LinearMap.mul' K (QuantizedEnvelopingAlgebra D q)
        ((antipodeLinearEquiv D q).symm.toLinearMap.rTensor _ (comulAlgHom D q (e D q i))) =
      (1 - (q ^ D.symmetrizer i) ^ 2) • (simpleKInv D q i * e D q i) := by
  simp [e_mul_simpleKInv, sub_smul, zpow_ofNat, neg_add_eq_sub]

/-- The coproduct of the powers of `Eᵢ`, for every parameter `q`:
`Δ(Eᵢⁿ) = ∑_(a ≤ n) qᵢ^(a(n - a)) [n choose a]_(qᵢ) Eᵢ^a Kᵢ^(n - a) ⊗ Eᵢ^(n - a)`. -/
theorem comulAlgHom_e_pow (i : ι) (n : ℕ) :
    comulAlgHom D q (e D q i ^ n) = ∑ a ∈ range (n + 1),
      ((q ^ D.symmetrizer i) ^ (a * (n - a)) * quantumBinomial (q ^ D.symmetrizer i) n a) •
        ((e D q i ^ a * simpleK D q i ^ (n - a)) ⊗ₜ[K] (e D q i ^ (n - a))) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rcases n with _ | n
    · simp [Algebra.TensorProduct.one_def]
    · rw [e_zero, zero_pow n.succ_ne_zero, map_zero]
      refine (sum_eq_zero fun a _ ↦ ?_).symm
      rcases a with _ | a <;> simp
  · have h : simpleK D q i ⊗ₜ[K] e D q i * e D q i ⊗ₜ[K] 1 =
        (q ^ D.symmetrizer i) ^ 2 • (e D q i ⊗ₜ[K] 1 * simpleK D q i ⊗ₜ[K] e D q i) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [simpleK_mul_e, D.cartan_apply_self, zpow_ofNat, TensorProduct.smul_tmul']
    rw [map_pow, comulAlgHom_e, add_pow_of_mul_eq_smul_mul (pow_ne_zero _ hq) h]
    simp [Algebra.TensorProduct.tmul_pow]

/-- The coproduct of the powers of `Fᵢ`, for every parameter `q`:
`Δ(Fᵢⁿ) = ∑_(a ≤ n) qᵢ^(a(n - a)) [n choose a]_(qᵢ) Fᵢ^a ⊗ Fᵢ^(n - a) Kᵢ^(-a)`. -/
theorem comulAlgHom_f_pow (i : ι) (n : ℕ) :
    comulAlgHom D q (f D q i ^ n) = ∑ a ∈ range (n + 1),
      ((q ^ D.symmetrizer i) ^ (a * (n - a)) * quantumBinomial (q ^ D.symmetrizer i) n a) •
        ((f D q i ^ a) ⊗ₜ[K] (f D q i ^ (n - a) * simpleKInv D q i ^ a)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rcases n with _ | n
    · simp [Algebra.TensorProduct.one_def]
    · rw [f_zero, zero_pow n.succ_ne_zero, map_zero]
      refine (sum_eq_zero fun a _ ↦ ?_).symm
      rcases a with _ | a <;> simp
  · have h : f D q i ⊗ₜ[K] simpleKInv D q i * 1 ⊗ₜ[K] f D q i =
        (q ^ D.symmetrizer i) ^ 2 • (1 ⊗ₜ[K] f D q i * f D q i ⊗ₜ[K] simpleKInv D q i) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [simpleKInv_mul_f, D.cartan_apply_self, zpow_ofNat, TensorProduct.tmul_smul]
    rw [map_pow, comulAlgHom_f, add_comm, add_pow_of_mul_eq_smul_mul (pow_ne_zero _ hq) h,
      ← sum_range_reflect]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [show n + 1 - 1 - a = n - a by omega, Nat.sub_sub_self ha', quantumBinomial_symm _ ha',
      mul_comm (n - a) a]
    simp [Algebra.TensorProduct.tmul_pow]

/-- The coproduct of `Eᵢ²`, for every parameter `q`: the middle coefficient is `1 + qᵢ²`. -/
theorem comulAlgHom_e_sq (i : ι) :
    comulAlgHom D q (e D q i ^ 2) = (e D q i ^ 2) ⊗ₜ[K] 1 +
      (1 + (q ^ D.symmetrizer i) ^ 2) • ((e D q i * simpleK D q i) ⊗ₜ[K] e D q i) +
        (simpleK D q i ^ 2) ⊗ₜ[K] (e D q i ^ 2) := by
  have h : simpleK D q i * e D q i = (q ^ D.symmetrizer i) ^ 2 • (e D q i * simpleK D q i) := by
    rw [simpleK_mul_e, D.cartan_apply_self, zpow_ofNat]
  rw [map_pow, comulAlgHom_e, sq, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, ← TensorProduct.smul_tmul', add_smul, one_smul, sq (e D q i), sq (simpleK D q i)]
  abel

end QuantizedEnvelopingAlgebra

end TauCeti
