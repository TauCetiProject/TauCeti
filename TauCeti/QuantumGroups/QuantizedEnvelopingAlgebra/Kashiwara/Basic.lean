/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

import Mathlib.Data.Nat.Factorial.Cast

/-!
# Kashiwara's generators and anti-involutions

The change from the Drinfeld–Jimbo generators to `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ` is an
algebra automorphism fixing the torus. This lets us use the same presentation in both
normalizations. In Kashiwara's generators, the two commuting anti-involutions reverse
products. One fixes the root generators and inverts the torus, while the other exchanges
the raising and lowering operators and fixes the torus.

* `kashiwaraEquiv` combines `reverseOpEquiv` with `antipodeEquiv` and a sign change.
* `kashiwaraEquiv_quantumDividedPower_e` and `kashiwaraEquiv_quantumDividedPower_f` give the images
  of the divided powers `Eᵢ^(n)` and `Fᵢ^(n)`.
* `kashiwaraEquiv_reverse_chevalleyInvolution_kashiwaraEquiv` is `Φ ∘ τ ∘ Φ = τ` for
  `Φ = kashiwaraEquiv` and the anti-automorphism `τ` that exchanges `Eᵢ` and `Fᵢ` and fixes `K_y`.
* `kashiwaraStar` and `kashiwaraPhi` are Kashiwara's `*` and `φ`, bundled as algebra
  equivalences to the opposite algebra. Apply `MulOpposite.unop` to read their values in `U`.

## References

* M. Kashiwara, *On crystal bases*, §§2.1–2.2.
* M. Kashiwara, *Global crystal bases of quantum groups*, (1.2.2)–(1.2.3).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The change of generators -/

/-- The algebra automorphism taking `Eᵢ, Fᵢ` to `Kᵢ⁻¹ Eᵢ, Fᵢ Kᵢ` and fixing every `K_y`. -/
def kashiwaraEquiv : U ≃ₐ[K] U :=
  ((rescale D q fun _ => -1).trans (reverseOpEquiv D q)).trans
    (AlgEquiv.opComm (antipodeEquiv D q))

@[simp] theorem kashiwaraEquiv_e (i : ι) :
    kashiwaraEquiv D q (e D q i) = normalizedE D q i := by
  simp [kashiwaraEquiv, AlgEquiv.opComm_apply_apply, normalizedE_def]

@[simp] theorem kashiwaraEquiv_f (i : ι) :
    kashiwaraEquiv D q (f D q i) = normalizedF D q i := by
  simp [kashiwaraEquiv, AlgEquiv.opComm_apply_apply, normalizedF_def]

@[simp] theorem kashiwaraEquiv_k (y : Y) :
    kashiwaraEquiv D q (k D q y) = k D q y := by
  simp [kashiwaraEquiv, AlgEquiv.opComm_apply_apply]

@[simp] theorem kashiwaraEquiv_simpleK (i : ι) :
    kashiwaraEquiv D q (simpleK D q i) = simpleK D q i := by
  simp [simpleK_def]

@[simp] theorem kashiwaraEquiv_simpleKInv (i : ι) :
    kashiwaraEquiv D q (simpleKInv D q i) = simpleKInv D q i := by
  simp [simpleKInv_def]

@[simp] theorem kashiwaraEquiv_symm_normalizedE (i : ι) :
    (kashiwaraEquiv D q).symm (normalizedE D q i) = e D q i := by
  rw [← kashiwaraEquiv_e, AlgEquiv.symm_apply_apply]

@[simp] theorem kashiwaraEquiv_symm_normalizedF (i : ι) :
    (kashiwaraEquiv D q).symm (normalizedF D q i) = f D q i := by
  rw [← kashiwaraEquiv_f, AlgEquiv.symm_apply_apply]

@[simp] theorem kashiwaraEquiv_symm_k (y : Y) :
    (kashiwaraEquiv D q).symm (k D q y) = k D q y := by
  rw [AlgEquiv.symm_apply_eq, kashiwaraEquiv_k]

@[simp] theorem kashiwaraEquiv_symm_e (i : ι) :
    (kashiwaraEquiv D q).symm (e D q i) = simpleK D q i * e D q i := by
  simp [AlgEquiv.symm_apply_eq, normalizedE_def]

@[simp] theorem kashiwaraEquiv_symm_f (i : ι) :
    (kashiwaraEquiv D q).symm (f D q i) = f D q i * simpleKInv D q i := by
  simp [AlgEquiv.symm_apply_eq, normalizedF_def, mul_assoc]

/-- For `Φ = kashiwaraEquiv D q`, `Φ(Eᵢ^(n)) = qᵢ^(n(n - 1)) K_(-n dᵢhᵢ) Eᵢ^(n)`. -/
theorem kashiwaraEquiv_quantumDividedPower_e (i : ι) (n : ℕ) :
    kashiwaraEquiv D q (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) =
      (q ^ D.symmetrizer i) ^ ((n : ℤ) * (n - 1)) • (k D q (-(n • D.simpleTorus i)) *
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) := by
  rw [map_quantumDividedPower, kashiwaraEquiv_e, quantumDividedPower_normalizedE, simpleKInv_pow,
    ← Nat.cast_descFactorial_two, zpow_natCast, Nat.descFactorial_succ, Nat.descFactorial_one,
    mul_comm (n - 1)]

/-- For `Φ = kashiwaraEquiv D q`, `Φ(Fᵢ^(n)) = qᵢ^(-n(n - 1)) Fᵢ^(n) K_(n dᵢhᵢ)`. -/
theorem kashiwaraEquiv_quantumDividedPower_f (i : ι) (n : ℕ) :
    kashiwaraEquiv D q (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) =
      (q ^ D.symmetrizer i) ^ (-((n : ℤ) * (n - 1))) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n * k D q (n • D.simpleTorus i)) := by
  rw [map_quantumDividedPower, kashiwaraEquiv_f, quantumDividedPower_normalizedF, simpleK_pow,
    ← Nat.cast_descFactorial_two, zpow_neg, zpow_natCast, Nat.descFactorial_succ,
    Nat.descFactorial_one, mul_comm (n - 1), inv_pow]

/-- Let `τ` be the anti-automorphism `reverse ∘ chevalleyInvolution`, which exchanges `Eᵢ` and `Fᵢ`
and fixes `K_y`. Then `Φ ∘ τ ∘ Φ = τ` for `Φ = kashiwaraEquiv D q`. -/
theorem kashiwaraEquiv_reverse_chevalleyInvolution_kashiwaraEquiv (x : U) :
    kashiwaraEquiv D q (reverse D q (chevalleyInvolution D q (kashiwaraEquiv D q x))) =
      reverse D q (chevalleyInvolution D q x) := by
  induction x using induction D q with
  | algebraMap' c => simp
  | e i => simp [normalizedE_def, normalizedF_def, simpleK_def, simpleKInv_def, mul_assoc]
  | f i => simp [normalizedE_def, normalizedF_def, simpleK_def, simpleKInv_def]
  | k y => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, reverse_mul, ha, hb]

/-- The normalized root generators and the full torus generate the algebra. -/
@[elab_as_elim]
theorem normalized_induction {P : U → Prop}
    (algebraMap' : ∀ c : K, P (algebraMap K U c))
    (e : ∀ i, P (normalizedE D q i)) (f : ∀ i, P (normalizedF D q i))
    (k : ∀ y, P (k D q y)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) (x : U) : P x := by
  obtain ⟨u, rfl⟩ := (kashiwaraEquiv D q).surjective x
  induction u using induction D q with
  | algebraMap' c => simpa using algebraMap' c
  | e i => simpa using e i
  | f i => simpa using f i
  | k y => simpa using k y
  | add a b ha hb => simpa using add _ _ ha hb
  | mul a b ha hb => simpa using mul _ _ ha hb

/-- Algebra maps are determined by the normalized root generators and the torus. -/
theorem hom_ext_normalized {A : Type*} [Semiring A] [Algebra K A] {φ ψ : U →ₐ[K] A}
    (he : ∀ i, φ (normalizedE D q i) = ψ (normalizedE D q i))
    (hf : ∀ i, φ (normalizedF D q i) = ψ (normalizedF D q i))
    (hk : ∀ y, φ (k D q y) = ψ (k D q y)) : φ = ψ := by
  apply AlgHom.ext
  intro x
  induction x using normalized_induction D q with
  | algebraMap' c => simp
  | e i => exact he i
  | f i => exact hf i
  | k y => exact hk y
  | add a b ha hb | mul a b ha hb => simp [ha, hb]

/-! ### Relations in Kashiwara's generators -/

theorem k_mul_normalizedE_mul_k_neg (y : Y) (i : ι) :
    k D q y * normalizedE D q i * k D q (-y) =
      q ^ D.pairing (D.root i) y • normalizedE D q i := by
  simpa using congrArg (kashiwaraEquiv D q) (k_mul_e_mul_k_neg D q y i)

theorem k_mul_normalizedF_mul_k_neg (y : Y) (i : ι) :
    k D q y * normalizedF D q i * k D q (-y) =
      q ^ (-D.pairing (D.root i) y) • normalizedF D q i := by
  simpa using congrArg (kashiwaraEquiv D q) (k_mul_f_mul_k_neg D q y i)

/-- Normalization preserves the diagonal commutator. -/
theorem normalizedE_mul_normalizedF_sub_normalizedF_mul_normalizedE_self (i : ι) :
    normalizedE D q i * normalizedF D q i - normalizedF D q i * normalizedE D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i - simpleKInv D q i) := by
  simpa using congrArg (kashiwaraEquiv D q) (e_mul_f_sub_f_mul_e_self D q i)

theorem commute_normalizedE_normalizedF {i j : ι} (hij : i ≠ j) :
    Commute (normalizedE D q i) (normalizedF D q j) := by
  simpa using (commute_e_f D q hij).map (kashiwaraEquiv D q)

/-- The positive quantum Serre relation for Kashiwara's raising operators when the relevant
quantum factorial is nonzero. -/
theorem serreNormalizedE_eq_zero {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (normalizedE D q) i j = 0 := by
  simpa using congrArg (kashiwaraEquiv D q) (serreE_eq_zero D q hij hfac)

/-- The negative quantum Serre relation for Kashiwara's lowering operators when the relevant
quantum factorial is nonzero. -/
theorem serreNormalizedF_eq_zero {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (normalizedF D q) i j = 0 := by
  simpa using congrArg (kashiwaraEquiv D q) (serreF_eq_zero D q hij hfac)

/-! ### Kashiwara's commuting anti-involutions -/

/-- Kashiwara's `*` fixes `normalizedE` and `normalizedF` and inverts the torus. -/
def kashiwaraStar : U ≃ₐ[K] Uᵐᵒᵖ :=
  ((kashiwaraEquiv D q).symm.trans (reverseOpEquiv D q)).trans
    (AlgEquiv.op (kashiwaraEquiv D q))

@[simp] theorem kashiwaraStar_normalizedE (i : ι) :
    kashiwaraStar D q (normalizedE D q i) = op (normalizedE D q i) := by
  simp [kashiwaraStar]

@[simp] theorem kashiwaraStar_normalizedF (i : ι) :
    kashiwaraStar D q (normalizedF D q i) = op (normalizedF D q i) := by
  simp [kashiwaraStar]

@[simp] theorem kashiwaraStar_k (y : Y) :
    kashiwaraStar D q (k D q y) = op (k D q (-y)) := by
  simp [kashiwaraStar]

@[simp] theorem kashiwaraStar_simpleK (i : ι) :
    kashiwaraStar D q (simpleK D q i) = op (simpleKInv D q i) := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem kashiwaraStar_simpleKInv (i : ι) :
    kashiwaraStar D q (simpleKInv D q i) = op (simpleK D q i) := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem kashiwaraStar_e (i : ι) :
    kashiwaraStar D q (e D q i) = op (normalizedE D q i * simpleKInv D q i) := by
  simp [kashiwaraStar]

@[simp] theorem kashiwaraStar_f (i : ι) :
    kashiwaraStar D q (f D q i) = op (simpleK D q i * normalizedF D q i) := by
  simp [kashiwaraStar]

/-- Kashiwara's `φ` interchanges `normalizedE` and `normalizedF` and fixes the torus. -/
def kashiwaraPhi : U ≃ₐ[K] Uᵐᵒᵖ :=
  ((kashiwaraEquiv D q).symm.trans (chevalleyInvolution D q)).trans
    ((reverseOpEquiv D q).trans (AlgEquiv.op (kashiwaraEquiv D q)))

@[simp] theorem kashiwaraPhi_normalizedE (i : ι) :
    kashiwaraPhi D q (normalizedE D q i) = op (normalizedF D q i) := by
  simp [kashiwaraPhi]

@[simp] theorem kashiwaraPhi_normalizedF (i : ι) :
    kashiwaraPhi D q (normalizedF D q i) = op (normalizedE D q i) := by
  simp [kashiwaraPhi]

@[simp] theorem kashiwaraPhi_k (y : Y) :
    kashiwaraPhi D q (k D q y) = op (k D q y) := by
  simp [kashiwaraPhi]

@[simp] theorem kashiwaraPhi_simpleK (i : ι) :
    kashiwaraPhi D q (simpleK D q i) = op (simpleK D q i) := by
  simp [simpleK_def]

@[simp] theorem kashiwaraPhi_simpleKInv (i : ι) :
    kashiwaraPhi D q (simpleKInv D q i) = op (simpleKInv D q i) := by
  simp [simpleKInv_def]

@[simp] theorem kashiwaraPhi_e (i : ι) :
    kashiwaraPhi D q (e D q i) = op (normalizedF D q i * simpleK D q i) := by
  have he : e D q i = simpleK D q i * normalizedE D q i := by simp [normalizedE_def]
  simpa using congrArg (kashiwaraPhi D q) he

@[simp] theorem kashiwaraPhi_f (i : ι) :
    kashiwaraPhi D q (f D q i) = op (simpleKInv D q i * normalizedE D q i) := by
  have hf : f D q i = normalizedF D q i * simpleKInv D q i := by simp [normalizedF_def, mul_assoc]
  simpa using congrArg (kashiwaraPhi D q) hf

/-- Kashiwara's `*` is involutive. -/
@[simp] theorem kashiwaraStar_unop_kashiwaraStar (x : U) :
    kashiwaraStar D q (unop (kashiwaraStar D q x)) = op x := by
  induction x using normalized_induction D q <;> simp_all [Algebra.algebraMap_eq_smul_one]

/-- Kashiwara's `φ` is involutive. -/
@[simp] theorem kashiwaraPhi_unop_kashiwaraPhi (x : U) :
    kashiwaraPhi D q (unop (kashiwaraPhi D q x)) = op x := by
  induction x using normalized_induction D q <;> simp_all [Algebra.algebraMap_eq_smul_one]

@[simp] theorem kashiwaraStar_symm_apply (x : Uᵐᵒᵖ) :
    (kashiwaraStar D q).symm x = unop (kashiwaraStar D q (unop x)) := by
  rw [AlgEquiv.symm_apply_eq, kashiwaraStar_unop_kashiwaraStar, op_unop]

@[simp] theorem kashiwaraPhi_symm_apply (x : Uᵐᵒᵖ) :
    (kashiwaraPhi D q).symm x = unop (kashiwaraPhi D q (unop x)) := by
  rw [AlgEquiv.symm_apply_eq, kashiwaraPhi_unop_kashiwaraPhi, op_unop]

/-- The anti-involutions `*` and `φ` commute on the entire algebra. -/
theorem kashiwaraStar_unop_kashiwaraPhi (x : U) :
    kashiwaraStar D q (unop (kashiwaraPhi D q x)) =
      kashiwaraPhi D q (unop (kashiwaraStar D q x)) := by
  induction x using normalized_induction D q <;> simp_all [Algebra.algebraMap_eq_smul_one]

end TauCeti.QuantizedEnvelopingAlgebra
