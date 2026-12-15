/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode

/-!
# Kashiwara's generators and anti-involutions

The change from the Drinfeld–Jimbo generators to `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ` is an
algebra automorphism fixing the torus. This lets us use the same presentation in both
normalizations. In particular the word reversal on the negative half and the adjunction
between raising and lowering operators extend to commuting anti-involutions of the full
algebra in Kashiwara's normalization.

* `reverseOpEquiv` reverses products, fixes `Eᵢ` and `Fᵢ`, and inverts the torus.
* `kashiwaraEquiv` combines this reversal with `antipodeEquiv` and a sign change.
* `kashiwaraStar` and `kashiwaraPhi` are Kashiwara's `*` and `φ`, bundled as algebra
  equivalences to the opposite algebra. Apply `MulOpposite.unop` to read their values in `U`.

The opposite-algebra construction of reversal follows the pattern of
`TauCeti.KLR.QuiverHeckeAlgebra.reverseOpEquiv`.

## References

* M. Kashiwara, *On crystal bases*, §§2.1–2.2.
* M. Kashiwara, *Global crystal bases of quantum groups*, (1.2.2)–(1.2.3).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### Reversal in the original generators -/

private def reverseTuple : GeneratorTuple D q Uᵐᵒᵖ where
  e i := op (e D q i)
  f i := op (f D q i)
  k y := op (k D q (-y))
  k_zero := by simp
  k_mul_k y z := unop_injective <| by simp [neg_add_rev]
  conjugate_e y i := unop_injective <| by
    simpa [mul_assoc] using k_mul_e_mul_k_neg D q y i
  conjugate_f y i := unop_injective <| by
    simpa [mul_assoc] using k_mul_f_mul_k_neg D q y i
  commutator_self i := unop_injective <| by
    simpa [neg_sub, ← smul_neg, simpleK_def, simpleKInv_def] using
      congrArg Neg.neg (e_mul_f_sub_f_mul_e_self D q i)
  commutator_ne hij := unop_injective <| by
    simpa [neg_sub] using congrArg Neg.neg (e_mul_f_sub_f_mul_e_of_ne D q hij)
  serre_e hij := unop_injective <| by rw [unop_serreSum, serreE_eq_zero D q hij]; simp
  serre_f hij := unop_injective <| by rw [unop_serreSum, serreF_eq_zero D q hij]; simp

private theorem reverse_comp_self :
    (AlgHom.opComm (lift (reverseTuple D q))).comp (lift (reverseTuple D q)) =
      AlgHom.id K U := by
  apply hom_ext <;> intro <;> simp [AlgHom.opComm_apply_apply, reverseTuple]

/-- The anti-involution fixing the original root generators and sending `K_y` to `K_(-y)`. -/
def reverseOpEquiv : U ≃ₐ[K] Uᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (lift (reverseTuple D q)) (AlgHom.opComm (lift (reverseTuple D q)))
    (AlgHom.ext fun a => unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using AlgHom.congr_fun (reverse_comp_self D q) (unop a))
    (reverse_comp_self D q)

@[simp] theorem reverseOpEquiv_e (i : ι) : reverseOpEquiv D q (e D q i) = op (e D q i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_f (i : ι) : reverseOpEquiv D q (f D q i) = op (f D q i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_k (y : Y) : reverseOpEquiv D q (k D q y) = op (k D q (-y)) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_symm_apply (x : Uᵐᵒᵖ) :
    (reverseOpEquiv D q).symm x = unop (reverseOpEquiv D q (unop x)) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply, AlgHom.opComm_apply_apply]

@[simp] theorem reverseOpEquiv_unop_reverseOpEquiv (x : U) :
    reverseOpEquiv D q (unop (reverseOpEquiv D q x)) = op x := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using (reverseOpEquiv D q).apply_symm_apply (op x)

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
  simp [AlgEquiv.symm_apply_eq, normalizedE_def, simpleK_def, simpleKInv_def]

@[simp] theorem kashiwaraEquiv_symm_f (i : ι) :
    (kashiwaraEquiv D q).symm (f D q i) = f D q i * simpleKInv D q i := by
  simp [AlgEquiv.symm_apply_eq, normalizedF_def, simpleK_def, simpleKInv_def, mul_assoc]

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
  simpa [simpleK_def, simpleKInv_def] using
    congrArg (kashiwaraEquiv D q) (e_mul_f_sub_f_mul_e_self D q i)

theorem commute_normalizedE_normalizedF {i j : ι} (hij : i ≠ j) :
    Commute (normalizedE D q i) (normalizedF D q j) := by
  simpa using (commute_e_f D q hij).map (kashiwaraEquiv D q)

/-- The negative quantum Serre relation, complementary to `serreNormalizedE_eq_zero`. -/
theorem serreNormalizedF_eq_zero {i j : ι} (hij : i ≠ j) :
    serreSum D q (normalizedF D q) i j = 0 := by
  simpa using congrArg (kashiwaraEquiv D q) (serreF_eq_zero D q hij)

/-- Raising divided powers acquire the factor `qᵢ^(n(n-1))` and a torus factor on the left. -/
theorem quantumDividedPower_normalizedE (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) n =
      (q ^ D.symmetrizer i) ^ (n * (n - 1)) •
        (simpleKInv D q i ^ n * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) := by
  have h := quantumDividedPower_neg_simpleKInv_mul_e D q i n
  rw [← normalizedE_def, ← neg_one_smul K, quantumDividedPower_smul, mul_smul] at h
  exact smul_right_injective U (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) h

/-- Lowering divided powers acquire the factor `qᵢ^(-n(n-1))` and a torus factor on the right. -/
theorem quantumDividedPower_normalizedF (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n =
      ((q ^ D.symmetrizer i)⁻¹) ^ (n * (n - 1)) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n * simpleK D q i ^ n) := by
  have h := quantumDividedPower_neg_f_mul_simpleK D q i n
  rw [← normalizedF_def, ← neg_one_smul K, quantumDividedPower_smul, mul_smul] at h
  exact smul_right_injective U (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) h

/-! ### Kashiwara's commuting anti-involutions -/

/-- Kashiwara's `*` fixes `eᵢ, fᵢ` and inverts the torus. -/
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

@[simp] theorem kashiwaraStar_e (i : ι) :
    kashiwaraStar D q (e D q i) = op (normalizedE D q i * simpleKInv D q i) := by
  simp [kashiwaraStar, simpleK_def, simpleKInv_def]

@[simp] theorem kashiwaraStar_f (i : ι) :
    kashiwaraStar D q (f D q i) = op (simpleK D q i * normalizedF D q i) := by
  simp [kashiwaraStar, simpleK_def, simpleKInv_def]

/-- Kashiwara's `φ` interchanges `eᵢ, fᵢ` and fixes the torus. It gives the adjunction
for the contravariant form on a highest-weight module. -/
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

@[simp] theorem kashiwaraPhi_e (i : ι) :
    kashiwaraPhi D q (e D q i) = op (normalizedF D q i * simpleK D q i) := by
  simp [kashiwaraPhi, simpleK_def]

@[simp] theorem kashiwaraPhi_f (i : ι) :
    kashiwaraPhi D q (f D q i) = op (simpleKInv D q i * normalizedE D q i) := by
  simp [kashiwaraPhi, simpleKInv_def]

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
