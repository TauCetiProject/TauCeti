/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Basic

/-!
# Kashiwara's bar involution

Kashiwara's bar is Lusztig's bar transported through the normalization equivalence. It fixes
`normalizedE` and `normalizedF` and their divided powers, inverts the torus, and commutes
with Kashiwara's two anti-involutions. It is semilinear for an involution of the coefficient
field carrying the nonzero quantum parameter to its inverse.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  (1.2.1)–(1.2.3).
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} {σ : K →+* K} (hq : q ≠ 0)
  (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- Kashiwara's bar is Lusztig's bar transported to the normalized generators. -/
def kashiwaraBar : U ≃+* U :=
  (kashiwaraEquiv D q).symm.toRingEquiv.trans
    ((lusztigBar D hq hσ hσ₂).trans (kashiwaraEquiv D q).toRingEquiv)

/-- Transporting Lusztig's bar through the normalization equivalence gives Kashiwara's bar. -/
@[simp] theorem kashiwaraBar_kashiwaraEquiv (x : U) :
    kashiwaraBar D hq hσ hσ₂ (kashiwaraEquiv D q x) =
      kashiwaraEquiv D q (lusztigBar D hq hσ hσ₂ x) := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_normalizedE (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (normalizedE D q i) = normalizedE D q i := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_normalizedF (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (normalizedF D q i) = normalizedF D q i := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_k (y : Y) :
    kashiwaraBar D hq hσ hσ₂ (k D q y) = k D q (-y) := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_simpleK (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (simpleK D q i) = simpleKInv D q i := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem kashiwaraBar_simpleKInv (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (simpleKInv D q i) = simpleK D q i := by
  simp [simpleK_def, simpleKInv_def]

/-- Kashiwara's bar sends the Drinfeld–Jimbo raising generator to `Kᵢ⁻¹ eᵢ`. -/
@[simp] theorem kashiwaraBar_e (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (e D q i) = simpleKInv D q i * normalizedE D q i := by
  have he : e D q i = simpleK D q i * normalizedE D q i := by simp [normalizedE_def]
  exact (congrArg (kashiwaraBar D hq hσ hσ₂) he).trans
    (by simp [simpleK_def, simpleKInv_def])

/-- Kashiwara's bar sends the Drinfeld–Jimbo lowering generator to `fᵢ Kᵢ`. -/
@[simp] theorem kashiwaraBar_f (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (f D q i) = normalizedF D q i * simpleK D q i := by
  have hf : f D q i = normalizedF D q i * simpleKInv D q i := by
    simp [normalizedF_def, mul_assoc]
  exact (congrArg (kashiwaraBar D hq hσ hσ₂) hf).trans
    (by simp [simpleK_def, simpleKInv_def])

/-- Kashiwara's bar acts on the coefficients by the scalar involution. -/
@[simp] theorem kashiwaraBar_smul (c : K) (x : U) :
    kashiwaraBar D hq hσ hσ₂ (c • x) = σ c • kashiwaraBar D hq hσ hσ₂ x := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_algebraMap (c : K) :
    kashiwaraBar D hq hσ hσ₂ (algebraMap K U c) = algebraMap K U (σ c) := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Applying Kashiwara's bar twice gives the identity. -/
@[simp] theorem kashiwaraBar_kashiwaraBar (x : U) :
    kashiwaraBar D hq hσ hσ₂ (kashiwaraBar D hq hσ hσ₂ x) = x := by
  simp [kashiwaraBar]

/-- Kashiwara's bar commutes with the anti-involution `*`. -/
theorem kashiwaraBar_unop_kashiwaraStar (x : U) :
    kashiwaraBar D hq hσ hσ₂ (MulOpposite.unop (kashiwaraStar D q x)) =
      MulOpposite.unop (kashiwaraStar D q (kashiwaraBar D hq hσ hσ₂ x)) := by
  induction x using normalized_induction D q <;>
    simp_all [Algebra.algebraMap_eq_smul_one]

/-- Kashiwara's bar commutes with the anti-involution `φ`. -/
theorem kashiwaraBar_unop_kashiwaraPhi (x : U) :
    kashiwaraBar D hq hσ hσ₂ (MulOpposite.unop (kashiwaraPhi D q x)) =
      MulOpposite.unop (kashiwaraPhi D q (kashiwaraBar D hq hσ hσ₂ x)) := by
  induction x using normalized_induction D q <;>
    simp_all [Algebra.algebraMap_eq_smul_one]

/-- The inverse of Kashiwara's bar is itself. -/
@[simp] theorem kashiwaraBar_symm :
    (kashiwaraBar D hq hσ hσ₂).symm = kashiwaraBar D hq hσ hσ₂ := by
  ext x
  apply (kashiwaraBar D hq hσ hσ₂).injective
  simp

/-- Kashiwara's bar commutes with divided powers at every natural power of the parameter. -/
@[simp] theorem kashiwaraBar_quantumDividedPower (m : ℕ) (x : U) (n : ℕ) :
    kashiwaraBar D hq hσ hσ₂ (quantumDividedPower (q ^ m) x n) =
      quantumDividedPower (q ^ m) (kashiwaraBar D hq hσ hσ₂ x) n := by
  rw [σ.map_quantumDividedPower_of_map_smul _ (kashiwaraBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv]

/-- Kashiwara's bar fixes every divided power of a normalized raising generator. -/
theorem kashiwaraBar_quantumDividedPower_normalizedE (i : ι) (n : ℕ) :
    kashiwaraBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) n := by
  simp

/-- Kashiwara's bar fixes every divided power of a normalized lowering generator. -/
theorem kashiwaraBar_quantumDividedPower_normalizedF (i : ι) (n : ℕ) :
    kashiwaraBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n := by
  simp

end TauCeti.QuantizedEnvelopingAlgebra
