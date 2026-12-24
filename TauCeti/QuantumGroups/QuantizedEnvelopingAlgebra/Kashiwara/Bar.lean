/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.FieldExtension
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseParameter

/-!
# Bar involutions of the quantized enveloping algebra

An involution of the coefficient field carrying the nonzero quantum parameter to its inverse
induces two semilinear involutions of the quantized enveloping algebra. Both invert the torus.
Lusztig's bar fixes the Drinfeld–Jimbo generators, and Kashiwara's bar fixes the normalized
generators. Thus each fixes the divided powers in its own normalization. Kashiwara's bar
commutes with his two anti-involutions. These formulas allow the bar to be used on integral
forms and in semilinear actions on modules. Over `ℚ(v)`, take `q = RatFunc.X` and the scalar
involution `TauCeti.RatFunc.branchPointAut ℚ (Equiv.swap 0 2)`, which exchanges zero and infinity.

## Main definitions

* `lusztigBar`: the bar involution fixing `e` and `f`.
* `kashiwaraBar`: the bar involution fixing `normalizedE` and `normalizedF`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  (1.2.1)–(1.2.3).
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} {σ : K →+* K} (hq : q ≠ 0)
  (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)

local notation "U" => QuantizedEnvelopingAlgebra D q

private def lusztigBarHom : U →+* U :=
  (inverseParameterEquiv D hq).toRingEquiv.toRingHom.comp (mapRingHom σ hσ)

@[simp] private theorem lusztigBarHom_e (i : ι) :
    lusztigBarHom D hq hσ (e D q i) = e D q i := by
  simp [lusztigBarHom]

@[simp] private theorem lusztigBarHom_f (i : ι) :
    lusztigBarHom D hq hσ (f D q i) = f D q i := by
  simp [lusztigBarHom]

@[simp] private theorem lusztigBarHom_k (y : Y) :
    lusztigBarHom D hq hσ (k D q y) = k D q (-y) := by
  simp [lusztigBarHom]

@[simp] private theorem lusztigBarHom_smul (c : K) (x : U) :
    lusztigBarHom D hq hσ (c • x) = σ c • lusztigBarHom D hq hσ x := by
  simp [lusztigBarHom]

include hσ₂ in
private theorem lusztigBarHom_involutive : Function.Involutive (lusztigBarHom D hq hσ) := by
  intro x
  have hscalar (c : K) : σ (σ c) = c := hσ₂ c
  induction x using QuantizedEnvelopingAlgebra.induction <;>
    simp_all [Algebra.algebraMap_eq_smul_one]

/-- Lusztig's bar involution is semilinear for `σ`, fixes the Drinfeld–Jimbo root generators,
and inverts the torus. -/
def lusztigBar : U ≃+* U :=
  RingEquiv.ofBijective (lusztigBarHom D hq hσ)
    (lusztigBarHom_involutive D hq hσ hσ₂).bijective

@[simp] theorem lusztigBar_e (i : ι) :
    lusztigBar D hq hσ hσ₂ (e D q i) = e D q i := lusztigBarHom_e D hq hσ i

@[simp] theorem lusztigBar_f (i : ι) :
    lusztigBar D hq hσ hσ₂ (f D q i) = f D q i := lusztigBarHom_f D hq hσ i

@[simp] theorem lusztigBar_k (y : Y) :
    lusztigBar D hq hσ hσ₂ (k D q y) = k D q (-y) := lusztigBarHom_k D hq hσ y

/-- Lusztig's bar sends the normalized raising generator to `Kᵢ Eᵢ`. -/
@[simp] theorem lusztigBar_normalizedE (i : ι) :
    lusztigBar D hq hσ hσ₂ (normalizedE D q i) = simpleK D q i * e D q i := by
  simp [normalizedE_def, simpleKInv_def, simpleK_def]

/-- Lusztig's bar sends the normalized lowering generator to `Fᵢ Kᵢ⁻¹`. -/
@[simp] theorem lusztigBar_normalizedF (i : ι) :
    lusztigBar D hq hσ hσ₂ (normalizedF D q i) = f D q i * simpleKInv D q i := by
  simp [normalizedF_def, simpleK_def, simpleKInv_def]

/-- Lusztig's bar acts on the coefficients by the scalar involution. -/
@[simp] theorem lusztigBar_smul (c : K) (x : U) :
    lusztigBar D hq hσ hσ₂ (c • x) = σ c • lusztigBar D hq hσ hσ₂ x :=
  lusztigBarHom_smul D hq hσ c x

@[simp] theorem lusztigBar_algebraMap (c : K) :
    lusztigBar D hq hσ hσ₂ (algebraMap K U c) = algebraMap K U (σ c) := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Applying Lusztig's bar twice gives the identity. -/
@[simp] theorem lusztigBar_lusztigBar (x : U) :
    lusztigBar D hq hσ hσ₂ (lusztigBar D hq hσ hσ₂ x) = x :=
  lusztigBarHom_involutive D hq hσ hσ₂ x

/-- Kashiwara's bar is Lusztig's bar transported to the normalized generators. -/
def kashiwaraBar : U ≃+* U :=
  (kashiwaraEquiv D q).symm.toRingEquiv.trans
    ((lusztigBar D hq hσ hσ₂).trans (kashiwaraEquiv D q).toRingEquiv)

@[simp] theorem kashiwaraBar_normalizedE (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (normalizedE D q i) = normalizedE D q i := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_normalizedF (i : ι) :
    kashiwaraBar D hq hσ hσ₂ (normalizedF D q i) = normalizedF D q i := by
  simp [kashiwaraBar]

@[simp] theorem kashiwaraBar_k (y : Y) :
    kashiwaraBar D hq hσ hσ₂ (k D q y) = k D q (-y) := by
  simp [kashiwaraBar]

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

/-- Lusztig's bar fixes every divided power of a Drinfeld–Jimbo raising generator. -/
@[simp] theorem lusztigBar_quantumDividedPower_e (i : ι) (n : ℕ) :
    lusztigBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n := by
  rw [map_quantumDividedPower_of_map_smul σ _ (lusztigBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv, lusztigBar_e]

/-- Lusztig's bar fixes every divided power of a Drinfeld–Jimbo lowering generator. -/
@[simp] theorem lusztigBar_quantumDividedPower_f (i : ι) (n : ℕ) :
    lusztigBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n := by
  rw [map_quantumDividedPower_of_map_smul σ _ (lusztigBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv, lusztigBar_f]

/-- Kashiwara's bar fixes every divided power of a normalized raising generator. -/
@[simp] theorem kashiwaraBar_quantumDividedPower_normalizedE (i : ι) (n : ℕ) :
    kashiwaraBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) n := by
  rw [map_quantumDividedPower_of_map_smul σ _ (kashiwaraBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv, kashiwaraBar_normalizedE]

/-- Kashiwara's bar fixes every divided power of a normalized lowering generator. -/
@[simp] theorem kashiwaraBar_quantumDividedPower_normalizedF (i : ι) (n : ℕ) :
    kashiwaraBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n := by
  rw [map_quantumDividedPower_of_map_smul σ _ (kashiwaraBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv, kashiwaraBar_normalizedF]

end TauCeti.QuantizedEnvelopingAlgebra
