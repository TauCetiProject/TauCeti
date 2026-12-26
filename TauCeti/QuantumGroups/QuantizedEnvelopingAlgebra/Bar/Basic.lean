/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.FieldExtension
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseParameter

/-!
# Lusztig's bar involution

An involution of the coefficient field carrying the nonzero quantum parameter to its inverse
induces a semilinear involution of the quantized enveloping algebra. Lusztig's bar fixes the
Drinfeld–Jimbo root generators, inverts the torus, and fixes their divided powers and the toral
binomials. It commutes with the Chevalley involution. Over `ℚ(v)`, take `q = RatFunc.X` and
`TauCeti.RatFunc.branchPointAut ℚ (Equiv.swap 0 2)` for the scalar involution, exchanging zero and
infinity.

## References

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

@[simp] theorem lusztigBar_simpleK (i : ι) :
    lusztigBar D hq hσ hσ₂ (simpleK D q i) = simpleKInv D q i := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem lusztigBar_simpleKInv (i : ι) :
    lusztigBar D hq hσ hσ₂ (simpleKInv D q i) = simpleK D q i := by
  simp [simpleK_def, simpleKInv_def]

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

/-- The inverse of Lusztig's bar is itself. -/
@[simp] theorem lusztigBar_symm :
    (lusztigBar D hq hσ hσ₂).symm = lusztigBar D hq hσ hσ₂ := by
  ext x
  apply (lusztigBar D hq hσ hσ₂).injective
  simp

/-- Lusztig's bar commutes with divided powers at every natural power of the parameter. -/
@[simp] theorem lusztigBar_quantumDividedPower (m : ℕ) (x : U) (n : ℕ) :
    lusztigBar D hq hσ hσ₂ (quantumDividedPower (q ^ m) x n) =
      quantumDividedPower (q ^ m) (lusztigBar D hq hσ hσ₂ x) n := by
  rw [σ.map_quantumDividedPower_of_map_smul _ (lusztigBar_smul D hq hσ hσ₂),
    map_pow, hσ, inv_pow, quantumDividedPower_inv]

/-- Lusztig's bar fixes every divided power of a Drinfeld–Jimbo raising generator. -/
theorem lusztigBar_quantumDividedPower_e (i : ι) (n : ℕ) :
    lusztigBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n := by
  simp

/-- Lusztig's bar fixes every divided power of a Drinfeld–Jimbo lowering generator. -/
theorem lusztigBar_quantumDividedPower_f (i : ι) (n : ℕ) :
    lusztigBar D hq hσ hσ₂ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n := by
  simp

/-- Lusztig's bar fixes the toral binomials `[K_y; c choose m]_u` at every parameter `u` which the
scalar involution inverts. -/
theorem lusztigBar_toralBinomial {u : K} (hu : σ u = u⁻¹) (y : Y) (c : ℤ) (m : ℕ) :
    lusztigBar D hq hσ hσ₂ (toralBinomial D q u y c m) = toralBinomial D q u y c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [toralBinomial_succ, map_mul, ih, lusztigBar_smul, map_sub, lusztigBar_smul, lusztigBar_smul,
      lusztigBar_k, lusztigBar_k, neg_neg, map_inv₀, map_sub, map_zpow₀, map_zpow₀, map_zpow₀,
      map_zpow₀, hu]
    -- both the numerator and the denominator of the last factor change sign
    simp only [inv_zpow', neg_neg, neg_sub]
    rw [← neg_sub (u ^ ((m : ℤ) + 1)), inv_neg, neg_smul, ← smul_neg, neg_sub]

/-- Lusztig's bar fixes the simple-coroot binomials `[Kᵢ; 0 choose m]`. -/
@[simp] theorem lusztigBar_simpleToralBinomial (i : ι) (m : ℕ) :
    lusztigBar D hq hσ hσ₂ (simpleToralBinomial D q i m) = simpleToralBinomial D q i m := by
  rw [simpleToralBinomial_def]
  exact lusztigBar_toralBinomial D hq hσ hσ₂ (by rw [map_pow, hσ, inv_pow]) _ _ _

/-- **Lusztig's bar commutes with the Chevalley involution** `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ`,
`K_y ↦ K_(-y)`. -/
theorem lusztigBar_chevalleyInvolution (x : U) :
    lusztigBar D hq hσ hσ₂ (chevalleyInvolution D q x) =
      chevalleyInvolution D q (lusztigBar D hq hσ hσ₂ x) := by
  induction x using QuantizedEnvelopingAlgebra.induction <;> simp_all

end TauCeti.QuantizedEnvelopingAlgebra
