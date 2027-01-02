/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Padic.Lift
public import TauCeti.NumberTheory.Padics.AddChar.PrimePower
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Weight
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit

/-!
# Finite character twists of the smoothed Bernoulli measure

After bounded extension of coefficients, a character of `ZMod (p ^ n)` weights the smoothed
Bernoulli measure on `ℤ_[p]`. The tests for multiplicative characters use their zero extension
from the units of the residue ring. Tests for additive characters use a frequency in the same
residue ring.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory **4** (2025), §5.1, pp. 139–141.
-/

public noncomputable section

open AbstractMeasure
open Units (padicSmoothedMeasure)

variable {p n : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K]
variable {B : ℝ} {j : ℤ_[p] →+* K} (hj : ∀ a, ‖j a‖ ≤ B)

namespace DirichletCharacter

/-- The smoothed Bernoulli measure weighted by the lifted Dirichlet character `χ`. -/
def twistedSmoothedMeasure (χ : DirichletCharacter K (p ^ n)) (hj : ∀ a, ‖j a‖ ≤ B)
    (u : ℤ_[p]ˣ) : D(ℤ_[p], K) :=
  weight χ.primePowerCharacter (extendCoefficients j hj (padicSmoothedMeasure u))

/-- The multiplicative twist is the character weight of the extended smoothing measure. -/
theorem twistedSmoothedMeasure_eq_weight (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ) :
    χ.twistedSmoothedMeasure hj u =
      weight χ.primePowerCharacter (extendCoefficients j hj (padicSmoothedMeasure u)) :=
  (rfl)

/-- Integrating against the twisted measure inserts the lifted character into the test. -/
@[simp]
theorem twistedSmoothedMeasure_apply (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ)
    (f : C(ℤ_[p], K)) :
    χ.twistedSmoothedMeasure hj u f =
      extendCoefficients j hj (padicSmoothedMeasure u) (χ.primePowerCharacter * f) := by
  rw [twistedSmoothedMeasure_eq_weight, weight_apply]

@[simp]
theorem twistedSmoothedMeasure_one (χ : DirichletCharacter K (p ^ n)) :
    χ.twistedSmoothedMeasure hj (1 : ℤ_[p]ˣ) = 0 := by
  simp [twistedSmoothedMeasure]

@[simp]
theorem twistedSmoothedMeasure_zeroLevel (χ : DirichletCharacter K (p ^ 0)) (u : ℤ_[p]ˣ) :
    χ.twistedSmoothedMeasure hj u = extendCoefficients j hj (padicSmoothedMeasure u) := by
  simp [twistedSmoothedMeasure]

/-- The positive-level principal twist is the ambient unit restriction. -/
@[simp]
theorem twistedSmoothedMeasure_principal [NeZero n] (u : ℤ_[p]ˣ) :
    (1 : DirichletCharacter K (p ^ n)).twistedSmoothedMeasure hj u =
      unitRestriction (extendCoefficients j hj (padicSmoothedMeasure u)) := by
  rw [twistedSmoothedMeasure_eq_weight, weight_primePowerCharacter_principal]

/-- Applying a second character weight gives the twist by the product of the two characters. -/
theorem twistedSmoothedMeasure_mul (χ ψ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ) :
    (χ * ψ).twistedSmoothedMeasure hj u =
      weight χ.primePowerCharacter (ψ.twistedSmoothedMeasure hj u) := by
  simp only [twistedSmoothedMeasure, DirichletCharacter.primePowerCharacter_mul, weight_mul]

/-- At positive level, twisting back by the inverse character recovers the unit restriction. -/
@[simp]
theorem weight_inv_twistedSmoothedMeasure [NeZero n] (χ : DirichletCharacter K (p ^ n))
    (u : ℤ_[p]ˣ) :
    weight (χ⁻¹).primePowerCharacter (χ.twistedSmoothedMeasure hj u) =
      unitRestriction (extendCoefficients j hj (padicSmoothedMeasure u)) := by
  rw [twistedSmoothedMeasure_eq_weight, weight_inv_primePowerCharacter]

/-- Twisting by a character of positive `p`-power level is invariant under raising that level. -/
@[simp]
theorem twistedSmoothedMeasure_changeLevel {m : ℕ} [NeZero m] (h : m ≤ n)
    (χ : DirichletCharacter K (p ^ m)) (u : ℤ_[p]ˣ) :
    (χ.changeLevel (pow_dvd_pow p h)).twistedSmoothedMeasure hj u =
      χ.twistedSmoothedMeasure hj u := by
  simp only [twistedSmoothedMeasure, DirichletCharacter.primePowerCharacter_changeLevel h]

section CoefficientMap

variable {L : Type*} [NormedCommRing L] [CompleteSpace L] [IsUltrametricDist L]
variable (φ : K →+* L) (hφ : Continuous φ) {B' : ℝ} (hφj : ∀ a, ‖φ (j a)‖ ≤ B')

/-- Applying a continuous coefficient map to a twisted integral transports both character and
test. The composite coefficient map only needs a uniform bound on `ℤ_[p]`. -/
theorem map_twistedSmoothedMeasure_apply (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ)
    (f : C(ℤ_[p], K)) :
    φ (χ.twistedSmoothedMeasure hj u f) =
      twistedSmoothedMeasure (χ.ringHomComp φ) (j := φ.comp j) hφj u
        ((⟨φ, hφ⟩ : C(K, L)).comp f) := by
  rw [twistedSmoothedMeasure_eq_weight, twistedSmoothedMeasure_eq_weight,
    map_weight_extendCoefficients_apply j _ hj φ hφ hφj, primePowerCharacter_ringHomComp χ φ hφ]

end CoefficientMap

end DirichletCharacter

namespace AddChar

/-- Weight the extended smoothing measure by the additive character `e` at frequency `c`. -/
def additiveTwistedSmoothedMeasure (e : AddChar (ZMod (p ^ n)) K) (hj : ∀ a, ‖j a‖ ≤ B)
    (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) : D(ℤ_[p], K) :=
  weight (e.mulShift c).primePowerAddChar (extendCoefficients j hj (padicSmoothedMeasure u))

/-- The additive twist is the shifted character weight of the extended smoothing measure. -/
theorem additiveTwistedSmoothedMeasure_eq_weight (e : AddChar (ZMod (p ^ n)) K)
    (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    e.additiveTwistedSmoothedMeasure hj c u =
      weight (e.mulShift c).primePowerAddChar (extendCoefficients j hj (padicSmoothedMeasure u)) :=
  (rfl)

/-- Evaluation of the additive twist on an arbitrary continuous test. -/
@[simp]
theorem additiveTwistedSmoothedMeasure_apply (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n))
    (u : ℤ_[p]ˣ) (f : C(ℤ_[p], K)) :
    e.additiveTwistedSmoothedMeasure hj c u f =
      extendCoefficients j hj (padicSmoothedMeasure u) ((e.mulShift c).primePowerAddChar * f) := by
  rw [additiveTwistedSmoothedMeasure_eq_weight, weight_apply]

@[simp]
theorem additiveTwistedSmoothedMeasure_one (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n)) :
    e.additiveTwistedSmoothedMeasure hj c (1 : ℤ_[p]ˣ) = 0 := by
  simp [additiveTwistedSmoothedMeasure]

@[simp]
theorem additiveTwistedSmoothedMeasure_zero_frequency (e : AddChar (ZMod (p ^ n)) K)
    (u : ℤ_[p]ˣ) :
    e.additiveTwistedSmoothedMeasure hj 0 u =
      extendCoefficients j hj (padicSmoothedMeasure u) := by
  simp [additiveTwistedSmoothedMeasure]

@[simp]
theorem additiveTwistedSmoothedMeasure_trivial (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    (1 : AddChar (ZMod (p ^ n)) K).additiveTwistedSmoothedMeasure hj c u =
      extendCoefficients j hj (padicSmoothedMeasure u) := by
  have h : ((1 : AddChar (ZMod (p ^ n)) K).mulShift c).primePowerAddChar = 1 := by ext x; simp
  rw [additiveTwistedSmoothedMeasure, h, weight_one]

/-- Adding frequencies amounts to applying their two character weights successively. -/
theorem additiveTwistedSmoothedMeasure_add (e : AddChar (ZMod (p ^ n)) K)
    (c d : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    e.additiveTwistedSmoothedMeasure hj (c + d) u =
      weight (e.mulShift c).primePowerAddChar (e.additiveTwistedSmoothedMeasure hj d u) := by
  simp only [additiveTwistedSmoothedMeasure_eq_weight, ← mulShift_mul e c d,
    primePowerAddChar_mul, weight_mul]

/-- Raising the residue level of an additive character reduces its frequency to the old level. -/
@[simp]
theorem additiveTwistedSmoothedMeasure_changeLevel {m : ℕ} (h : m ≤ n)
    (e : AddChar (ZMod (p ^ m)) K) (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    additiveTwistedSmoothedMeasure
        (e.compAddMonoidHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) :
          ZMod (p ^ n) →+ ZMod (p ^ m))) hj c u =
      e.additiveTwistedSmoothedMeasure hj (ZMod.cast c) u := by
  simp only [additiveTwistedSmoothedMeasure_eq_weight, primePowerAddChar_mulShift_comp_castHom h]

/-- Coefficient transport of an additive twist also transports its finite additive character. -/
theorem map_additiveTwistedSmoothedMeasure_apply {L : Type*} [NormedCommRing L] [CompleteSpace L]
    [IsUltrametricDist L] (φ : K →+* L) (hφ : Continuous φ) {B' : ℝ}
    (hφj : ∀ a, ‖φ (j a)‖ ≤ B') (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n))
    (u : ℤ_[p]ˣ) (f : C(ℤ_[p], K)) :
    φ (e.additiveTwistedSmoothedMeasure hj c u f) =
      (φ.toMonoidHom.compAddChar e).additiveTwistedSmoothedMeasure (j := φ.comp j) hφj c u
        ((⟨φ, hφ⟩ : C(K, L)).comp f) := by
  have hshift : φ.toMonoidHom.compAddChar (e.mulShift c) =
      (φ.toMonoidHom.compAddChar e).mulShift c := by
    ext x
    simp [MonoidHom.coe_compAddChar]
  rw [additiveTwistedSmoothedMeasure_eq_weight, additiveTwistedSmoothedMeasure_eq_weight,
    map_weight_extendCoefficients_apply j _ hj φ hφ hφj, ← hshift]
  have hcont : Continuous φ.toMonoidHom := by
    simpa only [RingHom.coe_toMonoidHom] using hφ
  have hmap : (⟨φ.toMonoidHom, hcont⟩ : C(K, L)) = ⟨φ, hφ⟩ := by
    ext x
    simp only [ContinuousMap.coe_mk, RingHom.coe_toMonoidHom]
  rw [(e.mulShift c).primePowerAddChar_compAddChar φ.toMonoidHom hcont, hmap]

end AddChar
