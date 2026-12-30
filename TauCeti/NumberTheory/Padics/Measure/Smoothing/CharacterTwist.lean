/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.NumberTheory.DirichletCharacter.PadicLift
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.Residue
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit
public import TauCeti.NumberTheory.Padics.Measure.Multiples

/-!
# Finite character twists of the smoothed Bernoulli measure

After bounded extension of coefficients, a character of `ZMod (p ^ n)` weights the smoothed
Bernoulli measure on `ℤ_[p]`. The tests for multiplicative characters use their zero extension
from the units of the residue ring. Tests for additive characters use a frequency in the same
residue ring. The residue-class expression for a twisted moment uses the original integral
measure on each residue class.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory **4** (2025), §5.1, pp. 139–141.
-/

public noncomputable section

open ContinuousMap PadicInt DirichletCharacter
open Units (padicSmoothedMeasure)
open scoped AbstractMeasure

namespace AddChar

variable {p n : ℕ} [Fact p.Prime] {M : Type*} [Monoid M] [TopologicalSpace M]

/-- Pull back a finite additive character along reduction modulo `p ^ n`. -/
def padicTest (e : AddChar (ZMod (p ^ n)) M) : C(ℤ_[p], M) :=
  ⟨fun x ↦ e (toZModPow n x), (continuous_of_discreteTopology (f := e)).comp
    (continuous_toZModPow n)⟩

@[simp]
theorem padicTest_apply (e : AddChar (ZMod (p ^ n)) M) (x : ℤ_[p]) :
    e.padicTest x = e (toZModPow n x) := (rfl)

@[simp]
theorem padicTest_one : (1 : AddChar (ZMod (p ^ n)) M).padicTest = 1 := by
  ext x
  simp

/-- Pulling an additive character back to a higher residue level gives the same test. -/
theorem padicTest_comp_castHom {m : ℕ} (h : m ≤ n) (e : AddChar (ZMod (p ^ m)) M) :
    (e.compAddMonoidHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom).padicTest =
      e.padicTest := by
  ext x
  simp [ZMod.castHom_apply, cast_toZModPow m n h]

end AddChar

namespace AbstractMeasure

variable {p n : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K]
variable {B : ℝ} (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ B)

/-- The smoothed Bernoulli measure weighted by the lifted Dirichlet character `χ`. -/
def twistedSmoothedMeasure (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ) : D(ℤ_[p], K) :=
  weight χ.primePowerCharacter (extendCoefficients j hj (padicSmoothedMeasure u))

/-- Integrating against the twisted measure inserts the lifted character into the test. -/
@[simp]
theorem twistedSmoothedMeasure_apply (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ)
    (f : C(ℤ_[p], K)) :
    twistedSmoothedMeasure j hj χ u f =
      extendCoefficients j hj (padicSmoothedMeasure u) (χ.primePowerCharacter * f) := by
  rw [twistedSmoothedMeasure, weight_apply]

@[simp]
theorem twistedSmoothedMeasure_one (χ : DirichletCharacter K (p ^ n)) :
    twistedSmoothedMeasure j hj χ (1 : ℤ_[p]ˣ) = 0 := by
  simp [twistedSmoothedMeasure]

@[simp]
theorem twistedSmoothedMeasure_zeroLevel (χ : DirichletCharacter K (p ^ 0)) (u : ℤ_[p]ˣ) :
    twistedSmoothedMeasure j hj χ u = extendCoefficients j hj (padicSmoothedMeasure u) := by
  simp [twistedSmoothedMeasure]

/-- The positive-level principal twist is the ambient unit restriction. -/
@[simp]
theorem twistedSmoothedMeasure_principal [NeZero n] (u : ℤ_[p]ˣ) :
    twistedSmoothedMeasure j hj (1 : DirichletCharacter K (p ^ n)) u =
      unitRestriction (extendCoefficients j hj (padicSmoothedMeasure u)) := by
  have hχ : (1 : DirichletCharacter K (p ^ n)).primePowerCharacter =
      1 - pMultiplesIndicator p K := by
    ext x
    by_cases hx : IsUnit x
    · have hnd : ¬(p : ℤ_[p]) ∣ x := fun hd ↦ (PadicInt.not_isUnit_iff_dvd.mpr hd) hx
      simp [primePowerCharacter_one_of_isUnit hx, pMultiplesIndicator_eq_zero hnd]
    · simp [primePowerCharacter_eq_zero_of_not_isUnit _ hx,
        pMultiplesIndicator_eq_one (PadicInt.not_isUnit_iff_dvd.mp hx)]
  rw [twistedSmoothedMeasure, unitRestriction_eq_weight, hχ]

/-- Applying a second character weight gives the twist by the product of the two characters. -/
theorem twistedSmoothedMeasure_mul (χ ψ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ) :
    twistedSmoothedMeasure j hj (χ * ψ) u =
      weight χ.primePowerCharacter (twistedSmoothedMeasure j hj ψ u) := by
  simp only [twistedSmoothedMeasure, DirichletCharacter.primePowerCharacter_mul, weight_mul]

/-- At positive level, twisting back by the inverse character recovers the unit restriction. -/
@[simp]
theorem weight_inv_twistedSmoothedMeasure [NeZero n] (χ : DirichletCharacter K (p ^ n))
    (u : ℤ_[p]ˣ) :
    weight (χ⁻¹).primePowerCharacter (twistedSmoothedMeasure j hj χ u) =
      unitRestriction (extendCoefficients j hj (padicSmoothedMeasure u)) := by
  rw [← twistedSmoothedMeasure_mul, inv_mul_cancel, twistedSmoothedMeasure_principal]

/-- Twisting by a character of positive `p`-power level is invariant under raising that level. -/
@[simp]
theorem twistedSmoothedMeasure_changeLevel {m : ℕ} [NeZero m] (h : m ≤ n)
    (χ : DirichletCharacter K (p ^ m)) (u : ℤ_[p]ˣ) :
    twistedSmoothedMeasure j hj (χ.changeLevel (pow_dvd_pow p h)) u =
      twistedSmoothedMeasure j hj χ u := by
  simp only [twistedSmoothedMeasure, DirichletCharacter.primePowerCharacter_changeLevel h]

section CoefficientMap

variable {L : Type*} [NormedCommRing L] [CompleteSpace L] [IsUltrametricDist L]
variable (φ : K →+* L) (hφ : Continuous φ) {B' : ℝ} (hφj : ∀ a, ‖φ (j a)‖ ≤ B')

/-- Applying a continuous coefficient map to a twisted integral transports both character and
test. The composite coefficient map only needs a uniform bound on `ℤ_[p]`. -/
theorem map_twistedSmoothedMeasure_apply (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ)
    (f : C(ℤ_[p], K)) :
    φ (twistedSmoothedMeasure j hj χ u f) =
      twistedSmoothedMeasure (φ.comp j) hφj (χ.ringHomComp φ) u
        ((⟨φ, hφ⟩ : C(K, L)).comp f) := by
  rw [twistedSmoothedMeasure_apply, twistedSmoothedMeasure_apply,
    map_extendCoefficients_apply j _ hj φ hφ hφj, primePowerCharacter_ringHomComp χ φ hφ]
  congr 1
  ext x
  simp

end CoefficientMap

/-- Weight the extended smoothing measure by the additive character `e` at frequency `c`. -/
def additiveTwistedSmoothedMeasure (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n))
    (u : ℤ_[p]ˣ) : D(ℤ_[p], K) :=
  weight (e.mulShift c).padicTest (extendCoefficients j hj (padicSmoothedMeasure u))

/-- Evaluation of the additive twist on an arbitrary continuous test. -/
theorem additiveTwistedSmoothedMeasure_apply (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n))
    (u : ℤ_[p]ˣ) (f : C(ℤ_[p], K)) :
    additiveTwistedSmoothedMeasure j hj e c u f =
      extendCoefficients j hj (padicSmoothedMeasure u) ((e.mulShift c).padicTest * f) := by
  rw [additiveTwistedSmoothedMeasure, weight_apply]

@[simp]
theorem additiveTwistedSmoothedMeasure_one (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n)) :
    additiveTwistedSmoothedMeasure j hj e c (1 : ℤ_[p]ˣ) = 0 := by
  simp [additiveTwistedSmoothedMeasure]

@[simp]
theorem additiveTwistedSmoothedMeasure_zero_frequency (e : AddChar (ZMod (p ^ n)) K)
    (u : ℤ_[p]ˣ) :
    additiveTwistedSmoothedMeasure j hj e 0 u =
      extendCoefficients j hj (padicSmoothedMeasure u) := by
  simp [additiveTwistedSmoothedMeasure]

@[simp]
theorem additiveTwistedSmoothedMeasure_trivial (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    additiveTwistedSmoothedMeasure j hj 1 c u =
      extendCoefficients j hj (padicSmoothedMeasure u) := by
  have h : ((1 : AddChar (ZMod (p ^ n)) K).mulShift c).padicTest = 1 := by ext x; simp
  rw [additiveTwistedSmoothedMeasure, h, weight_one]

/-- Raising the residue level of an additive character reduces its frequency to the old level. -/
theorem additiveTwistedSmoothedMeasure_changeLevel {m : ℕ} (h : m ≤ n)
    (e : AddChar (ZMod (p ^ m)) K) (c : ZMod (p ^ n)) (u : ℤ_[p]ˣ) :
    additiveTwistedSmoothedMeasure j hj
        (e.compAddMonoidHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom) c u =
      additiveTwistedSmoothedMeasure j hj e (ZMod.cast c) u := by
  let r := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
  have hr (a : ZMod (p ^ n)) : r.toAddMonoidHom a = r a := rfl
  have hc : r c = ZMod.cast c := rfl
  have hshift : (e.compAddMonoidHom r.toAddMonoidHom).mulShift c =
      (e.mulShift (ZMod.cast c)).compAddMonoidHom r.toAddMonoidHom := by
    ext x
    simp only [AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply, hr, map_mul]
    rw [hc]
  have htest := congrArg AddChar.padicTest hshift
  rw [AddChar.padicTest_comp_castHom h] at htest
  simp only [additiveTwistedSmoothedMeasure, ← htest, r]

/-- Coefficient transport of an additive twist also transports its finite additive character. -/
theorem map_additiveTwistedSmoothedMeasure_apply {L : Type*} [NormedCommRing L] [CompleteSpace L]
    [IsUltrametricDist L] (φ : K →+* L) (hφ : Continuous φ) {B' : ℝ}
    (hφj : ∀ a, ‖φ (j a)‖ ≤ B') (e : AddChar (ZMod (p ^ n)) K) (c : ZMod (p ^ n))
    (u : ℤ_[p]ˣ) (f : C(ℤ_[p], K)) :
    φ (additiveTwistedSmoothedMeasure j hj e c u f) =
      additiveTwistedSmoothedMeasure (φ.comp j) hφj (φ.toMonoidHom.compAddChar e) c u
        ((⟨φ, hφ⟩ : C(K, L)).comp f) := by
  rw [additiveTwistedSmoothedMeasure_apply, additiveTwistedSmoothedMeasure_apply,
    map_extendCoefficients_apply j _ hj φ hφ hφj]
  congr 1
  ext x
  simp [MonoidHom.coe_compAddChar]

/-- The `k`th moment of an integral measure weighted by a finite Dirichlet character, expressed
as a sum of the integral moments restricted to the individual residue classes. -/
def characterMoment {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    (χ : DirichletCharacter R (p ^ n)) (k : ℕ) : R :=
  ∑ a : ZMod (p ^ n), χ a * i (restrictResidue n a μ ((ContinuousMap.id ℤ_[p]) ^ k))

/-- The residue-class sum is natural under coefficient maps, without topological assumptions. -/
theorem map_characterMoment {R S : Type*} [CommRing R] [CommRing S] (i : ℤ_[p] →+* R)
    (φ : R →+* S) (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    φ (characterMoment i μ χ k) = characterMoment (φ.comp i) μ (χ.ringHomComp φ) k := by
  simp only [characterMoment, map_sum, map_mul, MulChar.ringHomComp_apply, RingHom.comp_apply]

/-- The residue-class moment is the ordinary moment of the weighted coefficient extension. -/
theorem characterMoment_eq_weight_apply (hcont : Continuous j) (μ : D(ℤ_[p], ℤ_[p]))
    (χ : DirichletCharacter K (p ^ n)) (k : ℕ) :
    characterMoment j μ χ k =
      weight χ.primePowerCharacter (extendCoefficients j hj μ)
        ((⟨j, hcont⟩ : C(ℤ_[p], K)) ^ k) := by
  classical
  let q : C(ℤ_[p], ZMod (p ^ n)) := ⟨toZModPow n, continuous_toZModPow n⟩
  let f : C(ℤ_[p], ℤ_[p]) := (ContinuousMap.id ℤ_[p]) ^ k
  let i : C(ℤ_[p], K) := ⟨j, hcont⟩
  have htest : χ.primePowerCharacter * i ^ k =
      ∑ a, χ a • i.comp (q.fiberIndicator a * f) := by
    ext x
    simp [i, f, q, ite_mul, apply_ite j]
  simp only [characterMoment, weight_apply, htest, map_sum, map_smul,
    extendCoefficients_apply_comp, restrictResidue_apply, smul_eq_mul, i, q, f]

/-- The ordinary moment of the twisted smoothing measure is the corresponding residue sum. -/
theorem twistedSmoothedMeasure_apply_pow (hcont : Continuous j)
    (χ : DirichletCharacter K (p ^ n)) (u : ℤ_[p]ˣ) (k : ℕ) :
    twistedSmoothedMeasure j hj χ u ((⟨j, hcont⟩ : C(ℤ_[p], K)) ^ k) =
      characterMoment j (padicSmoothedMeasure u) χ k :=
  (characterMoment_eq_weight_apply j hj hcont _ χ k).symm

end AbstractMeasure
