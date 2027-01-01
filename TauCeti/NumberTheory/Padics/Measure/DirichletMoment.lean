/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Padic.Lift
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.Residue

/-!
# Residue-class moments of finite Dirichlet characters

Integrating against a character weighted measure can be written as a sum of the original
integral moments on each residue class. The finite sum is defined over arbitrary coefficient
semirings and, for bounded continuous coefficient maps, agrees with the weighted integral.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory **4** (2025), §5.1, pp. 139–141.
-/

public noncomputable section

open ContinuousMap PadicInt

namespace AbstractMeasure

variable {p n : ℕ} [Fact p.Prime]

/-- The `k`th moment of an integral measure weighted by a finite Dirichlet character, expressed
as a sum of the integral moments restricted to the individual residue classes. -/
def characterMoment {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    (χ : DirichletCharacter R (p ^ n)) (k : ℕ) : R :=
  ∑ a : ZMod (p ^ n), χ a * i (restrictResidue n a μ ((ContinuousMap.id ℤ_[p]) ^ k))

/-- Expand a weighted moment as a sum over residue classes. -/
theorem characterMoment_eq_sum {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    characterMoment i μ χ k =
      ∑ a : ZMod (p ^ n), χ a * i (restrictResidue n a μ ((ContinuousMap.id ℤ_[p]) ^ k)) :=
  (rfl)

/-- The residue-class sum is natural under coefficient maps, without topological assumptions. -/
theorem map_characterMoment {R S : Type*} [CommRing R] [CommRing S] (i : ℤ_[p] →+* R)
    (φ : R →+* S) (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    φ (characterMoment i μ χ k) = characterMoment (φ.comp i) μ (χ.ringHomComp φ) k := by
  simp only [characterMoment, map_sum, map_mul, MulChar.ringHomComp_apply, RingHom.comp_apply]

/-- An integral with a finite residue weight is the sum of the weighted integrals over
the residue classes. -/
theorem weight_extendCoefficients_apply_eq_sum {K : Type*} [NormedCommRing K] [CompleteSpace K]
    [IsUltrametricDist K] {B : ℝ} (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ B)
    (hcont : Continuous j) (μ : D(ℤ_[p], ℤ_[p])) (g : ZMod (p ^ n) → K)
    (f : C(ℤ_[p], ℤ_[p])) :
    weight ((equivFnOfDiscrete.symm g).comp ⟨toZModPow n, continuous_toZModPow n⟩)
        (extendCoefficients j hj μ) ((⟨j, hcont⟩ : C(ℤ_[p], K)).comp f) =
      ∑ a, g a * j (restrictResidue n a μ f) := by
  classical
  let q : C(ℤ_[p], ZMod (p ^ n)) := ⟨toZModPow n, continuous_toZModPow n⟩
  let i : C(ℤ_[p], K) := ⟨j, hcont⟩
  have htest : (equivFnOfDiscrete.symm g).comp q * i.comp f =
      ∑ a, g a • i.comp (q.fiberIndicator a * f) := by
    ext x
    simp [i, q, ite_mul, apply_ite j]
  simp only [weight_apply, htest, map_sum, map_smul,
    extendCoefficients_apply_comp, restrictResidue_apply, smul_eq_mul, i, q]

/-- The residue-class moment is the ordinary moment of the weighted coefficient extension. -/
theorem characterMoment_eq_weight_apply {K : Type*} [NormedCommRing K] [CompleteSpace K]
    [IsUltrametricDist K] {B : ℝ} (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ B)
    (hcont : Continuous j) (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter K (p ^ n)) (k : ℕ) :
    characterMoment j μ χ k =
      weight χ.primePowerCharacter (extendCoefficients j hj μ)
        ((⟨j, hcont⟩ : C(ℤ_[p], K)) ^ k) := by
  have hχ : (equivFnOfDiscrete.symm (χ : ZMod (p ^ n) → K)).comp
      ⟨toZModPow n, continuous_toZModPow n⟩ = χ.primePowerCharacter := by
    ext x
    simp
  have hpow : (⟨j, hcont⟩ : C(ℤ_[p], K)).comp (ContinuousMap.id ℤ_[p] ^ k) =
      (⟨j, hcont⟩ : C(ℤ_[p], K)) ^ k := by
    ext x
    simp
  rw [characterMoment_eq_sum, ← weight_extendCoefficients_apply_eq_sum j hj hcont, hχ, hpow]

end AbstractMeasure
