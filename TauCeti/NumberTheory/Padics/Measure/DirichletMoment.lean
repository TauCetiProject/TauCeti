/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Padic.Lift
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Weight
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

/-- At modulus one the character moment is the ordinary moment. -/
@[simp]
theorem characterMoment_zeroLevel {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ 0)) (k : ℕ) :
    characterMoment i μ χ k = i (μ (ContinuousMap.id ℤ_[p] ^ k)) := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [characterMoment_eq_sum, Fintype.sum_subsingleton _ 1, restrictResidue_zero_depth,
    map_one, one_mul]

/-- Character moments respect addition of integral measures. -/
@[simp]
theorem characterMoment_add {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (μ ν : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    characterMoment i (μ + ν) χ k = characterMoment i μ χ k + characterMoment i ν χ k := by
  simp only [characterMoment_eq_sum, map_add, _root_.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scaling an integral measure scales its character moment by the image of the scalar. -/
@[simp]
theorem characterMoment_smul {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (c : ℤ_[p]) (μ : D(ℤ_[p], ℤ_[p])) (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    characterMoment i (c • μ) χ k = i c * characterMoment i μ χ k := by
  simp only [characterMoment_eq_sum, map_smul, _root_.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- The zero measure has zero character moment. -/
@[simp]
theorem characterMoment_zero {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (χ : DirichletCharacter R (p ^ n)) (k : ℕ) :
    characterMoment i 0 χ k = 0 := by
  simp only [characterMoment_eq_sum, map_zero, ← coe_toCLMEquiv,
    _root_.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Refining the residue level of a positive-level character preserves its moments. -/
@[simp]
theorem characterMoment_changeLevel {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (μ : D(ℤ_[p], ℤ_[p])) {m : ℕ} [NeZero m] (h : m ≤ n)
    (χ : DirichletCharacter R (p ^ m)) (k : ℕ) :
    characterMoment i μ (χ.changeLevel (pow_dvd_pow p h)) k = characterMoment i μ χ k := by
  classical
  let q := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
  let f := ContinuousMap.id ℤ_[p] ^ k
  simp only [characterMoment_eq_sum, χ.changeLevel_apply_castHom h]
  calc
    ∑ b, χ (q b) * i (restrictResidue n b μ f) =
        ∑ a, ∑ b ∈ Finset.univ.filter (fun b ↦ q b = a),
          χ (q b) * i (restrictResidue n b μ f) := by
      exact (Finset.sum_fiberwise Finset.univ q _).symm
    _ = ∑ a, χ a * i (restrictResidue m a μ f) := by
      apply Finset.sum_congr rfl
      intro a _
      have href : restrictResidue m a μ f =
          ∑ b ∈ Finset.univ.filter (fun b ↦ q b = a), restrictResidue n b μ f := by
        simpa only [← coe_toCLMEquiv, map_sum, _root_.sum_apply] using
          congrArg (fun ν : D(ℤ_[p], ℤ_[p]) ↦ ν f) (restrictResidue_refinement h a μ)
      rw [href, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]

/-- The positive-level principal character computes the ordinary moment on the units. -/
@[simp]
theorem characterMoment_principal {R : Type*} [CommSemiring R] (i : ℤ_[p] →+* R)
    (μ : D(ℤ_[p], ℤ_[p])) [NeZero n] (k : ℕ) :
    characterMoment i μ (1 : DirichletCharacter R (p ^ n)) k =
      i (unitRestriction μ (ContinuousMap.id ℤ_[p] ^ k)) := by
  classical
  let χ : DirichletCharacter ℤ_[p] (p ^ n) := 1
  let q : C(ℤ_[p], ZMod (p ^ n)) := ⟨toZModPow n, continuous_toZModPow n⟩
  let f := ContinuousMap.id ℤ_[p] ^ k
  have hχ (a : ZMod (p ^ n)) : i (χ a) = (1 : DirichletCharacter R (p ^ n)) a := by
    by_cases ha : IsUnit a
    · simp [χ, MulChar.one_apply ha]
    · simp [χ, MulChar.map_nonunit _ ha]
  have htest : ∑ a, χ a • (q.fiberIndicator a * f) = χ.primePowerCharacter * f := by
    ext x
    simp [q, ite_mul, mul_ite, mul_comm, smul_eq_mul]
  rw [characterMoment_eq_sum, unitRestriction_apply,
    ← DirichletCharacter.primePowerCharacter_principal_positiveLevel (n := n)]
  simp only [← hχ, ← map_mul, ← map_sum, restrictResidue_apply]
  congr 1
  simpa only [map_sum, map_smul, smul_eq_mul, q, f] using congrArg μ htest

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
  simpa only [characterMoment_eq_sum, hχ, hpow, restrictResidue_apply, weight_apply] using
    (weight_extendCoefficients_apply_eq_sum j μ hj hcont
      ⟨toZModPow n, continuous_toZModPow n⟩ χ (ContinuousMap.id ℤ_[p] ^ k)).symm

end AbstractMeasure
