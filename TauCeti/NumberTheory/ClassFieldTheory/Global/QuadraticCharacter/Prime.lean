/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.Algebra.Ring.Int.Units
/-! # Frobenius signs in a quadratic extension of number fields

At an unramified prime every uniformizer has sign 1 or −1 according as the residue degree
is 1 or 2. Outside any finite set containing the ramified primes these values determine
the quadratic character composed with the ideal Artin map on fractional ideals prime to the set. -/
public section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open GlobalNumberFields Algebra.IsQuadraticExtension
variable {K : Type} (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
open scoped nonZeroDivisors
variable (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
  [Algebra.IsUnramifiedAt (𝓞 K) Q]
/-- At an unramified place every uniformizer has the sign of the prime idele class. -/
theorem finiteNormCharacter_eq_quadraticIdeleClassCharacter_primeIdeleClass_of_isUniformizer
    (hv : haveI := NumberField.of_module_finite K L
          v ∉ Chebotarev.ramifiedPrimes K L) {π : (v.adicCompletion K)ˣ}
    (hπ : IsUniformizer (v.adicCompletion K) π) :
    finiteNormCharacter K L v π = quadraticIdeleClassCharacter K L (primeIdeleClass K v) := by
  obtain ⟨ρ, hρ, he⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [he, quadraticIdeleClassCharacter_ofAdicCompletion, ← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact finiteNormCharacter_eq_one_of_notMem_ramifiedPrimes_of_mem_unitFiltration_zero K L v hv
    (mul_inv_mem_unitFiltration_zero ((isUniformizer_def π).mp hπ) ((isUniformizer_def ρ).mp hρ))
/-- At an unramified prime the idele sign is the quadratic sign of arithmetic Frobenius. -/
theorem quadraticIdeleClassCharacter_primeIdeleClass_eq_of_isArithFrobAt
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    quadraticIdeleClassCharacter K L (primeIdeleClass K v) = quadraticCharacter K L σ := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_intermediateField_algEquiv K L
  have := NumberField.of_module_finite K E
  let f := (RingOfIntegers.mapAlgEquiv e).symm
  let P := Q.comap (f : 𝓞 E →+* 𝓞 L)
  have : P.LiesOver v.asIdeal :=
    Ideal.comap_liesOver (p := v.asIdeal) (Q := Q) (f : 𝓞 E →ₐ[𝓞 K] 𝓞 L)
  have : Algebra.IsUnramifiedAt (𝓞 K) P :=
    (f.isUnramifiedAt_iff_of_eq_comap (q := Q) rfl).mpr inferInstance
  rw [e.quadraticIdeleClassCharacter_eq,
    quadraticIdeleClassCharacter_eq_quadraticSign_globalArtinMap K E IsSepClosed.lift,
    globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt E _ v P (e.isArithFrobAt_autCongr hσ),
    toMul_ofMul, quadraticSign_of, ← Int.units_eq_one_iff_eq_one_iff_eq,
    quadraticCharacter_eq_one_iff, quadraticCharacter_eq_one_iff, EmbeddingLike.map_eq_one_iff]
/-- At an unramified prime the sign has order equal to the residue degree. -/
theorem orderOf_quadraticIdeleClassCharacter_primeIdeleClass :
    orderOf (quadraticIdeleClassCharacter K L (primeIdeleClass K v)) = Q.inertiaDeg (𝓞 K) := by
  have := NumberField.of_module_finite K L
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [quadraticIdeleClassCharacter_primeIdeleClass_eq_of_isArithFrobAt L v Q hσ,
    orderOf_injective _ (quadraticCharacter_injective K L),
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]
/-- At an unramified prime the sign is 1 exactly for residue degree 1 (split). -/
theorem quadraticIdeleClassCharacter_primeIdeleClass_eq_one_iff_inertiaDeg_eq_one :
    quadraticIdeleClassCharacter K L (primeIdeleClass K v) = 1 ↔ Q.inertiaDeg (𝓞 K) = 1 := by
  rw [← orderOf_quadraticIdeleClassCharacter_primeIdeleClass L v Q, orderOf_eq_one_iff]
/-- At an unramified prime the sign is −1 exactly for residue degree 2 (inert). -/
theorem quadraticIdeleClassCharacter_primeIdeleClass_eq_neg_one_iff_inertiaDeg_eq_two :
    quadraticIdeleClassCharacter K L (primeIdeleClass K v) = -1 ↔ Q.inertiaDeg (𝓞 K) = 2 := by
  rw [← orderOf_quadraticIdeleClassCharacter_primeIdeleClass L v Q]
  rcases Int.units_eq_one_or (quadraticIdeleClassCharacter K L (primeIdeleClass K v)) with h | h <;>
    simp [h]

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)
/-- If `S` contains the ramified primes and `I` represents a prime `v` outside `S`, the sign
of its prime idele class is the quadratic character of `artinHomAway` evaluated at `I`. -/
theorem quadraticIdeleClassCharacter_primeIdeleClass_eq_quadraticCharacter_artinHomAway
    (v : HeightOneSpectrum (𝓞 K)) (I : NumberFieldArithmetic.idealsAway K S)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    haveI := NumberField.of_module_finite K L
    quadraticIdeleClassCharacter K L (primeIdeleClass K v) = quadraticCharacter K L
      (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur I) := by
  have := NumberField.of_module_finite K L
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have hv := NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  have := hur v hv Q
  rw [NumberFieldArithmetic.artinHomAway_apply_eq_artinElementAway _ S hur I v hI]
  exact quadraticIdeleClassCharacter_primeIdeleClass_eq_of_isArithFrobAt L v Q
    (NumberFieldArithmetic.isArithFrobAt_artinElementAway _ S hur hv Q)
/-- A homomorphism on fractional ideals prime to a finite set `S` containing the ramified
primes equals the quadratic character composed with `artinHomAway` if it takes each prime
outside `S` to the quadratic idele class character of its prime idele class. -/
theorem eq_quadraticCharacter_comp_artinHomAway_of_quadraticIdeleClassCharacter_primeIdeleClass
    (φ : NumberFieldArithmetic.idealsAway K S →* ℤˣ)
    (hφ : ∀ (I : NumberFieldArithmetic.idealsAway K S) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      φ I = quadraticIdeleClassCharacter K L (primeIdeleClass K v)) :
    haveI := NumberField.of_module_finite K L
    φ = (quadraticCharacter K L).comp
      (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur) := by
  refine NumberFieldArithmetic.idealsAway_hom_ext fun I v hv hI ↦ ?_
  rw [hφ I v hv hI, MonoidHom.comp_apply,
    quadraticIdeleClassCharacter_primeIdeleClass_eq_quadraticCharacter_artinHomAway L S hur v I hI]
end TauCeti.ClassFieldTheory
