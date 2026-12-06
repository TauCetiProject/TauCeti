/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.BauerComparison
public import TauCeti.NumberTheory.NumberField.GeneratedFieldSplitting
public import TauCeti.NumberTheory.ComplexMultiplication.IdealClassBridge
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.RationalPrimeSplitting

/-!
# The first ring class field inclusion from the prime modular equation

## Provenance

Cox, Theorem 11.1(ii), pp. 237–238. The splitting argument is adapted from
Xiangmiao Yin's [proof](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L97-L208).
-/

public section

open Polynomial NumberField Filter Module
open scoped NumberField
open TauCeti.ModularForm TauCeti.GlobalNumberFields UpperHalfPlane

namespace TauCeti.ClassFieldTheory

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K]
variable (O : NumberFieldOrder K)

/-- For any compatible embedding of the ring class field in ℂ, the prime diagonal
specialization and its Frobenius reduction imply the first inclusion of Cox 11.1(ii). -/
theorem generatedField_jInvariant_le_ringClassField_of_prime_diagonal
    (hK : finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal K.val.toRingHom)
    (I : O.nonzeroFractionalIdeals) (e : ringClassField O →ₐ[K] ℂ)
    (hdiag : ∀ (p : ℕ) [Fact p.Prime], ∃ D : ℤ[X],
      (∀ τ : ℍ, aeval (j τ) D = (cyclicIsogenyPolynomial p j τ).eval (j τ)) ∧
      (∀ (F : Type) [Field F] [CharP F p] (z : F), aeval z D = 0 → z ^ p = z)) :
    generatedField K (O.jInvariant hK hσ I) ≤ (e.restrictScalars ℚ).fieldRange := by
  let x := O.jInvariant hK hσ I
  let M := generatedField K x
  let f := e.restrictScalars ℚ
  have hint := NumberFieldOrder.isIntegral_jInvariant hK hσ I
  have : NumberField M := generatedField_numberField K x hint
  have : FiniteDimensional ℚ f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField f.fieldRange := {}
  have := isGalois_ringClassField_of_finrank_eq_two O hK
  have := IsGalois.of_algEquiv f.equivFieldRange
  apply IntermediateField.le_of_eventually_rational_split M f.fieldRange
  filter_upwards [eventually_split_generatedField_of_pow_eq K x hint,
    eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm O hK]
    with p hgen hnorm hp hsplit
  have : Fact p.Prime := ⟨hp⟩
  have hs := (IntermediateField.split_fieldRange_iff f p).mp hsplit
  obtain ⟨a, ha, hn⟩ := (hnorm hp).mp hs
  have : FaithfulSMul (𝓞 K) (𝓞 (ringClassField O)) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 (ringClassField O))).mpr
      (RingOfIntegers.algebraMap.injective K (ringClassField O))
  apply hgen hp
  · rw [← RingOfIntegers.rank]
    exact Ideal.ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 (ringClassField O))
      (Ideal.span {(p : ℤ)}) (by rwa [RingOfIntegers.rank])
  obtain ⟨D, hD, hFr⟩ := hdiag p
  obtain ⟨τ, hj, hroot⟩ :=
    NumberFieldOrder.exists_isRoot_cyclicIsogenyPolynomial_of_norm hK hσ I hp.squarefree ha hn
  have hxD : aeval x D = 0 := by simpa only [x, hj, hD, Polynomial.IsRoot.def] using hroot
  intro P hP z hz
  have := hP.1
  have := hP.2
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  have := residue_charP hp P hP
  let : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  apply hFr
  have hzD : aeval z D = 0 := by
    let g := (M.val.restrictScalars ℤ).comp (Algebra.ofId (𝓞 M) M |>.restrictScalars ℤ)
    apply (show Function.Injective g from fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    change aeval ((z : M) : ℂ) D = 0
    rwa [hz]
  let r := (Ideal.Quotient.mk P).toIntAlgHom
  change aeval (r z) D = 0
  rw [Polynomial.aeval_algHom_apply, hzD, map_zero]

end TauCeti.ClassFieldTheory
