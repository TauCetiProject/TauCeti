/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Bauer.RationalPrimes
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.RationalPrimeSplitting
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.IndexEquation
public import TauCeti.NumberTheory.ComplexMultiplication.IdealClass.Picard
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Kronecker
public import TauCeti.NumberTheory.NumberField.GeneratedField.Splitting

/-!
# Ideal class invariants in the embedded ring class field

Let `O` be an order in an imaginary quadratic field `K`. For every nonzero fractional ideal
`I` of `O`, the field `K(j(I))` lies in the image of the ring class field under each
`K`-algebra embedding into `ℂ`. For an invertible ideal, the same inclusion is stated directly
for its class in `Pic O`, so it applies without choosing an ideal representative. This gives
one inclusion in the identification of the ring class field of `O` with the field generated
over `K` by the singular modulus of a proper invertible ideal.

## Provenance

Cox, Theorem 11.1(ii), equations (11.29)–(11.31). The proof follows Xiangmiao Yin's
[formalization](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L97-L216).
-/

public section

open scoped IntermediateField
open Polynomial NumberField Filter Module UpperHalfPlane
open TauCeti.ModularForm TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K]
variable (O : NumberFieldOrder K) (hK : finrank ℚ K = 2)

/-- For every nonzero fractional ideal `I` of `O`, the field `K(j(I))` lies in the image of
the ring class field under every `K`-algebra embedding into `ℂ`. This is the first inclusion of
Cox, Theorem 11.1(ii). -/
theorem adjoin_jInvariant_le_ringClassField_fieldRange (I : O.nonzeroFractionalIdeals)
    (e : ringClassField O →ₐ[K] ℂ) :
    K⟮O.jInvariant hK (IsTotallyComplex.complexEmbedding_not_isReal K.val.toRingHom) I⟯ ≤
      e.fieldRange := by
  let hσ := IsTotallyComplex.complexEmbedding_not_isReal K.val.toRingHom
  let x := O.jInvariant hK hσ I
  let M := (K⟮x⟯).restrictScalars ℚ
  let f := e.restrictScalars ℚ
  have hint := NumberFieldOrder.isIntegral_jInvariant hK hσ I
  have : NumberField M := K.numberField_adjoin_simple x (hint.tower_top (A := ℚ))
  have : FiniteDimensional ℚ f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField f.fieldRange := {}
  have := isGalois_ringClassField_of_finrank_eq_two O hK
  have := IsGalois.of_algEquiv f.equivFieldRange
  -- Bauer reduces the inclusion to complete splitting at almost every rational prime.
  apply (IntermediateField.restrictScalars_le_iff ℚ).mp
  apply M.le_of_eventually_splitCompletely_imp_splitCompletely_rat f.fieldRange
  filter_upwards [K.eventually_splitCompletely_adjoin_simple_of_pow_eq x hint,
    eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm O hK]
    with p hgen hnorm hp hsplit
  have : Fact p.Prime := ⟨hp⟩
  have hs := (f.equivFieldRange.ncard_primesOver_eq_finrank_iff (Ideal.span {(p : ℤ)})).mp hsplit
  -- Splitting in the ring class field gives an order element of norm p.
  obtain ⟨a, ha, hn⟩ := (hnorm hp).mp hs
  have : FaithfulSMul (𝓞 K) (𝓞 (ringClassField O)) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 (ringClassField O))).mpr
      (RingOfIntegers.algebraMap.injective K (ringClassField O))
  apply hgen hp
  · -- Complete splitting descends to the quadratic base field.
    rw [← RingOfIntegers.rank]
    exact Ideal.ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 (ringClassField O))
      (Ideal.span {(p : ℤ)}) (by rwa [RingOfIntegers.rank])
  -- Its cyclic self-isogeny gives a diagonal root, so Frobenius fixes the reduction.
  obtain ⟨τ, hj, hroot⟩ :=
    NumberFieldOrder.exists_isRoot_cyclicIsogenyPolynomial_of_norm hK hσ I hp.squarefree ha hn
  have hx : aevalAeval x x (modularPolynomial p) = 0 := by
    simpa only [x, hj, aevalAeval_j_modularPolynomial, Polynomial.IsRoot.def] using hroot
  intro P hP z hz
  have := hP.1
  have := hP.2
  have := P.charP_quotient_of_liesOver_span_int p
  let g := (M.val.restrictScalars ℤ).comp ((Algebra.ofId (𝓞 M) M).restrictScalars ℤ)
  apply map_pow_eq_of_aevalAeval_self_modularPolynomial_eq_zero p g
    (M.val.injective.comp RingOfIntegers.coe_injective) (Ideal.Quotient.mk P).toIntAlgHom z
  have hgz : g z = x := by
    simpa only [g, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,
      ← RingOfIntegers.coe_eq_algebraMap, IntermediateField.coe_val] using hz
  rwa [hgz]

/-- The field of an invertible ideal class is contained in every compatible image of the
ring class field. -/
theorem adjoin_picJInvariant_le_ringClassField_fieldRange (c : Pic O)
    (e : ringClassField O →ₐ[K] ℂ) :
    K⟮IdealClassMonoid.picJInvariant hK (IsTotallyComplex.complexEmbedding_not_isReal
      K.val.toRingHom) c⟯ ≤ e.fieldRange := by
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  rw [IdealClassMonoid.picJInvariant_mkPic]
  exact adjoin_jInvariant_le_ringClassField_fieldRange O hK _ e

end TauCeti.ClassFieldTheory
