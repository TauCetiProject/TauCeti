/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Split
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.WorkedExamples.FifthCyclotomic.Invariants

/-!
# Reflex orders in the fifth cyclotomic field

For every CM type on `ℚ(ζ₅)`, including the pair of embeddings with exponents one and two,
the reflex field is the embedded cyclotomic field itself. Indeed, the product of the
two selected images of a primitive root is again primitive, and the first two power
sums recover that product. Thus the selected factor splits over the reflex field.
For the input order `ℤ + 2 𝓞` the integral tensor image misses the coordinate idempotents.

See X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, §2.2, p. 546,
for the integral structure defined by the tensor image.
-/

public section

open NumberField Polynomial IntermediateField
open scoped ComplexConjugate

namespace TauCeti.FifthCyclotomicCMType

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]

/-- Every CM type on the fifth cyclotomic field selects two embeddings. -/
@[simp] theorem card_eq_two (Φ : CMType K) : Nat.card Φ = 2 := by
  have h := Φ.two_mul_card_eq_finrank
  rw [TauCeti.NumberField.FifthCyclotomic.finrank_eq_four K] at h
  omega

private theorem exists_primitive_root_mem_reflexField (Φ : CMType K) :
    ∃ z ∈ Φ.reflexField, IsPrimitiveRoot z 5 := by
  have hc : (Φ : Set (K →+* ℂ)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    exact card_eq_two Φ
  obtain ⟨φ, ψ, hne, hpair⟩ := Set.ncard_eq_two.mp hc
  let ζ := IsCyclotomicExtension.zeta 5 ℚ K
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ K
  have hφ := hζ.map_of_injective φ.injective
  have hψ := hζ.map_of_injective ψ.injective
  refine ⟨φ ζ * ψ ζ, ?_, ?_⟩
  · have htr (a : K) : φ a + ψ a ∈ Φ.reflexField := by
      simpa only [CMType.typeTrace_apply, hpair, finsum_mem_pair hne] using
        Φ.typeTrace_mem_reflexField a
    have hs := htr (ζ ^ 2)
    rw [map_pow, map_pow] at hs
    have he : φ ζ * ψ ζ = ((φ ζ + ψ ζ) ^ 2 - (φ ζ ^ 2 + ψ ζ ^ 2)) / 2 := by ring
    rw [he]
    exact div_mem (sub_mem (pow_mem (htr ζ) _) hs) (by norm_num)
  · refine isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_five
      ((mem_nthRootsFinset (by decide : 0 < 5) (1 : ℂ)).mpr
        (by rw [mul_pow, hφ.pow_eq_one, hψ.pow_eq_one, one_mul])) ?_
    intro h
    have he : ψ ζ = conj (φ ζ) :=
      (inv_eq_of_mul_eq_one_right h).symm.trans (Complex.inv_eq_conj (hφ.norm'_eq_one (by decide)))
    have heq : ψ.toRatAlgHom = (star φ).toRatAlgHom := by
      apply (hζ.powerBasis ℚ).algHom_ext
      rw [IsPrimitiveRoot.powerBasis_gen]
      simpa only [RingHom.toRatAlgHom_apply, RingHom.star_apply, Complex.star_def] using he
    have heq' : ψ = star φ :=
      (RingHom.equivRatAlgHom K ℂ).injective heq
    have hstar : star φ ∈ Φ := by rw [← heq']; simp [← SetLike.mem_coe, hpair]
    exact (Φ.star_mem_iff φ).mp hstar (by simp [← SetLike.mem_coe, hpair])

/-- The reflex field is the embedded fifth cyclotomic field, in any embedding. -/
theorem reflexField_eq_fieldRange (Φ : CMType K) (σ : K →+* ℂ) :
    Φ.reflexField = σ.toRatAlgHom.fieldRange := by
  obtain ⟨z, hz, hprim⟩ := exists_primitive_root_mem_reflexField Φ
  have := IsCyclotomicExtension.isGalois {5} ℚ K
  refine le_antisymm (Φ.reflexField_le_normalClosure.trans
    (IntermediateField.normalClosure_eq_fieldRange σ.toRatAlgHom).le) ?_
  have hcyc : IsCyclotomicExtension {5} ℚ σ.toRatAlgHom.fieldRange :=
    IsCyclotomicExtension.equiv (S := {5}) (A := ℚ) (f := σ.toRatAlgHom.equivFieldRange)
  rw [(IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin 5 ℚ ℂ _ hprim).mp hcyc]
  exact IntermediateField.adjoin_simple_le_iff.mpr hz

/-- For `ℤ + 2 𝓞 K` in the fifth cyclotomic field, the reflex order is strictly
smaller than the integral closure in the selected factor over the reflex field. -/
theorem reflexOrder_lt_integralClosure (Φ : CMType K) :
    Φ.reflexOrder Φ.reflexField (GlobalNumberFields.intAddMulOrder K 2).toSubalgebra <
      (integralClosure (𝓞 Φ.reflexField) (Φ.typeFactor Φ.reflexField)).map
        ((Φ.typeFactor Φ.reflexField).val.restrictScalars (𝓞 Φ.reflexField)) := by
  have : Nontrivial Φ := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_eq_two]; decide)
  refine CMType.reflexOrder_intAddMulOrder_lt_integralClosure (by decide) fun φ a => ?_
  rw [reflexField_eq_fieldRange Φ φ.val]
  exact ⟨a, rfl⟩

end TauCeti.FifthCyclotomicCMType
