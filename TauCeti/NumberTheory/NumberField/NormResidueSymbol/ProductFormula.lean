/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Places
import Mathlib.FieldTheory.KummerExtension
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Hilbert's product formula for the degree-`n` norm-residue symbol

Let `K` be a number field containing the `n`-th roots of unity. The local norm-residue symbols
of two nonzero elements of `K` take values in the same group `rootsOfUnity n K`. Their product
over all places is one. This is the identity from which power reciprocity follows by evaluating
the factors away from `n` by the tame formula.

In the convention of Shastri the first argument acts by arithmetic reciprocity and the second
supplies the radical. In a splitting field of `Xⁿ - b`, the Kummer character `σ ↦ σ β / β`,
where `βⁿ = b`, reads both kinds of local Artin symbol as norm-residue symbols. Thus the product
formula is Artin reciprocity for the principal idele of `a`, evaluated at this character.

## Main results

* `TauCeti.GlobalNumberFields.finprod_normResidueSymbolAt_eq_one`: Hilbert's product formula.
* `TauCeti.GlobalNumberFields.finprod_normResidueSymbolAtFinitePlace_mul_prod_eq_one`: the same
  formula, with the finite and the infinite places in separate products.
* `TauCeti.GlobalNumberFields.finprod_normResidueSymbolAtFinitePlace_eq_one_of_two_lt`:
  the finite places alone suffice when `2 < n`.

## References

* Parvati Shastri, *Reciprocity Laws: Artin–Hilbert*, §8, Theorem 4, p. 181.
* J. S. Milne, *Class Field Theory*, Chapter V, Example 5.4.
-/

public section

noncomputable section

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.NumberField ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- Evaluate the principal Artin product in any finite Galois extension containing a radical. -/
private theorem productFormula_of_pow_eq {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (a b : Kˣ) {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), v.normResidueSymbolAtFinitePlace n a b) *
      (∏ w : InfinitePlace K, w.normResidueSymbol n a b) = 1 := by
  have hne := ne_zero_of_pow_eq_algebraMap hβ
  let χ := kummerCharacterOfPowEq hne hβ
  -- The same character reads both the finite and the infinite Artin factors.
  have eval (g : Group.Abelianization Gal(L/K)) (ζ : rootsOfUnity n K)
      (h : ∀ σ : Gal(L/K), Group.Abelianization.of σ = g →
        σ β = algebraMap K L ((ζ : Kˣ) : K) * β) :
      Group.Abelianization.lift χ g = restrictRootsOfUnity (algebraMap K L) n ζ := by
    obtain ⟨σ, rfl⟩ := Group.Abelianization.surjective_of _ g
    rw [Group.Abelianization.lift_apply_of]
    ext
    simp only [χ, coe_kummerCharacterOfPowEq_apply, restrictRootsOfUnity_coe_apply,
      h σ rfl, mul_div_cancel_right₀ _ hne]
  have hf := hasFiniteMulSupport_localArtinAt K L (IdeleGroup.unitEmbedding (𝓞 K) K a)
  simp only [ideleFiniteCoord_unitEmbedding] at hf
  have h := congrArg (Group.Abelianization.lift χ)
    (finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K L a)
  rw [map_mul, map_finprod _ hf, map_prod, map_one] at h
  apply restrictRootsOfUnity_injective (algebraMap K L) n (algebraMap K L).injective
  rw [map_mul, map_finprod _ (hasFiniteMulSupport_normResidueSymbolAtFinitePlace a b),
    map_prod, map_one, ← h]
  congr 1
  · exact finprod_congr fun v ↦ (eval _ _ fun σ hσ ↦
      v.normResidueSymbolAtFinitePlace_spec a b σ hσ hβ).symm
  · exact Finset.prod_congr rfl fun w _ ↦ (eval _ _ fun σ hσ ↦
      w.normResidueSymbol_spec_of_infiniteLocalArtinAt a b σ hσ hβ).symm

open Polynomial in
/-- **Hilbert's product formula, split by type of place**: the product over the finite places times
the product over the infinite places is one. -/
theorem finprod_normResidueSymbolAtFinitePlace_mul_prod_eq_one (a b : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), v.normResidueSymbolAtFinitePlace n a b) *
      (∏ w : InfinitePlace K, w.normResidueSymbol n a b) = 1 := by
  let L := (X ^ n - C (b : K)).SplittingField
  have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  exact productFormula_of_pow_eq a b (rootOfSplitsXPowSubC_pow (n := n) (b : K) L)

/-- **Hilbert's product formula.** Over a number field containing the `n`-th roots of unity,
the product of the degree-`n` norm-residue symbols over all places is one. -/
theorem finprod_normResidueSymbolAt_eq_one (a b : Kˣ) :
    ∏ᶠ v : Place K, normResidueSymbolAt v n a b = 1 := by
  have hf := hasFiniteMulSupport_normResidueSymbolAt (n := n) a b
  rw [finprod_sum_type _ (hf.comp_of_injective Sum.inl_injective) (Set.toFinite _),
    finprod_eq_prod_of_fintype (α := InfinitePlace K)]
  simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr]
  exact finprod_normResidueSymbolAtFinitePlace_mul_prod_eq_one a b

/-- When `n > 2`, all infinite places are complex, so the finite factors alone multiply to one. -/
theorem finprod_normResidueSymbolAtFinitePlace_eq_one_of_two_lt (hn : 2 < n) (a b : Kˣ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.normResidueSymbolAtFinitePlace n a b = 1 := by
  simpa only [InfinitePlace.normResidueSymbol_eq_one_of_two_lt _ hn, Finset.prod_const_one,
    mul_one] using finprod_normResidueSymbolAtFinitePlace_mul_prod_eq_one (n := n) a b

end TauCeti.GlobalNumberFields
