/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.NormResidueSymbol
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
import Mathlib.FieldTheory.KummerExtension
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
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

/-- The degree-`n` norm-residue symbol `(a,b)ᵥ` at a place of `K`. The Artin symbol of `a`
acts on an `n`-th root of `b` by this root of unity. -/
def normResidueSymbolAt (v : Place K) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (a b : Kˣ) : rootsOfUnity n K :=
  Sum.elim (fun p ↦ p.normResidueSymbolAtFinitePlace n a b)
    (fun w ↦ w.normResidueSymbol n a b) v

/-- At a finite place use the symbol of the adic completion. -/
@[simp]
theorem normResidueSymbolAt_inl (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    normResidueSymbolAt (.inl v) n a b = v.normResidueSymbolAtFinitePlace n a b := (rfl)

/-- At an infinite place use the archimedean symbol. -/
@[simp]
theorem normResidueSymbolAt_inr (w : InfinitePlace K) (a b : Kˣ) :
    normResidueSymbolAt (.inr w) n a b = w.normResidueSymbol n a b := (rfl)

/-- The symbol is trivial when the Artin argument is one. -/
@[simp]
theorem normResidueSymbolAt_one_left (v : Place K) (b : Kˣ) :
    normResidueSymbolAt v n 1 b = 1 := by
  cases v <;> simp

/-- The symbol is trivial when the radical argument is one. -/
@[simp]
theorem normResidueSymbolAt_one_right (v : Place K) (a : Kˣ) :
    normResidueSymbolAt v n a 1 = 1 := by
  cases v <;> simp

/-- Multiplicativity in the Artin argument at every place. -/
theorem normResidueSymbolAt_mul_left (v : Place K) (a a' b : Kˣ) :
    normResidueSymbolAt v n (a * a') b =
      normResidueSymbolAt v n a b * normResidueSymbolAt v n a' b := by
  cases v <;> simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr,
    normResidueSymbolAtFinitePlace_mul_left, InfinitePlace.normResidueSymbol_mul_left]

/-- Multiplicativity in the radical argument at every place. -/
theorem normResidueSymbolAt_mul_right (v : Place K) (a b b' : Kˣ) :
    normResidueSymbolAt v n a (b * b') =
      normResidueSymbolAt v n a b * normResidueSymbolAt v n a b' := by
  cases v <;> simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr,
    normResidueSymbolAtFinitePlace_mul_right, InfinitePlace.normResidueSymbol_mul_right]

/-- The Steinberg relation at every place. In particular every factor of the cubic product
for `ζ₃` and `1 - ζ₃` is trivial, even above `3`. -/
theorem normResidueSymbolAt_eq_one_of_add_eq_one (v : Place K) {a b : Kˣ}
    (hab : (a : K) + b = 1) : normResidueSymbolAt v n a b = 1 := by
  cases v with
  | inl v =>
    apply restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) n
      (algebraMap K (v.adicCompletion K)).injective
    rw [normResidueSymbolAt_inl, restrictRootsOfUnity_normResidueSymbolAtFinitePlace, map_one]
    apply normResidueSymbol_eq_one_of_add_eq_one
    simpa using congrArg (algebraMap K (v.adicCompletion K)) hab
  | inr w =>
    rw [normResidueSymbolAt_inr]
    by_cases hw : w.IsReal
    · have h := congrArg (InfinitePlace.embedding_of_isReal hw) hab
      rw [map_add, map_one] at h
      by_cases ha : 0 < InfinitePlace.embedding_of_isReal hw (a : K)
      · exact InfinitePlace.normResidueSymbol_eq_one_of_pos_left hw ha b
      · exact InfinitePlace.normResidueSymbol_eq_one_of_pos_right hw a (by linarith)
    · exact w.normResidueSymbol_eq_one_of_isComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw) a b

/-- The local factors of Hilbert's product formula are trivial outside a finite set. -/
theorem hasFiniteMulSupport_normResidueSymbolAt (a b : Kˣ) :
    Function.HasFiniteMulSupport fun v : Place K ↦ normResidueSymbolAt v n a b :=
  hasFiniteMulSupport_sum_type (hasFiniteMulSupport_normResidueSymbolAtFinitePlace a b)
    (Set.toFinite _)

/-- Evaluate the principal Artin product in any finite Galois extension containing a radical. -/
private theorem productFormula_of_pow_eq {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (a b : Kˣ) {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), v.normResidueSymbolAtFinitePlace n a b) *
      (∏ w : InfinitePlace K, w.normResidueSymbol n a b) = 1 := by
  have hne := ne_zero_of_pow_eq_algebraMap hβ
  let χ : Gal(L/K) →* rootsOfUnity n L := MonoidHom.mk'
    (fun σ ↦ rootsOfUnity.mkOfPowEq (σ β / β) (apply_div_pow_eq_one hne
      (by rw [hβ, AlgEquiv.commutes]))) (by
        intro σ τ
        ext
        simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul]
        exact σ.mul_apply_div_self_of_pow_eq τ hβ)
  -- The same character reads both the finite and the infinite Artin factors.
  have eval (g : Group.Abelianization Gal(L/K)) (ζ : rootsOfUnity n K)
      (h : ∀ σ : Gal(L/K), Group.Abelianization.of σ = g →
        σ β = algebraMap K L ((ζ : Kˣ) : K) * β) :
      Group.Abelianization.lift χ g = restrictRootsOfUnity (algebraMap K L) n ζ := by
    obtain ⟨σ, rfl⟩ := Group.Abelianization.surjective_of _ g
    rw [Group.Abelianization.lift_apply_of]
    ext
    simp only [χ, MonoidHom.mk'_apply, rootsOfUnity.coe_mkOfPowEq,
      restrictRootsOfUnity_coe_apply, h σ rfl, mul_div_cancel_right₀ _ hne]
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
/-- **Hilbert's product formula.** Over a number field containing the `n`-th roots of unity,
the product of the degree-`n` norm-residue symbols over all places is one. -/
theorem finprod_normResidueSymbolAt_eq_one (a b : Kˣ) :
    ∏ᶠ v : Place K, normResidueSymbolAt v n a b = 1 := by
  rw [finprod_sum_type _ (hasFiniteMulSupport_normResidueSymbolAtFinitePlace a b)
    (Set.toFinite _), finprod_eq_prod_of_fintype (α := InfinitePlace K)]
  let L := (X ^ n - C (b : K)).SplittingField
  have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr]
  exact productFormula_of_pow_eq a b (rootOfSplitsXPowSubC_pow (n := n) (b : K) L)

/-- When `n > 2`, all infinite places are complex, so the finite factors alone multiply to one. -/
theorem finprod_normResidueSymbolAtFinitePlace_eq_one_of_two_lt (hn : 2 < n) (a b : Kˣ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.normResidueSymbolAtFinitePlace n a b = 1 := by
  have h := finprod_normResidueSymbolAt_eq_one (n := n) a b
  rw [finprod_sum_type _ (hasFiniteMulSupport_normResidueSymbolAtFinitePlace a b)
    (Set.toFinite _)] at h
  simpa only [normResidueSymbolAt_inl, normResidueSymbolAt_inr,
    InfinitePlace.normResidueSymbol_eq_one_of_two_lt _ hn, finprod_one, mul_one] using h

end TauCeti.GlobalNumberFields
