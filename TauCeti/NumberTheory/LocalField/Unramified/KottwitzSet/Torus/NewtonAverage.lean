/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GaloisDescent
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NormCoinvariants
import TauCeti.Algebra.Bialgebra.GroupLike.Galois
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# The Newton point of a torus is the Galois average

Let `E` be a nonarchimedean local field and `T = Spec H` a torus over `E` that splits over a finite
Galois extension `M` of `E`. A homomorphism `ν : D → T` over `E` from the slope protorus is given by
its slopes on the characters of `T` over `M`, which form a homomorphism from the character group to
`ℚ`, that is, a rational cocharacter. For the rational Newton representative of a class in `B(T)`
this rational cocharacter is the average over `Gal(M/E)` of the class in `X_*(T)_{Gal(M/E)}` that
the isomorphism `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv` attaches to it.

The torus may be ramified. The comparison uses characters defined over `E` only: there the slope is
the valuation of the value of the character, and the product of the conjugates of any character over
`M` is defined over `E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isNewtonRepresentative_iff_splitCharacterMap`: the
  rational Newton representative of a class is the Galois average of the attached class of
  cocharacters.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), (1.1.2.4).
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Sections 2.4–2.8.
* R. E. Kottwitz, *`B(G)` for all local and global fields*, arXiv:1401.5728, Sections 12–13.
-/

public section

open Function Multiplicative Representation ValuativeRel WithConv
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

universe u

variable {M L H : Type u} [Field M] [Algebra E M] [IsGalois E M] [FiniteDimensional E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  [CommRing H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H] (hsplit : SplitsOver E M H)
  [Group.FG (CharacterGroup E M H)] [IsMulTorsionFree (CharacterGroup E M H)]
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

namespace KottwitzSet

/-- **The Newton point of a torus is the Galois average.** Let `ν : D → T` over `E` be the rational
Newton representative of a class `x` in `B(T)`. Its slope on a character `χ` over `M` is the pairing
of `χ` with the average over `Gal(M/E)` of the class of cocharacters that corresponds to `x`. -/
theorem IsNewtonRepresentative.toAdd_splitCharacterMap {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} (hν : x.IsNewtonRepresentative ν)
    (χ : CharacterGroup E M H) :
    (ν.splitCharacterMap M χ).toAdd = dualTensorHom ℤ _ ℚ
      ((cocharacterRepresentation E M H).rationalAverage
        (torusNormKottwitzMulEquiv hsplit hφ x).toAdd) (.ofMul χ) := by
  obtain ⟨b, rfl, hb⟩ := isNewtonRepresentative_def.1 hν
  obtain ⟨t, rfl⟩ := galoisNorm_surjective (K := Breve E) (L := L) hsplit
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L) b
  obtain ⟨x, hx⟩ := χ.exists_groupLikeBaseChange_eq_prod_smul
  set l := (cocharacterOfPoint hsplit
    ((valuation (Breve E)).normalizedValuation.comp (Algebra.normUnits (Breve E))) t).toAdd
  -- The slope of `x` is the normalized valuation of its value at the norm of `t`.
  have hx' : ν.splitCharacterMap M (groupLikeBaseChange x) =
      ofAdd ((∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) : ℤ) : ℚ) := by
    have hl : ((valuation (Breve E)).normalizedValuation
        (x.characterValue (Breve E) (galoisNorm (Breve E) t))).toAdd =
          ∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) := by
      rw [GroupLike.characterValue_galoisNorm, ← splitPointsMulEquiv_groupLikeBaseChange L hsplit,
        hx, ← MonoidHom.comp_apply, ← toAdd_cocharacterOfPoint_apply_ofMul, ofMul_prod, map_sum]
    have h := (galoisNorm (Breve E) t).newtonHom_one_tmul_groupLike x
    rw [hl, hb, BialgHom.monoidAlgebraBaseChange_tmul, one_smul] at h
    generalize ∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) = m at h ⊢
    -- The coefficients of `ν x` lie in `E`, so its value can be computed over `Breve E`.
    have hνx : ν x.val = MonoidAlgebra.single (ofAdd (m : ℚ)) 1 :=
      MonoidAlgebra.mapAlgHom_injective (f := Algebra.ofId E (Breve E))
        (algebraMap E (Breve E)).injective (h.trans (by simp))
    rw [BialgHom.splitCharacterMap_apply_eq_iff, val_groupLikeBaseChange]
    simp [hνx]
  -- All conjugates of `χ` have the same slope, and `x` comes from their product.
  have hsum : (ν.splitCharacterMap M χ).toAdd * Nat.card (M ≃ₐ[E] M) =
      (∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) : ℤ) := by
    have h := congrArg toAdd hx'
    simp only [hx, map_prod, BialgHom.splitCharacterMap_smul, Finset.prod_const, Finset.card_univ,
      toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h
    rw [mul_comm, Nat.card_eq_fintype_card, h]
  rw [torusNormKottwitzMulEquiv_mk_galoisNorm, toAdd_ofAdd, dualTensorHom_rationalAverage_cocharacterRepresentation_mk,
    eq_div_iff (by simp), hsum]

/-- **Newton points of a torus are Galois averages.** A homomorphism `ν : D → T` over `E` is the
rational Newton representative of a class `x` in `B(T)` exactly when its slope on each character `χ`
over `M` is the pairing of `χ` with the average over `Gal(M/E)` of the class of cocharacters that
corresponds to `x`. -/
theorem isNewtonRepresentative_iff_splitCharacterMap {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} :
    x.IsNewtonRepresentative ν ↔ ∀ χ : CharacterGroup E M H,
      (ν.splitCharacterMap M χ).toAdd = dualTensorHom ℤ _ ℚ
        ((cocharacterRepresentation E M H).rationalAverage
          (torusNormKottwitzMulEquiv hsplit hφ x).toAdd) (.ofMul χ) := by
  refine ⟨fun h ↦ h.toAdd_splitCharacterMap hsplit hφ, fun h ↦ ?_⟩
  obtain ⟨ν', hν', -⟩ := (isBasic_of_isCocomm x).existsUnique_isNewtonRepresentative
  rwa [BialgHom.splitCharacterMap_injective hsplit <| MonoidHom.ext fun χ ↦ toAdd.injective <|
    (h χ).trans (hν'.toAdd_splitCharacterMap hsplit hφ χ).symm]

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
