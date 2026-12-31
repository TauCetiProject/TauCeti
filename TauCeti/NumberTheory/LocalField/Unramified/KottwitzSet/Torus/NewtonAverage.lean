/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

* `TauCeti.MaxUnramifiedCompletion.newtonHom_one_tmul_groupLike`: the slope of the Newton morphism
  of `b` on a character `χ` defined over `E` is the normalized valuation of `χ(b)`.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isNewtonRepresentative_iff_forall_groupLike`: the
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

/-- The value of the Newton morphism of `b` at a character `χ` defined over `E` is the character of
the slope protorus whose slope is the normalized valuation of `χ(b)`. -/
@[simp]
theorem newtonHom_one_tmul_groupLike {H : Type*} [Semiring H] [HopfAlgebra E H]
    (b : WithConv (H →ₐ[E] Breve E)) (χ : GroupLike E H) :
    newtonHom b (1 ⊗ₜ χ.val) = MonoidAlgebra.single (ofAdd (((valuation
      (Breve E)).normalizedValuation (χ.characterValue (Breve E) b)).toAdd : ℚ)) 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let ϖ : (Breve E)ˣ := .mk0 _ hπ.algebraMap_breve_ne_zero
  have hϖ : (valuation (Breve E)).normalizedValuation ϖ = .ofAdd 1 :=
    Valuation.normalizedValuation_eq_ofAdd_one_iff.2 hπ.isUniformizer_algebraMap_breve
  set u := χ.characterValue (Breve E) b
  set m := ((valuation (Breve E)).normalizedValuation u).toAdd
  refine newtonHom_one_tmul_of_isGroupLikeElem b hπ χ.isGroupLikeElem_val ?_
  -- `χ(b)` and `ϖ ^ m` have the same normalized valuation.
  have h : (valuation (Breve E)).normalizedValuation (u / ϖ ^ m) = 1 := by
    rw [map_div, map_zpow, hϖ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, div_self']
  rw [Valuation.normalizedValuation_eq_one_iff, Units.val_div_eq_div_val, map_div₀,
    div_eq_one_iff_eq ((map_ne_zero _).2 (Units.ne_zero _)), Units.val_zpow_eq_zpow_val,
    map_zpow₀, GroupLike.val_characterValue, Units.val_mk0] at h
  exact h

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
theorem IsNewtonRepresentative.monoidAlgebraBaseChange_groupLike {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} (hν : x.IsNewtonRepresentative ν)
    (χ : CharacterGroup E M H) :
    ν.monoidAlgebraBaseChange M χ.val = MonoidAlgebra.single (ofAdd (dualTensorHom ℤ _ ℚ
      ((cocharacterRepresentation E M H).rationalAverage
        (torusNormKottwitzMulEquiv hsplit hφ x).toAdd) (.ofMul χ))) 1 := by
  obtain ⟨b, rfl, hb⟩ := isNewtonRepresentative_def.1 hν
  obtain ⟨t, rfl⟩ := galoisNorm_surjective (K := Breve E) (L := L) hsplit
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L) b
  obtain ⟨x, hx⟩ := χ.exists_groupLikeBaseChange_eq_prod_smul
  -- The slope of the composite of `ν` with a character over `M`.
  let e : CharacterGroup E M H →* Multiplicative ℚ :=
    (MonoidAlgebra.groupLikeEquiv M).toMonoidHom.comp (ν.monoidAlgebraBaseChange M).mapGroupLike
  have he (ψ : CharacterGroup E M H) (q : ℚ) :
      e ψ = ofAdd q ↔ ν.monoidAlgebraBaseChange M ψ.val = MonoidAlgebra.single (ofAdd q) 1 := by
    simp [e, MonoidAlgebra.groupLikeEquiv_apply_eq_iff]
  have heγ (γ : M ≃ₐ[E] M) : e (γ • χ) = e χ := by
    rw [← ofAdd_toAdd (e χ), he, ScalarAut.val_smul,
      BialgHom.monoidAlgebraBaseChange_smul_groupLike, ← he, ofAdd_toAdd]
  set l := (cocharacterOfPoint hsplit
    ((valuation (Breve E)).normalizedValuation.comp (Algebra.normUnits (Breve E))) t).toAdd
  -- The slope of `x` is the normalized valuation of its value at the norm of `t`.
  have hx' : e (groupLikeBaseChange x) = ofAdd ((∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) : ℤ) : ℚ) := by
    have hl : ((valuation (Breve E)).normalizedValuation
        (x.characterValue (Breve E) (galoisNorm (Breve E) t))).toAdd =
          ∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) := by
      rw [GroupLike.characterValue_galoisNorm, ← splitPointsMulEquiv_groupLikeBaseChange L hsplit,
        hx, ← MonoidHom.comp_apply, ← toAdd_cocharacterOfPoint_apply_ofMul, ofMul_prod, map_sum]
    have h := newtonHom_one_tmul_groupLike (galoisNorm (Breve E) t) x
    rw [hl, hb, BialgHom.monoidAlgebraBaseChange_tmul, one_smul] at h
    generalize ∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) = m at h ⊢
    -- The coefficients of `ν x` lie in `E`, so its value can be computed over `Breve E`.
    have hνx : ν x.val = MonoidAlgebra.single (ofAdd (m : ℚ)) 1 :=
      MonoidAlgebra.mapAlgHom_injective (f := Algebra.ofId E (Breve E))
        (algebraMap E (Breve E)).injective (h.trans (by simp))
    rw [he, val_groupLikeBaseChange, BialgHom.monoidAlgebraBaseChange_tmul, hνx, one_smul]
    simp
  rw [← he, torusNormKottwitzMulEquiv_mk_galoisNorm, toAdd_ofAdd, dualTensorHom_rationalAverage_mk]
  rw [hx, map_prod] at hx'
  simp only [heγ, Finset.prod_const, Finset.card_univ] at hx'
  rw [← ofAdd_toAdd (e χ), ← ofAdd_nsmul, ofAdd.injective.eq_iff, nsmul_eq_mul] at hx'
  rw [← ofAdd_toAdd (e χ), ofAdd.injective.eq_iff, eq_div_iff (by simp), mul_comm, ← hx',
    Nat.card_eq_fintype_card]

/-- **Newton points of a torus are Galois averages.** A homomorphism `ν : D → T` over `E` is the
rational Newton representative of a class `x` in `B(T)` exactly when its slope on each character `χ`
over `M` is the pairing of `χ` with the average over `Gal(M/E)` of the class of cocharacters that
corresponds to `x`. -/
theorem isNewtonRepresentative_iff_forall_groupLike {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} :
    x.IsNewtonRepresentative ν ↔ ∀ χ : CharacterGroup E M H,
      ν.monoidAlgebraBaseChange M χ.val = MonoidAlgebra.single (ofAdd (dualTensorHom ℤ _ ℚ
        ((cocharacterRepresentation E M H).rationalAverage
          (torusNormKottwitzMulEquiv hsplit hφ x).toAdd) (.ofMul χ))) 1 := by
  refine ⟨fun h ↦ h.monoidAlgebraBaseChange_groupLike hsplit hφ, fun h ↦ ?_⟩
  obtain ⟨ν', hν', -⟩ := (isBasic_of_isCocomm x).existsUnique_isNewtonRepresentative
  rwa [hsplit.monoidAlgebraHom_ext fun χ ↦
    (h χ).trans (hν'.monoidAlgebraBaseChange_groupLike hsplit hφ χ).symm]

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
