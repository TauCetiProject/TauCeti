/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.WeilRestriction
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction.Factor
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.Bialgebra.GroupLike.WeilRestriction

/-!
# The geometric characters of a Weil restriction

Let `L/K` be a finite separable extension and let `G` be an affine group scheme over `L`. This file
computes the geometric character group of `Res_{L/K} G` with its Galois action.

Fix an embedding `σ` of `L` in a separable closure of `K`. It identifies the absolute Galois group
of `L` with an open subgroup `U` of the absolute Galois group `Γ_K` of `K`. Choose representatives
`s t` of the cosets `t` in `Γ_K ⧸ U`. We construct an isomorphism

```text
(Γ_K ⧸ U → X^*(G)) ≃ X^*(Res_{L/K} G).
```

An element `γ` of `Γ_K` moves the family of `y` to the family `t ↦ u_t • y (γ⁻¹ • t)`, where `u_t`
in `U` is given by `γ * s (γ⁻¹ • t) = s t * u_t`. So the character group of `Res_{L/K} G` is the
Galois module induced from that of `G`. No condition on `G` is needed, and the extension is
separable because `σ` exists. For groups of multiplicative type and their cocharacters see
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.WeilRestriction`.

## Main definitions

* `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`: the characters of `Res_{L/K} G` as
  families.
* `TauCeti.HopfIdeal.weilRestrictionCharacterEquiv`: the characters of `Res_{L/K} T`, as a closed
  subgroup of `Res_{L/K} G`, as families of characters of the closed subgroup `T` of `G`.

## Main results

* `TauCeti.CommHopfAlgCat.val_weilRestrictionCharacterEquiv`: the character of a family, as a
  product of conjugates of pullbacks along the projection `(Res_{L/K} G)_L → G`.
* `TauCeti.CommHopfAlgCat.val_weilRestrictionCharacterEquiv_symm`: the family of a character, by
  restriction of its conjugates along the inclusion of the factor `G` of `Res_{L/K} G` over `Lᵃˡ`.
* `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul`: the Galois action.
* `TauCeti.HopfIdeal.weilRestrictionCharacterEquiv_symm_smul`: the Galois action for a closed
  subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and Lemma 14.39.
* A. Borel, *Automorphic L-functions*, §§4–5.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

open _root_.Subgroup Algebra.WeilRestriction Field.absoluteGaloisGroup

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)

variable [FiniteDimensional K L] {U : Subgroup (Field.absoluteGaloisGroup K)}
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)

variable (H : _root_.CommHopfAlgCat.{u} L) (s : U.LeftTransversal)

/-- `weilRestrictionCharacterEquiv` in multiplicative notation. -/
private noncomputable def weilRestrictionCharacterMulEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → geometricCharacterGroup H) ≃*
      geometricCharacterGroup (.of K (Algebra.WeilRestriction K L H)) :=
  haveI : U.FiniteIndex := hU ▸ inferInstance
  haveI : Algebra.IsSeparable K L := .of_algHom K _ σ
  letI := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  (groupLikeEquiv (σ.bijective_autCongr_leftTransversalRep_smul hU s)).trans
    (algebraicClosureAlgEquivOfEmbedding K L σ).groupLikeScalarCongr

/-- **The character group of a Weil restriction.** Let `G` be an affine group scheme over `L` with
coordinate ring `H`. Let `σ` be an embedding of `L` in a separable closure of `K`, and let `U` be
the image of the absolute Galois group of `L` in that of `K`. The geometric characters of
`Res_{L/K} G` are the families of geometric characters of `G` indexed by the cosets of `U`. The
isomorphism depends on `σ` and on the representatives `s` of the cosets. See
`val_weilRestrictionCharacterEquiv` and `val_weilRestrictionCharacterEquiv_symm` for formulas. -/
noncomputable def weilRestrictionCharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → additiveCharacterGroup H) ≃ₗ[ℤ]
      additiveCharacterGroup (.of K (Algebra.WeilRestriction K L H)) :=
  ((AddEquiv.funAdditive _ _).symm.trans
    (MulEquiv.toAdditive (weilRestrictionCharacterMulEquiv σ hU H s))).toIntLinearEquiv

/-- In multiplicative notation `weilRestrictionCharacterEquiv` is `groupLikeEquiv`, followed by the
identification of the characters over `Lᵃˡ` with those over `Kᵃˡ`. -/
private theorem toMul_weilRestrictionCharacterEquiv [Algebra.IsSeparable K L]
    [hι : Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : Field.absoluteGaloisGroup K ⧸ U → additiveCharacterGroup H) :
    (weilRestrictionCharacterEquiv σ hU H s x).toMul =
      (algebraicClosureAlgEquivOfEmbedding K L σ).groupLikeScalarCongr
        (groupLikeEquiv (σ.bijective_autCongr_leftTransversalRep_smul hU s)
          fun t ↦ (x t).toMul) := by
  have : U.FiniteIndex := hU ▸ inferInstance
  -- `weilRestrictionCharacterMulEquiv` uses another `Fintype` instance
  obtain rfl : hι = Fintype.ofFinite _ := Subsingleton.elim _ _
  -- the definitions of the two equivalences and of the additive notation
  rfl

/-- The inverse of `weilRestrictionCharacterEquiv` in multiplicative notation. -/
private theorem toMul_weilRestrictionCharacterEquiv_symm [Algebra.IsSeparable K L]
    [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (χ : additiveCharacterGroup (.of K (Algebra.WeilRestriction K L H)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    ((weilRestrictionCharacterEquiv σ hU H s).symm χ t).toMul =
      (groupLikeEquiv (σ.bijective_autCongr_leftTransversalRep_smul hU s)).symm
        ((algebraicClosureAlgEquivOfEmbedding K L σ).groupLikeScalarCongr.symm χ.toMul) t := by
  obtain ⟨x, rfl⟩ := (weilRestrictionCharacterEquiv σ hU H s).surjective χ
  rw [toMul_weilRestrictionCharacterEquiv, LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply]

/-- The character of `Res_{L/K} G` attached to a family `x` of characters of `G`. It is the product
over the cosets `t` of the conjugates by `s t` of the pullbacks of `x t` along the projection
`(Res_{L/K} G)_L → G`. Here the isomorphism of `Lᵃˡ` with `Kᵃˡ` attached to `σ` transports a
character over `Lᵃˡ` to one over `Kᵃˡ`. -/
@[simp]
theorem val_weilRestrictionCharacterEquiv [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : Field.absoluteGaloisGroup K ⧸ U → additiveCharacterGroup H) :
    (weilRestrictionCharacterEquiv σ hU H s x).toMul.val =
      ∏ t, toAlgEquiv (leftTransversalRep U s t) •
        Algebra.TensorProduct.map (algebraicClosureAlgEquivOfEmbedding K L σ).toAlgHom
          (AlgHom.id K _) (factorProjection K L H (AlgebraicClosure L) (x t).toMul.val) := by
  have : Algebra.IsSeparable K L := .of_algHom K _ σ
  rw [toMul_weilRestrictionCharacterEquiv, groupLikeEquiv_apply, map_prod]
  refine (map_prod (GroupLike.valMonoidHom (AlgebraicClosure K)
    (AlgebraicClosure K ⊗[K] Algebra.WeilRestriction K L H)) _ _).trans
    (Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [AlgEquiv.groupLikeScalarCongr_smul, ← AlgEquiv.autCongr_symm, MulEquiv.apply_symm_apply]
  refine (ScalarAut.val_smul _ _).trans (congrArg (_ • ·) ?_)
  rw [AlgEquiv.val_groupLikeScalarCongr, BialgHom.val_mapGroupLike]

/-- The family of characters of `G` attached to a character `χ` of `Res_{L/K} G`. Its member at the
coset `t` is the restriction of the conjugate of `χ` by `(s t)⁻¹` along the inclusion
`factorInclusion` of the factor `G` over `Lᵃˡ`. Here the isomorphism of `Kᵃˡ` with `Lᵃˡ` attached to
`σ` transports a character over `Kᵃˡ` to one over `Lᵃˡ`. -/
@[simp]
theorem val_weilRestrictionCharacterEquiv_symm [Algebra.IsSeparable K L]
    (χ : additiveCharacterGroup (.of K (Algebra.WeilRestriction K L H)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    ((weilRestrictionCharacterEquiv σ hU H s).symm χ t).toMul.val =
      factorInclusion K L H (AlgebraicClosure L)
        (Algebra.TensorProduct.map (algebraicClosureAlgEquivOfEmbedding K L σ).symm.toAlgHom
          (AlgHom.id K _) ((toAlgEquiv (leftTransversalRep U s t))⁻¹ • χ.toMul.val)) := by
  have : U.FiniteIndex := hU ▸ inferInstance
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  rw [toMul_weilRestrictionCharacterEquiv_symm, groupLikeEquiv_symm_apply, ← map_inv,
    AlgEquiv.groupLikeScalarCongr_symm, ← AlgEquiv.groupLikeScalarCongr_smul]
  simp only [BialgHom.val_mapGroupLike, AlgEquiv.val_groupLikeScalarCongr, ScalarAut.val_smul]

/-- **The character group of `Res_{L/K} G` is the Galois module induced from that of `G`.** The
member at `t` of the family of `γ • χ` is the member at `γ⁻¹ • t` of the family of `χ`, moved by the
element `(s t)⁻¹ * γ * s (γ⁻¹ • t)` of `U`. -/
theorem weilRestrictionCharacterEquiv_symm_smul (γ : Field.absoluteGaloisGroup K)
    (χ : additiveCharacterGroup (.of K (Algebra.WeilRestriction K L H)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCharacterEquiv σ hU H s).symm (γ • χ) t =
      (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t) •
        (weilRestrictionCharacterEquiv σ hU H s).symm χ (γ⁻¹ • t) := by
  have : U.FiniteIndex := hU ▸ inferInstance
  have : Algebra.IsSeparable K L := .of_algHom K _ σ
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  let v := (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t)
  have hv : absoluteGaloisGroupExtend K L σ v = (U.monomialHom s γ).left t := by
    rw [← coe_absoluteGaloisGroupExtendEquiv_apply K L σ hU]
    exact congrArg Subtype.val ((absoluteGaloisGroupExtendEquiv K L σ hU).apply_symm_apply _)
  have hs : γ * leftTransversalRep U s (γ⁻¹ • t) =
      leftTransversalRep U s t * absoluteGaloisGroupExtend K L σ v := by
    rw [hv, monomialHom_left, transversal_mul_lWord]
  -- the same relation, read on `Lᵃˡ`
  have hγ := congrArg
    (fun g ↦ (algebraicClosureAlgEquivOfEmbedding K L σ).symm.autCongr (toAlgEquiv g)) hs
  simp only [map_mul, autCongr_absoluteGaloisGroupExtend] at hγ
  refine Additive.toMul.injective ?_
  simp only [toMul_smul, toMul_weilRestrictionCharacterEquiv_symm]
  rw [smul_groupLike_def, smul_groupLike_def, AlgEquiv.groupLikeScalarCongr_symm,
    AlgEquiv.groupLikeScalarCongr_smul]
  exact groupLikeEquiv_symm_smul (σ.bijective_autCongr_leftTransversalRep_smul hU s) hγ _

end TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

open Field.absoluteGaloisGroup

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
  [FiniteDimensional K L] {U : Subgroup (Field.absoluteGaloisGroup K)}
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)
  {H : _root_.CommHopfAlgCat.{u} L} (T : HopfIdeal L H) (s : U.LeftTransversal)

/-- **The characters of `Res_{L/K} T`**, for a closed subgroup `T` of `G`, are the families of
characters of `T` indexed by the cosets of `U`. This is
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv` for the group `T`, where `Res_{L/K} T` is
regarded as a closed subgroup of `Res_{L/K} G`. -/
noncomputable def weilRestrictionCharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U →
        CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H T)) ≃ₗ[ℤ]
      CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
        (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)) :=
  (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s).trans
    (CommHopfAlgCat.additiveCharacterLinearEquiv
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).symm)

/-- The identification of the characters is
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`, followed by the pullback along the
isomorphism of `Res_{L/K} T` with the closed subgroup of `Res_{L/K} G`. -/
theorem weilRestrictionCharacterEquiv_apply (x : Field.absoluteGaloisGroup K ⧸ U →
    CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H T)) :
    weilRestrictionCharacterEquiv σ hU T s x = CommHopfAlgCat.additiveCharacterLinearEquiv
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).symm
        (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s x) :=
  (rfl)

/-- The family of characters of `T` attached to a character `χ` of `Res_{L/K} T` is the one given by
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`, after the pullback along the isomorphism of
`Res_{L/K} T` with the closed subgroup of `Res_{L/K} G`. -/
theorem weilRestrictionCharacterEquiv_symm_apply
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K))) :
    (weilRestrictionCharacterEquiv σ hU T s).symm χ =
      (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s).symm
        (CommHopfAlgCat.additiveCharacterMap
          (CommHopfAlgCat.quotientWeilRestrictionIso K H T).hom χ) := by
  rw [weilRestrictionCharacterEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    CommHopfAlgCat.additiveCharacterLinearEquiv_symm_apply, CategoryTheory.Iso.symm_inv]

/-- **The characters of `Res_{L/K} T` are the Galois module induced from the characters of `T`.**
See `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul`. -/
theorem weilRestrictionCharacterEquiv_symm_smul (γ : Field.absoluteGaloisGroup K)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCharacterEquiv σ hU T s).symm (γ • χ) t =
      (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t) •
        (weilRestrictionCharacterEquiv σ hU T s).symm χ (γ⁻¹ • t) := by
  rw [weilRestrictionCharacterEquiv_symm_apply, weilRestrictionCharacterEquiv_symm_apply,
    CommHopfAlgCat.additiveCharacterMap_smul,
    CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul]

end TauCeti.HopfIdeal
