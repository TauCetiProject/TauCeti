/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction.Factor
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.Bialgebra.GroupLike.WeilRestriction
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure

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

## Main results

* `TauCeti.CommHopfAlgCat.val_weilRestrictionCharacterEquiv`: the character of a family, as a
  product of conjugates of pullbacks along the projection `(Res_{L/K} G)_L → G`.
* `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul`: the Galois action.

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

/-- The identification of the algebraic closures attached to `σ`, as an isomorphism over `K`. -/
private noncomputable abbrev closureEquiv : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K :=
  .ofCommutes (algebraicClosureRingEquiv K L σ) (algebraicClosureRingEquiv_algebraMap_base K L σ)

variable [FiniteDimensional K L] {U : Subgroup (Field.absoluteGaloisGroup K)}
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)

include hU in
/-- The representatives of the cosets of `U`, read on `Lᵃˡ`, move the structure map `L → Lᵃˡ` to the
distinct maps `L →ₐ[K] Lᵃˡ`. -/
private theorem bijective_autCongr_smul (s : U.LeftTransversal) :
    Function.Bijective fun t : Field.absoluteGaloisGroup K ⧸ U ↦
      (closureEquiv σ).symm.autCongr (toAlgEquiv (leftTransversalRep U s t)) •
        IsScalarTower.toAlgHom K L (AlgebraicClosure L) := by
  convert ((AlgEquiv.refl (R := K) (A₁ := L)).arrowCongr (closureEquiv σ).symm).bijective.comp
    (bijective_leftTransversalRep_smul σ hU s) using 2 with t
  ext x
  simp
  -- `toAlgEquiv` is the identity
  rfl

/-- An automorphism `τ` of `Lᵃˡ` over `L` acts on `Kᵃˡ` as its image in the absolute Galois group
of `K`. -/
private theorem autCongr_absoluteGaloisGroupExtend (τ : Field.absoluteGaloisGroup L) :
    (closureEquiv σ).symm.autCongr (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ)) =
      (toAlgEquiv τ).restrictScalars K :=
  AlgEquiv.ext fun x ↦ by
    refine ((closureEquiv σ).symm_apply_eq).2 ?_
    exact absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv K L σ τ x

variable (H : _root_.CommHopfAlgCat.{u} L) (s : U.LeftTransversal)

/-- `weilRestrictionCharacterEquiv` in multiplicative notation. -/
private noncomputable def weilRestrictionCharacterMulEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → geometricCharacterGroup H) ≃*
      geometricCharacterGroup (.of K (Algebra.WeilRestriction K L H)) :=
  haveI : U.FiniteIndex := hU ▸ inferInstance
  haveI : Algebra.IsSeparable K L := .of_algHom K _ σ
  letI := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  (groupLikeEquiv (bijective_autCongr_smul σ hU s)).trans (groupLikeScalarCongr (closureEquiv σ))

/-- **The character group of a Weil restriction.** Let `G` be an affine group scheme over `L` with
coordinate ring `H`. Let `σ` be an embedding of `L` in a separable closure of `K`, and let `U` be
the image of the absolute Galois group of `L` in that of `K`. The geometric characters of
`Res_{L/K} G` are the families of geometric characters of `G` indexed by the cosets of `U`. The
isomorphism depends on `σ` and on the representatives `s` of the cosets. See
`val_weilRestrictionCharacterEquiv` for a formula. -/
noncomputable def weilRestrictionCharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → additiveCharacterGroup H) ≃ₗ[ℤ]
      additiveCharacterGroup (.of K (Algebra.WeilRestriction K L H)) :=
  ((AddEquiv.funAdditive _ _).symm.trans
    (MulEquiv.toAdditive (weilRestrictionCharacterMulEquiv σ hU H s))).toIntLinearEquiv

/-- The character of `Res_{L/K} G` attached to a family `x` of characters of `G`. It is the product
over the cosets `t` of the conjugates by `s t` of the pullbacks of `x t` along the projection
`(Res_{L/K} G)_L → G`. Here the isomorphism of `Lᵃˡ` with `Kᵃˡ` attached to `σ` transports a
character over `Lᵃˡ` to one over `Kᵃˡ`. -/
theorem val_weilRestrictionCharacterEquiv [hι : Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : Field.absoluteGaloisGroup K ⧸ U → additiveCharacterGroup H) :
    (weilRestrictionCharacterEquiv σ hU H s x).toMul.val =
      ∏ t, toAlgEquiv (leftTransversalRep U s t) •
        Algebra.TensorProduct.map (AlgEquiv.ofCommutes (algebraicClosureRingEquiv K L σ)
          (algebraicClosureRingEquiv_algebraMap_base K L σ)).toAlgHom (AlgHom.id K _)
          (factorProjection K L H (AlgebraicClosure L) (x t).toMul.val) := by
  have h : (weilRestrictionCharacterEquiv σ hU H s x).toMul =
      ∏ t, toAlgEquiv (leftTransversalRep U s t) • groupLikeScalarCongr (closureEquiv σ)
        ((factorProjection K L H (AlgebraicClosure L)).mapGroupLike (x t).toMul) := by
    have : U.FiniteIndex := hU ▸ inferInstance
    have : Algebra.IsSeparable K L := .of_algHom K _ σ
    -- `weilRestrictionCharacterMulEquiv` uses another `Fintype` instance
    obtain rfl : hι = Fintype.ofFinite _ := Subsingleton.elim _ _
    let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
    refine (congrArg (groupLikeScalarCongr (closureEquiv σ))
      (groupLikeEquiv_apply (bijective_autCongr_smul σ hU s) fun t ↦ (x t).toMul)).trans ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ ↦ (groupLikeScalarCongr_smul _ _ _).trans ?_
    congr 1
    ext a
    simp
  rw [h]
  refine (map_prod (GroupLike.valMonoidHom (AlgebraicClosure K)
    (AlgebraicClosure K ⊗[K] Algebra.WeilRestriction K L H)) _ _).trans
    (Finset.prod_congr rfl fun t _ ↦ ?_)
  refine (ScalarAut.val_smul _ _).trans (congrArg (_ • ·) ?_)
  rw [val_groupLikeScalarCongr, BialgHom.val_mapGroupLike]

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
  let e := closureEquiv σ
  let v := (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t)
  have hv : absoluteGaloisGroupExtend K L σ v = (U.monomialHom s γ).left t := by
    rw [← coe_absoluteGaloisGroupExtendEquiv_apply K L σ hU]
    exact congrArg Subtype.val ((absoluteGaloisGroupExtendEquiv K L σ hU).apply_symm_apply _)
  -- the relation `γ * s (γ⁻¹ • t) = s t * v`, read on `Lᵃˡ`
  have hγ : e.symm.autCongr (toAlgEquiv γ) *
      e.symm.autCongr (toAlgEquiv (leftTransversalRep U s (γ⁻¹ • t))) =
      e.symm.autCongr (toAlgEquiv (leftTransversalRep U s t)) *
        (toAlgEquiv v).restrictScalars K := by
    rw [← autCongr_absoluteGaloisGroupExtend, hv, monomialHom_left, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, transversal_mul_lWord]
  have hy : (groupLikeScalarCongr e).symm (toAlgEquiv γ • χ.toMul) =
      e.symm.autCongr (toAlgEquiv γ) • (groupLikeScalarCongr e).symm χ.toMul := by
    rw [MulEquiv.symm_apply_eq, groupLikeScalarCongr_smul, MulEquiv.apply_symm_apply]
    congr 1
    ext a
    simp
  -- In multiplicative notation the family of `χ` is by definition that of `groupLikeEquiv` for the
  -- character over `Lᵃˡ` that corresponds to `χ`.
  exact congrArg Additive.ofMul ((congrArg (fun y ↦ (groupLikeEquiv
    (bijective_autCongr_smul σ hU s)).symm y t) hy).trans
      (groupLikeEquiv_symm_smul (bijective_autCongr_smul σ hU s) hγ _))

end TauCeti.CommHopfAlgCat
