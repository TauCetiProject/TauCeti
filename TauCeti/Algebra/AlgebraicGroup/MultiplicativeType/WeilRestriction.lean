/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.WeilRestriction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Embeddings

/-!
# Weil restriction of tori and of groups of multiplicative type

Let `L/K` be a finite separable extension and let `T` be a group of multiplicative type over `L`.
This file shows that `Res_{L/K} T` is of multiplicative type over `K`, and that it is a torus if `T`
is a torus. It computes the character and cocharacter lattices with their Galois actions.

Fix an embedding `σ` of `L` in a separable closure of `K`. It identifies the absolute Galois group
of `L` with an open subgroup `U` of the absolute Galois group `Γ_K` of `K`. Choose representatives
`s t` of the cosets `t` in `Γ_K ⧸ U`. We construct isomorphisms

```text
(Γ_K ⧸ U → X^*(T)) ≃ X^*(Res_{L/K} T),    (Γ_K ⧸ U → X_*(T)) ≃ X_*(Res_{L/K} T).
```

An element `γ` of `Γ_K` moves the family of `y` to the family `t ↦ u_t • y (γ⁻¹ • t)`, where `u_t`
in `U` is given by `γ * s (γ⁻¹ • t) = s t * u_t`. So both lattices of `Res_{L/K} T` are induced from
the Galois modules of `T`. The pairing of `Res_{L/K} T` is the sum over `t` of the pairings of `T`.

## Main definitions

* `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestriction`,
  `TauCeti.TorusCommHopfAlgCat.weilRestriction`: the Weil restriction of a group of multiplicative
  type and of a torus.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestrictionCharacterEquiv`,
  `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestrictionCocharacterEquiv`: the characters and the
  cocharacters of `Res_{L/K} T` as families.

## Main results

* `TauCeti.multiplicativeTypeCommHopfAlgProperty.weilRestriction`,
  `TauCeti.torusCommHopfAlgProperty.weilRestriction`: the Weil restriction of a group of
  multiplicative type is of multiplicative type, and that of a torus is a torus.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.val_weilRestrictionCharacterEquiv`: the character of a
  family, as a product of conjugates of pullbacks along the projection `(Res_{L/K} T)_L → T`.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul`,
  `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestrictionCocharacterEquiv_symm_smul`: the Galois
  actions.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_weilRestriction`: the
  pairing.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and Lemma 14.39.
* A. Borel, *Automorphic L-functions*, §§4–5.
-/

public section

open scoped TensorProduct

namespace TauCeti

open _root_.Subgroup Algebra.WeilRestriction

universe u

section MulEquiv

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)

/-- The structure of an `L`-algebra on `Kᵃˡ` given by `σ`, written as a composite through `Lᵃˡ`. -/
@[reducible] private noncomputable def algebraicClosureAlgebraOfEmbedding :
    Algebra L (AlgebraicClosure K) :=
  ((algebraicClosureRingEquiv K L σ).toRingHom.comp (algebraMap L (AlgebraicClosure L))).toAlgebra

/-- The embedding `σ` is the identity on `K`. -/
private theorem isScalarTower_algebraicClosureAlgebraOfEmbedding :
    letI := algebraicClosureAlgebraOfEmbedding σ
    IsScalarTower K L (AlgebraicClosure K) := by
  let _ := algebraicClosureAlgebraOfEmbedding σ
  refine .of_algebraMap_eq fun x ↦ ?_
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  exact (algebraicClosureRingEquiv_algebraMap_base K L σ x).symm

variable [FiniteDimensional K L] {U : Subgroup (Field.absoluteGaloisGroup K)}
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)

include hU in
/-- The subgroup `U` is the stabilizer of the structure map `L → Kᵃˡ`. -/
private theorem mem_iff_smul_toAlgHom_eq (g : Field.absoluteGaloisGroup K) :
    letI := algebraicClosureAlgebraOfEmbedding σ
    haveI := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
    g ∈ U ↔ Field.absoluteGaloisGroup.toAlgEquiv g •
      IsScalarTower.toAlgHom K L (AlgebraicClosure K) =
        IsScalarTower.toAlgHom K L (AlgebraicClosure K) := by
  let _ := algebraicClosureAlgebraOfEmbedding σ
  have := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  have hσ (x : L) : algebraMap L (AlgebraicClosure K) x = σ x :=
    algebraicClosureRingEquiv_algebraMap K L σ x
  rw [← hU, mem_range_absoluteGaloisGroupExtend_iff, mem_galoisSubgroup_iff, AlgHom.ext_iff]
  refine forall_congr' fun x ↦ Subtype.ext_iff.trans (Eq.congr ?_ (hσ x).symm)
  refine (coe_absoluteGaloisGroupRestrictEquiv_apply K g _).trans ?_
  rw [← hσ]
  -- the action on embeddings is composition
  rfl

include hU in
/-- The representatives of the cosets of `U` move the structure map `L → Kᵃˡ` to the distinct
embeddings of `L`. -/
private theorem bijective_smul (s : U.LeftTransversal) :
    letI := algebraicClosureAlgebraOfEmbedding σ
    haveI := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
    Function.Bijective fun t : Field.absoluteGaloisGroup K ⧸ U ↦
      Field.absoluteGaloisGroup.toAlgEquiv (leftTransversalRep U s t) •
        IsScalarTower.toAlgHom K L (AlgebraicClosure K) := by
  let _ := algebraicClosureAlgebraOfEmbedding σ
  have := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  have key (g h : Field.absoluteGaloisGroup K) : (g : Field.absoluteGaloisGroup K ⧸ U) = h ↔
      Field.absoluteGaloisGroup.toAlgEquiv g • IsScalarTower.toAlgHom K L (AlgebraicClosure K) =
      Field.absoluteGaloisGroup.toAlgEquiv h • IsScalarTower.toAlgHom K L (AlgebraicClosure K) := by
    rw [QuotientGroup.eq, mem_iff_smul_toAlgHom_eq σ hU, map_mul, map_inv, mul_smul,
      inv_smul_eq_iff, eq_comm]
  refine ⟨fun t t' h ↦ ?_, fun φ ↦ ?_⟩
  · rw [← leftTransversalRep_mk U s t, ← leftTransversalRep_mk U s t']
    exact (key _ _).2 h
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (IsScalarTower.toAlgHom K L (AlgebraicClosure K)) φ
    obtain ⟨g, rfl⟩ := Field.absoluteGaloisGroup.toAlgEquiv.surjective g
    exact ⟨g, (key _ _).1 (leftTransversalRep_mk U s g)⟩

section Character

variable {H : Type u} [CommRing H] [HopfAlgebra L H]
  (hH : Submodule.span (AlgebraicClosure L)
    (Set.range (GroupLike.val (R := AlgebraicClosure L) (A := AlgebraicClosure L ⊗[L] H))) = ⊤)

/-- The families of geometric characters of `G` as the geometric characters of `Res_{L/K} G`. -/
private noncomputable def weilRestrictionCharacterMulEquiv (s : U.LeftTransversal) :
    (Field.absoluteGaloisGroup K ⧸ U → CommHopfAlgCat.geometricCharacterGroup (.of L H)) ≃*
      CommHopfAlgCat.geometricCharacterGroup (.of K (Algebra.WeilRestriction K L H)) :=
  letI := algebraicClosureAlgebraOfEmbedding σ
  haveI := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  letI : Algebra (AlgebraicClosure L) (AlgebraicClosure K) :=
    (algebraicClosureRingEquiv K L σ).toRingHom.toAlgebra
  haveI : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  haveI := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  haveI : U.FiniteIndex := hU ▸ inferInstance
  letI := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  (MulEquiv.piCongrRight fun _ ↦ groupLikeScalarTowerEquiv (K := AlgebraicClosure K) hH).trans
    (groupLikeEquiv (bijective_smul σ hU s))

/-- The character of a family is the product of the conjugates by the `s t` of the pullbacks along
the projection `(Res_{L/K} G)_L → G`, transported from `Lᵃˡ` to `Kᵃˡ`. -/
private theorem val_weilRestrictionCharacterMulEquiv
    [hι : Fintype (Field.absoluteGaloisGroup K ⧸ U)] (s : U.LeftTransversal)
    (x : Field.absoluteGaloisGroup K ⧸ U → CommHopfAlgCat.geometricCharacterGroup (.of L H)) :
    (weilRestrictionCharacterMulEquiv σ hU hH s x).val =
      ∏ t, Field.absoluteGaloisGroup.toAlgEquiv (leftTransversalRep U s t) •
        Algebra.TensorProduct.map (AlgEquiv.ofCommutes (algebraicClosureRingEquiv K L σ)
          (algebraicClosureRingEquiv_algebraMap_base K L σ)).toAlgHom (AlgHom.id K _)
          (factorProjection K L H (AlgebraicClosure L) (x t).val) := by
  let _ := algebraicClosureAlgebraOfEmbedding σ
  have := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  let _ : Algebra (AlgebraicClosure L) (AlgebraicClosure K) :=
    (algebraicClosureRingEquiv K L σ).toRingHom.toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  have := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  have h := groupLikeEquiv_apply (bijective_smul σ hU s) fun t ↦
    groupLikeScalarTowerEquiv (K := AlgebraicClosure K) hH (x t)
  refine (congrArg GroupLike.val (Eq.trans ?_ h)).trans ?_
  · -- `weilRestrictionCharacterMulEquiv` uses another `Fintype` instance
    have : U.FiniteIndex := hU ▸ inferInstance
    rw [Subsingleton.elim hι (Fintype.ofFinite _)]
    rfl
  refine (map_prod (GroupLike.valMonoidHom (AlgebraicClosure K)
    (AlgebraicClosure K ⊗[K] Algebra.WeilRestriction K L H)) _ _).trans
    (Finset.prod_congr rfl fun t _ ↦ ?_)
  refine (ScalarAut.val_smul _ _).trans (congrArg (_ • ·) ?_)
  rw [BialgHom.val_mapGroupLike, val_groupLikeScalarTowerEquiv]
  exact factorProjection_map _ _

/-- The Galois action on the characters of `Res_{L/K} G`, as an action on families. -/
private theorem weilRestrictionCharacterMulEquiv_symm_smul (s : U.LeftTransversal)
    (γ : Field.absoluteGaloisGroup K)
    (y : CommHopfAlgCat.geometricCharacterGroup (.of K (Algebra.WeilRestriction K L H)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCharacterMulEquiv σ hU hH s).symm (γ • y) t =
      (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t) •
        (weilRestrictionCharacterMulEquiv σ hU hH s).symm y (γ⁻¹ • t) := by
  let _ := algebraicClosureAlgebraOfEmbedding σ
  have := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  let _ : Algebra (AlgebraicClosure L) (AlgebraicClosure K) :=
    (algebraicClosureRingEquiv K L σ).toRingHom.toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  have := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  have : U.FiniteIndex := hU ▸ inferInstance
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  let u := (U.monomialHom s γ).left t
  let v := (absoluteGaloisGroupExtendEquiv K L σ hU).symm u
  have hv : absoluteGaloisGroupExtend K L σ v = u := by
    rw [← coe_absoluteGaloisGroupExtendEquiv_apply K L σ hU]
    exact congrArg Subtype.val ((absoluteGaloisGroupExtendEquiv K L σ hU).apply_symm_apply u)
  -- `u` as an automorphism of `Kᵃˡ` over `L`, acting as `v` acts on `Lᵃˡ`
  have huv (a : AlgebraicClosure L) : Field.absoluteGaloisGroup.toAlgEquiv (u : _)
      (algebraMap (AlgebraicClosure L) (AlgebraicClosure K) a) =
      algebraMap (AlgebraicClosure L) (AlgebraicClosure K)
        (Field.absoluteGaloisGroup.toAlgEquiv v a) := by
    rw [← hv]
    exact absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv K L σ v a
  let uL : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K :=
    AlgEquiv.ofCommutes (Field.absoluteGaloisGroup.toAlgEquiv (u : _)).toRingEquiv
      fun x ↦ (huv (algebraMap L _ x)).trans <| congrArg _ (AlgEquiv.commutes _ x)
  have hu : Field.absoluteGaloisGroup.toAlgEquiv γ *
      Field.absoluteGaloisGroup.toAlgEquiv (leftTransversalRep U s (γ⁻¹ • t)) =
      Field.absoluteGaloisGroup.toAlgEquiv (leftTransversalRep U s t) * uL.restrictScalars K := by
    have h := congrArg Field.absoluteGaloisGroup.toAlgEquiv
      (transversal_mul_lWord U (leftTransversalRep U s) t γ)
    rw [map_mul, map_mul] at h
    refine h.symm.trans (congrArg (HMul.hMul _) (AlgEquiv.ext fun x ↦ ?_))
    exact congrArg (fun g : U ↦ Field.absoluteGaloisGroup.toAlgEquiv (g : _) x)
      (monomialHom_left U s γ t).symm
  -- By definition `weilRestrictionCharacterMulEquiv` is `e` on each factor followed by
  -- `groupLikeEquiv`. So the claim is the formula for `groupLikeEquiv`, transported along `e`.
  let e := groupLikeScalarTowerEquiv (K := AlgebraicClosure K) hH
  refine e.injective ?_
  have h1 := groupLikeScalarTowerEquiv_smul (K := AlgebraicClosure K) hH uL
    (Field.absoluteGaloisGroup.toAlgEquiv v) huv
    ((weilRestrictionCharacterMulEquiv σ hU hH s).symm y (γ⁻¹ • t))
  have h2 := groupLikeEquiv_symm_smul (bijective_smul σ hU s) (i := t) (j := γ⁻¹ • t) (u := uL)
    (σ := Field.absoluteGaloisGroup.toAlgEquiv γ) hu y
  refine Eq.trans ?_ (h2.trans (Eq.trans ?_ h1.symm))
  · exact e.apply_symm_apply _
  · exact congrArg (uL • ·) (e.apply_symm_apply _).symm

end Character

end MulEquiv

section Property

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] {H : FiniteTypeCommHopfAlgCat.{u, u} L}

/-- **The Weil restriction of a group of multiplicative type is of multiplicative type**, for a
finite separable extension `L/K`. -/
theorem multiplicativeTypeCommHopfAlgProperty.weilRestriction
    (hH : multiplicativeTypeCommHopfAlgProperty L H) :
    multiplicativeTypeCommHopfAlgProperty K (.of K (Algebra.WeilRestriction K L H)) := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let _ := algebraicClosureAlgebraOfEmbedding σ
  have := isScalarTower_algebraicClosureAlgebraOfEmbedding σ
  let _ : Algebra (AlgebraicClosure L) (AlgebraicClosure K) :=
    (algebraicClosureRingEquiv K L σ).toRingHom.toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  rw [multiplicativeTypeCommHopfAlgProperty_iff, DiagonalizableGroup.groupLikeSpannedProperty_iff,
    Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
  exact span_groupLike_eq_top (bijective_smul σ rfl default)
    (span_groupLike_eq_top_of_scalarTower hH.span_groupLike_algebraicClosure_eq_top)

/-- **The Weil restriction of a torus is a torus**, for a finite separable extension `L/K`. -/
theorem torusCommHopfAlgProperty.weilRestriction (hH : torusCommHopfAlgProperty L H) :
    torusCommHopfAlgProperty K (.of K (Algebra.WeilRestriction K L H)) := by
  have hm := hH.multiplicativeType
  have := hm.torus_iff_isMulTorsionFree_geometricCharacterGroup.1 hH
  exact (hm.weilRestriction K).torus_iff_isMulTorsionFree_geometricCharacterGroup.2 <|
    (weilRestrictionCharacterMulEquiv IsSepClosed.lift rfl
      hm.span_groupLike_algebraicClosure_eq_top default).isMulTorsionFree_iff.1 inferInstance

/-- The Weil restriction of a group of multiplicative type along a finite separable extension. -/
@[expose] noncomputable def MultiplicativeTypeCommHopfAlgCat.weilRestriction
    (T : MultiplicativeTypeCommHopfAlgCat L) : MultiplicativeTypeCommHopfAlgCat K :=
  ⟨.of K (Algebra.WeilRestriction K L T.obj), T.property.weilRestriction K⟩

/-- The Weil restriction of a torus along a finite separable extension. -/
@[expose] noncomputable def TorusCommHopfAlgCat.weilRestriction
    (T : TorusCommHopfAlgCat L) : TorusCommHopfAlgCat K :=
  ⟨.of K (Algebra.WeilRestriction K L T.obj), T.property.weilRestriction K⟩

end Property

section Lattice

namespace MultiplicativeTypeCommHopfAlgCat

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] (σ : L →ₐ[K] SeparableClosure K)
  {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
  (T : MultiplicativeTypeCommHopfAlgCat L) (s : U.LeftTransversal)

/-- **The character lattice of the Weil restriction of a group of multiplicative type.** Let `σ` be
an embedding of `L` in a separable closure of `K`, and let `U` be the image of the absolute Galois
group of `L` in that of `K`. The geometric characters of `Res_{L/K} T` are the families of geometric
characters of `T` indexed by the cosets of `U`. The isomorphism depends on `σ` and on the
representatives `s` of the cosets. See `val_weilRestrictionCharacterEquiv` for a formula. -/
noncomputable def weilRestrictionCharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → CommHopfAlgCat.additiveCharacterGroup T.obj.obj) ≃ₗ[ℤ]
      CommHopfAlgCat.additiveCharacterGroup (T.weilRestriction K).obj.obj :=
  ((AddEquiv.funAdditive _ _).symm.trans (MulEquiv.toAdditive (weilRestrictionCharacterMulEquiv σ hU
    T.property.span_groupLike_algebraicClosure_eq_top s))).toIntLinearEquiv

/-- The character of `Res_{L/K} T` attached to a family `x` of characters of `T`. It is the product
over the cosets `t` of the conjugates by `s t` of the pullbacks of `x t` along the projection
`(Res_{L/K} T)_L → T`. Here the isomorphism of `Lᵃˡ` with `Kᵃˡ` attached to `σ` transports a
character over `Lᵃˡ` to one over `Kᵃˡ`. -/
theorem val_weilRestrictionCharacterEquiv [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : Field.absoluteGaloisGroup K ⧸ U → CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :
    (weilRestrictionCharacterEquiv σ hU T s x).toMul.val =
      ∏ t, Field.absoluteGaloisGroup.toAlgEquiv (leftTransversalRep U s t) •
        Algebra.TensorProduct.map (AlgEquiv.ofCommutes (algebraicClosureRingEquiv K L σ)
          (algebraicClosureRingEquiv_algebraMap_base K L σ)).toAlgHom (AlgHom.id K _)
          (factorProjection K L T.obj (AlgebraicClosure L) (x t).toMul.val) :=
  val_weilRestrictionCharacterMulEquiv σ hU T.property.span_groupLike_algebraicClosure_eq_top s
    fun t ↦ (x t).toMul

/-- **The character lattice of `Res_{L/K} T` is the Galois module induced from that of `T`.** The
member at `t` of the family of `γ • χ` is the member at `γ⁻¹ • t` of the family of `χ`, moved by the
element `(s t)⁻¹ * γ * s (γ⁻¹ • t)` of `U`. -/
theorem weilRestrictionCharacterEquiv_symm_smul (γ : Field.absoluteGaloisGroup K)
    (χ : CommHopfAlgCat.additiveCharacterGroup (T.weilRestriction K).obj.obj)
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCharacterEquiv σ hU T s).symm (γ • χ) t =
      (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t) •
        (weilRestrictionCharacterEquiv σ hU T s).symm χ (γ⁻¹ • t) :=
  congrArg Additive.ofMul (weilRestrictionCharacterMulEquiv_symm_smul σ hU
    T.property.span_groupLike_algebraicClosure_eq_top s γ χ.toMul t)

/-- **The cocharacter lattice of the Weil restriction of a group of multiplicative type.** The
cocharacters of `Res_{L/K} T` are the families of cocharacters of `T` indexed by the cosets of `U`.
The isomorphism is dual to `weilRestrictionCharacterEquiv`, see
`characterCocharacterPairing_weilRestriction`. -/
noncomputable def weilRestrictionCocharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → cocharacterLattice T) ≃ₗ[ℤ]
      cocharacterLattice (T.weilRestriction K) :=
  haveI : U.FiniteIndex := hU ▸ inferInstance
  letI := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  letI := Classical.decEq (Field.absoluteGaloisGroup K ⧸ U)
  (LinearEquiv.piCongrRight fun _ ↦ cocharacterLatticeLinearEquivDual T) ≪≫ₗ
    LinearMap.lsum ℤ (fun _ ↦ CommHopfAlgCat.additiveCharacterGroup T.obj.obj) ℤ ≪≫ₗ
      (weilRestrictionCharacterEquiv σ hU T s).symm.dualMap ≪≫ₗ
        (cocharacterLatticeLinearEquivDual (T.weilRestriction K)).symm

/-- **The pairing of characters and cocharacters of `Res_{L/K} T`** is the sum over the cosets of
`U` of the pairings of the members of the families. -/
theorem characterCocharacterPairing_weilRestriction [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : Field.absoluteGaloisGroup K ⧸ U → CommHopfAlgCat.additiveCharacterGroup T.obj.obj)
    (y : Field.absoluteGaloisGroup K ⧸ U → cocharacterLattice T) :
    characterCocharacterPairing (T.weilRestriction K) (weilRestrictionCharacterEquiv σ hU T s x)
        (weilRestrictionCocharacterEquiv σ hU T s y) =
      ∑ t, characterCocharacterPairing T (x t) (y t) := by
  rw [characterCocharacterPairing_apply, weilRestrictionCocharacterEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, characterCocharacterPairing_apply]
  rw [LinearMap.lsum_apply, LinearMap.sum_apply]
  -- the two sums differ only in the `Fintype` instance
  exact Finset.sum_congr (Finset.ext (by simp)) fun _ _ ↦ rfl

/-- **The cocharacter lattice of `Res_{L/K} T` is the Galois module induced from that of `T`.** The
member at `t` of the family of `γ • y` is the member at `γ⁻¹ • t` of the family of `y`, moved by the
element `(s t)⁻¹ * γ * s (γ⁻¹ • t)` of `U`. -/
theorem weilRestrictionCocharacterEquiv_symm_smul (γ : Field.absoluteGaloisGroup K)
    (y : cocharacterLattice (T.weilRestriction K)) (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCocharacterEquiv σ hU T s).symm
        (cocharacterGaloisRepresentation (T.weilRestriction K) γ y) t =
      cocharacterGaloisRepresentation T
        ((absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t))
          ((weilRestrictionCocharacterEquiv σ hU T s).symm y (γ⁻¹ • t)) := by
  have : U.FiniteIndex := hU ▸ inferInstance
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  obtain ⟨y, rfl⟩ := (weilRestrictionCocharacterEquiv σ hU T s).surjective y
  rw [LinearEquiv.symm_apply_apply]
  revert t
  rw [← funext_iff, LinearEquiv.symm_apply_eq]
  refine cocharacterLattice_ext fun χ ↦ ?_
  have key (χ : CommHopfAlgCat.additiveCharacterGroup (T.weilRestriction K).obj.obj)
      (y : Field.absoluteGaloisGroup K ⧸ U → cocharacterLattice T) :
      cocharacterLatticeLinearEquivDual _ (weilRestrictionCocharacterEquiv σ hU T s y) χ =
        ∑ t, characterCocharacterPairing T ((weilRestrictionCharacterEquiv σ hU T s).symm χ t)
          (y t) := by
    rw [← characterCocharacterPairing_weilRestriction σ hU T s, LinearEquiv.apply_symm_apply,
      characterCocharacterPairing_apply]
  rw [cocharacterGaloisRepresentation_apply_apply, key, key,
    ← Equiv.sum_comp (MulAction.toPerm γ⁻¹)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← characterCocharacterPairing_galois_invariant T
    ((absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t)),
    MulAction.toPerm_apply, ← weilRestrictionCharacterEquiv_symm_smul, smul_inv_smul]

end MultiplicativeTypeCommHopfAlgCat

end Lattice

end TauCeti
