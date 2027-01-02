/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue.BaseChange
public import TauCeti.Algebra.Group.TypeTags.IntDual
public import TauCeti.NumberTheory.LocalField.CharacterValuation
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Functoriality
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Valuation against all geometric characters

Let k be any field and let L be a nonarchimedean local subextension of its algebraic closure
over which all geometric characters are defined. For a k-point, `geometricCharacterValuation`
evaluates each character over L and takes the normalized valuation (a uniformizer has value +1).
This integral functional is natural over a common field of definition. It vanishes on compact
subgroups if the embedding of k into L is continuous.

For a group of multiplicative type split over L, integral duality gives the functorial
cocharacter `MultiplicativeTypeCommHopfAlgCat.valuationCocharacter`. It too vanishes on compact
subgroups under the continuity hypothesis. This is the construction used for unramified tori.

If k is a nonarchimedean local field, both constructions are Galois fixed and independent of
the field of definition at fixed ramification index. The fields need not be nested or have
the same degree.
-/

public noncomputable section

open ValuativeRel TensorProduct WithConv

namespace TauCeti

variable {k H L M : Type*} [Field k] [Semiring H] [HopfAlgebra k H]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)]
  (hL : Function.Surjective (groupLikeScalarTowerHom (k := k)
    (K := AlgebraicClosure k) (L := L) (A := H)))

/-- Evaluate the integral functional over a field to which every geometric character
descends. Extension of characters is injective, so the descended character is unique.
No spanning condition on the coordinate algebra is needed. -/
def geometricCharacterValuation : WithConv (H →ₐ[k] k) →*
    (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H) →* Multiplicative ℤ) :=
  ((characterValuation L _ L).comp (AlgHom.pointsBaseChange L)).compl₂
    (MulEquiv.ofBijective _ ⟨groupLikeScalarTowerHom_injective, hL⟩).symm.toMonoidHom

/-- The pairing on a character defined over the chosen field is the normalized valuation
of its value in that field. -/
@[simp]
theorem geometricCharacterValuation_apply (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike L (L ⊗[k] H)) :
    geometricCharacterValuation hL x (groupLikeScalarTowerHom χ) =
      normalizedValuation L (χ.characterValue L (AlgHom.pointsBaseChange L x)) := by
  let e := MulEquiv.ofBijective _ ⟨groupLikeScalarTowerHom_injective, hL⟩
  have he : e.symm (groupLikeScalarTowerHom χ) = χ :=
    e.symm_apply_eq.mpr (MulEquiv.ofBijective_apply _ _ χ).symm
  rw [geometricCharacterValuation, MonoidHom.compl₂_apply, MulEquiv.coe_toMonoidHom, he,
    MonoidHom.comp_apply, characterValuation_apply]

/-- Pushing a point along a group morphism pulls back the characters in its valuation.
It suffices that both sets of characters descend to the same field. -/
theorem _root_.BialgHom.geometricCharacterValuation_mapDomain
    {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    (hL' : Function.Surjective (groupLikeScalarTowerHom (k := k)
      (K := AlgebraicClosure k) (L := L) (A := H'))) (x : WithConv (H →ₐ[k] k)) :
    geometricCharacterValuation hL' (φ.mapDomain x) =
      (geometricCharacterValuation hL x).comp
        (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
          φ).mapGroupLike := by
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨ψ, rfl⟩ := hL' χ
  rw [MonoidHom.comp_apply, ← φ.groupLikeScalarTowerHom_mapGroupLike,
    geometricCharacterValuation_apply, geometricCharacterValuation_apply,
    ← BialgHom.mapDomain_pointsBaseChange, _root_.GroupLike.characterValue_mapDomain]

open scoped TauCeti.PointTopology in
/-- The geometric valuation functional vanishes on compact subgroups. -/
theorem geometricCharacterValuation_eq_one_of_isCompact [TopologicalSpace k]
    (hc : Continuous (algebraMap k L))
    {U : Subgroup (WithConv (H →ₐ[k] k))} (hU : IsCompact (U : Set (WithConv (H →ₐ[k] k))))
    {x : WithConv (H →ₐ[k] k)} (hx : x ∈ U) : geometricCharacterValuation hL x = 1 := by
  have ht : Continuous (AlgHom.pointsBaseChange (k := k) (A := H) L) := by
    rw [AlgHom.pointsBaseChange_def, ← PointTopology.toMulEquiv_baseChangePointsContinuousMulEquiv]
    exact (PointTopology.baseChangePointsContinuousMulEquiv (K := L)).continuous.comp
      (AlgHom.continuous_mapValue (ψ := Algebra.ofId k L) hc)
  have hu := hU.image ht
  rw [← Subgroup.coe_map] at hu
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨ψ, rfl⟩ := hL χ
  rw [geometricCharacterValuation_apply, ← characterValuation_apply,
    hu.characterValuation_eq_one ⟨x, hx, rfl⟩, one_apply, one_apply]

/-- Test the value in the algebraic closure against an element of the field of definition. -/
theorem geometricCharacterValuation_eq_iff_of_extension [ValuativeRel (AlgebraicClosure k)]
    [ValuativeExtension L (AlgebraicClosure k)] (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) (a : Lˣ) :
    geometricCharacterValuation hL x χ = normalizedValuation L a ↔
      valuation (AlgebraicClosure k)
        (χ.characterValue _ (AlgHom.pointsBaseChange (AlgebraicClosure k) x) : AlgebraicClosure k) =
      valuation (AlgebraicClosure k) (algebraMap L (AlgebraicClosure k) a) := by
  obtain ⟨ψ, rfl⟩ := hL χ
  rw [geometricCharacterValuation_apply,
    _root_.GroupLike.characterValue_scalarTower_pointsBaseChange]
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_normalizedValuation_eq_iff_valuation_eq]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, ← (valuation L).veq_iff_eq,
    ← (valuation (AlgebraicClosure k)).veq_iff_eq, ValuativeExtension.veq_iff_veq]

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- Test the functional against a base-field element in the algebraic closure. Raising
the character value to the ramification index compensates for the change of normalization. -/
theorem geometricCharacterValuation_eq_iff [ValuativeRel (AlgebraicClosure k)]
    [ValuativeExtension k (AlgebraicClosure k)] (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) (a : kˣ) :
    geometricCharacterValuation hL x χ = normalizedValuation k a ↔
      valuation (AlgebraicClosure k)
        (χ.characterValue _ (AlgHom.pointsBaseChange (AlgebraicClosure k) x) : AlgebraicClosure k) ^
          ramificationIndex k L =
      valuation (AlgebraicClosure k) (algebraMap k (AlgebraicClosure k) a) := by
  have := ValuativeExtension.of_isNonarchimedeanLocalField k L
  have := ValuativeExtension.of_isNonarchimedeanLocalField_tower
    (N := AlgebraicClosure k) k L
  have h := geometricCharacterValuation_eq_iff_of_extension hL (x ^ ramificationIndex k L) χ
    (Units.map (algebraMap k L : k →* L) a)
  simpa only [map_pow, pow_apply, normalizedValuation_algebraMap,
    pow_left_inj (ramificationIndex_pos (K := k) (L := L)).ne', Units.val_pow_eq_pow_val,
    Units.coe_map, MonoidHom.coe_ofClass, ← IsScalarTower.algebraMap_apply k L (AlgebraicClosure k)]
    using h

/-- Valuation commutes with transport of a point even when the geometric characters
of the two groups descend to fields with the same ramification index. -/
theorem _root_.BialgHom.geometricCharacterValuation_mapDomain_of_ramificationIndex_eq
    {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k M] [Algebra M (AlgebraicClosure k)] [IsScalarTower k M (AlgebraicClosure k)]
    (hM : Function.Surjective (groupLikeScalarTowerHom (k := k)
      (K := AlgebraicClosure k) (L := M) (A := H')))
    (he : ramificationIndex k L = ramificationIndex k M) (x : WithConv (H →ₐ[k] k)) :
    geometricCharacterValuation hM (φ.mapDomain x) =
      (geometricCharacterValuation hL x).comp
        (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
          φ).mapGroupLike := by
  let := algebraicExtensionValuativeRel k (AlgebraicClosure k)
  have := algebraicExtension_valuativeExtension k (AlgebraicClosure k)
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨a, ha⟩ := normalizedValuation_surjective (K := k)
    (geometricCharacterValuation hM (φ.mapDomain x) χ)
  refine ha.symm.trans (Eq.symm ?_)
  rw [MonoidHom.comp_apply, geometricCharacterValuation_eq_iff hL,
    ← _root_.GroupLike.characterValue_mapDomain, BialgHom.mapDomain_pointsBaseChange, he]
  exact (geometricCharacterValuation_eq_iff hM _ χ a).mp ha.symm

/-- Independence of the field of definition and embedding at fixed ramification index. -/
theorem geometricCharacterValuation_eq [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra k M] [Algebra M (AlgebraicClosure k)]
    [IsScalarTower k M (AlgebraicClosure k)]
    (hM : Function.Surjective (groupLikeScalarTowerHom (k := k)
      (K := AlgebraicClosure k) (L := M) (A := H)))
    (he : ramificationIndex k L = ramificationIndex k M) :
    geometricCharacterValuation hL = geometricCharacterValuation hM := by
  refine MonoidHom.ext fun x ↦ ?_
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, TauCeti.Bialgebra.TensorProduct.map_id,
    BialgHom.mapGroupLike_id, MonoidHom.comp_id] using
    (BialgHom.id k H).geometricCharacterValuation_mapDomain_of_ramificationIndex_eq hM hL he.symm x

/-- The functional of a rational point is fixed by the absolute Galois group. -/
@[simp]
theorem geometricCharacterValuation_smul (x : WithConv (H →ₐ[k] k))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) :
    geometricCharacterValuation hL x (σ • χ) = geometricCharacterValuation hL x χ := by
  let := algebraicExtensionValuativeRel k (AlgebraicClosure k)
  have := algebraicExtension_valuativeExtension k (AlgebraicClosure k)
  have := ValuativeExtension.of_isNonarchimedeanLocalField_tower
    (N := AlgebraicClosure k) k L
  obtain ⟨a, ha⟩ := normalizedValuation_surjective (K := L) (geometricCharacterValuation hL x χ)
  refine Eq.trans ?_ ha
  rw [geometricCharacterValuation_eq_iff_of_extension,
    _root_.GroupLike.characterValue_smul_pointsBaseChange, Units.coe_map,
    MonoidHom.coe_ofClass, AlgEquiv.valuation_eq]
  exact (geometricCharacterValuation_eq_iff_of_extension hL x χ a).mp ha.symm

namespace MultiplicativeTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] (T : MultiplicativeTypeCommHopfAlgCat k)
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)]
  (hL : Submodule.span L
    (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] T.obj.obj))) = ⊤)

/-- The cocharacter taking the normalized valuation of every geometric character at a point.
The integral dual is identified here with actual cocharacters of the geometric fiber. -/
def valuationCocharacter :
    WithConv (T.obj.obj →ₐ[k] k) →* Multiplicative T.cocharacterLattice :=
  T.cocharacterLatticeLinearEquivDual.symm.toAddEquiv.toMultiplicative.toMonoidHom.comp
    (MonoidHom.intDualMulEquiv.toMonoidHom.comp
      (geometricCharacterValuation (groupLikeScalarTowerHom_surjective hL)))

/-- The integral functional of the valuation cocharacter on a geometric character. -/
@[simp]
theorem cocharacterLatticeLinearEquivDual_valuationCocharacter
    (x : WithConv (T.obj.obj →ₐ[k] k)) (χ : CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :
    T.cocharacterLatticeLinearEquivDual (T.valuationCocharacter hL x).toAdd χ =
      (geometricCharacterValuation (groupLikeScalarTowerHom_surjective hL) x χ.toMul).toAdd := by
  simpa [valuationCocharacter] using
    MonoidHom.toAdd_intDualMulEquiv_apply_ofMul
      (geometricCharacterValuation (groupLikeScalarTowerHom_surjective hL) x) χ.toMul

open CategoryTheory in
/-- The valuation cocharacter commutes with a morphism of groups of multiplicative type
over a common splitting field. No unramifiedness hypothesis is needed here. -/
theorem valuationCocharacter_mapDomain {S : MultiplicativeTypeCommHopfAlgCat k}
    (f : S ⟶ T) (hS : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] S.obj.obj))) = ⊤)
    (x : WithConv (T.obj.obj →ₐ[k] k)) :
    (S.valuationCocharacter hS (f.hom.hom.hom.mapDomain x)).toAdd =
      cocharacterMap f (T.valuationCocharacter hL x).toAdd := by
  apply cocharacterLattice_ext
  intro χ
  rw [cocharacterLatticeLinearEquivDual_cocharacterMap_apply,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    CommHopfAlgCat.toMul_additiveCharacterMap_eq_mapGroupLike,
    BialgHom.geometricCharacterValuation_mapDomain (groupLikeScalarTowerHom_surjective hL),
    MonoidHom.comp_apply]

open scoped TauCeti.PointTopology in
/-- The valuation cocharacter vanishes on compact subgroups. -/
theorem valuationCocharacter_eq_one_of_isCompact [TopologicalSpace k]
    (hc : Continuous (algebraMap k L))
    {U : Subgroup (WithConv (T.obj.obj →ₐ[k] k))}
    (hU : IsCompact (U : Set (WithConv (T.obj.obj →ₐ[k] k))))
    {x : WithConv (T.obj.obj →ₐ[k] k)} (hx : x ∈ U) : T.valuationCocharacter hL x = 1 := by
  apply Multiplicative.toAdd.injective
  apply cocharacterLattice_ext
  intro χ
  rw [cocharacterLatticeLinearEquivDual_valuationCocharacter,
    geometricCharacterValuation_eq_one_of_isCompact
      (groupLikeScalarTowerHom_surjective hL) hc hU hx]
  simp

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

open CategoryTheory in
/-- The valuation cocharacter commutes with a morphism of groups of multiplicative type
that split over extensions with the same ramification index. -/
theorem valuationCocharacter_mapDomain_of_ramificationIndex_eq
    {S : MultiplicativeTypeCommHopfAlgCat k}
    (f : S ⟶ T) {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra k M] [Algebra M (AlgebraicClosure k)]
    [IsScalarTower k M (AlgebraicClosure k)]
    (hM : Submodule.span M
      (Set.range (_root_.GroupLike.val (R := M) (A := M ⊗[k] S.obj.obj))) = ⊤)
    (he : ramificationIndex k L = ramificationIndex k M) (x : WithConv (T.obj.obj →ₐ[k] k)) :
    (S.valuationCocharacter hM (f.hom.hom.hom.mapDomain x)).toAdd =
      cocharacterMap f (T.valuationCocharacter hL x).toAdd := by
  apply cocharacterLattice_ext
  intro χ
  rw [cocharacterLatticeLinearEquivDual_cocharacterMap_apply,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    CommHopfAlgCat.toMul_additiveCharacterMap_eq_mapGroupLike,
    BialgHom.geometricCharacterValuation_mapDomain_of_ramificationIndex_eq
      (groupLikeScalarTowerHom_surjective hL) _ _ he, MonoidHom.comp_apply]

/-- Splitting fields with equal ramification indices give the same valuation cocharacter. -/
theorem valuationCocharacter_eq {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra k M] [Algebra M (AlgebraicClosure k)]
    [IsScalarTower k M (AlgebraicClosure k)]
    (hM : Submodule.span M
      (Set.range (_root_.GroupLike.val (R := M) (A := M ⊗[k] T.obj.obj))) = ⊤)
    (he : ramificationIndex k L = ramificationIndex k M) :
    T.valuationCocharacter hL = T.valuationCocharacter hM := by
  refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (cocharacterLattice_ext fun χ ↦ ?_)
  rw [cocharacterLatticeLinearEquivDual_valuationCocharacter,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    geometricCharacterValuation_eq (groupLikeScalarTowerHom_surjective hL)
      (groupLikeScalarTowerHom_surjective hM) he]

/-- The valuation cocharacter of a rational point is Galois fixed. -/
@[simp]
theorem cocharacterGaloisRepresentation_valuationCocharacter
    (x : WithConv (T.obj.obj →ₐ[k] k)) (σ : Field.absoluteGaloisGroup k) :
    T.cocharacterGaloisRepresentation σ (T.valuationCocharacter hL x).toAdd =
      (T.valuationCocharacter hL x).toAdd := by
  apply cocharacterLattice_ext
  intro χ
  rw [cocharacterGaloisRepresentation_apply_apply,
    cocharacterLatticeLinearEquivDual_valuationCocharacter,
    cocharacterLatticeLinearEquivDual_valuationCocharacter, CommHopfAlgCat.toMul_smul,
    ← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ⁻¹,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, geometricCharacterValuation_smul]

end MultiplicativeTypeCommHopfAlgCat

end TauCeti
