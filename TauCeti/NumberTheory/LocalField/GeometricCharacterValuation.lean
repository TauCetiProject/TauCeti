/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue.BaseChange
public import TauCeti.NumberTheory.LocalField.CharacterValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.RingHom.Basic
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Valuation against all geometric characters

If the group splits over an unramified extension, a rational point gives a Galois-fixed
integral functional on its geometric characters. Evaluate a character in the splitting field
and take the normalized valuation, giving a uniformizer value +1. To compare two fields,
compare the valuation of the geometric character with that of a base-field element in the
algebraic closure. The splitting fields may have different degrees and need not be nested.
-/

public noncomputable section

open ValuativeRel TensorProduct WithConv

namespace TauCeti

variable {k H L M : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)]
  (hL : Submodule.span L
    (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)

/-- Evaluate the integral functional in a splitting field embedded in the algebraic closure.
The splitting hypothesis makes extension of characters to the algebraic closure bijective. -/
def geometricCharacterValuation : WithConv (H →ₐ[k] k) →*
    (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H) →* Multiplicative ℤ) :=
  MonoidHom.mk' (fun x ↦ (characterValuation L _ L (AlgHom.pointsBaseChange L x)).comp
    (groupLikeScalarTowerEquiv (K := AlgebraicClosure k) hL).symm.toMonoidHom)
    fun x y ↦ MonoidHom.ext fun χ ↦ by simp

/-- The pairing on a character defined over the splitting field is the normalized valuation
of its value in that field. -/
@[simp]
theorem geometricCharacterValuation_apply (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike L (L ⊗[k] H)) :
    geometricCharacterValuation hL x (groupLikeScalarTowerHom χ) =
      normalizedValuation L (χ.characterValue L (AlgHom.pointsBaseChange L x)) := by
  rw [← groupLikeScalarTowerEquiv_apply hL]
  simp [geometricCharacterValuation]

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
  unfold geometricCharacterValuation
  rw [MonoidHom.mk'_apply, hu.characterValuation_eq_one ⟨x, hx, rfl⟩]
  rfl

/-- Test the value in the algebraic closure against an element of the splitting field. -/
theorem geometricCharacterValuation_eq_iff_of_extension [ValuativeRel (AlgebraicClosure k)]
    [ValuativeExtension L (AlgebraicClosure k)] (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) (a : Lˣ) :
    geometricCharacterValuation hL x χ = normalizedValuation L a ↔
      valuation (AlgebraicClosure k)
        (χ.characterValue _ (AlgHom.pointsBaseChange (AlgebraicClosure k) x) : AlgebraicClosure k) =
      valuation (AlgebraicClosure k) (algebraMap L (AlgebraicClosure k) a) := by
  obtain ⟨ψ, rfl⟩ := (groupLikeScalarTowerEquiv (K := AlgebraicClosure k) hL).surjective χ
  rw [groupLikeScalarTowerEquiv_apply, geometricCharacterValuation_apply,
    _root_.GroupLike.characterValue_scalarTower_pointsBaseChange,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_normalizedValuation_eq_iff_valuation_eq,
    Units.coe_map, MonoidHom.coe_ofClass, ← (valuation _).veq_iff_eq,
    ← (valuation _).veq_iff_eq, ValuativeExtension.veq_iff_veq]

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

private theorem valuativeExtensions [ValuativeRel (AlgebraicClosure k)]
    [ValuativeExtension k (AlgebraicClosure k)] :
    ValuativeExtension k L ∧ ValuativeExtension L (AlgebraicClosure k) := by
  have h : ValuativeExtension k L :=
    .of_continuous_algebraMap (algebraMap k L).continuous_of_isNonarchimedeanLocalField
  have := finite_of_valuativeExtension k L
  exact ⟨h, .of_isScalarTower (K := k)⟩

variable [IsUnramified k L]

/-- Compare with a nonzero base-field element in the algebraic closure. A uniformizer of
the base field is also a uniformizer of an unramified extension. -/
theorem geometricCharacterValuation_eq_iff [ValuativeRel (AlgebraicClosure k)]
    [ValuativeExtension k (AlgebraicClosure k)] (x : WithConv (H →ₐ[k] k))
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) (a : kˣ) :
    geometricCharacterValuation hL x χ = normalizedValuation k a ↔
      valuation (AlgebraicClosure k)
        (χ.characterValue _ (AlgHom.pointsBaseChange (AlgebraicClosure k) x) : AlgebraicClosure k) =
      valuation (AlgebraicClosure k) (algebraMap k (AlgebraicClosure k) a) := by
  obtain ⟨_, _⟩ := valuativeExtensions (k := k) (L := L)
  rw [← IsUnramified.normalizedValuation_algebraMap (L := L) a,
    geometricCharacterValuation_eq_iff_of_extension, Units.coe_map, MonoidHom.coe_ofClass,
    IsScalarTower.algebraMap_apply k L (AlgebraicClosure k)]

/-- Independence of two unramified splitting extensions, including their embeddings. -/
theorem geometricCharacterValuation_eq [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra k M] [Algebra M (AlgebraicClosure k)]
    [IsScalarTower k M (AlgebraicClosure k)] [IsUnramified k M]
    (hM : Submodule.span M
      (Set.range (_root_.GroupLike.val (R := M) (A := M ⊗[k] H))) = ⊤) :
    geometricCharacterValuation hL = geometricCharacterValuation hM := by
  let := algebraicExtensionValuativeRel k (AlgebraicClosure k)
  have := algebraicExtension_valuativeExtension k (AlgebraicClosure k)
  refine MonoidHom.ext fun x ↦ MonoidHom.ext fun χ ↦ ?_
  obtain ⟨a, ha⟩ := normalizedValuation_surjective (K := k) (geometricCharacterValuation hM x χ)
  exact ((geometricCharacterValuation_eq_iff hL x χ a).mpr
    ((geometricCharacterValuation_eq_iff hM x χ a).mp ha.symm)).trans ha

omit [IsUnramified k L] in
/-- The functional of a rational point is fixed by the absolute Galois group. -/
@[simp]
theorem geometricCharacterValuation_smul (x : WithConv (H →ₐ[k] k))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (χ : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)) :
    geometricCharacterValuation hL x (σ • χ) = geometricCharacterValuation hL x χ := by
  let := algebraicExtensionValuativeRel k (AlgebraicClosure k)
  have := algebraicExtension_valuativeExtension k (AlgebraicClosure k)
  obtain ⟨_, _⟩ := valuativeExtensions (k := k) (L := L)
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
  MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (T.cocharacterLatticeLinearEquivDual.symm
    (geometricCharacterValuation hL x).toAdditiveLeft.toIntLinearMap)) fun x y ↦ by
      apply Multiplicative.toAdd.injective
      apply T.cocharacterLatticeLinearEquivDual.injective
      ext χ
      simp

/-- Evaluate the valuation cocharacter against a geometric character. -/
@[simp↓]
theorem characterCocharacterPairing_valuationCocharacter (x : WithConv (T.obj.obj →ₐ[k] k))
    (χ : CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :
    T.characterCocharacterPairing χ (T.valuationCocharacter hL x).toAdd =
      (geometricCharacterValuation hL x χ.toMul).toAdd := by
  rw [characterCocharacterPairing_apply]
  simp [valuationCocharacter]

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
  rw [← characterCocharacterPairing_apply, characterCocharacterPairing_valuationCocharacter,
    geometricCharacterValuation_eq_one_of_isCompact hL hc hU hx]
  simp

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsUnramified k L]

/-- The cocharacter is unchanged by a change of unramified splitting field. -/
theorem valuationCocharacter_eq {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra k M] [Algebra M (AlgebraicClosure k)]
    [IsScalarTower k M (AlgebraicClosure k)] [IsUnramified k M]
    (hM : Submodule.span M
      (Set.range (_root_.GroupLike.val (R := M) (A := M ⊗[k] T.obj.obj))) = ⊤) :
    T.valuationCocharacter hL = T.valuationCocharacter hM := by
  refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (cocharacterLattice_ext fun χ ↦ ?_)
  rw [← characterCocharacterPairing_apply, ← characterCocharacterPairing_apply,
    characterCocharacterPairing_valuationCocharacter,
    characterCocharacterPairing_valuationCocharacter, geometricCharacterValuation_eq hL hM]

omit [IsUnramified k L] in
/-- The valuation cocharacter of a rational point is Galois fixed. -/
theorem cocharacterGaloisRepresentation_valuationCocharacter
    (x : WithConv (T.obj.obj →ₐ[k] k)) (σ : Field.absoluteGaloisGroup k) :
    T.cocharacterGaloisRepresentation σ (T.valuationCocharacter hL x).toAdd =
      (T.valuationCocharacter hL x).toAdd := by
  apply cocharacterLattice_ext
  intro χ
  rw [cocharacterGaloisRepresentation_apply_apply,
    ← characterCocharacterPairing_apply, ← characterCocharacterPairing_apply,
    characterCocharacterPairing_valuationCocharacter,
    characterCocharacterPairing_valuationCocharacter, CommHopfAlgCat.toMul_smul]
  exact congrArg Multiplicative.toAdd
    (geometricCharacterValuation_smul hL x (Field.absoluteGaloisGroup.toAlgEquiv (σ⁻¹)) χ.toMul)

end MultiplicativeTypeCommHopfAlgCat

end TauCeti
