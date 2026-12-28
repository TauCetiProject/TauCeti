/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Torus
public import TauCeti.NumberTheory.LocalField.GeometricCharacterValuation
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.RingHom.Basic
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The valuation map of an unramified torus

A point of an unramified torus over a local field defines a Galois-fixed element of
the cocharacter lattice. Its pairing with a character is computed using the normalized
valuation over any finite unramified splitting field. A uniformizer has value +1.
-/

public noncomputable section

open scoped TensorProduct
open ValuativeRel WithConv

namespace TauCeti.TorusCommHopfAlgCat.IsUnramified

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {T : TorusCommHopfAlgCat k} (hT : T.IsUnramified)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
private theorem span_of_split {L : Type u} [Field L] [Algebra k L]
    (h : splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) T.obj)) :
    Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] T.obj.obj))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
      (splitTorusCommHopfAlgProperty.groupLikeSpanned _ _ h))

-- Use the canonical local field structure on a finite intermediate field.
-- No topology on the algebraic closure is needed.
attribute [local instance] finiteIntermediateFieldValuativeRel finiteIntermediateFieldTopology
  finiteIntermediateField_isNonarchimedeanLocalField finiteIntermediateField_valuativeExtension

/-- The valuation homomorphism on the base points of an unramified torus. -/
def valuationCocharacter : WithConv (T.obj.obj →ₐ[k] k) →*
    Multiplicative T.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice :=
  let E := Classical.choice hT.nonempty_unramifiedSplittingField
  T.toMultiplicativeTypeCommHopfAlgCat.valuationCocharacter (span_of_split E.split)

/-- Any unramified splitting extension gives the same cocharacter, independently of its degree
and of the given embedding into the algebraic closure. -/
theorem valuationCocharacter_eq {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k L] [Algebra L (AlgebraicClosure k)]
    [IsScalarTower k L (AlgebraicClosure k)] [TauCeti.IsUnramified k L]
    (hL : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] T.obj.obj))) = ⊤) :
    hT.valuationCocharacter = T.toMultiplicativeTypeCommHopfAlgCat.valuationCocharacter hL := by
  let E := Classical.choice hT.nonempty_unramifiedSplittingField
  have := E.field.val.le_maximalUnramifiedExtension_iff.mp E.field.le_maximalUnramifiedExtension
  exact T.toMultiplicativeTypeCommHopfAlgCat.valuationCocharacter_eq (span_of_split E.split) hL

/-- The defining valuation comparison for all geometric characters. This test takes
place in the algebraic closure and makes no choice of splitting field. -/
theorem characterCocharacterPairing_valuationCocharacter_eq_iff
    [ValuativeRel (AlgebraicClosure k)] [ValuativeExtension k (AlgebraicClosure k)]
    (x : WithConv (T.obj.obj →ₐ[k] k)) (χ : CommHopfAlgCat.additiveCharacterGroup T.obj.obj)
    (a : kˣ) :
    T.toMultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing χ
        (hT.valuationCocharacter x).toAdd = (normalizedValuation k a).toAdd ↔
      valuation (AlgebraicClosure k)
        (χ.toMul.characterValue _ (AlgHom.pointsBaseChange (AlgebraicClosure k) x) :
          AlgebraicClosure k) =
      valuation (AlgebraicClosure k) (algebraMap k (AlgebraicClosure k) a) := by
  let E := Classical.choice hT.nonempty_unramifiedSplittingField
  have := E.field.val.le_maximalUnramifiedExtension_iff.mp E.field.le_maximalUnramifiedExtension
  rw [hT.valuationCocharacter_eq (span_of_split E.split),
    MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_valuationCocharacter,
    Multiplicative.toAdd.injective.eq_iff, geometricCharacterValuation_eq_iff]

/-- The valuation cocharacter is invariant under the absolute Galois group. -/
@[simp↓]
theorem smul_valuationCocharacter (x : WithConv (T.obj.obj →ₐ[k] k))
    (σ : Field.absoluteGaloisGroup k) :
    σ • (hT.valuationCocharacter x).toAdd = (hT.valuationCocharacter x).toAdd := by
  unfold valuationCocharacter
  dsimp only
  rw [MultiplicativeTypeCommHopfAlgCat.cocharacterLattice_smul_def,
    MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation_valuationCocharacter]

open scoped TauCeti.PointTopology in
/-- Every compact subgroup is in the kernel. -/
theorem valuationCocharacter_eq_one_of_isCompact
    {U : Subgroup (WithConv (T.obj.obj →ₐ[k] k))}
    (hU : IsCompact (U : Set (WithConv (T.obj.obj →ₐ[k] k))))
    {x : WithConv (T.obj.obj →ₐ[k] k)} (hx : x ∈ U) :
    hT.valuationCocharacter x = 1 := by
  let E := Classical.choice hT.nonempty_unramifiedSplittingField
  rw [valuationCocharacter]
  exact MultiplicativeTypeCommHopfAlgCat.valuationCocharacter_eq_one_of_isCompact _
    (span_of_split E.split)
    (algebraMap k _).continuous_of_isNonarchimedeanLocalField hU hx

end TauCeti.TorusCommHopfAlgCat.IsUnramified
