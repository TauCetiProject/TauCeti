/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Unramified splitting fields of tori

Over a nonarchimedean local field a torus is unramified if it splits over a finite
unramified extension. We take the extension inside a fixed algebraic closure, so
that the comparison with inertia uses the same closure as the geometric lattices.
An unramified splitting field makes every geometric character and cocharacter
inertia invariant.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] (T : TorusCommHopfAlgCat k)

/-- A finite unramified extension splitting the torus. The extension can be larger
than the minimal field of definition of its characters. -/
@[ext]
structure UnramifiedSplittingField where
  /-- The extension viewed in the chosen algebraic closure. -/
  field : IntermediateField k (AlgebraicClosure k)
  /-- The extension is finite. -/
  finite : Module.Finite k field
  /-- Containment in the maximal unramified extension. -/
  unramified : field ≤ maximalUnramifiedExtension k (AlgebraicClosure k)
  /-- The torus becomes a split torus over this extension. -/
  split : splitTorusCommHopfAlgProperty field
    (FiniteTypeCommHopfAlgCat.baseChange (K := field) T.obj)

/-- A torus is unramified if it has a finite unramified splitting field. -/
@[expose] def IsUnramified : Prop :=
  Nonempty T.UnramifiedSplittingField

variable {T}

/-- A split torus is already split over the bottom intermediate field. -/
theorem isUnramified_of_split (h : splitTorusCommHopfAlgProperty k T.obj) :
    T.IsUnramified :=
  ⟨⟨⊥, inferInstance, bot_le, h.baseChange _⟩⟩

namespace UnramifiedSplittingField

variable (L : T.UnramifiedSplittingField)

/-- Geometric characters can be computed in the splitting field. -/
theorem span_eq_top :
    Submodule.span L.field
      (Set.range (_root_.GroupLike.val (R := L.field) (A := L.field ⊗[k] T.obj.obj))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
      (splitTorusCommHopfAlgProperty.groupLikeSpanned _ _ L.split))

end UnramifiedSplittingField

namespace IsUnramified

variable (hT : T.IsUnramified) {σ : Field.absoluteGaloisGroup k} (hσ : σ ∈ inertiaSubgroup k)

include hT hσ

/-- Inertia fixes every geometric character of an unramified torus. -/
theorem smul_character (χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj) : σ • χ = χ := by
  obtain ⟨L⟩ := hT
  exact _root_.GroupLike.smul_eq_self_of_span_eq_top L.span_eq_top
    (σ := Field.absoluteGaloisGroup.toAlgEquiv σ)
    (fun a ↦ mem_inertiaSubgroup_iff.mp hσ _ (L.unramified a.property)) χ

/-- Inertia fixes every geometric cocharacter of an unramified torus. -/
theorem smul_cocharacter (μ : T.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice) :
    σ • μ = μ :=
  T.toMultiplicativeTypeCommHopfAlgCat.smul_cocharacter_eq_of_forall_smul_eq
    (hT.smul_character hσ) μ

end IsUnramified

end TauCeti.TorusCommHopfAlgCat
