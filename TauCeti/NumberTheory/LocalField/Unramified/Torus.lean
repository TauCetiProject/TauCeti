/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Lattice
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting

/-!
# Unramified splitting fields of tori

Over a nonarchimedean local field a torus is unramified if it splits over a finite
unramified extension. We take the extension inside a fixed algebraic closure, so
that the comparison with inertia uses the same closure as the geometric lattices.
An unramified splitting field makes every geometric character and cocharacter
inertia invariant.
-/

public noncomputable section

open CategoryTheory ValuativeRel

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] (T : TorusCommHopfAlgCat k)

/-- A finite unramified extension splitting the torus. The extension can be larger
than the minimal field of definition of its characters. -/
@[ext]
structure UnramifiedSplittingField where
  /-- A finite unramified intermediate field of the chosen algebraic closure. -/
  field : FiniteUnramifiedSubextension k (AlgebraicClosure k)
  /-- The torus becomes a split torus over this extension. -/
  split : splitTorusCommHopfAlgProperty field.val
    (FiniteTypeCommHopfAlgCat.baseChange (K := field.val) T.obj)

/-- A torus is unramified if it has a finite unramified splitting field. -/
def IsUnramified : Prop :=
  Nonempty T.UnramifiedSplittingField

variable {T}

namespace UnramifiedSplittingField

variable (L : T.UnramifiedSplittingField)

instance finite : Module.Finite k L.field.val := by
  rw [← FiniteUnramifiedSubextension.unramifiedExtension_finrank k (AlgebraicClosure k) L.field]
  infer_instance

theorem le_maximalUnramifiedExtension :
    L.field.val ≤ maximalUnramifiedExtension k (AlgebraicClosure k) := by
  rw [← FiniteUnramifiedSubextension.unramifiedExtension_finrank k (AlgebraicClosure k) L.field]
  exact unramifiedExtension_le_maximalUnramifiedExtension k (AlgebraicClosure k) _

/-- A finite unramified splitting field witnesses unramifiedness. -/
theorem isUnramified (L : T.UnramifiedSplittingField) : T.IsUnramified :=
  ⟨L⟩

/-- Enlarge the splitting field inside the finite unramified subextensions. -/
def enlarge (M : FiniteUnramifiedSubextension k (AlgebraicClosure k)) (h : L.field ≤ M) :
    T.UnramifiedSplittingField where
  field := M
  split := by
    let _ : Algebra L.field.val M.val :=
      (IntermediateField.inclusion (show L.field.val ≤ M.val from h)).toAlgebra
    have : IsScalarTower k L.field.val M.val := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact (splitTorusCommHopfAlgProperty M.val).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L.field.val) k M.val T.obj)
      (L.split.baseChange M.val)

@[simp]
theorem enlarge_field (M : FiniteUnramifiedSubextension k (AlgebraicClosure k))
    (h : L.field ≤ M) : (L.enlarge M h).field = M :=
  (rfl)

end UnramifiedSplittingField

/-- Unramifiedness expressed in terms of a finite subfield of the maximal unramified
extension, with no choice of bundled splitting field. -/
theorem isUnramified_iff :
    T.IsUnramified ↔ ∃ L : IntermediateField k (AlgebraicClosure k), Module.Finite k L ∧
      L ≤ maximalUnramifiedExtension k (AlgebraicClosure k) ∧
      splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) T.obj) := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.field.val, inferInstance, L.le_maximalUnramifiedExtension, L.split⟩
  · rintro ⟨L, hL, hle, hs⟩
    let _ := finiteIntermediateFieldValuativeRel k (AlgebraicClosure k) L
    let _ := finiteIntermediateFieldTopology k (AlgebraicClosure k) L
    have := finiteIntermediateField_isNonarchimedeanLocalField k (AlgebraicClosure k) L
    have := finiteIntermediateField_valuativeExtension k (AlgebraicClosure k) L
    have := L.le_maximalUnramifiedExtension_iff.mp hle
    have hun : IsFiniteUnramifiedSubextension k (AlgebraicClosure k) L :=
      (isFiniteUnramifiedSubextension_iff_exists_eq_unramifiedExtension k _ _).mpr
        ⟨⟨Module.finrank k L, Module.finrank_pos⟩, L.eq_unramifiedExtension_finrank⟩
    exact (⟨⟨L, hun⟩, hs⟩ : T.UnramifiedSplittingField).isUnramified

/-- A split torus is unramified. -/
theorem isUnramified_of_split (h : splitTorusCommHopfAlgProperty k T.obj) :
    T.IsUnramified :=
  isUnramified_iff.mpr ⟨⊥, inferInstance, bot_le, h.baseChange _⟩

namespace IsUnramified

variable (hT : T.IsUnramified)

include hT in
theorem nonempty_unramifiedSplittingField : Nonempty T.UnramifiedSplittingField :=
  hT

include hT in
/-- Transport unramifiedness across an isomorphism of tori. -/
theorem of_iso {T' : TorusCommHopfAlgCat k} (e : T ≅ T') : T'.IsUnramified := by
  obtain ⟨L, hL, hle, hs⟩ := isUnramified_iff.mp hT
  refine isUnramified_iff.mpr ⟨L, hL, hle, ?_⟩
  exact (splitTorusCommHopfAlgProperty L).prop_of_iso
    ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := L)).mapIso
      ((torusCommHopfAlgProperty k).ι.mapIso e)) hs

variable {σ : Field.absoluteGaloisGroup k} (hσ : σ ∈ inertiaSubgroup k)

include hT hσ

/-- Inertia fixes every geometric character of an unramified torus. -/
theorem smul_character_eq_self_of_mem_inertiaSubgroup
    (χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj) : σ • χ = χ := by
  obtain ⟨L, _, hle, hs⟩ := isUnramified_iff.mp hT
  have hfix : ∀ x : L, σ • algebraMap L (AlgebraicClosure k) x =
      algebraMap L (AlgebraicClosure k) x :=
    fun x ↦ mem_inertiaSubgroup_iff.mp hσ _ (hle x.property)
  have h := CommHopfAlgCat.smul_eq_self_of_split (hs.groupLikeSpanned _ _) hfix
    (Additive.ofMul χ)
  have he := congrArg Additive.toMul h
  rw [CommHopfAlgCat.toMul_smul] at he
  exact he

/-- Inertia fixes every geometric cocharacter of an unramified torus. -/
theorem smul_cocharacter_eq_self_of_mem_inertiaSubgroup
    (μ : T.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice) : σ • μ = μ :=
  T.toMultiplicativeTypeCommHopfAlgCat.smul_cocharacter_eq_of_forall_smul_eq
    (hT.smul_character_eq_self_of_mem_inertiaSubgroup hσ) μ

end IsUnramified

end TauCeti.TorusCommHopfAlgCat
