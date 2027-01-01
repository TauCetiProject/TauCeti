/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Lattice
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.FieldTheory.Galois.FiberProduct

/-!
# Unramified splitting fields of tori

Over a nonarchimedean local field a torus is unramified if it splits over a finite
unramified extension. We take the extension inside a fixed algebraic closure, so
that the comparison with inertia uses the same closure as the geometric lattices.
An unramified splitting field makes every geometric character and cocharacter
inertia invariant, and conversely a torus whose geometric characters are inertia invariant is
unramified. An unramified torus also splits over the completion `Breve k` of the
maximal unramified extension.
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

/-- A finite unramified splitting field witnesses unramifiedness. -/
theorem isUnramified (L : T.UnramifiedSplittingField) : T.IsUnramified :=
  ⟨L⟩

/-- Enlarge the splitting field inside the finite unramified subextensions. -/
def enlarge (M : FiniteUnramifiedSubextension k (AlgebraicClosure k)) (h : L.field ≤ M) :
    T.UnramifiedSplittingField where
  field := M
  split := by
    let i := IntermediateField.inclusion (Subtype.coe_le_coe.mpr h)
    let := i.toAlgebra
    have := IsScalarTower.of_algHom i
    exact (splitTorusCommHopfAlgProperty M.val).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L.field.val) k M.val T.obj)
      (L.split.baseChange M.val)

@[simp]
theorem enlarge_field (M : FiniteUnramifiedSubextension k (AlgebraicClosure k))
    (h : L.field ≤ M) : (L.enlarge M h).field = M :=
  (rfl)

end UnramifiedSplittingField

/-- A torus is unramified exactly when it splits over a finite subextension of
the maximal unramified extension of `k`. -/
theorem isUnramified_iff :
    T.IsUnramified ↔ ∃ L : IntermediateField k (AlgebraicClosure k), Module.Finite k L ∧
      L ≤ maximalUnramifiedExtension k (AlgebraicClosure k) ∧
      splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) T.obj) := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.field.val, inferInstance, L.field.le_maximalUnramifiedExtension, L.split⟩
  · rintro ⟨L, hL, hle, hs⟩
    have hun := (isFiniteUnramifiedSubextension_iff_finite_and_le_maximalUnramifiedExtension
      k (AlgebraicClosure k) L).mpr ⟨hL, hle⟩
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

include hT in
/-- **An unramified torus splits over `Breve k`.** -/
theorem splitsOver_breve :
    MultiplicativeType.SplitsOver k (MaxUnramifiedCompletion.Breve k) T.obj.obj := by
  obtain ⟨L, _, hle, hs⟩ := isUnramified_iff.mp hT
  let i : L →ₐ[k] MaxUnramifiedCompletion.Breve k :=
    (Algebra.ofId (MaxUnramifiedCompletion.Unramified k)
      (MaxUnramifiedCompletion.Breve k)).restrictScalars k |>.comp
      (IntermediateField.inclusion hle)
  let := i.toAlgebra
  have := IsScalarTower.of_algHom i
  exact span_groupLike_eq_top_of_scalarTower (L := L)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp <|
      (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp (hs.groupLikeSpanned _ _))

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

/-- **A torus is unramified exactly when inertia acts trivially on its character lattice.** -/
theorem isUnramified_iff_forall_mem_inertiaSubgroup_smul_eq :
    T.IsUnramified ↔ ∀ σ ∈ inertiaSubgroup k,
      ∀ χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj, σ • χ = χ := by
  refine ⟨fun hT σ hσ ↦ hT.smul_character_eq_self_of_mem_inertiaSubgroup hσ, fun h ↦ ?_⟩
  -- The torus splits over a finite Galois extension `E`, and hence over `E ∩ kᵘʳ`.
  obtain ⟨E, hE⟩ := T.property.exists_finiteGalois_split
  have hE' := (T.property.splitTorusCommHopfAlgProperty_baseChange_iff_forall_smul_eq E).mp hE
  let U := maximalUnramifiedExtension k (AlgebraicClosure k)
  refine isUnramified_iff.mpr ⟨E.toIntermediateField ⊓ U, ?_, inf_le_right, ?_⟩
  · have hle : E.toIntermediateField ⊓ U ≤ E.toIntermediateField := inf_le_left
    exact .of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  refine (T.property.splitTorusCommHopfAlgProperty_baseChange_iff_forall_smul_eq _).mpr
    fun σ hσ χ ↦ ?_
  -- The automorphisms fixing `E ∩ kᵘʳ` are generated by those fixing `E` and by inertia.
  have hmem : σ ∈ (E.toIntermediateField ⊓ U).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ hσ ⟨x, hx⟩
  rw [IntermediateField.fixingSubgroup_inf_of_normal_right, ← inertiaSubgroup_def] at hmem
  let N : Subgroup (Field.absoluteGaloisGroup k) := (MulDistribMulAction.toMulAut
    (Field.absoluteGaloisGroup k) (CommHopfAlgCat.geometricCharacterGroup T.obj.obj)).ker
  have hN {τ : Field.absoluteGaloisGroup k} : τ ∈ N ↔
      ∀ χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj, τ • χ = χ := by
    simp only [N, MonoidHom.mem_ker, MulEquiv.ext_iff, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, MulAut.one_apply]
  have hle : E.toIntermediateField.fixingSubgroup ⊔ inertiaSubgroup k ≤ N := sup_le
    (fun τ hτ ↦ hN.mpr <| hE' τ fun a ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ a a.property)
    fun τ hτ ↦ hN.mpr (h τ hτ)
  exact hN.mp (hle hmem) χ

end TauCeti.TorusCommHopfAlgCat
