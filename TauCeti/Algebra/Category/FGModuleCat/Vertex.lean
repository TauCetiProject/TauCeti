/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Comma
public import TauCeti.Algebra.Category.FGModuleCat.End
public import TauCeti.CategoryTheory.Comma.Adjunction
public import TauCeti.CategoryTheory.Comma.Zero
public import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Category.FGModuleCat.Finrank
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Comma.Projection
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Dimension vectors of the vertex objects

The regular module at either vertex gives an indecomposable object over
any local coefficient ring. Right multiplication identifies the opposite coefficient
ring with the endomorphism ring at each vertex. Over a local ring the regular module at the source of a
comma object under a functor out of modules also gives an indecomposable object whenever
the structure map is epic. Over division rings, the dimension vector detects the zero
object and identifies the sink simple up to isomorphism. The effect of kernel
and cokernel reflection on dimensions follows from rank-nullity.
-/

public section

open CategoryTheory Limits ZeroObject
open scoped CategoryTheory.Comma

universe u v w z

open FGModuleCat

/-- Over a local ring, an epic structure map from the image of the regular module
gives an indecomposable object. Its endomorphisms are determined by their left components. -/
theorem CategoryTheory.Comma.indecomposable_of_epi_of_left_regular
    {D : Type u} [Ring D] [IsLocalRing D] {A : Type*} [Category* A] [Preadditive A]
    {F : FGModuleCat.{u} D ⥤ A} [F.Additive] [HasBinaryBiproducts (Comma F (𝟭 _))]
    {Y : A} (p : F.obj (of D D) ⟶ Y) [Epi p] :
    Indecomposable (⟨of D D, Y, p⟩ : Comma F (𝟭 _)) := by
  refine TauCeti.indecomposable_of_injective_of_isLocalRing
    (X := (⟨of D D, Y, p⟩ : Comma F (𝟭 _))) (R := D)
    (fun f ↦ f.left.hom.hom (1 : D)) ?_ rfl rfl ?_
  · intro f g h
    have he : f.left = g.left := FGModuleCat.hom_ext (LinearMap.ext_ring h)
    refine Comma.hom_ext _ _ he ((cancel_epi p).mp ?_)
    exact f.w.symm.trans ((congrArg (fun k ↦ F.map k ≫ p) he).trans g.w)
  · intro f
    let g : D →ₗ[D] D := f.left.hom.hom
    rw [Comma.comp_left, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    simpa using g.map_smul (g 1) (1 : D)

namespace CategoryTheory.Comma

noncomputable section

variable {D : Type u} [Ring D] {A : Type*} [Category* A] [HasZeroObject A]

/-- The regular module at the source, with zero target and zero structure map. -/
@[expose, simps left right hom, implicit_reducible]
def sourceObj [HasZeroMorphisms A] (F : FGModuleCat.{u} D ⥤ A) : Comma F (𝟭 A) :=
  ⟨of D D, 0, 0⟩

/-- The regular source object has zero target. -/
theorem isZero_sourceObj_right [HasZeroMorphisms A] (F : FGModuleCat.{u} D ⥤ A) :
    IsZero (sourceObj F).right := by
  rw [sourceObj_right]
  exact isZero_zero _

instance [HasZeroMorphisms A] (F : FGModuleCat.{u} D ⥤ A) : Epi (sourceObj F).hom :=
  ⟨fun g k _ ↦ (isZero_sourceObj_right F).eq_of_src g k⟩

/-- The regular source object has dimension vector `(1, 0)`. -/
@[simp]
theorem dimensionVector_sourceObj [StrongRankCondition D] {E : Type v} [Ring E] [Nontrivial E]
    [HasZeroObject (FGModuleCat.{w} E)] (F : FGModuleCat.{u} D ⥤ FGModuleCat.{w} E) :
    (sourceObj F).dimensionVector = (1, 0) := by
  simp [Prod.ext_iff]

section

variable [Preadditive A] (F : FGModuleCat.{u} D ⥤ A) [F.Additive]

/-- The regular source object is indecomposable over a local ring. -/
theorem indecomposable_sourceObj [IsLocalRing D] [HasBinaryBiproducts (Comma F (𝟭 _))] :
    Indecomposable (sourceObj F) :=
  indecomposable_of_epi_of_left_regular (F := F) (0 : F.obj (of D D) ⟶ 0)

private def sourceProjection :
    End (sourceObj F) ≃+* End (of D D) := by
  have hz : IsZero (sourceObj F).right := isZero_sourceObj_right F
  refine (fst F (𝟭 _)).mapEndRingEquivOfBijective (sourceObj F) ?_
  exact fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal

/-- Source scalars act by right multiplication at the source. -/
def sourceEnd : Dᵐᵒᵖ ≃+* End (sourceObj F) :=
  (regularEnd D).trans (sourceProjection F).symm

@[simp]
theorem sourceEnd_left (b : Dᵐᵒᵖ) :
    (sourceEnd F b).asHom.left = (regularEnd D b).asHom := by
  rw [sourceEnd, RingEquiv.trans_apply, sourceProjection, ← fst_map,
    Functor.map_mapEndRingEquivOfBijective_symm_apply_asHom]

@[simp]
theorem sourceEnd_symm_apply (f : End (sourceObj F)) :
    (sourceEnd F).symm f = MulOpposite.op (f.asHom.left.hom.hom (1 : D)) := by
  rw [sourceEnd, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, regularEnd_symm_apply,
    sourceProjection, Functor.mapEndRingEquivOfBijective_apply_asHom, fst_map]

end

variable {E : Type u} [Ring E] [Preadditive A] (F : A ⥤ FGModuleCat.{u} E) [F.Additive]

private def sinkProjection :
    End (atSink F (of E E)) ≃+* End (of E E) := by
  let X := atSink F (of E E)
  have hz : IsZero X.left := isZero_zero _
  refine (snd F (𝟭 _)).mapEndRingEquivOfBijective X ?_
  exact snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial

/-- Sink scalars act by right multiplication at the sink. -/
def sinkEnd : Eᵐᵒᵖ ≃+* End (atSink F (of E E)) :=
  (regularEnd E).trans (sinkProjection F).symm

@[simp]
theorem sinkEnd_right (a : Eᵐᵒᵖ) :
    (sinkEnd F a).asHom.right = (regularEnd E a).asHom := by
  rw [sinkEnd, RingEquiv.trans_apply, sinkProjection, ← snd_map,
    Functor.map_mapEndRingEquivOfBijective_symm_apply_asHom]

@[simp]
theorem sinkEnd_symm_apply (f : End (atSink F (of E E))) :
    (sinkEnd F).symm f = MulOpposite.op (f.asHom.right.hom.hom (1 : E)) := by
  rw [sinkEnd, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, regularEnd_symm_apply,
    sinkProjection, Functor.mapEndRingEquivOfBijective_apply_asHom, snd_map]

end

end CategoryTheory.Comma

/-- A map to the regular module over a local ring is indecomposable as a
comma object when the composites with mapped endomorphisms
determine the original endomorphisms of the other vertex. -/
theorem CategoryTheory.Comma.indecomposable_of_map_comp_injective
    {A : Type*} [Category* A] [HasZeroMorphisms A]
    {E : Type u} [Ring E] [IsLocalRing E] {F : A ⥤ FGModuleCat.{u} E} [F.PreservesZeroMorphisms]
    [HasBinaryBiproducts (Comma F (𝟭 _))] {X : A} (p : F.obj X ⟶ of E E)
    (hp : Function.Injective fun f : X ⟶ X ↦ F.map f ≫ p) :
    Indecomposable (⟨X, of E E, p⟩ : Comma F (𝟭 _)) := by
  let Y : Comma F (𝟭 _) := ⟨X, of E E, p⟩
  refine TauCeti.indecomposable_of_injective_of_isLocalRing
    (X := Y) (R := E) (fun f ↦ f.right.hom.hom (1 : E)) ?_ rfl rfl ?_
  · intro f g h
    have hr : f.right = g.right := FGModuleCat.hom_ext (LinearMap.ext_ring h)
    refine Comma.hom_ext _ _ (hp ?_) hr
    exact f.w.trans ((congrArg (fun a ↦ Y.hom ≫ (𝟭 _).map a) hr).trans g.w.symm)
  · intro f
    let g : E →ₗ[E] E := f.right.hom.hom
    rw [Comma.comp_right, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    simpa using g.map_smul (g 1) (1 : E)

/-- The regular module at the sink is indecomposable over a local ring. -/
theorem CategoryTheory.Comma.indecomposable_atSink {A : Type*} [Category* A] [HasZeroMorphisms A]
    [HasZeroObject A] {E : Type u} [Ring E] [IsLocalRing E]
    {F : A ⥤ FGModuleCat.{u} E} [F.PreservesZeroMorphisms]
    [HasBinaryBiproducts (Comma F (𝟭 _))] :
    Indecomposable (Comma.atSink F (of E E)) :=
  Comma.indecomposable_of_map_comp_injective (F := F) (X := 0) 0
    fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _

/-- A map from the regular module over a local ring is indecomposable as a
comma object when the composites with mapped endomorphisms
determine the original endomorphisms of the other vertex. -/
theorem CategoryTheory.Comma.indecomposable_of_comp_map_injective
    {A : Type*} [Category* A] [HasZeroMorphisms A]
    {E : Type u} [Ring E] [IsLocalRing E] {F : A ⥤ FGModuleCat.{u} E} [F.PreservesZeroMorphisms]
    [HasBinaryBiproducts (Comma (𝟭 _) F)] {X : A} (i : of E E ⟶ F.obj X)
    (hi : Function.Injective fun f : X ⟶ X ↦ i ≫ F.map f) :
    Indecomposable (⟨of E E, X, i⟩ : Comma (𝟭 _) F) := by
  let Y : Comma (𝟭 _) F := ⟨of E E, X, i⟩
  refine TauCeti.indecomposable_of_injective_of_isLocalRing
    (X := Y) (R := E) (fun f ↦ f.left.hom.hom (1 : E)) ?_ rfl rfl ?_
  · intro f g h
    have hl : f.left = g.left := FGModuleCat.hom_ext (LinearMap.ext_ring h)
    refine Comma.hom_ext _ _ hl (hi ?_)
    exact f.w.symm.trans ((congrArg (fun a ↦ (𝟭 _).map a ≫ Y.hom) hl).trans g.w)
  · intro f
    let g : E →ₗ[E] E := f.left.hom.hom
    rw [Comma.comp_left, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    simpa using g.map_smul (g 1) (1 : E)

/-- The regular module at the source is indecomposable over a local ring. -/
theorem CategoryTheory.Comma.indecomposable_atSource {A : Type*} [Category* A] [HasZeroMorphisms A]
    [HasZeroObject A] {E : Type u} [Ring E] [IsLocalRing E]
    {F : A ⥤ FGModuleCat.{u} E} [F.PreservesZeroMorphisms]
    [HasBinaryBiproducts (Comma (𝟭 _) F)] :
    Indecomposable (Comma.atSource F (of E E)) :=
  Comma.indecomposable_of_comp_map_injective (F := F) (X := 0) 0
    fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _

section

-- Over a trivial ring even the zero module has finrank one (Module.finrank_subsingleton).
variable {D : Type v} [Ring D] [Nontrivial D] {E : Type u} [Ring E] [StrongRankCondition E]
    [HasZeroObject (FGModuleCat.{w} D)] {F : FGModuleCat.{w} D ⥤ FGModuleCat.{u} E}

/-- The regular module at the sink has dimension vector `(0, 1)`. -/
@[simp]
theorem CategoryTheory.Comma.dimensionVector_atSink :
    (Comma.atSink F (of E E)).dimensionVector = (0, 1) := by
  simp [Prod.ext_iff]

/-- The regular module at the source has dimension vector `(1, 0)`. -/
@[simp]
theorem CategoryTheory.Comma.dimensionVector_atSource :
    (Comma.atSource F (of E E)).dimensionVector = (1, 0) := by
  simp [Prod.ext_iff]

end

section

variable {D : Type v} [DivisionRing D] {E : Type u} [DivisionRing E]
    {F : FGModuleCat.{w} D ⥤ FGModuleCat.{u} E}

/-- A representation with dimension vector `(0, 1)` is the sink simple. -/
theorem CategoryTheory.Comma.nonempty_iso_atSink_of_dimensionVector_eq
    [F.PreservesZeroMorphisms]
    (X : Comma F (𝟭 _)) (h : X.dimensionVector = (0, 1)) :
    Nonempty (X ≅ Comma.atSink F (of E E)) := by
  simp only [Prod.ext_iff, Comma.dimensionVector_fst, Comma.dimensionVector_snd,
    Nat.cast_eq_zero, Nat.cast_eq_one] at h
  have hz : IsZero X.left := isZero_iff_subsingleton.mpr
    ((Module.finrank_eq_zero_iff_of_free D X.left).mp h.1)
  have e := LinearEquiv.ofFinrankEq X.right E (h.2.trans (Module.finrank_self E).symm)
  exact ⟨Comma.isoMk hz.isoZero e.toFGModuleCatIso ((F.map_isZero hz).eq_of_src _ _)⟩

/-- Any two representations with the dimension of the sink simple are isomorphic. -/
theorem CategoryTheory.Comma.nonempty_iso_of_dimensionVector_eq_sink
    [F.PreservesZeroMorphisms] (X : Comma F (𝟭 _)) {Y : Comma F (𝟭 _)}
    (hX : X.dimensionVector = (0, 1)) (hY : Y.dimensionVector = (0, 1)) :
    Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := X.nonempty_iso_atSink_of_dimensionVector_eq hX
  obtain ⟨f⟩ := Y.nonempty_iso_atSink_of_dimensionVector_eq hY
  exact ⟨e ≪≫ f.symm⟩

/-- An indecomposable representation has nonzero dimension vector. -/
theorem CategoryTheory.Comma.dimensionVector_ne_zero [F.Additive]
    (X : Comma F (𝟭 _)) (hX : Indecomposable X) :
    X.dimensionVector ≠ 0 := by
  intro h
  apply hX.1
  simpa [Comma.isZero_iff, isZero_iff_subsingleton, Prod.ext_iff,
    Module.finrank_eq_zero_iff_of_free] using h

end

open CategoryTheory.Comma TauCeti

/-- The transpose of an indecomposable is monic outside the transposed source class. -/
theorem CategoryTheory.Adjunction.mono_transpose_iff_not_iso_atSource
    {A : Type*} [Category* A] [Preadditive A] [HasBinaryProducts A] [HasZeroObject A]
    {E : Type u} [DivisionRing E] {F : A ⥤ FGModuleCat.{u} E} {G : FGModuleCat.{u} E ⥤ A}
    [F.Additive] [G.Additive] (adj : G ⊣ F)
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y) :
    Mono (adj.commaEquivalence.inverse.obj Y).hom ↔
      ¬ Nonempty (Y ≅ adj.commaEquivalence.functor.obj (atSource F (of E E))) := by
  refine (FGModuleCat.mono_iff_not_iso_atSource F
    (adj.commaEquivalence.symm.indecomposable_functor_obj hY)).trans ?_
  apply not_congr
  exact ⟨fun ⟨i⟩ ↦ ⟨(adj.commaEquivalence.counitIso.app Y).symm ≪≫
      adj.commaEquivalence.functor.mapIso i⟩,
    fun ⟨i⟩ ↦ ⟨adj.commaEquivalence.inverse.mapIso i ≪≫
      (adj.commaEquivalence.unitIso.app _).symm⟩⟩

section

variable {D : Type u} [Ring D] {E : Type v} [Ring E]
    {F : FGModuleCat.{w} D ⥤ FGModuleCat.{z} E} {G : FGModuleCat.{z} E ⥤ FGModuleCat.{w} D}
    (adj : G ⊣ F)

/-- Transposing a structure map across an adjunction preserves both vertex dimensions. -/
@[simp]
theorem CategoryTheory.Adjunction.dimensionVector_commaEquivalence_functor_obj (X : Comma (𝟭 _) F) :
    (adj.commaEquivalence.functor.obj X).dimensionVector = X.dimensionVector := by
  rw [Adjunction.commaEquivalence_functor_obj]
  ext <;> simp

/-- Transposing back preserves both vertex dimensions. -/
@[simp]
theorem CategoryTheory.Adjunction.dimensionVector_commaEquivalence_inverse_obj (Y : Comma G (𝟭 _)) :
    (adj.commaEquivalence.inverse.obj Y).dimensionVector = Y.dimensionVector := by
  rw [Adjunction.commaEquivalence_inverse_obj]
  ext <;> simp

end

section

variable {D : Type u} [DivisionRing D] {E : Type v} [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{v} E} {G : FGModuleCat.{v} E ⥤ FGModuleCat.{u} D}
    (adj : G ⊣ F) [F.Additive] [G.Additive]

/-- An indecomposable whose dimension vector differs from the sink simple has epic
structure map. -/
theorem CategoryTheory.Indecomposable.epi_of_dimensionVector_ne
    {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    (hne : X.dimensionVector ≠ (0, 1)) : Epi X.hom := by
  apply (FGModuleCat.epi_iff_not_iso_atSink F hX).mpr
  rintro ⟨e⟩
  exact hne ((dimensionVector_eq_of_iso e).trans dimensionVector_atSink)

/-- The transpose is monic off the source simple among indecomposables. -/
theorem CategoryTheory.Adjunction.mono_transpose_of_dimensionVector_ne
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    (hne : Y.dimensionVector ≠ (1, 0)) : Mono (adj.commaEquivalence.inverse.obj Y).hom := by
  apply (adj.mono_transpose_iff_not_iso_atSource hY).mpr
  rintro ⟨e⟩
  exact hne ((dimensionVector_eq_of_iso e).trans
    ((adj.dimensionVector_commaEquivalence_functor_obj _).trans dimensionVector_atSource))

end

variable {D : Type v} [Ring D] {E : Type u} [Ring E] [IsNoetherianRing E]
    [HasRankNullity.{z} E] (F : FGModuleCat.{w} D ⥤ FGModuleCat.{z} E)

/-- At an epimorphism, kernel reflection subtracts the old sink dimension
from the dimension of the image of the source space under `F`. -/
theorem CategoryTheory.Comma.dimensionVector_kernelFunctor_obj
    (X : Comma F (𝟭 _)) [Epi X.hom] :
    dimensionVector ((kernelFunctor F).obj X) =
      (Module.finrank E (F.obj X.left) - X.dimensionVector.2, X.dimensionVector.1) := by
  have he := (AbelianK0.AdditiveInvariant.finrank E).map_shortExact
    (kernelSequence_shortExact X.hom)
  simp only [Prod.ext_iff, dimensionVector_fst, dimensionVector_snd, kernelFunctor_obj_left,
    kernelFunctor_obj_right, and_true]
  simp only [AbelianK0.AdditiveInvariant.finrank_obj, ShortComplex.kernelSequence_X₁,
    ShortComplex.kernelSequence_X₂, ShortComplex.kernelSequence_X₃] at he
  exact eq_sub_of_add_eq he.symm

/-- At a monomorphism, cokernel reflection subtracts the old source dimension
from the dimension of the image of the sink space under `F`. -/
theorem CategoryTheory.Comma.dimensionVector_cokernelFunctor_obj
    (Y : Comma (𝟭 _) F) [Mono Y.hom] :
    dimensionVector ((cokernelFunctor F).obj Y) =
      (Y.dimensionVector.2, Module.finrank E (F.obj Y.right) - Y.dimensionVector.1) := by
  have he := (AbelianK0.AdditiveInvariant.finrank E).map_shortExact
    (cokernelSequence_shortExact Y.hom)
  simp only [Prod.ext_iff, dimensionVector_fst, dimensionVector_snd, cokernelFunctor_obj_left,
    cokernelFunctor_obj_right, true_and]
  simp only [AbelianK0.AdditiveInvariant.finrank_obj, ShortComplex.cokernelSequence_X₁,
    ShortComplex.cokernelSequence_X₂, ShortComplex.cokernelSequence_X₃] at he
  exact eq_sub_of_add_eq' he.symm
