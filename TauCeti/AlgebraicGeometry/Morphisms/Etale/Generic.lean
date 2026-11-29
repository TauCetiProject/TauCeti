/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.Localization.GenericFinitePresentation

/-!
# Generic étaleness and separability of function fields

A dominant morphism of integral schemes locally of finite type is étale on an open
neighbourhood of the generic point exactly when its extension of function fields is separable.
This uses the formal unramifiedness criterion in `Morphisms/FormallyUnramified.lean` and
`AlgebraicGeometry.Scheme.Hom.etaleAt_iff_stalkMap` after obtaining finite presentation
near the generic point by generic freeness.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- A dominant morphism of integral schemes locally of finite type is étale on an open
neighbourhood of the generic point precisely when its extension of function fields is separable. -/
theorem etaleAt_genericPoint_iff_isSeparable_functionField [LocallyOfFiniteType f] :
    (∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ f)) ↔
      letI := f.functionFieldMap.hom.toAlgebra
      Algebra.IsSeparable Y.functionField X.functionField := by
  rw [← f.formallyUnramified_stalkMap_genericPoint_iff_isSeparable_functionField]
  refine ⟨fun ⟨U, hxU, _⟩ ↦ f.formallyUnramified_stalkMap_of_isOpenImmersion_comp
    U.ι ⟨genericPoint X, hxU⟩, fun hfu ↦ ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (genericPoint X))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  obtain ⟨a, ha, hfp⟩ :=
    TauCeti.exists_finitePresentation_away_of_finiteType (R := Γ(Y, U)) (S := Γ(X, V))
  have haV : algebraMap Γ(Y, U) Γ(X, V) a ≠ 0 := by
    rw [RingHom.algebraMap_toAlgebra]
    simpa only [map_zero] using (f.appLE_injective_of_isDominant U V hVU).ne ha
  let r := algebraMap Γ(Y, U) Γ(X, V) a
  let W := X.basicOpen r
  have hxW : genericPoint X ∈ W := by
    rw [hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hxV⟩, hV.primeIdealOf_genericPoint,
      genericPoint_eq_bot_of_affine]
    exact haV
  have hWV : W ≤ f ⁻¹ᵁ U := (X.basicOpen_le r).trans hVU
  have : LocallyOfFinitePresentation (W.ι ≫ f) := by
    rw [← f.resLE_comp_ι hWV]
    have := HasRingHomProperty.resLE_basicOpen @LocallyOfFinitePresentation hU hV hVU r
      (RingHom.finitePresentation_algebraMap.mpr hfp)
    infer_instance
  have hfield : IsField (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [f.genericPoint_eq_of_isDominant]
    exact Field.toIsField Y.functionField
  let x : W := ⟨_, hxW⟩
  have hflat := RingHom.Flat.of_isField hfield (f.stalkMap (genericPoint X)).hom
  obtain ⟨O, hxO, hO⟩ := ((W.ι ≫ f).etaleAt_iff_stalkMap x).mpr
    ⟨(RingHom.Flat.respectsIso.stalkMap_comp_isOpenImmersion_iff W.ι f x).mpr hflat,
     (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff W.ι f x).mpr hfu⟩
  refine ⟨W.ι ''ᵁ O, ⟨x, hxO, rfl⟩, ?_⟩
  rw [← W.ι.isoImage_inv_ι O, Category.assoc, Category.assoc]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
