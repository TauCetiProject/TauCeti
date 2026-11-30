/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.FiveTerm.Basic

/-!
# Naturality of the low-degree Leray map

A morphism between two short exact sequences with injective middle terms commutes with the
first non-edge map of the Leray sequence, in its cokernel presentation.
-/

public section

open CategoryTheory Abelian Limits AddCommGrpCat

namespace CategoryTheory.Sheaf.H

universe w w₁ w₂

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]
  {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} [pf.Additive]
  [PreservesFiniteLimits pf] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  {S T : ShortComplex (Sheaf K AddCommGrpCat.{w})}

variable [IsIso c]

omit [pf.Additive] [PreservesFiniteLimits pf] in
/-- The map from degree-zero cohomology to the cokernel cohomology is natural in a morphism
of short complexes. -/
theorem lerayFiveTermAux_naturality (φ : S ⟶ T) (y : H S.X₃ 0) :
    lerayFiveTermAux adj c (H.map φ.τ₃ 0 y) =
      H.map (cokernel.map (pf.map S.g) (pf.map T.g) (pf.map φ.τ₂) (pf.map φ.τ₃)
        (by rw [← pf.map_comp, φ.comm₂₃, pf.map_comp])) 0
          (lerayFiveTermAux adj c y) := by
  obtain ⟨z, rfl⟩ := (lerayEdge_zero_bijective adj c S.X₃).2 y
  rw [← lerayEdge_naturality, lerayFiveTermAux_lerayEdge, lerayFiveTermAux_lerayEdge,
    ← H.map_comp_apply, ← H.map_comp_apply]
  simp [cokernel.map]

/-- The cokernel-valued Leray map is natural in a morphism of the chosen short exact sequences
with injective middle terms. -/
theorem lerayFiveTermCokernelMap_naturality (hS : S.ShortExact) (hT : T.ShortExact)
    [Injective S.X₂] [Injective T.X₂] (φ : S ⟶ T) (x : H S.X₁ 1) :
    lerayFiveTermCokernelMap adj c hT (H.map φ.τ₁ 1 x) =
      H.map (cokernel.map (pf.map S.g) (pf.map T.g) (pf.map φ.τ₂) (pf.map φ.τ₃)
        (by rw [← pf.map_comp, φ.comm₂₃, pf.map_comp])) 0
          (lerayFiveTermCokernelMap adj c hS x) := by
  obtain ⟨y, rfl⟩ := δ_surjective hS 0 1 rfl inferInstance x
  rw [← δ_naturality 0 1 rfl hS hT φ, lerayFiveTermCokernelMap_δ, lerayFiveTermCokernelMap_δ]
  exact lerayFiveTermAux_naturality adj c φ y

end CategoryTheory.Sheaf.H
