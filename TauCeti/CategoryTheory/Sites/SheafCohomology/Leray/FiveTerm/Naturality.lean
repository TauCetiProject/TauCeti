/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.FiveTerm.Basic

/-!
# Naturality of the low-degree Leray map

A morphism between two short exact sequences with injective middle terms commutes with
`Sheaf.H.lerayFiveTermMap`, the map `H¹(D, F) ⟶ H⁰(C, R¹ f_* F)` constructed from an injective
presentation `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` for the five-term sequence of the Leray spectral sequence. This
gives naturality of `Sheaf.H.lerayFiveTermMap` in the coefficient sheaf and its independence of the
injective presentation.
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

variable [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]

/-- The Leray map to degree-zero cohomology of the first derived direct image
commutes with maps of injective presentations. -/
theorem lerayFiveTermMap_naturality_of_shortComplexHom
    (hS : S.ShortExact) (hT : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (φ : S ⟶ T) (x : H S.X₁ 1) :
    lerayFiveTermMap adj c hT (H.map φ.τ₁ 1 x) =
      H.map ((pf.rightDerived 1).map φ.τ₁) 0 (lerayFiveTermMap adj c hS x) := by
  simp only [lerayFiveTermMap_apply_cokernel, lerayFiveTermCokernelMap_naturality adj c hS hT φ,
    ← H.map_comp_apply, pf.rightDerivedOneIsoCokernel_inv_naturality hS hT φ]

/-- The Leray map is natural in the coefficient sheaf, for any injective
presentations of its source and target. -/
theorem lerayFiveTermMap_naturality
    (hS : S.ShortExact) (hT : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (f : S.X₁ ⟶ T.X₁) (x : H S.X₁ 1) :
    lerayFiveTermMap adj c hT (H.map f 1 x) =
      H.map ((pf.rightDerived 1).map f) 0 (lerayFiveTermMap adj c hS x) := by
  simpa only [ShortComplex.ShortExact.homOfInjective_τ₁] using
    lerayFiveTermMap_naturality_of_shortComplexHom adj c hS hT (hS.homOfInjective f) x

end CategoryTheory.Sheaf.H
