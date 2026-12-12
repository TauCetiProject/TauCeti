/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.Topology.Sheaves.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Topology.Sets.Opens

/-!
# Exactness of module sheaves on an open basis

A short complex of module sheaves is exact if it is exact on sections over every member of an
open basis. Applied to the affine basis, this detects exactness of a complex in any degree from
the global sections of its restrictions to affine opens. The converse need not hold, since
taking sections is only left exact.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Exactness on sections over an open basis implies exactness of a short complex of module
sheaves. -/
theorem _root_.CategoryTheory.ShortComplex.exact_of_isBasis_sectionsFunctor
    (S : ShortComplex X.Modules) {B : Set X.Opens}
    (hB : TopologicalSpace.Opens.IsBasis B)
    (h : ∀ U ∈ B, (S.map (Scheme.Modules.sectionsFunctor U)).Exact) : S.Exact := by
  refine (toSheaf X).reflects_exact_of_faithful _
    (TopCat.Sheaf.exact_of_isBasis hB ?_)
  intro U hU
  exact (ShortComplex.moduleCat_exact_iff _).1 (h U hU)

/-- A short complex is exact if its additive groups of sections are exact on all opens
contained in a member of an open cover. -/
theorem _root_.CategoryTheory.ShortComplex.exact_of_sections_le_cover
    (S : ShortComplex X.Modules) {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ (W : X.Opens) (j : ι), W ≤ U j →
      (S.map (Scheme.Modules.sectionsFunctor W ⋙ forget₂ _ AddCommGrpCat)).Exact) :
    S.Exact := by
  refine S.exact_of_isBasis_sectionsFunctor (TopologicalSpace.Opens.IsBasis.of_iSup_eq_top U hU) ?_
  rintro W ⟨j, hW⟩
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (ModuleCat _) AddCommGrpCat)]
  exact h W j hW

/-- Exactness of a complex of module sheaves in degree `j` follows from exactness in degree `j`
of the global sections of its restrictions to all affine opens. -/
theorem exactAt_of_forall_isAffineOpen {ι : Type*} {c : ComplexShape ι}
    (F : HomologicalComplex X.Modules c) (j : ι)
    (h : ∀ U : X.Opens, IsAffineOpen U →
      (((Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens)).mapHomologicalComplex c).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex c).obj F)).ExactAt j) :
    F.ExactAt j := by
  rw [HomologicalComplex.exactAt_iff]
  apply (F.sc j).exact_of_isBasis_sectionsFunctor X.isBasis_affineOpens
  intro U hU
  have h' := h U hU
  rw [HomologicalComplex.exactAt_iff,
    ← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (ModuleCat _) AddCommGrpCat)] at h'
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (ModuleCat _) AddCommGrpCat)]
  -- Global sections of the restriction to `U` are the sections over `U`, with the same maps.
  exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    ((F.sc j).X₁.restrictAppTopIso U) ((F.sc j).X₂.restrictAppTopIso U)
    ((F.sc j).X₃.restrictAppTopIso U)
    (Scheme.Modules.restrictFunctor_map_app_restrictAppTopIso_hom (F.sc j).f U).symm
    (Scheme.Modules.restrictFunctor_map_app_restrictAppTopIso_hom (F.sc j).g U).symm)).1 h'

end TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- A map of complexes of module sheaves is a quasi-isomorphism if it is one after restricting
to each affine open. -/
theorem quasiIso_of_restrictFunctor_map_affine {Y : Scheme.{u}} {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex Y.Modules c}
    (φ : K ⟶ L) (h : ∀ W : Y.Opens, IsAffineOpen W →
      QuasiIso (((restrictFunctor W.ι).mapHomologicalComplex c).map φ)) : QuasiIso φ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine isIso_of_isIso_restrictFunctor_map_affine _ fun W hW ↦ ?_
  let F := restrictFunctor W.ι
  let ψ := (F.mapHomologicalComplex c).map φ
  have : QuasiIso ψ := h W hW
  have : IsIso ((HomologicalComplex.homologyFunctor _ c i).map ψ) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ i).1 inferInstance
  let e := F.mapHomologicalComplexCompHomologyFunctorIso c i
  have he := e.hom.naturality φ
  simp only [Functor.comp_map] at he
  exact IsIso.of_isIso_fac_left he.symm

end AlgebraicGeometry.Scheme.Modules
