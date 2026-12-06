/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.Topology.Sheaves.Exact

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
