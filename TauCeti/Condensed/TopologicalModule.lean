/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Module
public import TauCeti.Condensed.TopComparison

/-!
# The condensed module of a topological module

A topological module `E` over a ring `R` defines a condensed `R`-module `condensedModOfTop R E`
whose sections on a compact Hausdorff space `S` are the continuous maps `S → E`, with pointwise
operations, and whose restriction maps are precomposition. Its underlying condensed set is Mathlib's
`TopCat.toCondensedSet` (`TauCeti.forgetCondensedModOfTopIso`). This is how topological groups such
as the real line enter condensed mathematics. The analogue for light condensed modules is
`TauCeti.lightCondModOfTop`; both are cases of `TauCeti.moduleSheafCompHausLike`. When `E` carries
the discrete topology, `condensedModOfTop R E` agrees with the locally constant module sheaf
`(CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R E)`
(`TauCeti.condensedModOfTopIsoLocallyConstant`) and is therefore discrete
(`TauCeti.isDiscrete_condensedModOfTop`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture I, Example 1.5.
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti

variable (R : Type (u + 1)) [Ring R] (E : Type (u + 1)) [AddCommGroup E] [Module R E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E]

/-- The condensed module of a topological module `E`: its sections on a compact Hausdorff space
`S` are the continuous maps `S → E`. -/
noncomputable def condensedModOfTop : CondensedMod.{u} R :=
  moduleSheafCompHausLike.{u, u + 1} _ R E fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp

/-- Sections of `condensedModOfTop R E`, presented as continuous maps. -/
noncomputable def condensedModOfTopSectionsEquiv (S : CompHaus.{u}) :
    (condensedModOfTop R E).obj.obj (op S) ≃ₗ[R] C(S, E) :=
  moduleSheafCompHausLikeSectionsEquiv.{u, u + 1} _ R E _ S

variable {R E}

/-- Restricting a section of `condensedModOfTop R E` is precomposition. -/
@[simp]
theorem condensedModOfTopSectionsEquiv_map_apply {S T : CompHaus.{u}} (f : S ⟶ T)
    (φ : (condensedModOfTop R E).obj.obj (op T)) (x : S) :
    condensedModOfTopSectionsEquiv R E S ((condensedModOfTop R E).obj.map f.op φ) x =
      condensedModOfTopSectionsEquiv R E T φ (f x) :=
  moduleSheafCompHausLikeSectionsEquiv_map_apply.{u, u + 1} _ R E _ f φ x

variable (R E) in
/-- The underlying condensed set of `condensedModOfTop R E` is the condensed set of the space
`E`. -/
noncomputable def forgetCondensedModOfTopIso :
    (Condensed.forget R).obj (condensedModOfTop R E) ≅ (TopCat.of E).toCondensedSet :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (moduleSheafCompHausLikeForgetIso.{u, u + 1} _ R E _)

/-- On sections, `forgetCondensedModOfTopIso` is the identification of sections with continuous
maps. -/
@[simp]
theorem forgetCondensedModOfTopIso_hom_app_apply (S : CompHaus.{u})
    (φ : (condensedModOfTop R E).obj.obj (op S)) :
    (forgetCondensedModOfTopIso R E).hom.hom.app (op S) φ =
      condensedModOfTopSectionsEquiv R E S φ :=
  moduleSheafCompHausLikeForgetIso_hom_app_apply.{u, u + 1} _ R E _ S φ

section Discrete

variable [DiscreteTopology E]

variable (R E) in
/-- When `E` has the discrete topology, `condensedModOfTop R E` is the condensed module of locally
constant maps to `E`. -/
noncomputable def condensedModOfTopIsoLocallyConstant :
    condensedModOfTop R E ≅ (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R E) :=
  moduleSheafCompHausLikeIsoLocallyConstant.{u, u + 1} _ R E _

/-- On sections over `S`, `condensedModOfTopIsoLocallyConstant` regards a continuous map to the
discrete module `E` as a locally constant one. -/
@[simp]
theorem condensedModOfTopIsoLocallyConstant_hom_hom_app_apply (S : CompHaus.{u})
    (φ : (condensedModOfTop R E).obj.obj (op S)) (x : S) :
    ModuleCat.locallyConstantSectionsEquiv (ModuleCat.of R E) S
        ((condensedModOfTopIsoLocallyConstant R E).hom.hom.app (op S) φ) x =
      condensedModOfTopSectionsEquiv R E S φ x := by
  rw [ModuleCat.locallyConstantSectionsEquiv_eq]
  exact moduleSheafCompHausLikeIsoLocallyConstant_hom_hom_app_apply.{u, u + 1} _ R E _ S φ x

/-- On sections over `S`, the inverse of `condensedModOfTopIsoLocallyConstant` regards a locally
constant map to `E` as a continuous one. -/
@[simp]
theorem condensedModOfTopIsoLocallyConstant_inv_hom_app_apply (S : CompHaus.{u})
    (φ : ((CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R E)).obj.obj (op S)) (x : S) :
    condensedModOfTopSectionsEquiv R E S
        ((condensedModOfTopIsoLocallyConstant R E).inv.hom.app (op S) φ) x =
      ModuleCat.locallyConstantSectionsEquiv (ModuleCat.of R E) S φ x := by
  rw [ModuleCat.locallyConstantSectionsEquiv_eq]
  unfold condensedModOfTopIsoLocallyConstant condensedModOfTopSectionsEquiv
  exact moduleSheafCompHausLikeIsoLocallyConstant_inv_hom_app_apply.{u, u + 1} _ R E _ S φ x

/-- The condensed module of a discrete topological module is discrete. -/
instance isDiscrete_condensedModOfTop : Condensed.IsDiscrete (condensedModOfTop R E) :=
  Sheaf.isConstant_of_iso _ (condensedModOfTopIsoLocallyConstant R E ≪≫
    (CondensedMod.LocallyConstant.functorIsoDiscrete R).app (ModuleCat.of R E))

end Discrete

end TauCeti
