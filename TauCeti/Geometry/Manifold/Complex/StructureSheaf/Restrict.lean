/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
-- These identify sections with bundled analytic maps and unfold their algebra pullbacks.
import all TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# Holomorphic functions on an open subset as functions on an open submanifold

An open subset `U` of a complex manifold `X` is itself a complex manifold. The holomorphic
functions on `U`, as sections over `U` of the structure sheaf of `X`, are the global sections of the
structure sheaf of the manifold `U`: this is the `ℂ`-algebra equivalence
`TauCeti.holomorphicStructureSheaf.openTopSectionsAlgEquiv`. In the same namespace, it is compatible
with restriction between open subsets (`openTopSectionsAlgEquiv_comp_restrictAlgHom`), with
restriction from `X` (`openTopSectionsAlgEquiv_comp_restrictAlgHom_top`,
`openTopSectionsAlgEquiv_map`) and with germs (`stalkPrecomp_subtypeVal_germ`).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- Sections of `holomorphicStructureSheaf I X` over an open subset `U` are canonically isomorphic
as a `ℂ`-algebra to global sections of `holomorphicStructureSheaf I U`. -/
def openTopSectionsAlgEquiv (U : Opens X) :
    (holomorphicStructureSheaf I X).obj.obj (op U) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I U).obj.obj (op ⊤) :=
  AlgEquiv.ofAlgHom
    ((restrictAlgHom I (X := U)
      (U := (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj U) (V := ⊤)
      fun x _ ↦ x.property).comp
      (precompAlgHom I U Subtype.val contMDiff_subtypeVal (op U)))
    (ContMDiffMap.compRightAlgHom ℂ ℂ
      (⟨fun x ↦ ⟨x, trivial⟩,
        (TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens U) _).1 contMDiff_id⟩ :
        C^ω⟮I, U; I, (⊤ : Opens U)⟯))
    -- Both composites are precomposition with a map that is definitionally the identity.
    rfl rfl

/-- `openTopSectionsAlgEquiv` evaluates a section on `U` at the underlying point of
`⊤ : Opens U`. -/
@[simp]
theorem openTopSectionsAlgEquiv_apply (U : Opens X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : ↥(⊤ : Opens U)) :
    toFun I U (op ⊤) (no_index (openTopSectionsAlgEquiv I U s)) x = toFun I X (op U) s x.val :=
  (rfl)

/-- `(openTopSectionsAlgEquiv I U).symm` evaluates a global section on `U` at `⟨x, trivial⟩`. -/
@[simp]
theorem openTopSectionsAlgEquiv_symm_apply (U : Opens X)
    (t : (holomorphicStructureSheaf I U).obj.obj (op ⊤)) (x : U) :
    toFun I X (op U) (no_index ((openTopSectionsAlgEquiv I U).symm t)) x =
      toFun I U (op ⊤) t ⟨x, trivial⟩ :=
  (rfl)

/-- `openTopSectionsAlgEquiv` intertwines `restrictAlgHom` along `V ≤ U` with `precompTopAlgHom`
along `Opens.inclusion`. -/
theorem openTopSectionsAlgEquiv_comp_restrictAlgHom {U V : Opens X} (h : V ≤ U) :
    (openTopSectionsAlgEquiv I V).toAlgHom.comp (restrictAlgHom I h) =
      (precompTopAlgHom I V (Opens.inclusion h) (contMDiff_inclusion h)).comp
        (openTopSectionsAlgEquiv I U).toAlgHom := by
  ext s x
  -- Explicit rewrites bridge the non-reducible section representations that simp cannot match.
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
    openTopSectionsAlgEquiv_apply, restrictAlgHom_apply, precompTopAlgHom_apply, precompTop_apply,
    openTopSectionsAlgEquiv_apply]

/-- Restricting global sections of `𝒪_X` to an open subset `U` and identifying `𝒪_X(U)` with
`𝒪_U(⊤)` agrees with global pullback along `Subtype.val : U → X`. -/
theorem openTopSectionsAlgEquiv_comp_restrictAlgHom_top (U : Opens X) :
    (openTopSectionsAlgEquiv I U).toAlgHom.comp (restrictAlgHom I (le_top : U ≤ ⊤)) =
      precompTopAlgHom I U Subtype.val contMDiff_subtypeVal := by
  ext s x
  -- Explicit rewrites bridge the non-reducible section representations that simp cannot match.
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, openTopSectionsAlgEquiv_apply,
    restrictAlgHom_apply, precompTopAlgHom_apply, precompTop_apply]

/-- Restricting a global section to `U` and viewing it on the manifold `U` is precomposition with
the inclusion of `U`. This is `openTopSectionsAlgEquiv_comp_restrictAlgHom_top` on elements, for
the restriction map of the presheaf. -/
@[simp]
theorem openTopSectionsAlgEquiv_map (U : Opens X)
    (g : (holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) :
    openTopSectionsAlgEquiv I U
        ((holomorphicStructureSheaf I X).presheaf.map (homOfLE le_top).op g) =
      precompTop I U Subtype.val contMDiff_subtypeVal g :=
  DFunLike.congr_fun (openTopSectionsAlgEquiv_comp_restrictAlgHom_top I U) g

/-- Pulling back along the inclusion of `U` the germ of a section over `U` gives the germ of the
same function on the manifold `U`. -/
theorem stalkPrecomp_subtypeVal_germ (U : Opens X) (u : U)
    (g : (holomorphicStructureSheaf I X).presheaf.obj (op U)) :
    stalkPrecomp I U Subtype.val contMDiff_subtypeVal u
      ((holomorphicStructureSheaf I X).presheaf.germ U u.val u.property g) =
      (holomorphicStructureSheaf I U).presheaf.germ ⊤ u trivial (openTopSectionsAlgEquiv I U g) :=
  (stalkPrecomp_germ I U Subtype.val contMDiff_subtypeVal u U u.property g).trans <|
    (congrArg ((holomorphicStructureSheaf I U).presheaf.germ _ u _)
      (precompAlgHom_apply I U _ contMDiff_subtypeVal (op U) g).symm).trans
      (germ_restrictAlgHom (X := U) (V := ⊤)
        (U := (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj U)
        (fun w _ ↦ w.property) u trivial
        (precompAlgHom I U Subtype.val contMDiff_subtypeVal (op U) g)).symm

end TauCeti.holomorphicStructureSheaf
