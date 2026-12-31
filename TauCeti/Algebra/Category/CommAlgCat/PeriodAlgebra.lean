/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic
public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Module

/-!
# Period algebras and period coefficients

Let `k` be a commutative ring, `W(k)` its `p`-typical Witt vectors and `Λ` a `W(k)`-algebra. For a
`k`-algebra `b`, the period algebra is `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^`, the `p`-adic completion of the
base change to `Λ` of the Witt vectors of `b`. It is a functor `CommAlgCat.periodAlg p k Λ` from
`k`-algebras to `Λ`-algebras. For a `Λ`-algebra `K`, the period coefficients `b ↦ K ⊗_Λ P_Λ(b)` form
a functor `CommAlgCat.periodCoeff p k Λ K` to `K`-modules.

## Main definitions

* `CommAlgCat.periodAlg`: the functor `b ↦ P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` on `k`-algebras.
* `CommAlgCat.periodAlg_of_one_tmul_algebraMap`: the class of `1 ⊗ x` for `x : W(k)` is the
  image of `x` through `Λ`.
* `CommAlgCat.periodAlgModuleIso`: the underlying `Λ`-module of `P_Λ(b)` is the module-level
  `p`-adic completion of `Λ ⊗_{W(k)} W(b)`; it sends the class of `x` to the class of `x`
  (`CommAlgCat.periodAlgModuleIso_hom_app_of`, `CommAlgCat.periodAlgModuleIso_inv_app_of`).
* `CommAlgCat.periodCoeff`: the functor `b ↦ K ⊗_Λ P_Λ(b)` from `k`-algebras to `K`-modules.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.periodAlg`).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]
variable (Λ : Type v) [CommRing Λ] [Algebra (WittVector p k) Λ]

/-- The period algebra `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` of a `k`-algebra `b`, the `p`-adic completion
of the base change to `Λ` of the Witt vectors of `b`, as a functor from `k`-algebras to
`Λ`-algebras. -/
noncomputable abbrev periodAlg : CommAlgCat.{v} k ⥤ CommAlgCat.{v} Λ :=
  wittVector p k ⋙
    completedExtendScalars.{u, v, v} (WittVector p k) Λ (Ideal.span {(p : WittVector p k)})
      (Submodule.fg_span_singleton _) ⋙
    ObjectProperty.ι _

/-- The completion of `1 ⊗ x` for a scalar from `W(k)` is its image through `Λ` in the period
algebra. -/
theorem periodAlg_of_one_tmul_algebraMap (b : CommAlgCat.{v} k) (x : WittVector p k) :
    (AdicCompletion.of _ _
        (1 ⊗ₜ[WittVector p k] algebraMap (WittVector p k) ((wittVector p k).obj b) x) :
        (periodAlg p k Λ).obj b) = algebraMap Λ _ (algebraMap (WittVector p k) Λ x) := by
  let T := Λ ⊗[WittVector p k] (wittVector p k).obj b
  let I : Ideal Λ := (Ideal.span {(p : WittVector p k)}).map (algebraMap (WittVector p k) Λ)
  -- Unbundle `periodAlg` to use the scalar formula for `AdicCompletion`.
  change AdicCompletion.of (I.map (algebraMap Λ T)) T _ =
    algebraMap Λ (AdicCompletion (I.map (algebraMap Λ T)) T) _
  rw [AdicCompletion.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]

/-- The underlying `Λ`-module of the period algebra `P_Λ(b)` is the module-level `p`-adic completion
of `Λ ⊗_{W(k)} W(b)`, naturally in `b`. -/
noncomputable def periodAlgModuleIso :
    (wittVector p k ⋙ extendScalars.{u, v, v} (WittVector p k) Λ ⋙
      forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙ forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ)) ⋙
        ModuleCat.adicCompletion (Ideal.span {(p : Λ)}) ≅
      periodAlg p k Λ ⋙ forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙
        forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ) :=
  -- `p` generates the same ideal of `Λ` as its image from `W(k)`.
  Functor.isoWhiskerLeft _ (ModuleCat.adicCompletionCongr (Ideal.map_span_natCast _ p).symm) ≪≫
    Functor.isoWhiskerLeft (wittVector p k ⋙ extendScalars.{u, v, v} (WittVector p k) Λ)
      (adicCompletionModuleIso.{v, v} Λ
        ((Ideal.span {(p : WittVector p k)}).map (algebraMap (WittVector p k) Λ)))

/-- `periodAlgModuleIso` sends the class of `x` to the class of `x`. -/
@[simp]
theorem periodAlgModuleIso_hom_app_of (b : CommAlgCat.{v} k)
    (x : Λ ⊗[WittVector p k] (wittVector p k).obj b) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj,
      forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((periodAlgModuleIso p k Λ).hom.app b).hom (AdicCompletion.of _ _ x) =
        AdicCompletion.of _ _ x) := by
  simp only [periodAlgModuleIso, Iso.trans_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact (congrArg _ (ModuleCat.adicCompletionCongr_hom_app_of
    (Ideal.map_span_natCast (algebraMap (WittVector p k) Λ) p).symm
    (ModuleCat.of Λ (Λ ⊗[WittVector p k] (wittVector p k).obj b)) x)).trans
      (adicCompletionModuleIso_hom_app_of Λ _
        ((extendScalars.{u, v, v} (WittVector p k) Λ).obj ((wittVector p k).obj b)) x)

/-- The inverse of `periodAlgModuleIso` sends the class of `x` to the class of `x`. -/
@[simp]
theorem periodAlgModuleIso_inv_app_of (b : CommAlgCat.{v} k)
    (x : Λ ⊗[WittVector p k] (wittVector p k).obj b) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj,
      forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((periodAlgModuleIso p k Λ).inv.app b).hom (AdicCompletion.of _ _ x) =
        AdicCompletion.of _ _ x) :=
  (congrArg _ (periodAlgModuleIso_hom_app_of p k Λ b x).symm).trans
    (Iso.hom_inv_id_apply ((periodAlgModuleIso p k Λ).app b) _)

variable (K : Type v) [CommRing K] [Algebra Λ K]

/-- The period coefficients `b ↦ K ⊗_Λ P_Λ(b)` of a `Λ`-algebra `K`, as a functor from `k`-algebras
to `K`-modules. -/
noncomputable abbrev periodCoeff : CommAlgCat.{v} k ⥤ ModuleCat.{v} K :=
  periodAlg p k Λ ⋙ forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙
    forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ) ⋙ ModuleCat.extendScalars (algebraMap Λ K)

end CommAlgCat
