/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicSheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The structure sheaf of the complex line

`isHolomorphicSection_iff_contMDiff` identifies the sections of
`holomorphicSheaf` with manifold-analytic functions. In the scalar case,
`holomorphicStructureSheafIsoHolomorphicSheaf` identifies the sheaf of types
underlying `holomorphicStructureSheaf 𝓘(ℂ) ℂ` with `holomorphicSheaf ℂ`,
preserving section values in both directions.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- For maps from an open subset of `ℂ` to a normed complex vector space, the holomorphic
section predicate agrees with manifold analyticity for the identity models. -/
theorem isHolomorphicSection_iff_contMDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Opens (TopCat.of ℂ)} {f : U → E} :
    IsHolomorphicSection f ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω f := by
  rw [isHolomorphicSection_iff]
  constructor
  · rintro ⟨g, hg, hfg⟩
    have h : ContDiffOn ℂ ω g (U : Set ℂ) := hg.contDiffOn U.isOpen.uniqueDiffOn
    have hf : f = g ∘ Subtype.val := funext hfg
    rw [hf]
    exact h.contMDiff_comp_subtypeVal
  · intro hf
    obtain ⟨g, hg, hfg⟩ := hf.exists_contDiffOn_extend
    exact ⟨g, U.isOpen.analyticOn_iff_analyticOnNhd.mp hg.analyticOn, fun x ↦ (hfg x).symm⟩

/-- On the complex line, forgetting the rings of the manifold structure sheaf gives the
holomorphic sheaf of types, by identifying sections with the same underlying function. -/
def holomorphicStructureSheafIsoHolomorphicSheaf :
    (sheafCompose (Opens.grothendieckTopology (TopCat.of ℂ)) (forget CommRingCat)).obj
      (holomorphicStructureSheaf 𝓘(ℂ) ℂ) ≅ holomorphicSheaf ℂ :=
  ObjectProperty.isoMk _ <| (NatIso.ofComponents
    (fun U ↦
      ({
        toFun := fun f ↦ ⟨f, isHolomorphicSection_iff_contMDiff.mpr
          (holomorphicStructureSheaf.contMDiff f)⟩
        invFun := fun f ↦ holomorphicStructureSheaf.ofContMDiff f.val
          (isHolomorphicSection_iff_contMDiff.mp f.property)
        left_inv := fun f ↦ holomorphicStructureSheaf.ext fun x ↦
          holomorphicStructureSheaf.ofContMDiff_apply _ _ x
        right_inv := fun f ↦ Subtype.ext (funext fun x ↦
          holomorphicStructureSheaf.ofContMDiff_apply _ _ x) } :
        (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U ≃
          (holomorphicPresheaf ℂ).obj U).toIso)
    (by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro f
      exact Subtype.ext (funext fun x ↦ holomorphicStructureSheaf.map_apply i f x))) ≪≫
    eqToIso (holomorphicSheaf_obj (E := ℂ)).symm

/-- The forward comparison preserves the value of a section at each point, read on the target
via the presheaf identification `holomorphicSheaf_obj`. -/
@[simp]
theorem holomorphicStructureSheafIsoHolomorphicSheaf_hom_app_apply
    {U : (Opens (TopCat.of ℂ))ᵒᵖ} (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U)
    (x : ↥(unop U)) :
    Subtype.val (p := IsHolomorphicSection (U := unop U))
      (eqToHom (Functor.congr_obj (holomorphicSheaf_obj (E := ℂ)) U)
        (ConcreteCategory.hom (X := (forget CommRingCat).obj
          ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U))
          (holomorphicStructureSheafIsoHolomorphicSheaf.hom.hom.app U) s)) x = s x := by
  rw [← eqToHom_app (holomorphicSheaf_obj (E := ℂ)) U, ← types_comp_apply, ← NatTrans.comp_app]
  simp only [holomorphicStructureSheafIsoHolomorphicSheaf, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

/-- The inverse comparison preserves the value of a section at each point, with the input
identified with a sheaf section by `holomorphicSheaf_obj`. -/
@[simp]
theorem holomorphicStructureSheafIsoHolomorphicSheaf_inv_app_apply
    {U : (Opens (TopCat.of ℂ))ᵒᵖ} (s : (holomorphicPresheaf ℂ).obj U) (x : ↥(unop U)) :
    holomorphicStructureSheaf.toFun 𝓘(ℂ) ℂ U
      (ConcreteCategory.hom (Y := (forget CommRingCat).obj
        ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U))
        (holomorphicStructureSheafIsoHolomorphicSheaf.inv.hom.app U)
        (eqToHom (Functor.congr_obj (holomorphicSheaf_obj (E := ℂ)).symm U) s)) x = s.val x := by
  rw [← eqToHom_app (holomorphicSheaf_obj (E := ℂ)).symm U, ← types_comp_apply,
    ← NatTrans.comp_app]
  simp only [holomorphicStructureSheafIsoHolomorphicSheaf, ObjectProperty.isoMk_inv,
    ObjectProperty.homMk_hom, Iso.trans_inv, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact holomorphicStructureSheaf.ofContMDiff_apply _ _ _

end TauCeti
