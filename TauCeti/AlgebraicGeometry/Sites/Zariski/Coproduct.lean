/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# Gluing morphisms out of a coproduct of schemes into a Zariski sheaf

A presheaf `F` on schemes that is a sheaf for the big Zariski topology sends coproducts of schemes
to products. Hence morphisms `a i : h_{U i} ⟶ F` from the functors of points of schemes `U i` glue
to a morphism `h_{∐ U i} ⟶ F` restricting to each `a i`.

## Main results

* `TauCeti.AlgebraicGeometry.existsUnique_uliftYoneda_sigma_desc`: morphisms `h_{U i} ⟶ F` to a
  Zariski sheaf glue uniquely to a morphism `h_{∐ U i} ⟶ F`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v w

/-- Morphisms `a i : h_{U i} ⟶ F` from schemes to a sheaf for the Zariski topology glue to a
morphism `h_{∐ U i} ⟶ F` uniquely restricting to each `a i`. -/
theorem existsUnique_uliftYoneda_sigma_desc {F : Scheme.{u}ᵒᵖ ⥤ Type (max u w)}
    {ι : Type v} [Small.{u} ι] {U : ι → Scheme.{u}}
    (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
    (a : ∀ i, uliftYoneda.{w}.obj (U i) ⟶ F) :
    ∃! b : uliftYoneda.{w}.obj (∐ U) ⟶ F, ∀ i, uliftYoneda.map (Sigma.ι U i) ≫ b = a i := by
  let : Small.{max u w} ι :=
    Small.mk' ((equivShrink.{u} ι).trans (Equiv.ulift.{w}).symm)
  have := preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := F) (ι := ι) hF
  let t := isLimitFanMkObjOfIsLimit F _ _ (Cofan.IsColimit.op (coproductIsCoproduct U))
  let f i : PUnit.{max u w + 1} ⟶ F.obj (op (U i)) := TypeCat.ofHom fun _ ↦ uliftYonedaEquiv (a i)
  let x := Fan.IsLimit.lift t f PUnit.unit
  refine ⟨uliftYonedaEquiv.symm x, fun i ↦ ?_, fun b hb ↦ ?_⟩
  · rw [uliftYonedaEquiv_symm_naturality_left, Equiv.symm_apply_eq]
    exact ConcreteCategory.congr_hom (Fan.IsLimit.fac t f i) PUnit.unit
  · apply uliftYonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h : TypeCat.ofHom (fun _ : PUnit.{max u w + 1} ↦ uliftYonedaEquiv b) =
        Fan.IsLimit.lift t f := by
      apply t.hom_ext
      rintro ⟨i⟩
      have hi : TypeCat.ofHom (fun _ : PUnit.{max u w + 1} ↦ uliftYonedaEquiv b) ≫
          F.map (Sigma.ι U i).op = f i := by
        ext ⟨⟩
        exact (uliftYonedaEquiv_naturality b (Sigma.ι U i).op).trans
          (congrArg uliftYonedaEquiv (hb i))
      exact hi.trans (Fan.IsLimit.fac t f i).symm
    exact ConcreteCategory.congr_hom h PUnit.unit

end TauCeti.AlgebraicGeometry
