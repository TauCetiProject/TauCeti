/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.CategoryTheory.Preadditive.Telescope

/-!
# Telescopes mapped to modules

Let `E : C ⥤ ModuleCat R` be an additive functor from a preadditive category. If `E` preserves
the coproduct of the stages of a sequential diagram `D : ℕ ⥤ C` and a colimit of `D`, then `E`
sends the telescope short complex of a colimit cocone over `D`
(`CategoryTheory.Functor.telescopeShortComplex`) to a short exact sequence
(`CategoryTheory.Functor.shortExact_map_telescopeShortComplex`). The image is identified with the
module telescope `ModuleCat.telescopeShortComplex (D ⋙ E) (E.mapCocone c)`, which is short exact by
`ModuleCat.shortExact_telescopeShortComplex`.

This applies for instance to evaluation of complexes of modules in a fixed degree and to
evaluation of module-valued presheaves at an object.
-/

public section

noncomputable section

namespace CategoryTheory

open Category DirectSum Limits

universe w v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*} [Ring R]

private theorem telescopeShortComplex_map_g (D : ℕ ⥤ C) [HasCoproduct D.obj]
    (c : Cocone D) (E : C ⥤ ModuleCat.{w} R)
    (e : ModuleCat.of R (⨁ i, E.obj (D.obj i)) ≅ E.obj (∐ D.obj))
    (hι : ∀ i : ℕ, ModuleCat.ofHom (lof R ℕ (fun j ↦ E.obj (D.obj j)) i) ≫
      e.hom = E.map (Sigma.ι D.obj i)) :
    let t := E.mapCocone c
    e.hom ≫ E.map (eqToHom (D.telescopeShortComplex_X₂ c).symm ≫
        (D.telescopeShortComplex c).g ≫ eqToHom (D.telescopeShortComplex_X₃ c)) =
      ModuleCat.ofHom (toModule R ℕ t.pt (fun j ↦ (t.ι.app j).hom)) := by
  intro t
  apply Cofan.IsColimit.hom_ext (ModuleCat.coproductCoconeIsColimit (D ⋙ E).obj)
  intro i
  simp only [ModuleCat.coproductCocone, Cofan.inj, Cofan.mk_ι_app]
  rw [← assoc, hι, ← E.map_comp, ι_telescopeShortComplex_g]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply]
  rw [DirectSum.toModule_lof]
  simp only [t, Functor.mapCocone_ι_app]

/-- An additive functor to modules that preserves the coproduct of the stages of a sequential
diagram and a colimit of the diagram sends the telescope short complex of a colimit cocone to a
short exact sequence. -/
theorem shortExact_map_telescopeShortComplex (D : ℕ ⥤ C) [HasCoproduct D.obj] {c : Cocone D}
    (hc : IsColimit c) (E : C ⥤ ModuleCat.{w} R) [E.Additive] [PreservesColimit D E]
    [PreservesColimit (Discrete.functor D.obj) E] :
    ((D.telescopeShortComplex c).map E).ShortExact := by
  let H := D ⋙ E
  let t := E.mapCocone c
  let S := D.telescopeShortComplex c
  let P := ModuleCat.coproductCoconeIsColimit H.obj
  let Q := isColimitOfHasCoproductOfPreservesColimit E D.obj
  let e : ModuleCat.of R (⨁ i, H.obj i) ≅ E.obj (∐ D.obj) := P.coconePointUniqueUpToIso Q
  have hι (i : ℕ) :
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun j ↦ H.obj j) i) ≫ e.hom =
        E.map (Sigma.ι D.obj i) :=
    P.comp_coconePointUniqueUpToIso_hom Q (Discrete.mk i)
  have hι_apply (i : ℕ) (x : H.obj i) :
      e.hom.hom (DirectSum.lof R ℕ (fun j ↦ H.obj j) i x) =
        (E.map (Sigma.ι D.obj i)).hom x :=
    congrArg (fun m : H.obj i ⟶ E.obj (∐ D.obj) ↦ m.hom x) (hι i)
  have hf : e.hom ≫ E.map (eqToHom (D.telescopeShortComplex_X₁ c).symm ≫ S.f ≫
      eqToHom (D.telescopeShortComplex_X₂ c)) =
      ModuleCat.ofHom (ModuleCat.telescopeDiff H) ≫ e.hom := by
    apply Cofan.IsColimit.hom_ext P
    intro i
    simp only [ModuleCat.coproductCocone, Cofan.inj, Cofan.mk_ι_app]
    rw [← assoc, hι, ← E.map_comp, ι_telescopeShortComplex_f, E.map_sub, E.map_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, ModuleCat.hom_ofHom]
    rw [ModuleCat.telescopeDiff_lof, LinearMap.map_sub, hι_apply, hι_apply]
    simp only [H, Functor.comp_map]
  have hg := telescopeShortComplex_map_g D c E e hι
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ModuleCat.telescopeShortComplex H t) (S₂ := S.map E)
      (eqToIso (ModuleCat.telescopeShortComplex_X₁ H t) ≪≫ e ≪≫
        E.mapIso (eqToIso (D.telescopeShortComplex_X₁ c).symm))
      (eqToIso (ModuleCat.telescopeShortComplex_X₂ H t) ≪≫ e ≪≫
        E.mapIso (eqToIso (D.telescopeShortComplex_X₂ c).symm))
      (eqToIso (ModuleCat.telescopeShortComplex_X₃ H t) ≪≫
        E.mapIso (eqToIso (D.telescopeShortComplex_X₃ c).symm)) ?_ ?_)
    (ModuleCat.shortExact_telescopeShortComplex H (isColimitOfPreserves E hc))
  · have hf' := congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₁ H t) ≫ · ≫
        E.map (eqToHom (D.telescopeShortComplex_X₂ c).symm)) hf
    simpa [S, ModuleCat.telescopeShortComplex_f, Functor.map_comp, assoc] using hf'
  · have hg' := congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₂ H t) ≫ · ≫
        E.map (eqToHom (D.telescopeShortComplex_X₃ c).symm)) hg
    simpa [t, S, ModuleCat.telescopeShortComplex_g, Functor.map_comp, assoc] using hg'

end Functor

end CategoryTheory
