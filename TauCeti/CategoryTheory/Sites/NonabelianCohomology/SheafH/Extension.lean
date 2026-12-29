/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Pullback

/-!
# Abelian torsors as fibres over one

For an abelian sheaf `F`, an extension of the constant integer sheaf by `F` determines an
`F`-torsor by taking the fibre over the global section `1`. We represent this section by the
identity of the constant sheaf under `H.zeroMulEquivSections`.

Given a torsor, present it as the torsor of lifts of a section of `I / F` for an injective
embedding `F ⟶ I`. Pulling this sequence back along the corresponding map from the integers
gives an extension whose fibre over one is the original torsor. The comparison
`NonabelianH1.equivSheafH` sends the torsor to the class of any such extension.

## References

* [The Stacks project, Lemma 21.4.3 (03AJ)](https://stacks.math.columbia.edu/tag/03AJ).
-/

public noncomputable section

open CategoryTheory Abelian AddCommGrpCat Limits

universe w' w v u

namespace CategoryTheory.Sheaf

open NonabelianH1

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- Pulling an extension back along a map from the constant integers turns the torsor of
lifts of the corresponding section into the fibre over one. -/
theorem NonabelianH1.connecting_pull_mk₀_id {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (f : (constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶ S.X₃) :
    connecting (hS.pull f).isGroupExtension
        (H.zeroMulEquivSections ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ)))
          (.ofAdd (Ext.mk₀ (𝟙 _)))) =
      connecting hS.isGroupExtension (H.zeroMulEquivSections S.X₃ (.ofAdd (Ext.mk₀ f))) := by
  refine connecting_eq_connecting_of_comp_eq _ _
    ((abelianSheafToGrpSheaf J).map (pullback.snd f S.g)) ((abelianSheafToGrpSheaf J).map f)
    (by rw [← Functor.map_comp]; simp)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ pullback.condition.symm)
    _ _ fun U ↦ ?_
  rw [← H.zeroMulEquivSections_map f, H.map_apply, Ext.mk₀_id_comp]

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] {F E : Sheaf J AddCommGrpCat.{w}}
  {i : F ⟶ E} {p : E ⟶ (constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))}
  {wip : i ≫ p = 0}

/-- An extension of the constant integers represents the cohomology class of a torsor
exactly when the torsor is isomorphic to its fibre over one. -/
theorem NonabelianH1.equivSheafH_mk_eq_extClass_iff (P : Torsor ((abelianSheafToGrpSheaf J).obj F))
    (hS : (ShortComplex.mk i p wip).ShortExact) :
    equivSheafH F (NonabelianH1.mk P) = hS.extClass ↔
      Nonempty (P ≅ hS.isGroupExtension.lifts
        (H.zeroMulEquivSections _ (.ofAdd (Ext.mk₀ (𝟙 _))))) := by
  rw [← mk_eq_mk_iff, ← connecting_def, ← (equivSheafH F).injective.eq_iff,
    equivSheafH_connecting hS, MulEquiv.symm_apply_apply, toAdd_ofAdd, H.δ_apply,
    Ext.mk₀_id_comp]

namespace Torsor

variable (P : Torsor ((abelianSheafToGrpSheaf J).obj F))

/-- The extension of the constant integers by `F` attached to `P`. Choose a section of
`I / F` whose torsor of lifts is `P` and pull back `F ⟶ I ⟶ I / F` along the induced map
from the constant integers. The abbreviation keeps both endpoints reducible. -/
abbrev integerExtension : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
  let s := (connecting_surjective_of_injective
    (TauCeti.injectiveCokernelSequence_shortExact F).isGroupExtension (NonabelianH1.mk P)).choose
  (TauCeti.injectiveCokernelSequence F).pull
    (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _).symm
      (((constIntHomMulEquivSections _).symm s).toAdd))

omit [HasExt (Sheaf J AddCommGrpCat.{w})] in
/-- The extension attached to a torsor is short exact. -/
theorem integerExtension_shortExact : P.integerExtension.ShortExact :=
  (TauCeti.injectiveCokernelSequence_shortExact F).pull _

/-- The fibre over one of the extension attached to `P` is isomorphic to `P`. -/
theorem nonempty_iso_integerExtension_lifts :
    Nonempty (P ≅ P.integerExtension_shortExact.isGroupExtension.lifts
      (H.zeroMulEquivSections _ (.ofAdd (Ext.mk₀ (𝟙 _))))) := by
  have h := TauCeti.injectiveCokernelSequence_shortExact F
  have hs := connecting_surjective_of_injective h.isGroupExtension (NonabelianH1.mk P)
  rw [← mk_eq_mk_iff, ← connecting_def]
  symm
  refine (connecting_pull_mk₀_id h _).trans ?_
  rw [← H.zeroMulEquivSections_symm_apply_toAdd, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  exact hs.choose_spec

/-- The comparison with sheaf cohomology sends `P` to the class of its extension of the
constant integers. -/
theorem equivSheafH_mk_eq_integerExtension_extClass :
    equivSheafH F (NonabelianH1.mk P) = P.integerExtension_shortExact.extClass :=
  (equivSheafH_mk_eq_extClass_iff P P.integerExtension_shortExact).2
    P.nonempty_iso_integerExtension_lifts

end Torsor

end CategoryTheory.Sheaf
