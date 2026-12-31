/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import TauCeti.CategoryTheory.Action.Smooth.Site

/-!
# Detecting sheaf isomorphisms on transitive smooth sets

The coset actions of open subgroups are cover-dense for jointly surjective covers.
Each point lifts to the identity coset of its stabilizer.
Thus `Action.SmoothSet.isIso_of_isIso_app_quotient` tests isomorphisms of sheaves
with values in any category on these actions.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1.
-/

public section

open CategoryTheory Opposite

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousConstSMul (ConjAct G) G]

/-- Every smooth set is covered by the coset actions of its point stabilizers. -/
instance isCoverDense_quotient :
    (inducedFunctor fun H : OpenSubgroup G ↦
      (⟨_, H.isSmooth_ofMulAction_quotient⟩ : SmoothSet G)).IsCoverDense
        (jointlySurjectivePretopology G).toGrothendieck where
  is_cover X := by
    refine mem_toGrothendieck_jointlySurjectivePretopology_iff.mpr fun x ↦ ?_
    -- The underlying set of a smooth set is the carrier of its action.
    change X.obj.V at x
    let H : OpenSubgroup G := ⟨MulAction.stabilizer G x, (isSmooth_iff X.obj).mp X.property x⟩
    let Y : SmoothSet G := ⟨_, H.isSmooth_ofMulAction_quotient⟩
    let φ : Y.obj.V →[G] X.obj.V :=
      ⟨MulAction.ofQuotientStabilizer G x, MulAction.ofQuotientStabilizer_smul G x⟩
    let i : Y ⟶ X := ⟨Action.Hom.ofMulActionHom φ⟩
    refine ⟨Y, i, Presieve.in_coverByImage
      (inducedFunctor fun U : OpenSubgroup G ↦
        (⟨_, U.isSmooth_ofMulAction_quotient⟩ : SmoothSet G)) (Y := H) i,
      ((1 : G) : G ⧸ (H : Subgroup G)), ?_⟩
    -- The forgetful functor applies the underlying action morphism.
    exact (Action.Hom.ofMulActionHom_hom_apply φ _).trans
      ((MulAction.ofQuotientStabilizer_mk G x 1).trans (one_smul G x))

/-- A morphism of sheaves on smooth sets is invertible if it is invertible on the cosets
of every open subgroup. -/
theorem isIso_of_isIso_app_quotient {A : Type*} [Category* A]
    {F K : Sheaf (jointlySurjectivePretopology G).toGrothendieck A}
    (f : F ⟶ K)
    (h : ∀ H : OpenSubgroup G, IsIso (f.hom.app (op ⟨_, H.isSmooth_ofMulAction_quotient⟩))) :
    IsIso f :=
  Functor.IsCoverDense.iso_of_restrict_iso
    (G := inducedFunctor fun H : OpenSubgroup G ↦
      (⟨_, H.isSmooth_ofMulAction_quotient⟩ : SmoothSet G)) f
    ((NatTrans.isIso_iff_isIso_app _).2 fun H ↦ h H.unop)

end Action.SmoothSet
