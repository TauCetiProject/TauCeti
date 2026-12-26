/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Relative

/-!
# Pullback of cohomology with supports

Let `g : Y ⟶ X` be a morphism of schemes, `M` a sheaf of modules on `X`, `Z` a closed subset of
`X` and `W` an open subset. This file constructs the pullback map

`g.cohomologyWithSupportPullback M Z W q : H^q_Z(W, M) →+ H^q_{g⁻¹ Z}(g⁻¹ W, g^* M)`

on cohomology with supports (Stacks, Tag 0A39). Cohomology with supports is the relative
cohomology `H^q(W, W ∖ Z; M)` of the underlying abelian sheaf
(`Scheme.Modules.cohomologyWithSupport`), and `g⁻¹ W ∖ g⁻¹ Z = g⁻¹ (W ∖ Z)`
(`TopologicalSpace.Closeds.map_inf_compl`), so the pullback of
relative cohomology along the inverse image functor `g⁻¹`
(`CategoryTheory.Sheaf.relativeH'.pullback`) applies; it is followed by the map induced by the
comparison `g⁻¹ M ⟶ g^* M` from the inverse image of the underlying abelian sheaf
to the underlying abelian sheaf of the module pullback
(`AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison`), exactly as for the pullback
`AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback` on the cohomology of opens.

The pullback is natural in `M`, semilinear for the action of global functions along
`g^♯ : Γ(X, 𝒪_X) ⟶ Γ(Y, 𝒪_Y)`, and, in degree zero on global sections (`W = ⊤`), is the
pullback of sections supported in `Z`. It maps the long exact sequence of supports

`⋯ ⟶ H^q_Z(W, M) ⟶ H^q(W, M) ⟶ H^q(W ∖ Z, M) ⟶ H^{q+1}_Z(W, M) ⟶ ⋯`

to that of `g^* M`, `g⁻¹ Z` and `g⁻¹ W`, through `Scheme.Hom.cohomologyOnPullback` on the
cohomology of the opens `W` and `W ∖ Z`. No hypothesis on `g` or `M` is needed.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback`: the map
  `H^q_Z(W, M) →+ H^q_{g⁻¹ Z}(g⁻¹ W, g^* M)`, with its semilinear form
  `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullbackSemilinear`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_cohomologyWithSupportMap`:
  naturality in `M`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_cohomologyWithSupportRestrict`:
  compatibility with restriction to smaller opens;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_smul`: semilinearity over global
  functions;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportToCohomologyOn_cohomologyWithSupportPullback`
  and `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_cohomologyWithSupportδ`:
  compatibility with the long exact sequences of supports;
* `Scheme.Hom.coe_cohomologyWithSupportZeroLinearEquiv_cohomologyWithSupportPullback`: in degree
  zero it is the pullback of global sections supported in `Z`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39)
* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) (Z : Closeds X) (W : X.Opens)

/-- The pullback `H^q_Z(W, M) →+ H^q_{g⁻¹ Z}(g⁻¹ W, g^* M)` of cohomology with supports along a
morphism of schemes `g : Y ⟶ X`: the pullback of relative cohomology along the inverse image
functor `g⁻¹`, for the identification `g⁻¹ W ∖ g⁻¹ Z = g⁻¹ (W ∖ Z)`, followed by the map induced by
the comparison `g⁻¹ M ⟶ g^* M`. -/
def cohomologyWithSupportPullback (q : ℕ) :
    M.cohomologyWithSupport Z W q →+
      ((Scheme.Modules.pullback g).obj M).cohomologyWithSupport (Z.preimage g.continuous)
        (g ⁻¹ᵁ W) q :=
  ((Abelian.Ext.mk₀ ((toSheafPullbackComparison g).app M)).postcomp _ (add_zero q)).comp
    (CategoryTheory.Sheaf.relativeH'.pullback
      ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M)
      (Z.complInclusion W) ((Z.preimage g.continuous).complInclusion (g ⁻¹ᵁ W))
      (homOfLE (Z.map_inf_compl g.base W).ge) (𝟙 _)
      (Subsingleton.elim _ _) q)

/-- The pullback on cohomology with supports is the pullback of relative cohomology along the
inverse image functor, followed by postcomposition with the comparison `g⁻¹ M ⟶ g^* M`. -/
lemma cohomologyWithSupportPullback_apply (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullback M Z W q x =
      (CategoryTheory.Sheaf.relativeH'.pullback
        ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
        ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M)
        (Z.complInclusion W) ((Z.preimage g.continuous).complInclusion (g ⁻¹ᵁ W))
        (homOfLE (Z.map_inf_compl g.base W).ge) (𝟙 _) (Subsingleton.elim _ _) q x).comp
        (Abelian.Ext.mk₀ ((toSheafPullbackComparison g).app M)) (add_zero q) :=
  (rfl)

/-- The pullback on cohomology with supports is natural in the coefficient sheaf. -/
theorem cohomologyWithSupportPullback_cohomologyWithSupportMap {M N : X.Modules} (α : M ⟶ N)
    (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullback N Z W q (cohomologyWithSupportMap Z W α q x) =
      cohomologyWithSupportMap (Z.preimage g.continuous) (g ⁻¹ᵁ W)
        ((Scheme.Modules.pullback g).map α) q (g.cohomologyWithSupportPullback M Z W q x) := by
  rw [cohomologyWithSupportPullback_apply, cohomologyWithSupportPullback_apply,
    cohomologyWithSupportMap_apply, cohomologyWithSupportMap_apply,
    CategoryTheory.Sheaf.relativeH'.pullback_naturality, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]
  congr 2
  exact (toSheafPullbackComparison g).naturality α

variable {W} in
/-- The pullback on cohomology with supports commutes with restriction to smaller opens. -/
lemma cohomologyWithSupportPullback_cohomologyWithSupportRestrict {W' : X.Opens} (h : W' ≤ W)
    (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullback M Z W' q (M.cohomologyWithSupportRestrict Z h q x) =
      ((Scheme.Modules.pullback g).obj M).cohomologyWithSupportRestrict (Z.preimage g.continuous)
        (g.preimage_mono h) q (g.cohomologyWithSupportPullback M Z W q x) := by
  rw [cohomologyWithSupportPullback_apply, cohomologyWithSupportPullback_apply,
    cohomologyWithSupportRestrict_apply, cohomologyWithSupportRestrict_apply,
    Sheaf.supportedHRestrict_comp, Sheaf.supportedHRestrict_apply, Sheaf.supportedHRestrict_apply,
    Sheaf.relativeH'.pullback_map, Sheaf.relativeH'.map_pullback]
  -- both sides pull back along a square of inclusions of opens, which agree in a thin category
  rfl

/-- The pullback on cohomology with supports is semilinear for the action of global functions
along `g^♯ : Γ(X, 𝒪_X) ⟶ Γ(Y, 𝒪_Y)`. -/
theorem cohomologyWithSupportPullback_smul (q : ℕ) (r : Γ(X, ⊤))
    (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullback M Z W q (r • x) =
      g.appTop r • g.cohomologyWithSupportPullback M Z W q x := by
  rw [← cohomologyWithSupportMap_globalSectionsSmul, ← cohomologyWithSupportMap_globalSectionsSmul,
    cohomologyWithSupportPullback_cohomologyWithSupportMap,
    Scheme.Modules.pullback_map_globalSectionsSmul]

/-- The pullback on cohomology with supports as a semilinear map over global functions. -/
def cohomologyWithSupportPullbackSemilinear (q : ℕ) :
    M.cohomologyWithSupport Z W q →ₛₗ[g.appTop.hom]
      ((Scheme.Modules.pullback g).obj M).cohomologyWithSupport (Z.preimage g.continuous)
        (g ⁻¹ᵁ W) q where
  toFun := g.cohomologyWithSupportPullback M Z W q
  map_add' := map_add _
  map_smul' := g.cohomologyWithSupportPullback_smul M Z W q

@[simp]
lemma cohomologyWithSupportPullbackSemilinear_apply (q : ℕ)
    (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullbackSemilinear M Z W q x =
      g.cohomologyWithSupportPullback M Z W q x :=
  (rfl)

section supportSequence

/-- The pullback on cohomology with supports commutes with forgetting the support: the square from
`H^q_Z(W, M) ⟶ H^q(W, M)` to `H^q_{g⁻¹ Z}(g⁻¹ W, g^* M) ⟶ H^q(g⁻¹ W, g^* M)` commutes. -/
theorem cohomologyWithSupportToCohomologyOn_cohomologyWithSupportPullback (q : ℕ)
    (x : M.cohomologyWithSupport Z W q) :
    ((Scheme.Modules.pullback g).obj M).cohomologyWithSupportToCohomologyOn
        (Z.preimage g.continuous) (g ⁻¹ᵁ W) q (g.cohomologyWithSupportPullback M Z W q x) =
      g.cohomologyOnPullback M q W (M.cohomologyWithSupportToCohomologyOn Z W q x) := by
  apply (Sheaf.H'AddEquivExt ((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)) q
    (g ⁻¹ᵁ W)).injective
  rw [cohomologyWithSupportToCohomologyOn_apply, cohomologyWithSupportToCohomologyOn_apply,
    cohomologyWithSupportPullback_apply, Sheaf.relativeH'.H'AddEquivExt_toH']
  refine Eq.trans ?_ (congrArg _ (g.cohomologyOnPullback_apply M q W _)).symm
  rw [Sheaf.cohomologyPresheafFunctor_map_app_apply, ← Sheaf.relativeH'.toH'_pullback _ _ _ _
    ((Z.preimage g.continuous).complInclusion (g ⁻¹ᵁ W)) (homOfLE (Z.map_inf_compl g.base W).ge) _
    (Subsingleton.elim _ _)]
  rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, ← Sheaf.relativeH'.H'AddEquivExt_toH']
  -- The two sides differ only in writing the inverse image of the underlying sheaf of `M` as
  -- `(toSheaf X ⋙ g⁻¹).obj M` or as `g⁻¹.obj ((toSheaf X).obj M)`.
  rfl

/-- The pullback on cohomology with supports commutes with the connecting maps
`H^q(W ∖ Z, M) ⟶ H^{q+1}_Z(W, M)` of the long exact sequences of supports, the cohomology of
`W ∖ Z` being pulled back to that of `g⁻¹ (W ∖ Z) = g⁻¹ W ∖ g⁻¹ Z`. -/
theorem cohomologyWithSupportPullback_cohomologyWithSupportδ {q₀ q₁ : ℕ} (h : 1 + q₀ = q₁)
    (x : cohomologyOn M q₀ (W ⊓ Z.compl)) :
    g.cohomologyWithSupportPullback M Z W q₁ (M.cohomologyWithSupportδ Z W h x) =
      ((Scheme.Modules.pullback g).obj M).cohomologyWithSupportδ (Z.preimage g.continuous)
        (g ⁻¹ᵁ W) h (g.cohomologyOnPullback M q₀ (W ⊓ Z.compl) x) := by
  let φ := Abelian.Ext.mk₀ ((toSheafPullbackComparison g).app M)
  -- The classes are compared as terms: `x` lies in `Hⁿ(W ∖ Z, M)`, read both as the cohomology of
  -- the open `W ⊓ Z.compl` and of its preimage, so rewriting would retype it.
  refine (congrArg (g.cohomologyWithSupportPullback M Z W q₁)
    (M.cohomologyWithSupportδ_apply Z W h x)).trans
      (Eq.trans ?_ (cohomologyWithSupportδ_apply _ _ _ h _).symm)
  refine (congrArg (fun y ↦ y.comp φ (add_zero q₁)) (Sheaf.relativeH'.pullback_δ
    ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M)
    (Z.complInclusion W) ((Z.preimage g.continuous).complInclusion (g ⁻¹ᵁ W))
    (homOfLE (Z.map_inf_compl g.base W).ge) (𝟙 _) (Subsingleton.elim _ _) h x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (g.cohomologyOnPullback_apply M q₀ _ x)).symm
  rw [Sheaf.relativeH'.δ_apply]
  exact (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans
    (Sheaf.relativeH'.δ_apply _ _ h _).symm

end supportSequence

/-- In degree zero, under the identification of `H⁰_Z(X, M)` with the global sections supported in
`Z`, the pullback on cohomology with supports is the pullback of global sections. -/
theorem coe_cohomologyWithSupportZeroLinearEquiv_cohomologyWithSupportPullback
    (x : M.cohomologyWithSupport Z ⊤ 0) :
    (((Scheme.Modules.pullback g).obj M).cohomologyWithSupportZeroLinearEquiv
        (Z.preimage g.continuous) (g.cohomologyWithSupportPullback M Z ⊤ 0 x) :
        Γ((Scheme.Modules.pullback g).obj M, ⊤)) =
      g.pullbackSections M ⊤ (M.cohomologyWithSupportZeroLinearEquiv Z x) := by
  -- The preimage `g ⁻¹ᵁ ⊤` is `⊤` only by definition, so the steps are composed as terms.
  exact (cohomologyOnZeroEquiv_cohomologyWithSupportToCohomologyOn _ _ _).symm.trans
    ((congrArg (((Scheme.Modules.pullback g).obj M).cohomologyOnZeroEquiv ⊤)
      (g.cohomologyWithSupportToCohomologyOn_cohomologyWithSupportPullback M Z ⊤ 0 x)).trans
      ((g.cohomologyOnZeroEquiv_cohomologyOnPullback M ⊤ _).trans
        (congrArg _ (cohomologyOnZeroEquiv_cohomologyWithSupportToCohomologyOn M Z x))))

end AlgebraicGeometry.Scheme.Hom
