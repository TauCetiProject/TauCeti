/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient.Boundary
import TauCeti.CategoryTheory.Thin

/-!
# Connecting classes from local lifts of module sections

For a short exact sequence of sheaves of modules on a scheme, a global section
and its lifts to two covering opens give a representative of the connecting class
on the intersection. The comparison uses the terminal-object isomorphism of
the cohomology presheaf with global cohomology.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {S : ShortComplex X.Modules} (hS : S.ShortExact)

/-- Given local lifts of a global section in a short exact sequence of modules,
the Mayer–Vietoris class of their difference is its coefficient connecting class. -/
lemma mayerVietorisBoundaryLinear_eq_cohomologyδ (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (s : Γ(S.X₁, U ⊓ V)) (p : Γ(S.X₃, ⊤))
    (qU : Γ(S.X₂, U)) (qV : Γ(S.X₂, V))
    (hU : S.g.app U qU = S.X₃.presheaf.map U.leTop.op p)
    (hV : S.g.app V qV = S.X₃.presheaf.map V.leTop.op p)
    (hs : S.f.app (U ⊓ V) s = mayerVietorisSectionsDifference S.X₂ U V (qU, qV)) :
    mayerVietorisBoundaryLinear S.X₁ U V hUV s =
      cohomologyδ hS 0 1 rfl ((cohomologyZeroEquiv S.X₃).symm p) := by
  let T := (_root_.SheafOfModules.toSheaf X.ringCatSheaf).mapShortComplex.obj S
  let Q := Opens.mayerVietorisSquare U V
  let htop : IsTerminal (U ⊔ V) := by rw [hUV]; exact isTerminalTop
  let p' : Γ(S.X₃, U ⊔ V) := S.X₃.presheaf.map (U ⊔ V).leTop.op p
  have hp (W : X.Opens) (i : W ⟶ U ⊔ V) :
      S.X₃.presheaf.map i.op p' = S.X₃.presheaf.map W.leTop.op p := by
    exact T.X₃.obj.map_map_apply (U ⊔ V).leTop.op i.op W.leTop.op p
  -- The underlying sheaf uses the same additive section maps. In `Q`, the restriction
  -- arrows are the inclusions of each open into the union and of the overlap into each open.
  have h₂ : T.g.hom.app (op Q.X₂) qU = T.X₃.obj.map Q.f₂₄.op p' := by
    change S.g.app U qU = S.X₃.presheaf.map (homOfLE le_sup_left).op p'
    exact hU.trans (hp U (homOfLE le_sup_left)).symm
  have h₃ : T.g.hom.app (op Q.X₃) qV = T.X₃.obj.map Q.f₃₄.op p' := by
    change S.g.app V qV = S.X₃.presheaf.map (homOfLE le_sup_right).op p'
    exact hV.trans (hp V (homOfLE le_sup_right)).symm
  have hs₁ : T.f.hom.app (op Q.X₁) s = T.X₂.obj.map Q.f₁₂.op qU - T.X₂.obj.map Q.f₁₃.op qV := by
    change S.f.app (U ⊓ V) s =
      S.X₂.presheaf.map (homOfLE inf_le_left).op qU -
        S.X₂.presheaf.map (homOfLE inf_le_right).op qV
    exact hs.trans (mayerVietorisSectionsDifference_apply S.X₂ U V qU qV)
  have h := mayerVietorisSectionClass_eq_δ Q T
    (shortExact_map_toSheaf hS) htop s p' qU qV h₂ h₃ hs₁
  rw [cohomologyδ_eq]
  refine (mayerVietorisBoundaryLinear_apply S.X₁ U V hUV s).trans (h.trans ?_)
  apply congrArg (_root_.CategoryTheory.Sheaf.H.δ (shortExact_map_toSheaf hS) 0 1 rfl)
  refine (_root_.CategoryTheory.Sheaf.H.equiv₀_symm_map_terminal_change T.X₃ htop isTerminalTop
    (U ⊔ V).leTop p).trans ?_
  apply (cohomologyZeroEquiv S.X₃).injective
  rw [AddEquiv.apply_symm_apply, cohomologyZeroEquiv_apply]
  -- The third object of the mapped short complex is the underlying sheaf of `S.X₃`.
  change (_root_.CategoryTheory.Sheaf.H.equiv₀ T.X₃ isTerminalTop)
    ((_root_.CategoryTheory.Sheaf.H.equiv₀ T.X₃ isTerminalTop).symm p) = p
  exact AddEquiv.apply_symm_apply _ _

end TauCeti.AlgebraicGeometry
