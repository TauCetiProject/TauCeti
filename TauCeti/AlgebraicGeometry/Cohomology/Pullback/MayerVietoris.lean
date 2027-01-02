/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Pushforward
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear

/-!
# The Leray edge map and Mayer–Vietoris classes

Let `f : X ⟶ Y` be a morphism of schemes, `M` a sheaf of modules on `X` and `Y = U ∪ V` with `U`
and `V` open. The Leray edge map `f.lerayEdge M 1 : H¹(Y, f_* M) →+ H¹(X, M)` sends the class of a
section of `f_* M` over `U ∩ V` to the class of the same section of `M` over `f⁻¹ U ∩ f⁻¹ V`
(`AlgebraicGeometry.Scheme.Hom.lerayEdge_mayerVietorisBoundaryLinear`).

## References

* The Stacks project, [Tag 01EB](https://stacks.math.columbia.edu/tag/01EB), for the
  Mayer–Vietoris sequence. The compatibility with direct images is not stated there.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Mayer–Vietoris classes.** Let `Y = U ∪ V` and let `s` be a section of `f_* M` over `U ∩ V`,
that is, a section of `M` over `f⁻¹ U ∩ f⁻¹ V`. The map `H¹(Y, f_* M) →+ H¹(X, M)` sends the
Mayer–Vietoris class of `s` for the cover `U`, `V` to its class for the cover `f⁻¹ U`, `f⁻¹ V`. -/
theorem lerayEdge_mayerVietorisBoundaryLinear (M : X.Modules) (U V : Y.Opens)
    (hUV : U ⊔ V = ⊤) (s : Γ((pushforward f).obj M, U ⊓ V)) :
    f.lerayEdge M 1
        (mayerVietorisBoundaryLinear ((pushforward f).obj M) U V hUV s) =
      mayerVietorisBoundaryLinear M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (f.preimage_sup_eq_top hUV) s := by
  refine (congrArg (f.lerayEdge M 1)
    (mayerVietorisBoundaryLinear_apply ((pushforward f).obj M) U V hUV s)).trans
      (Eq.trans ?_ (mayerVietorisBoundaryLinear_apply M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) _ s).symm)
  refine (f.cohomologyPresheafObjIsoH_hom_cohomologyOnPushforwardMap M 1 _ _ _).symm.trans
    (congrArg _ ?_)
  refine (congrArg (f.cohomologyOnPushforwardMap M 1 (U ⊔ V))
    (TauCeti.CategoryTheory.mayerVietorisSectionClass_apply (Opens.mayerVietorisSquare U V) _
      s)).trans (Eq.trans ?_ (TauCeti.CategoryTheory.mayerVietorisSectionClass_apply
        (Opens.mayerVietorisSquare (f ⁻¹ᵁ U) (f ⁻¹ᵁ V)) _ s).symm)
  refine (f.cohomologyOnPushforwardMap_mayerVietorisδ M U V rfl _).trans
    (congrArg (mayerVietorisδ M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) 0 1 rfl) ?_)
  refine (AddEquiv.eq_symm_apply _).mpr ((M.cohomologyOnZeroEquiv_apply _ _).symm.trans ?_)
  exact (f.cohomologyOnZeroEquiv_cohomologyOnPushforwardMap M (U ⊓ V) _).trans
    ((((pushforward f).obj M).cohomologyOnZeroEquiv_apply _ _).trans
      (AddEquiv.apply_symm_apply _ s))

end AlgebraicGeometry.Scheme.Hom
