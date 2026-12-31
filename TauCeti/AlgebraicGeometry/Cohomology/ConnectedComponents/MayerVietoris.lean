/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Connecting
public import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Basic

/-!
# Mayer–Vietoris classes on connected components

Let `X` be a locally connected scheme with finitely many connected components, and `M` a sheaf of
modules on `X`. In the decomposition of `H¹(X, M)` along the connected components of `X`, the
components of the Mayer–Vietoris class of a section are the Mayer–Vietoris classes of its
restrictions (`TauCeti.AlgebraicGeometry.Scheme.Modules.`
`cohomologyConnectedComponentsLinearEquiv_mayerVietorisBoundaryLinear`).

## References

* The Stacks project, [Tag 01EB](https://stacks.math.columbia.edu/tag/01EB), for the
  Mayer–Vietoris sequence. The compatibility with connected components is not stated there.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [LocallyConnectedSpace X] [Finite (ConnectedComponents X)]

/-- **Components of a Mayer–Vietoris class.** Let `X` be locally connected with finitely many
connected components, `X = U ∪ V` an open cover and `s` a section of `M` over `U ∩ V`. In the
decomposition of `H¹(X, M)` along the connected components of `X`, the component at `C` of the
Mayer–Vietoris class of `s` is the Mayer–Vietoris class of the restriction of `s` to
`C ∩ U ∩ V`, for the cover `C ∩ U`, `C ∩ V` of `C`. -/
theorem cohomologyConnectedComponentsLinearEquiv_mayerVietorisBoundaryLinear
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] {M : X.Modules} (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (s : Γ(M, U ⊓ V)) (C : ConnectedComponents X) :
    cohomologyConnectedComponentsLinearEquiv R M 1 (mayerVietorisBoundaryLinear M U V hUV s) C =
      mayerVietorisBoundaryLinear ((restrictFunctor (Scheme.Opens.ι C.opens)).obj M)
        (Scheme.Opens.ι C.opens ⁻¹ᵁ U) (Scheme.Opens.ι C.opens ⁻¹ᵁ V)
        ((Scheme.Opens.ι C.opens).preimage_sup_eq_top hUV)
        (((restrictAdjunction (Scheme.Opens.ι C.opens)).unit.app M).app (U ⊓ V) s) :=
  (cohomologyConnectedComponentsLinearEquiv_apply R M 1 _ C).trans
    (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv_restrict_mayerVietorisBoundaryLinear
      (Scheme.Opens.ι C.opens) R M U V hUV s)

end TauCeti.AlgebraicGeometry.Scheme.Modules
