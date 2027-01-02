/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup
import TauCeti.AlgebraicGeometry.Rigidity.LocallyNoetherian

/-!
# The kernel `K(L)` of the Mumford map of a line bundle, as a group scheme

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, for instance an abelian scheme, and `L` a line bundle on `G`. The kernel `K(L)` of the
Mumford map of `L` is the closed subgroup scheme `LineBundleClass.pairingKernelScheme` of `G` of the
class of `L`. This file names the underlying group scheme over `S` and its inclusion in `G`, and
records that `K(L)` is commutative.

## Main definitions

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mumfordKernel L`: the group scheme `K(L)`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mumfordKernelι L`: its inclusion in `G`.

## References

* D. Mumford, *Abelian Varieties*, §13: `K(L)` as a closed subgroup scheme.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom] (L : InvertibleSheaf G.left)

/-- **The kernel `K(L)` of the Mumford map of a line bundle `L`**, as a group scheme over `S`: the
closed subgroup scheme `LineBundleClass.pairingKernelScheme` of `G`. A `T`-point of `G` factors
through it exactly when it lies in `K(L)(T)`, by
`LineBundleClass.exists_comp_pairingKernelScheme_arrow_iff`. -/
noncomputable abbrev mumfordKernel : Over S :=
  ((LineBundleClass.mk L).pairingKernelScheme.val : Grp (Over S)).X

/-- The inclusion of `K(L)` in `G`. -/
noncomputable abbrev mumfordKernelι : L.mumfordKernel ⟶ G :=
  (LineBundleClass.mk L).pairingKernelScheme.val.arrow.hom.hom

instance : Mono L.mumfordKernelι :=
  Over.mono_of_mono_left _

/-- `K(L)` is commutative, because `G` is. -/
instance : IsCommMonObj L.mumfordKernel :=
  have : IsCommMonObj (Grp.mk G).X := isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian G
  ClosedSubgroupScheme.isCommMonObj _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
