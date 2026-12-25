/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules
public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Coherent modules on a locally noetherian formal scheme

The structure sheaf of a locally noetherian formal scheme `X` is a coherent sheaf of rings: the
kernel of every map from a finite free module to `𝒪_X`, over any open of `X`, is of finite type
(EGA I, Ch. I, 10.10.3). Hence an `𝒪_X`-module is locally finitely presented if and only if it is
coherent in the sense of EGA I, Ch. 0, 5.3.1, that is, of finite type and with every kernel of a
map from a finite free module over an open again of finite type. Coherent modules are closed under
kernels, cokernels, extensions and finite direct sums, so `TauCeti.FormalScheme.Coh X` is an
abelian category whose inclusion in all `𝒪_X`-modules is exact.

The proof does not use the comparison of coherent modules with modules over the ring of sections of
an affine formal open. For a noetherian affine formal open `U`, the ring `Γ(X, U)` is noetherian and
its maps to the stalks of `X` at the points of `U` are flat, and that is enough for `𝒪_X` to be
coherent (`SheafOfModules.isCoherentRing_of_flat`).

## Main results

* `TauCeti.FormalScheme.isCoherentRing_structureSheaf`: `𝒪_X` is a coherent sheaf of rings.
* `TauCeti.FormalScheme.isFiniteType_kernel_of_free`: the kernel of a map from a finite free
  module to `𝒪_X` over an open of `X` is of finite type.
* `TauCeti.FormalScheme.isFinitePresentation_iff`: the coherent modules are the modules of finite
  type for which the kernel of every map from a finite free module over an open is of finite type.
* `TauCeti.FormalScheme.Coh.closedUnderKernels`, `TauCeti.FormalScheme.Coh.closedUnderCokernels`,
  `TauCeti.FormalScheme.Coh.closedUnderExtensions`,
  `TauCeti.FormalScheme.Coh.closedUnderFiniteProducts`: closure properties of coherent modules.
  Only closure under kernels uses that `X` is locally noetherian.
* `TauCeti.FormalScheme.Coh.ker_mem`, `TauCeti.FormalScheme.Coh.coker_mem`,
  `TauCeti.FormalScheme.Coh.image_mem`: kernels, cokernels and images of maps of coherent modules,
  formed in `X.Modules`, are coherent.
* `TauCeti.FormalScheme.cohAbelian`: `Coh X` is abelian. Its preadditive structure is the one of a
  full subcategory of `X.Modules`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 5.3, and Ch. I,
  10.10.3 and 10.11.1.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

namespace TauCeti.FormalScheme

variable (X : FormalScheme.{u})

/-- Finite products of coherent `𝒪_X`-modules are coherent, so `Coh X` has finite products. -/
instance Coh.closedUnderFiniteProducts :
    (isFinitePresentation X.ringCatSheaf).IsClosedUnderFiniteProducts :=
  .mk'

/-- The cokernel of a map of coherent `𝒪_X`-modules is coherent. -/
instance Coh.closedUnderCokernels : (isFinitePresentation X.ringCatSheaf).IsClosedUnderCokernels :=
  isClosedUnderCokernels_isFinitePresentation X.sheaf

/-- An extension of coherent `𝒪_X`-modules is coherent: the middle term of a short exact sequence of
`𝒪_X`-modules whose outer terms are coherent is coherent. -/
instance Coh.closedUnderExtensions :
    (isFinitePresentation X.ringCatSheaf).IsClosedUnderExtensions :=
  isClosedUnderExtensions_isFinitePresentation X.sheaf

/-- The cokernel of a map of coherent `𝒪_X`-modules, formed in all `𝒪_X`-modules, is coherent. -/
instance Coh.coker_mem {X : FormalScheme.{u}} {F G : X.Modules} [hF : F.IsFinitePresentation]
    [hG : G.IsFinitePresentation] (f : F ⟶ G) : (cokernel f).IsFinitePresentation :=
  (isFinitePresentation X.ringCatSheaf).prop_cokernel f hF hG

variable [X.IsLocallyNoetherian]

/-- **The structure sheaf of a locally noetherian formal scheme is a coherent sheaf of rings**
(EGA I, Ch. I, 10.10.3). -/
instance isCoherentRing_structureSheaf : IsCoherentRing X.sheaf :=
  isCoherentRing_of_flat fun U x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨V, hVU, hxV, IsAffineOpen.isNoetherianRing hV, fun y hy ↦ IsAffineOpen.flat_germ hV hy⟩

variable {X}

/-- On a locally noetherian formal scheme `X`, the kernel of a map from a finite free module to the
structure sheaf over an open `U` of `X` is of finite type (EGA I, Ch. I, 10.10.3). -/
theorem isFiniteType_kernel_of_free (U : Opens X) {I : Type u} [Finite I]
    (f : free I ⟶ (unit X.ringCatSheaf).over U) : (kernel f).IsFiniteType :=
  (hasFiniteTypeRelations_iff_forall_isFiniteType_kernel _).mp
    (isCoherentRing_structureSheaf X) U I f

/-- On a locally noetherian formal scheme, the locally finitely presented modules are the coherent
modules of EGA I, Ch. 0, 5.3.1: the modules of finite type for which the kernel of every map from a
finite free module over an open is of finite type. -/
theorem isFinitePresentation_iff {F : X.Modules} :
    F.IsFinitePresentation ↔ F.IsFiniteType ∧
      ∀ (U : Opens X) (I : Type u) [Finite I] (f : free I ⟶ F.over U), (kernel f).IsFiniteType :=
  (isFinitePresentation_iff_of_isCoherentRing (R := X.sheaf)).trans
    (and_congr_right' (hasFiniteTypeRelations_iff_forall_isFiniteType_kernel F))

namespace Coh

variable (X)

/-- The kernel of a map of coherent `𝒪_X`-modules is coherent. -/
instance closedUnderKernels : (isFinitePresentation X.ringCatSheaf).IsClosedUnderKernels :=
  isClosedUnderKernels_isFinitePresentation X.sheaf

variable {X} {F G : X.Modules} [hF : F.IsFinitePresentation] [hG : G.IsFinitePresentation]
  (f : F ⟶ G)

/-- The kernel of a map of coherent `𝒪_X`-modules, formed in all `𝒪_X`-modules, is coherent. -/
instance ker_mem : (kernel f).IsFinitePresentation :=
  (isFinitePresentation X.ringCatSheaf).prop_kernel f hF hG

/-- The image of a map of coherent `𝒪_X`-modules, formed in all `𝒪_X`-modules, is coherent. -/
instance image_mem : (Abelian.image f).IsFinitePresentation :=
  ker_mem (cokernel.π f)

end Coh

variable (X)

/-- **The coherent modules on a locally noetherian formal scheme form an abelian category**, with
the preadditive structure of a full subcategory of `X.Modules`. -/
noncomputable instance cohAbelian : Abelian X.Coh :=
  inferInstanceAs (Abelian (isFinitePresentation X.ringCatSheaf).FullSubcategory)

/-- The inclusion of coherent modules in all `𝒪_X`-modules preserves finite limits. -/
instance Coh.preservesFiniteLimits_ι : PreservesFiniteLimits (Coh.ι X) :=
  ObjectProperty.preservesFiniteLimits_ι _

/-- The inclusion of coherent modules in all `𝒪_X`-modules preserves finite colimits. -/
instance Coh.preservesFiniteColimits_ι : PreservesFiniteColimits (Coh.ι X) :=
  ObjectProperty.preservesFiniteColimits_ι _

/-- The preadditive structure of the abelian category `Coh X` is that of a full subcategory of
`X.Modules`: morphisms of coherent modules are added as morphisms of `𝒪_X`-modules. -/
theorem cohAbelian_toPreadditive :
    (cohAbelian X).toPreadditive = Preadditive.fullSubcategory _ :=
  rfl

end TauCeti.FormalScheme
