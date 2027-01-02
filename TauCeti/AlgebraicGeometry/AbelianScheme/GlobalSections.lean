/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Smooth

/-!
# Global functions on abelian schemes

The structure morphism `π : A ⟶ S` of an abelian scheme satisfies `𝒪_S ≅ π_*𝒪_A`, over an
arbitrary base `S`. Being proper, `π` is therefore a contraction
(`AbelianScheme.isContraction_toOver_hom`). Since the base change of an abelian scheme is an
abelian scheme, `𝒪_S ≅ π_*𝒪_A` holds universally.

This is the case of abelian schemes of
`TauCeti.AlgebraicGeometry.IsContraction.of_smooth_of_geometricallyConnected`, which holds for all
proper smooth geometrically connected morphisms.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isContraction_toOver_hom`: the structure morphism of an
  abelian scheme is a contraction.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_app`: the maps `Γ(S, V) ⟶ Γ(A, π⁻¹ V)` are
  isomorphisms.
* `TauCeti.AlgebraicGeometry.AbelianScheme.baseRingToGlobalSections_bijective`: the global
  functions on an abelian scheme over `Spec B` are the elements of `B`.

## Provenance

In place of the hypothesis `New.HasConstFunctions` of `src/Lib/Shimura/AbelianScheme/Basic.lean`
and its proofs for pull-backs of geometric fibres in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}}

/-- **The structure morphism of an abelian scheme is a contraction**: it is proper, and
`𝒪_S ≅ π_*𝒪_A`. There is no condition on the base `S`. -/
instance isContraction_toOver_hom (A : AbelianScheme S) : IsContraction A.toOver.hom :=
  .of_smooth_of_geometricallyConnected A.toOver.hom

/-- **Regular functions on an abelian scheme come from the base.** The structure morphism `π` of an
abelian scheme over any scheme `S` induces isomorphisms `Γ(S, V) ≅ Γ(A, π⁻¹ V)` for all opens `V` of
`S`, that is, `𝒪_S ≅ π_*𝒪_A`. -/
theorem isIso_app (A : AbelianScheme S) (V : S.Opens) : IsIso (A.toOver.hom.app V) :=
  IsContraction.isIso_app V

/-- **Global functions on an abelian scheme are constant.** The global functions on an abelian
scheme over `Spec B` are the elements of the ring `B`. -/
theorem baseRingToGlobalSections_bijective {B : Type u} [CommRing B]
    (A : AbelianScheme (Spec (.of B))) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections B A.toScheme) := by
  -- The structure morphism `A ↘ Spec B` is `A.toOver.hom` by definition.
  have : IsIso (A.toScheme ↘ Spec (.of B)).appTop := A.isIso_app ⊤
  have h := ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of B)).inv ≫ (A.toScheme ↘ Spec (.of B)).appTop)
  rwa [← Scheme.Modules.ofHom_baseRingToGlobalSections] at h

end TauCeti.AlgebraicGeometry.AbelianScheme
