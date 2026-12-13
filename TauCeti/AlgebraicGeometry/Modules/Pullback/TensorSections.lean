/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Pull-back of a product of sections

Let `g : Y ⟶ X` be a morphism of schemes and let `F`, `L` be sheaves of modules on `X`. For
sections `t` of `F` and `e` of `L` over an open `U` of `X`, the product `t ⊗ e` is the section
`AlgebraicGeometry.Scheme.Modules.tmulRight F e t` of `F ⊗ L` over `U`. Pull-back of sections along
`g` is multiplicative: under the tensor comparison `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` of the pull-back
of modules, the pull-back of `t ⊗ e` is the product of the pull-backs of `t` and of `e`.

Over `g ⁻¹ᵁ U` this is `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSections_μ`, stated with the
tensor map of the sections functor (`AlgebraicGeometry.Scheme.Modules.tmulRight_apply` passes
between the two forms). This file gives the statement in terms of `tmulRight` for the pull-back
of sections to an open contained in the inverse image of `U`
(`AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE`), in particular for global sections.

## Main results

* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSectionsLE_tmulRight`: the comparison
  `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` sends the pull-back of `t ⊗ e` to an open `V ≤ g ⁻¹ᵁ U` to the
  product of the pull-backs of `t` and `e` to `V`.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F L : X.Modules) {U : X.Opens}

/-- **Pull-back of sections is multiplicative.** The comparison `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L`
sends the pull-back of the product `t ⊗ e` of two sections over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to the product of the pull-backs of `t` and `e` restricted to `V`. -/
theorem δ_app_pullbackSectionsLE_tmulRight (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U))
    (t : Γ(F, U)) :
    (Functor.OplaxMonoidal.δ (pullback g) F L).app V
        (g.pullbackSectionsLE (F ⊗ L) U V hV (tmulRight F e t)) =
      tmulRight ((pullback g).obj F) (g.pullbackSectionsLE L U V hV e)
        (g.pullbackSectionsLE F U V hV t) := by
  rw [pullbackSectionsLE_apply, pullbackSectionsLE_apply, pullbackSectionsLE_apply,
    ← map_tmulRight, tmulRight_apply, tmulRight_apply, ← δ_app_pullbackSections_μ]
  -- The comparison commutes with restriction of sections from `g ⁻¹ᵁ U` to `V`.
  exact PresheafOfModules.naturality_apply (Functor.OplaxMonoidal.δ (pullback g) F L).val
    (homOfLE hV).op _

end AlgebraicGeometry.Scheme.Hom
