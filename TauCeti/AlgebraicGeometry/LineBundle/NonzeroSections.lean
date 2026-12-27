/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Line bundles with nonzero sections in both directions

Let `X` be an integral scheme, universally closed over a field, for instance a proper integral
scheme. If a line bundle `L` on `X` and its dual both have a nonzero global section, then `L` is
trivial (`TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_of_ne_zero`): the
composite `𝒪_X ⟶ L^∨ ⟶ 𝒪_X` of the two sections is a nonzero global function, hence a unit because
`Γ(X, 𝒪_X)` is a field.

## References

* D. Mumford, *Abelian Varieties*, §5 and §8.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
  [UniversallyClosed f]

include f in
/-- **Nonzero sections in both directions trivialize a line bundle.** Let `X` be an integral scheme
universally closed over a field. A line bundle `L` on `X` with a nonzero global section, whose dual
also has a nonzero global section, has trivial class. -/
theorem LineBundleClass.mk_eq_one_of_ne_zero (L : InvertibleSheaf X)
    {s : 𝟙_ X.Modules ⟶ L.obj} (hs : s ≠ 0) {t : 𝟙_ X.Modules ⟶ L.dual.obj} (ht : t ≠ 0) :
    LineBundleClass.mk L = 1 := by
  -- The section `s` is a nonzero functional `β` on the dual, which is mono since `X` is integral.
  let eD : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let β : L.dual.obj ⟶ 𝟙_ X.Modules :=
    eD.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  have hβ : β ≠ 0 := by
    rwa [Ne, Preadditive.IsIso.comp_left_eq_zero, Equiv.symm_apply_eq,
      Scheme.Modules.dualHomUnitEquiv_zero]
  have : Mono β := L.dual.mono_of_ne_zero_to_unit β hβ
  -- The composite `t ≫ β` is a nonzero global function, hence an isomorphism because
  -- `Γ(X, 𝒪_X)` is a field. So `β` is also epi, and it trivializes the dual of `L`.
  have hcomp : t ≫ β ≠ 0 := fun hz ↦ ht ((cancel_mono β).mp (hz.trans zero_comp.symm))
  have : IsIso (t ≫ β) :=
    (t ≫ β).isIso_of_ne_zero_of_isField_of_isInvertible (isField_of_universallyClosed k f) hcomp
  have : Epi β := epi_of_epi t β
  have : IsIso β := isIso_of_mono_of_epi β
  have : LineBundleClass.mk L.dual = 1 := LineBundleClass.mk_eq_one_iff.mpr ⟨asIso β⟩
  simpa only [← LineBundleClass.inv_mk, inv_eq_one] using this

end TauCeti.AlgebraicGeometry
