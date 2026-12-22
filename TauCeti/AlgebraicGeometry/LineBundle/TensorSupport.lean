/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor

/-!
# Twisting a module by a line bundle

Let `M` be an `𝒪_X`-module and `L` a line bundle on `X`. Near every point, `L` is trivial, so the
twist `M ⊗ L` is isomorphic to `M` over a neighbourhood of that point. In particular `M ⊗ L` and
`M` have nontrivial stalks at the same points: twisting does not change the support.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_restrict_iso_tensor`: near each point, `M ⊗ L` is
  isomorphic to `M`.
* `AlgebraicGeometry.Scheme.Modules.setOf_nontrivial_stalk_tensor`: `M ⊗ L` and `M` have the same
  support.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Near a point, a module is isomorphic to its twist by a line bundle. -/
theorem exists_restrict_iso_tensor (M : X.Modules) (L : InvertibleSheaf X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ (M ⊗ L.obj).restrict U.ι) := by
  obtain ⟨U, -, hxU, -, ⟨e⟩⟩ := exists_isAffineOpen_mem_trivialization_le L.obj (Opens.mem_top x)
  refine ⟨U, hxU, ⟨(ρ_ (M.restrict U.ι)).symm ≪≫ whiskerLeftIso _ e ≪≫
    asIso (Functor.LaxMonoidal.μ (restrictFunctor U.ι) M L.obj)⟩⟩

/-- **Twisting preserves the support.** The twist of a module by a line bundle has nontrivial
stalks at the same points as the module. -/
theorem setOf_nontrivial_stalk_tensor (M : X.Modules) (L : InvertibleSheaf X) :
    {x : X | Nontrivial ((M ⊗ L.obj).presheaf.stalk x)} =
      {x : X | Nontrivial (M.presheaf.stalk x)} := by
  ext x
  obtain ⟨U, hxU, ⟨e⟩⟩ := exists_restrict_iso_tensor M L x
  exact (nontrivial_stalk_iff_of_restrict_iso U.ι ⟨x, hxU⟩ e).symm

end AlgebraicGeometry.Scheme.Modules
