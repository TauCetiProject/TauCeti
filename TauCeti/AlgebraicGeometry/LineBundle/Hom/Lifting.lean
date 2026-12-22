/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Lifting morphisms out of a line bundle

The duality equivalence `InvertibleSheaf.homEquivUnitHom` and the long exact cohomology sequence
give a lifting criterion for maps out of a line bundle. In a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0`, every morphism `L ⟶ M₃` lifts to `M₂` as soon as
`H¹(X, M₁ ⊗ L^∨) = 0`
(`CategoryTheory.ShortComplex.ShortExact.surjective_comp_of_subsingleton_cohomology_tensor_dual`).
Applying the criterion to the identity of the quotient gives a splitting of the extension.

## References

* Adapted from
  [QPainleve's line bundle lifting](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Cohomology/LineBundleLifting.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : Scheme.{u}}

/-- **Lifting maps out of a line bundle.** In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
`𝒪_X`-modules, every morphism `L ⟶ M₃` from a line bundle `L` lifts through `M₂ ⟶ M₃` when the
first cohomology of the twist `M₁ ⊗ L^∨` vanishes. -/
theorem surjective_comp_of_subsingleton_cohomology_tensor_dual {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (L : InvertibleSheaf X)
    (h : Subsingleton (Cohomology (S.X₁ ⊗ L.dual.obj) 1)) :
    Function.Surjective (fun f : L.obj ⟶ S.X₂ ↦ f ≫ S.g) := by
  let F := tensorRight L.dual.obj
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  intro g
  obtain ⟨t, ht⟩ := exists_unitHom_comp_eq_of_surjective_app_top (p := S.g ▷ L.dual.obj)
    (sections_surjective hS' h) (L.homEquivUnitHom S.X₃ g)
  refine ⟨(L.homEquivUnitHom S.X₂).symm t, ?_⟩
  calc
    _ = (L.homEquivUnitHom S.X₃).symm (t ≫ S.g ▷ L.dual.obj) :=
      (L.homEquivUnitHom_symm_comp t S.g).symm
    _ = (L.homEquivUnitHom S.X₃).symm (L.homEquivUnitHom S.X₃ g) :=
      congrArg (L.homEquivUnitHom S.X₃).symm ht
    _ = g := Equiv.symm_apply_apply _ _

end CategoryTheory.ShortComplex.ShortExact
