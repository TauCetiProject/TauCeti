/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.AlgebraicGeometry.Modules.Linear
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact

/-!
# Extensions of a vector bundle by a coherent sheaf

Let `X` be a locally Noetherian scheme. Morphisms `E ⟶ G` of coherent sheaves are the global
sections of the coherent sheaf `𝓗om(E, G)`. When `E` is a vector bundle, `𝓗om(E, -)` is exact, and
an extension `0 ⟶ G ⟶ H ⟶ E ⟶ 0` splits as soon as `H¹(X, 𝓗om(E, G)) = 0`. Thus `Ext¹(E, G)`,
computed in the abelian category of coherent sheaves, vanishes when `H¹(X, 𝓗om(E, G))` does.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.subsingleton_ext_one`: for a vector bundle `E`,
  `Ext¹(E, G) = 0` if `H¹(X, 𝓗om(E, G)) = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Propositions 6.3 and 6.7.
-/

public section

open CategoryTheory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  _root_.AlgebraicGeometry.Scheme.Modules

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasExt.{w} (FinitelyPresentedSheaf X)]

/-- **Vanishing of `Ext¹` out of a vector bundle.** Let `E` be a vector bundle and `G` a coherent
sheaf on a locally Noetherian scheme `X` with `H¹(X, 𝓗om(E, G)) = 0`. Then `Ext¹(E, G) = 0` in the
category of coherent sheaves: a section of an extension of `E` by `G` is a lift of `𝟙 E`, and
`Hom(E, -) = H⁰(X, 𝓗om(E, -))`. -/
theorem subsingleton_ext_one {E G : FinitelyPresentedSheaf X}
    (hE : Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj E))
    (h : Subsingleton (Cohomology ((ihom ((toModules X).obj E)).obj ((toModules X).obj G)) 1)) :
    Subsingleton (Abelian.Ext.{w} E G 1) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨H, i, p, hip, hT, rfl⟩ := Abelian.Ext.exists_extClass_eq α
  refine hT.extClass_eq_zero_iff_exists_section.2 ?_
  have : ((toModules X).obj E).IsLocallyFree := hE.1
  have hS := shortExact_map_ihom ((toModules X).obj E) (hT.map_of_exact (toModules X))
  -- Lift the identity of `E`, seen as a class in `H⁰(X, 𝓗om(E, E))`, to `H⁰(X, 𝓗om(E, H))`.
  let : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
  obtain ⟨y, hy⟩ := cohomologyMap_surjective hS 0 1 rfl h
    (homLinearEquivCohomologyZeroIhom Γ(X, ⊤) _ _ (𝟙 ((toModules X).obj E)))
  obtain ⟨s, rfl⟩ := (homLinearEquivCohomologyZeroIhom Γ(X, ⊤) _ _).surjective y
  refine ⟨(toModules X).preimage s, (toModules X).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, CategoryTheory.Functor.map_id]
  apply (homLinearEquivCohomologyZeroIhom Γ(X, ⊤) _ _).injective
  exact (cohomologyMap_ihom_map_homLinearEquivCohomologyZeroIhom _ _).symm.trans hy

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
