/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.FiniteExtension
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Generic points over finite extensions of `Breve E₀`

Let `E₀` be a nonarchimedean local field of characteristic zero, for instance `ℚ_p`, and let
`Breve E₀` be its completed maximal unramified extension. For a finite extension `E` of `E₀` and an
integral scheme `X` locally of finite type over `E`, such as a flag variety, the generic point of
`X` is the image of a morphism `Spec K ⟶ X` over an `E₀`-embedding `E → K`, for some finite field
extension `K` of `Breve E₀`
(`TauCeti.MaxUnramifiedCompletion.exists_Spec_finite_genericPoint`).

This holds because `Breve E₀` has infinite transcendence degree over `E₀`
(`TauCeti.MaxUnramifiedCompletion.transcendenceDegree_infinite`), so the general statement
`TauCeti.AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint` applies. Applied to a flag
variety, such a point is a generic Hodge filtration, defined over a finite extension of
`Breve ℚ_p`, of the kind used to define filtered isocrystals in the generic admissibility theorem
of Gleason, Lim and Xu.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 5.10.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.MaxUnramifiedCompletion

/-- Let `E₀` be a nonarchimedean local field of characteristic zero, `E` a finitely generated
`E₀`-algebra (for instance a finite extension of `E₀`), and `X` an integral scheme locally of finite
type over `E`. Then there are a finite field extension `K` of `Breve E₀`, a ring map `ι : E → K`
over `E₀`, and a morphism `Spec K ⟶ X` over `ι` whose image is the generic point of `X`. -/
theorem exists_Spec_finite_genericPoint {E₀ E : Type u} [Field E₀] [ValuativeRel E₀]
    [TopologicalSpace E₀] [IsNonarchimedeanLocalField E₀] [CharZero E₀] [CommRing E]
    [Algebra E₀ E] [Algebra.FiniteType E₀ E] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra (Breve E₀) K) (_ : Module.Finite (Breve E₀) K)
      (ι : E →+* K) (g : Spec (.of K) ⟶ X),
      ι.comp (algebraMap E₀ E) = (algebraMap (Breve E₀) K).comp (algebraMap E₀ (Breve E₀)) ∧
      g ≫ f = Spec.map (CommRingCat.ofHom ι) ∧ ∀ z, g z = genericPoint X :=
  AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint (transcendenceDegree_infinite E₀) f

end TauCeti.MaxUnramifiedCompletion
