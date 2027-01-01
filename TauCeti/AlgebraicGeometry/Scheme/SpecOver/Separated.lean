/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Algebra-valued points of separated schemes

Let `X` be a separated scheme over `Spec R`. An injective homomorphism `O → M` of `R`-algebras
induces an injective map from the `O`-valued points of `X` over `R` to its `M`-valued points,
because `Spec M ⟶ Spec O` is scheme-theoretically dominant.

## Main results

* `CategoryTheory.Over.specOverMap_comp_injective`: a point of a separated scheme over `Spec R`
  with values in an `R`-algebra `O` is determined by its image in any `R`-algebra containing `O`.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Over

/-- **Points of a separated scheme are determined over a larger ring.** Let `X` be a separated
scheme over `Spec R`, and `f : O → M` an injective homomorphism of `R`-algebras. An `O`-valued point
of `X` over `R` is determined by the `M`-valued point it induces. -/
theorem specOverMap_comp_injective {R O M : Type u} [CommRing R]
    [CommRing O] [CommRing M] [Algebra R O] [Algebra R M] (X : Over (Spec (.of R)))
    [IsSeparated X.hom] (f : O →ₐ[R] M) (hf : Function.Injective f) :
    Function.Injective fun p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O))) ⟶ X ↦
      specOverMap f ≫ p := by
  intro p q hpq
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).2 hf
  refine Over.OverMorphism.ext (TauCeti.ext_of_isSchemeTheoreticallyDominant
    (Spec.map (CommRingCat.ofHom f.toRingHom)) X.hom ((Over.w p).trans (Over.w q).symm) ?_)
  have h := congrArg Over.Hom.left hpq
  rwa [Over.comp_left, Over.comp_left, specOverMap_left] at h

end CategoryTheory.Over
