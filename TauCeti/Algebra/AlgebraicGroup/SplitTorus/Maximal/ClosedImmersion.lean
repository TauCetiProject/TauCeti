/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.Coalgebra.MonoidAlgebra.Surjective

/-!
# Closed immersions on a split maximal torus

Let `T` be a split maximal torus of an affine group scheme `G` over a Noetherian ring `R` with
connected spectrum. If a homomorphism `φ : G → G'` becomes a closed immersion after base change to
one nonzero `R`-algebra, then its restriction to `T` is a closed immersion over `R`. The coefficient
ideals of the image in the group algebra of the character lattice are `0` or the whole ring, so
surjectivity after one base change gives surjectivity over `R`.

## Main results

* `TauCeti.SplitMaximalTorus.surjective_comp_coordinateMap_of_surjective_baseChangeMap`: the
  statement above.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] [PreconnectedSpace (PrimeSpectrum R)]
  {H H' : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- **On a torus, a closed immersion spreads out from one fibre.** Let `R` be a Noetherian ring
with connected spectrum and `φ : G → G'` a homomorphism of affine group schemes over `R`. If `φ`
becomes a closed immersion over some nonzero `R`-algebra `K`, for example over the fraction field of
a domain, then its restriction to a split maximal torus is a closed immersion over `R`. -/
theorem surjective_comp_coordinateMap_of_surjective_baseChangeMap [IsNoetherianRing R]
    (T : SplitMaximalTorus R H r) (K : Type*) [CommRing K] [Nontrivial K] [Algebra R K]
    {f : H' ⟶ H} (hf : Function.Surjective (baseChangeMap (K := K) f).hom) :
    Function.Surjective (f ≫ T.coordinateMap).hom := by
  refine CoalgHom.surjective_of_surjective_baseChange_monoidAlgebra (K := K)
    (f ≫ T.coordinateMap).hom.toCoalgHom ?_
  have h := (baseChangeMap_surjective (K := K) T.coordinateMap T.surjective).comp hf
  rw [← BialgHom.coe_comp, ← _root_.CommHopfAlgCat.hom_comp, ← baseChangeMap_comp] at h
  rw [funext (hom_baseChangeMap_apply _), ← LinearMap.baseChange_eq_lTensor] at h
  rwa [CoalgHom.toLinearMap_eq_ofClass, BialgHom.toCoalgHom_toLinearMap]

end TauCeti.SplitMaximalTorus
