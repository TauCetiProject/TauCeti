/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree
import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Acyclicity of cofree and injective comodules

For a bialgebra `H` over a commutative ring `R`, the shared Hochschild complex of a cofree
comodule `N ⊗ H` has vanishing cohomology in positive degrees, by the contracting homotopy
constructed in `TauCeti/Algebra/Coalgebra/Comodule/Hochschild/Cofree.lean`.

Every injective comodule is a retract of the cofree comodule on its underlying module through its
coaction. Mapping this retract through Hochschild cohomology therefore gives the same vanishing
for every injective comodule (`isZero_cohomology_succ_of_injective`). Together with the long exact
sequence, this makes the comodules with vanishing positive Hochschild cohomology a class adapted
to the invariants functor, which is how Hochschild cohomology is compared with its right derived
functors.

## Main declarations

* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_injective`: injective comodules are
  acyclic.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§3.9, 4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]

/-- A comodule which is an injective object has vanishing Hochschild cohomology in positive
degrees. It is a retract of the cofree comodule on its underlying module through its coaction. -/
theorem isZero_cohomology_succ_of_injective (I : ComoduleCat.{u, v, v} R H) [Injective I]
    (n : ℕ) : Limits.IsZero (cohomology R H I (n + 1)) := by
  let ι : I ⟶ _ := (ComoduleCat.cofreeAdjunction.{u, v, v} R H).unit.app I
  let r : Retract I _ :=
    { i := ι
      r := Injective.factorThru (𝟙 I) ι
      retract := Injective.comp_factorThru (𝟙 I) ι }
  let r' := r.map (cohomologyFunctor R H (n + 1))
  exact @Limits.IsZero.of_epi _ _ _ _ _ r'.r (r'.splitEpi.epi)
    (isZero_homology_hochschildComplex_cofree R H I n)

end TauCeti.Comodule.Cohomology
