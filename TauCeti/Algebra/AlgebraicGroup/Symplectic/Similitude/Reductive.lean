/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The symplectic similitude group is reductive

The symplectic similitude group `GSp₂ₘ` is reductive over every field, in every characteristic
and for every `m`. It is an extension

```text
1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1
```

of the multiplicative group by the symplectic group
(`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`). Both are reductive
(`TauCeti.Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra` and
`TauCeti.splitTorusCommHopfAlgProperty.reductive`), and reductivity is closed under extensions
(`TauCeti.reductiveCommHopfAlgProperty.of_isShortExact`).

Reductivity of `GSp₂g` over `ℚ` is part of the genus-`g` Siegel Shimura datum
`(GSp₂g, ℋ_g^±)`, whose group must be connected reductive.

## Main declaration

* `TauCeti.SymplecticSimilitude.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `GSp₂ₘ` is reductive over every field.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10 and Section 19.b.
* J. S. Milne, *Introduction to Shimura Varieties* (2017), §6, for the Siegel datum.
-/

public section

open CategoryTheory

namespace TauCeti.SymplecticSimilitude

universe u

/-- **The symplectic similitude group `GSp₂ₘ` is reductive over every field**, for every `m`. -/
theorem reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra (k : Type u) [Field k]
    (m : ℕ) : reductiveCommHopfAlgProperty k (finiteTypeCoordinateHopfAlgebra k m) := by
  -- Repackage `Sp₂ₘ` with its coordinate algebra definitionally in place, so that it is the
  -- target of the kernel inclusion of `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1`.
  let N : FiniteTypeCommHopfAlgCat k :=
    ⟨Symplectic.coordinateHopfAlgebra k m, by
      rw [← Symplectic.finiteTypeCoordinateHopfAlgebra_obj]
      exact (Symplectic.finiteTypeCoordinateHopfAlgebra k m).property⟩
  let e : Symplectic.finiteTypeCoordinateHopfAlgebra k m ≅ N :=
    ObjectProperty.isoMk _ (eqToIso (Symplectic.finiteTypeCoordinateHopfAlgebra_obj k m))
  exact reductiveCommHopfAlgProperty.of_isShortExact (N := N)
    (isShortExact_multiplierCoordinateMap k m)
    (splitTorusCommHopfAlgProperty_laurentPolynomial k).reductive
    ((reductiveCommHopfAlgProperty k).prop_of_iso e
      (Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m))

end TauCeti.SymplecticSimilitude
