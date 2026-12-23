/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# The geometric points of an abelian variety

The points of an abelian variety `A` over a field `K` with values in the separable closure of `K`
form an abelian group, written additively. For an integer `n` nonzero in `K`, its `n`-torsion
subgroup is counted in `TauCeti.AlgebraicGeometry.AbelianVariety.natCard_torsionBy_geometricPoints`.
For a prime `ℓ`, the Tate module `TauCeti.AlgebraicGeometry.AbelianVariety.tateModule` is the
inverse limit of its `ℓ ^ k`-torsion subgroups under multiplication by `ℓ`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The additive group of points of an abelian variety over the separable closure of its base
field. -/
noncomputable abbrev geometricPoints (A : AbelianVariety K) :=
  Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) ⟶ A.toOver)

end TauCeti.AlgebraicGeometry.AbelianVariety
