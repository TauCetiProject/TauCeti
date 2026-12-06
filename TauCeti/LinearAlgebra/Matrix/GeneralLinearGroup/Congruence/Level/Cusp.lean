/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index

/-!
# Finitely many cusps for the congruence level `K₀(I)`

Let `A` be a Dedekind domain with fraction field `K` and finite class group, and let `I` be an
ideal of `A` with finite quotient. The congruence subgroup `K₀(I)` has finite index in `GL₂(A)`,
so its image in `GL₂(K)` has finitely many orbits on the projective line `ℙ¹(K)`, because the
image of every finite-index subgroup of `GL₂(A)` does
(`Projectivization.finite_orbitRel_quotient_map_of_finiteIndex`). For the ring of
integers of an imaginary quadratic field these orbits are the cusps of the Bianchi congruence
subgroup `Γ₀(𝔫)`.

## Main results

* `TauCeti.GL2K0.finite_orbitRel_quotient_map`: the congruence subgroup `K₀(I)` of an ideal of
  finite norm has finitely many orbits on `ℙ¹(K)`.
-/

public section

open Matrix MulAction Projectivization
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsDedekindDomain A]

/-- For an ideal `I` of finite norm in a Dedekind domain `A` with finite class group, the image of
the congruence subgroup `K₀(I) ≤ GL₂(A)` in `GL₂(K)` has finitely many orbits on `ℙ¹(K)`. -/
theorem GL2K0.finite_orbitRel_quotient_map [Finite (ClassGroup A)] (I : Ideal A)
    [Finite (A ⧸ I)] :
    Finite (orbitRel.Quotient ((GL2K0 I).map (GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_map_of_finiteIndex

end TauCeti
