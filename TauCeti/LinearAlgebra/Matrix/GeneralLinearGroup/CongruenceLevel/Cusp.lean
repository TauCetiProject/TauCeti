/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Finitely many cusps for the congruence level `K₀(I)`

Let `A` be a Dedekind domain with fraction field `K` and finite class group, and let `I` be an
ideal of `A` with finite quotient. The congruence subgroup `K₀(I)` has finite index in `GL₂(A)`,
so its image in `GL₂(K)` has finitely many orbits on the projective line `ℙ¹(K)`, because the
image of `GL₂(A)` has one orbit per ideal class
(`Projectivization.finite_orbitRel_quotient_of_relIndex_range_map_ne_zero`). For the ring of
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
      (ℙ K (Fin 2 → K))) := by
  refine finite_orbitRel_quotient_of_relIndex_range_map_ne_zero (A := A) ?_
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _
    (GeneralLinearGroup.map_injective (IsFractionRing.injective A K)),
    Subgroup.relIndex_top_right]
  exact Subgroup.FiniteIndex.index_ne_zero

end TauCeti
