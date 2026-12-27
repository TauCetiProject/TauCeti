/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap

/-!
# Laurent expansion and iterates of semilinear germ matrices

The expansion intertwines twisted norms and preserves the intertwining relation
at every iterate of the dilation.
-/

public section

open Matrix
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

open MonoidHom

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

variable {K : Type*} [NontriviallyNormedField K]
local notation "F" => meromorphicGerms K 0
local notation "ℓ" => laurentSeries (0 : K)

/-- Entrywise Laurent expansion commutes with the twisted norm of a germ matrix. -/
theorem map_laurentSeries_twistedNorm (q : Kˣ) (A : Matrix α α F) (d : ℕ) :
    (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d A).map (ℓ) =
    twistedNorm (LaurentSeries.rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d
      (A.map (ℓ)) :=
  MonoidHom.map_twistedNorm (ℓ).toRingHom.mapMatrix.toMonoidHom
    (τ := (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom)
    (τ' := (LaurentSeries.rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom)
    (map_laurentSeries_map_rescale q) d A

/-- A formal horizontal matrix intertwines every pair of corresponding iterates. -/
theorem map_laurentSeries_twistedNorm_mul_map_rescale_pow
    {q : Kˣ} {A : Matrix α α F} {B : Matrix β β F}
    {X : Matrix α β K⸨X⸩}
    (h : A.map (ℓ) * X.map (LaurentSeries.rescale q) = X * B.map (ℓ)) (d : ℕ) :
    (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d A).map (ℓ) *
      X.map (LaurentSeries.rescale (q ^ d)) =
      X * (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d B).map (ℓ) := by
  rw [map_laurentSeries_twistedNorm, map_laurentSeries_twistedNorm, map_pow, AlgEquiv.coe_pow]
  exact RingHom.twistedNorm_mul_map_iterate (LaurentSeries.rescale q).toRingEquiv.toRingHom
    (A := A.map (ℓ)) (B := B.map (ℓ)) (X := X) h d

end TauCeti.meromorphicGerms
