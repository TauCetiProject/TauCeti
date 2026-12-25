/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Homotopy

/-!
# Functoriality of the normalized contraction

A graded change of generators intertwining the two endomorphisms induces a map
commuting both with the differential and with the normalized homotopy.
This includes inclusions of smaller systems of pairs.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {G : InternalGrading R V ℤ} {H : InternalGrading R W ℤ} {k : ℤ}
  {d : Module.End R V} {e : Module.End R W}
  (hd : LinearMap.IsHomogeneous d G.piece G.piece k)
  (he : LinearMap.IsHomogeneous e H.piece H.piece k) (hk : (-1 : ℤˣ) ^ k = -1)
  {f : V →ₗ[R] W} (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
  (h : ∀ x, e (f x) = f (d x))

include hk h

/-- Transport the odd derivation along any intertwining map on generators. -/
theorem endDerivation_map (a : SignedSym G) :
    endDerivation e he (map G H f hf a) = map G H f hf (endDerivation d hd a) := by
  simpa only [gradedMap_apply] using apply_map_eq_map_apply_of_leibniz
    (endDerivation_mul_of_odd d hd hk) (endDerivation_mul_of_odd e he hk)
    (gradedMap G H f hf) (fun x ↦ by simp [h]) a

/-- The same formula holds after word-length normalization. -/
theorem radialHomotopy_map [Algebra ℚ R] (a : SignedSym G) :
    radialHomotopy e he (map G H f hf a) = map G H f hf (radialHomotopy d hd a) := by
  rw [radialHomotopy_apply, endDerivation_map hd he hk hf h, invLength_map,
    radialHomotopy_apply]

end TauCeti.SignedSym
