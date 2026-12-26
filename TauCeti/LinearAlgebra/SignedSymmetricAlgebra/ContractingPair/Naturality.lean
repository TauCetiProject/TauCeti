/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Homotopy

import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators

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
  {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]
  {G : InternalGrading R V ι} {H : InternalGrading R W ι} {k : ι}
  {d : Module.End R V} {e : Module.End R W}
  (hd : LinearMap.IsHomogeneous d G.piece G.piece k)
  (he : LinearMap.IsHomogeneous e H.piece H.piece k)
  {f : V →ₗ[R] W} (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
  (h : ∀ x, e (f x) = f (d x))

include h

/-- Transport the signed derivation along any intertwining map on generators. -/
theorem endDerivation_map (a : SignedSym G) :
    endDerivation e he (map G H f hf a) = map G H f hf (endDerivation d hd a) := by
  simpa only [gradedMap_apply] using
    apply_map_eq_map_apply_of_signedLeibniz_of_adjoin_eq_top
      (𝒜 := signedSymPiece G) (ℬ := signedSymPiece H) (s := fun p ↦ (-1 : ℤˣ) ^ (k * p))
      (endDerivation_mul d hd) (endDerivation_mul e he)
      (gradedMap G H f hf) (fun ha ↦ Graded.map_mem _ ha) (adjoin_range_generator G)
      (Set.forall_mem_range.2 (fun x ↦ by simp [h])) a

/-- The same formula holds after word-length normalization. -/
theorem radialHomotopy_map [Algebra ℚ R] (a : SignedSym G) :
    radialHomotopy e he (map G H f hf a) = map G H f hf (radialHomotopy d hd a) := by
  rw [radialHomotopy_apply, endDerivation_map hd he hf h, invLength_map,
    radialHomotopy_apply]

end TauCeti.SignedSym
