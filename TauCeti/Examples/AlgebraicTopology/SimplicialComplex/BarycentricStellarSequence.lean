/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Barycentric
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map

/-!
# Consumers of the barycentric stellar sequence

These examples exercise the actual intermediate stellar moves and literal terminal equality for
an edge, a triangle, its boundary, the void precomplex, a singleton, and a finite complex inside
an infinite ambient vertex type.  The final two results transport the existing combinatorial
ball and sphere predicates across the constructed sequence.
-/

public section

open Finset

namespace TauCeti.BarycentricStellarSequenceExamples

open TauCeti.PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- Every stage transition in the canonical finite-face sequence is an actual stellar move. -/
theorem canonicalStep {K : PreAbstractSimplicialComplex ι} (hfaces : K.faces.Finite)
    {k : ℕ} (hk : k + 1 ≤ (reverseFaceOrderOfFinite hfaces).length) :
    (stellarStage (reverseFaceOrderOfFinite hfaces) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
        (stellarStage (reverseFaceOrderOfFinite hfaces) (k + 1) hk) :=
  isStellarMove_stellarStage_succ (reverseFaceOrderOfFinite hfaces) hk

/-- The canonical finite-face sequence has the native barycentric complex as its literal end. -/
theorem canonicalTerminal {K : PreAbstractSimplicialComplex ι} (hfaces : K.faces.Finite) :
    stellarStage (reverseFaceOrderOfFinite hfaces)
        (reverseFaceOrderOfFinite hfaces).length (le_refl _) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr :=
  stellarStage_length_eq_barycentricSubdivision_map_inr (reverseFaceOrderOfFinite hfaces)

/-- Arbitrary valid listings, including ones interleaving incomparable faces of different
cardinalities, have the same terminal complex. -/
theorem interleavedListingTerminal {K : PreAbstractSimplicialComplex ι}
    (o : ReverseFaceOrder K) :
    stellarStage o o.length (le_refl _) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr :=
  stellarStage_length_eq_barycentricSubdivision_map_inr o

/-- Every transition remains an actual stellar move for an arbitrary valid listing, including
listings which interleave incomparable faces of different cardinalities. -/
theorem interleavedListingStep {K : PreAbstractSimplicialComplex ι} (o : ReverseFaceOrder K)
    {k : ℕ} (hk : k + 1 ≤ o.length) :
    (stellarStage o k (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage o (k + 1) hk) :=
  isStellarMove_stellarStage_succ o hk

abbrev edge : PreAbstractSimplicialComplex (Fin 2) :=
  PreAbstractSimplicialComplex.simplex Finset.univ

abbrev triangle : PreAbstractSimplicialComplex (Fin 3) :=
  PreAbstractSimplicialComplex.simplex Finset.univ

abbrev triangleBoundary : PreAbstractSimplicialComplex (Fin 3) :=
  PreAbstractSimplicialComplex.simplexBoundary Finset.univ

abbrev singleton : PreAbstractSimplicialComplex ℕ :=
  PreAbstractSimplicialComplex.simplex {7}

abbrev infiniteAmbientTriangle : PreAbstractSimplicialComplex ℕ :=
  PreAbstractSimplicialComplex.simplex {10, 20, 30}

/-- The edge consumer exposes every actual move in its sequence. -/
theorem edgeStep {k : ℕ}
    (hk : k + 1 ≤ (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 2)))).length) :
    (stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 2)))) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          (Finset.univ : Finset (Fin 2)))) (k + 1) hk) :=
  canonicalStep _ hk

/-- The edge reaches its literal face-poset barycentric model. -/
theorem edgeTerminal :
    stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 2))))
      (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          (Finset.univ : Finset (Fin 2)))).length (le_refl _) =
      (barycentricSubdivision edge).toPreAbstractSimplicialComplex.map Sum.inr :=
  canonicalTerminal _

/-- Every transition for the full triangle is an actual stellar move. -/
theorem triangleStep {k : ℕ}
    (hk : k + 1 ≤ (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 3)))).length) :
    (stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 3)))) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          (Finset.univ : Finset (Fin 3)))) (k + 1) hk) :=
  canonicalStep _ hk

/-- The full triangle reaches its literal face-poset barycentric model. -/
theorem triangleTerminal :
    stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        (Finset.univ : Finset (Fin 3))))
      (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          (Finset.univ : Finset (Fin 3)))).length (le_refl _) =
      (barycentricSubdivision triangle).toPreAbstractSimplicialComplex.map Sum.inr :=
  canonicalTerminal _

/-- Every transition for the triangle boundary is an actual stellar move. -/
theorem triangleBoundaryStep {k : ℕ}
    (hk : k + 1 ≤ (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplexBoundary
        (Finset.univ : Finset (Fin 3)))).length) :
    (stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplexBoundary
        (Finset.univ : Finset (Fin 3)))) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplexBoundary
          (Finset.univ : Finset (Fin 3)))) (k + 1) hk) :=
  canonicalStep _ hk

/-- The triangle boundary reaches its literal barycentric model. -/
theorem triangleBoundaryTerminal :
    stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplexBoundary
        (Finset.univ : Finset (Fin 3))))
      (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplexBoundary
          (Finset.univ : Finset (Fin 3)))).length (le_refl _) =
      (barycentricSubdivision triangleBoundary).toPreAbstractSimplicialComplex.map Sum.inr :=
  canonicalTerminal _

/-- The void precomplex has a finite zero-length canonical sequence and the same terminal rule. -/
theorem voidTerminal :
    let K : PreAbstractSimplicialComplex (Fin 0) := ⊥
    let hfaces : K.faces.Finite := Set.finite_empty
    stellarStage (reverseFaceOrderOfFinite hfaces)
        (reverseFaceOrderOfFinite hfaces).length (le_refl _) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr := by
  dsimp only
  exact canonicalTerminal Set.finite_empty

/-- Even the singleton consumer uses genuine fresh native stellar moves. -/
theorem singletonStep {k : ℕ}
    (hk : k + 1 ≤ (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex ({7} : Finset ℕ))).length) :
    (stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex ({7} : Finset ℕ))) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex ({7} : Finset ℕ))) (k + 1) hk) :=
  canonicalStep _ hk

/-- The genuine fresh singleton move still has the literal barycentric terminal complex. -/
theorem singletonTerminal :
    stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex ({7} : Finset ℕ)))
      (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          ({7} : Finset ℕ))).length (le_refl _) =
      (barycentricSubdivision singleton).toPreAbstractSimplicialComplex.map Sum.inr :=
  canonicalTerminal _

/-- Every transition for the finite triangle in `ℕ` is an actual stellar move. -/
theorem infiniteAmbientTriangleStep {k : ℕ}
    (hk : k + 1 ≤ (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        ({10, 20, 30} : Finset ℕ))).length) :
    (stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex
        ({10, 20, 30} : Finset ℕ))) k
      (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          ({10, 20, 30} : Finset ℕ))) (k + 1) hk) :=
  canonicalStep _ hk

/-- No finiteness of the ambient type is used: only the faces of this triangle in `ℕ` matter. -/
theorem infiniteAmbientTriangleTerminal :
    stellarStage (reverseFaceOrderOfFinite
      (PreAbstractSimplicialComplex.finite_faces_simplex ({10, 20, 30} : Finset ℕ)))
      (reverseFaceOrderOfFinite
        (PreAbstractSimplicialComplex.finite_faces_simplex
          ({10, 20, 30} : Finset ℕ))).length (le_refl _) =
      (barycentricSubdivision infiniteAmbientTriangle).toPreAbstractSimplicialComplex.map
        Sum.inr :=
  canonicalTerminal _

/-- Barycentric subdivision preserves the existing combinatorial-ball status of a finite
simplex. -/
theorem simplexBarycentricIsCombinatorialBall {V : Finset ι} {n : ℕ}
    (hV : V.card = n + 1) :
    _root_.PreAbstractSimplicialComplex.IsCombinatorialBall
      ((barycentricSubdivision
        (PreAbstractSimplicialComplex.simplex V)).toPreAbstractSimplicialComplex.map
          (Sum.inr : SetLike.Face (PreAbstractSimplicialComplex.simplex V) →
            ι ⊕ SetLike.Face (PreAbstractSimplicialComplex.simplex V))) n := by
  have hsequence := stellarEquivalent_barycentricSubdivision_of_finite_faces
    (PreAbstractSimplicialComplex.finite_faces_simplex V)
  exact hsequence.isCombinatorialBall_iff.mp
    ((PreAbstractSimplicialComplex.isCombinatorialBall_simplex hV).map
      Sum.inl Sum.inl_injective)

/-- Barycentric subdivision preserves the existing combinatorial-sphere status of a finite
simplex boundary. -/
theorem simplexBoundaryBarycentricIsCombinatorialSphere {V : Finset ι} {n : ℕ}
    (hV : V.card = n + 2) :
    _root_.PreAbstractSimplicialComplex.IsCombinatorialSphere
      ((barycentricSubdivision
        (PreAbstractSimplicialComplex.simplexBoundary V)).toPreAbstractSimplicialComplex.map
          (Sum.inr : SetLike.Face (PreAbstractSimplicialComplex.simplexBoundary V) →
            ι ⊕ SetLike.Face (PreAbstractSimplicialComplex.simplexBoundary V))) n := by
  have hsequence := stellarEquivalent_barycentricSubdivision_of_finite_faces
    (PreAbstractSimplicialComplex.finite_faces_simplexBoundary V)
  exact hsequence.isCombinatorialSphere_iff.mp
    ((PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary hV).map
      Sum.inl Sum.inl_injective)

end TauCeti.BarycentricStellarSequenceExamples
