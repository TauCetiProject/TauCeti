/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Compression
public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton
public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence

/-!
# Acyclic preimage pairs of a Serre fibration, with local coefficients

Let `p : E → B` be a Serre fibration. A Serre fibration pulls `n`-connected pairs back to
`n`-connected pairs
(`TauCeti.TopCat.subsingleton_relHomotopyGroup_preimage_of_mem_serreFibrations`), and relative
homology with local coefficients vanishes below the connectivity of a pair
(`TauCeti.isZero_twistedHomology_ofSubset_of_relHomotopyGroup`). This file combines the two, as
`TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton` does for constant coefficients.

## Main results

* `TauCeti.TopCat.isZero_twistedHomology_preimage_of_relHomotopyGroup`: the homology of a Serre
  fibration relative to the preimage of a subspace vanishes, with all local coefficients, below the
  connectivity of the base pair.
* `TauCeti.TopCat.isZero_twistedHomology_preimage_of_homotopyRel`: a Serre fibration over a pair
  which deforms into its subspace has acyclic preimage pair with all local coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients) and Section 4.2, Theorem 4.41.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R]

/-- **Homology of a preimage pair with local coefficients vanishes below the connectivity of the
base pair.** Let `p : E ⟶ B` be a Serre fibration and `A ⊆ B`. If every point of `B` is joined by a
path to a point of `A`, and the relative homotopy set `π_{k+1}(B, A, a)` is trivial for every
`k + 1 < n` and every `a ∈ A`, then `Hₘ(E, p⁻¹(A); K) = 0` for every `m < n` and every local
coefficient system `K` on `E`. -/
theorem isZero_twistedHomology_preimage_of_relHomotopyGroup (hp : serreFibrations p)
    {A : Set B} {n : ℕ} (h₀ : ∀ b : B, ∃ a ∈ A, Joined b a)
    (h : ∀ k : ℕ, k + 1 < n → ∀ a : A,
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset A, a⟩))
    (K : LocalCoefficientSystem.{_, u, u} R E) {m : ℕ} (hm : m < n) :
    IsZero ((TopPair.ofSubset (p ⁻¹' A)).twistedHomology.{_, _, u} K m) :=
  isZero_twistedHomology_ofSubset_of_relHomotopyGroup
    (exists_joined_preimage_of_mem_serreFibrations hp h₀)
    (fun k hk e ↦ subsingleton_relHomotopyGroup_preimage_of_mem_serreFibrations hp e
      (h k hk ⟨p e, e.property⟩)) K hm

/-- **A Serre fibration over a deformation has acyclic preimage pair, with local coefficients.**
Let `p : E ⟶ B` be a Serre fibration and `A ⊆ S ⊆ B`. If the identity of `S` is homotopic,
relative to `A`, to a map with values in `A`, then `Hₘ(p⁻¹(S), p⁻¹(A); K) = 0` in every degree `m`
and for every local coefficient system `K` on `p⁻¹(S)`. -/
theorem isZero_twistedHomology_preimage_of_homotopyRel (hp : serreFibrations p) {A S : Set B}
    (hAS : A ⊆ S) {g : C(S, S)} (H : (ContinuousMap.id S).HomotopyRel g (Subtype.val ⁻¹' A))
    (hg : ∀ x, (g x : B) ∈ A) (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R
      (TopPair.ofInclusion (X := E) (preimage_mono (f := p) hAS)).fst) :
    IsZero ((TopPair.ofInclusion (X := E) (preimage_mono (f := p) hAS)).twistedHomology.{_, _, u}
      K m) :=
  -- The preimage pair of the restriction of `p` over `S` is the pair `(p⁻¹(S), p⁻¹(A))`, written
  -- inside `p⁻¹(S)`; it is isomorphic to the pair written inside `E`.
  (isZero_twistedHomology_preimage_of_relHomotopyGroup
    (mem_serreFibrations_restrictPreimage hp S) (fun b ↦ ⟨g b, hg b, ⟨H.evalAt b⟩⟩)
    (fun _ _ ↦ RelHomotopyGroup.subsingleton_ofSubset_of_homotopyRel H hg) _
    (Nat.lt_succ_self m)).of_iso
      (asIso (TopPair.twistedHomologyMap.{_, _, u}
        (TopPair.ofSubsetPreimageValIso (X := E) (preimage_mono (f := p) hAS)).hom K m)).symm

end TopCat

end TauCeti
