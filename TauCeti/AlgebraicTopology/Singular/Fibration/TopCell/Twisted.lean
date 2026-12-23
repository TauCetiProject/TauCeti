/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# The skeletal quotient over a single top cell, with local coefficients

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta
`Xⁿ = skeletonLT C (n + 1)`, whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`,
with centre `b = χⱼ(0)` and fibre `F = p⁻¹(b)`. This is the CW model of a closed `n`-manifold with
one top cell. With constant coefficients, the pair `(E ∖ F, p⁻¹(Xⁿ⁻¹))` is acyclic
(`TauCeti.TopCat.isZero_singularHomology_complFiber_preimageSkeletonLT`), which identifies the
homology of `E` relative to the part over `Xⁿ⁻¹` with the local homology along `F`.
This file proves the acyclicity with coefficients in an arbitrary local coefficient system
(`TauCeti.TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT`), so the quotient map of the
triple `(E, E ∖ F, p⁻¹(Xⁿ⁻¹))` is an isomorphism

`Hₖ(E, p⁻¹(Xⁿ⁻¹); K) ≅ Hₖ(E, E ∖ F; K)`

for every local coefficient system `K` on `E`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`, which holds for any subspace of the
base missing `b` whose preimage pair off the fibre is acyclic).

This is the form needed over a base which is not orientable. Such a base has a fundamental class
only with coefficients in its orientation system `or_B`, and the total space carries the
pulled-back coefficients `p*or_B`. For a system `K = p*L` pulled back from the base and a chart of
dimension `r` at `b`, the local homology along `F` is the shifted homology of the fibre with
coefficients in the fibre `L_b` (`TauCeti.TopCat.twistedHomologyComplFiberIso`), so

`Hₘ(E, p⁻¹(Xⁿ⁻¹); p*L) ≅ H_q(F; L_b)` for `m = q + r`

(`TauCeti.TopCat.twistedHomologyPreimageFiberIso`). Barraud, Damian, Humilière and Oancea
read the shriek map of the inclusion of `b` as the composite `Hₘ(E) ⟶ Hₘ(E, p⁻¹(Xⁿ⁻¹)) ≅ H_q(F)`
(their Lemma 2.9); the isomorphism above is its form with local coefficients. As with constant
coefficients, a class lives over the fundamental class at `b`
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly when its image in
`Hₖ(E, p⁻¹(Xⁿ⁻¹); K)` is nonzero
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`), that is,
exactly when it does not come from the part of `E` over the `(n - 1)`-skeleton
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`), and for `K = p*L`
exactly when its image in `H_q(F; L_b)` is nonzero
(`livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero`, in the namespace
`TauCeti.LocalCoefficientSystem`).
This is the twisted form of the equivalence of conditions (i) and (iii) of their Proposition 2.6.

## The proof

The argument is that of the constant case, with each acyclicity statement proved for every local
system. A Serre fibration pulls back a pair which deforms into its subspace, relative to that
subspace, to a pair with vanishing relative homology in every degree and with all local coefficients
(`TauCeti.TopCat.isZero_twistedHomology_preimage_of_homotopyRel`): the base pair is
`∞`-connected, so the preimage pair is too, and relative homology with local coefficients vanishes
below the connectivity of a pair (`TauCeti.isZero_twistedHomology_ofSubset_of_relHomotopyGroup`).
With a single `n`-cell, the punctured skeleton `Xⁿ ∖ {b}` deforms into a neighbourhood `N` of
`Xⁿ⁻¹`, which deforms onto `Xⁿ⁻¹`, so the pair `(E ∖ F, p⁻¹(Xⁿ⁻¹))` is acyclic with all local
coefficients (`TauCeti.TopCat.isZero_twistedHomology_preimage_skeletonDiffCenter`), and the long
exact sequence of the triple `(E, E ∖ F, p⁻¹(Xⁿ⁻¹))` gives the isomorphism.

## Main results

* `TauCeti.TopCat.isZero_twistedHomology_preimage_skeletonDiffCenter`: with a single `n`-cell, the
  pair `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(Xⁿ⁻¹))` is acyclic with all local coefficients.
* `TauCeti.TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT`: over an `n`-dimensional
  complex with a single `n`-cell, the pair `(E ∖ F, p⁻¹(Xⁿ⁻¹))` is acyclic with all local
  coefficients, so `Hₖ(E, p⁻¹(Xⁿ⁻¹); K) ≅ Hₖ(E, E ∖ F; K)`.
* `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`,
  `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`: living over the
  fundamental class at the centre of the top cell through the skeletal quotient.
* `livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the same criterion for a base with boundary, for the classes of
  `Hₖ(E, E ∖ p⁻¹(U); K)` living over the fundamental class relative to an interior `U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Proposition 2.6 and
  Lemma 2.9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and the orientation local system of a manifold).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex
open TauCeti.LocalCoefficientSystem

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R]

/-! ### A single top cell -/

section SingleTopCell

variable [T2Space B] {C D : Set B} [RelCWComplex C D] {n : ℕ}

variable [Subsingleton (cell C n)] (j : cell C n) (hp : serreFibrations p)

include hp

/-- **The part of a Serre fibration over the skeleton punctured at the centre of its only top cell
is acyclic modulo the part over the lower skeleton, with local coefficients.** Let `p : E ⟶ B` be
a Serre fibration and `C ⊆ B` a relative CW complex with a single `n`-cell `j`. Then
`Hₘ(p⁻¹(Xⁿ ∖ {χⱼ(0)}), p⁻¹(Xⁿ⁻¹); K) = 0` for every `m` and every local coefficient system `K` on
`p⁻¹(Xⁿ ∖ {χⱼ(0)})`. -/
theorem isZero_twistedHomology_preimage_skeletonDiffCenter (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))).fst) :
    IsZero ((TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))).twistedHomology.{_, _, u}
        K m) := by
  have hNS : skeletonNeighborhood C n ⊆ skeletonDiffCenter j :=
    skeletonDiffCore_eq_skeletonNeighborhood j ▸ skeletonDiffCore_subset_skeletonDiffCenter j
  -- The triple `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(N), p⁻¹(Xⁿ⁻¹))` for the neighbourhood `N` of `Xⁿ⁻¹`.
  let T := TopTriple.ofInclusions (X := E)
    (preimage_mono (f := p) (skeletonLT_subset_skeletonNeighborhood (C := C) n))
    (preimage_mono (f := p) hNS)
  -- The part over `N` is acyclic modulo the part over `Xⁿ⁻¹`.
  have hinner : IsZero ((TopTriple.innerPair.obj T).twistedHomology.{_, _, u}
      ((TopTriple.outerPair.obj T).subspaceSystem K) m) :=
    isZero_twistedHomology_preimage_of_homotopyRel hp
      (skeletonLT_subset_skeletonNeighborhood (C := C) n) (skeletonNeighborhoodHomotopyRel C n)
      (fun x ↦ skeletonNeighborhoodEndpoint_mem _ x.property) m _
  -- The part over `Xⁿ ∖ {b}` is acyclic modulo the part over `N`, which is the complement
  -- `skeletonDiffCore j` of the inner half of the cell. The isomorphism instance is passed
  -- explicitly: `K` is a system on the ambient space of the pair `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(Xⁿ⁻¹))`,
  -- which instance search does not unfold to that of `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(N))`.
  have houter : IsZero ((TopTriple.outerPair.obj T).twistedHomology.{_, _, u} K m) :=
    (isZero_twistedHomology_preimage_of_homotopyRel hp
      (skeletonDiffCore_subset_skeletonDiffCenter j) (skeletonDiffCenterHomotopyRel j)
      (skeletonDiffCenterEndpoint_mem j) m _).of_iso
        (@asIso _ _ _ _ _ (isIso_relativeTwistedHomologyMap_of_isIso.{_, _, u}
          (Q := TopPair.ofInclusion (X := E) (preimage_mono (f := p) hNS)) K
          (eqToHom (TopPair.ofInclusion_congr
            (preimage_mono (f := p) (skeletonDiffCore_subset_skeletonDiffCenter j))
            (preimage_mono (f := p) hNS) (by rw [skeletonDiffCore_eq_skeletonNeighborhood j])
            rfl)) m)).symm
  exact (T.twistedHomology_exact_total K m).isZero_of_both_zeros
    (hinner.eq_of_src _ _) (houter.eq_of_tgt _ _)

variable {j} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hB

/-- **The part of a Serre fibration off the fibre over the centre of the only top cell is acyclic
modulo the part over the lower skeleton, with local coefficients.** For a Serre fibration
`p : E ⟶ B` and a relative CW complex `C ⊆ B` whose `n`-skeleton `Xⁿ = skeletonLT C (n + 1)` is all
of `B` and which has a single `n`-cell `j`, with centre `b = χⱼ(0)`,
`Hₘ(E ∖ p⁻¹(b), p⁻¹(Xⁿ⁻¹); K) = 0` for every `m` and every local coefficient system `K`. So
`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber` identifies `Hₖ(E, p⁻¹(Xⁿ⁻¹); K)`
with `Hₖ(E, E ∖ p⁻¹(b); K)`, and `TauCeti.TopCat.twistedHomologyPreimageFiberIso` identifies
`Hₘ(E, p⁻¹(Xⁿ⁻¹); p*L)` with the shifted homology of the fibre. -/
theorem isZero_twistedHomology_complFiber_preimageSkeletonLT (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) (map_zero_notMem_skeletonLT j))).fst) :
    IsZero ((TopPair.ofInclusion (X := E) (preimage_subset_compl_fiber (p := p)
      (map_zero_notMem_skeletonLT j))).twistedHomology.{_, _, u} K m) :=
  (isZero_twistedHomology_preimage_skeletonDiffCenter j hp m _).of_iso
    (asIso (TopPair.twistedHomologyMap.{_, _, u} (eqToHom (TopPair.ofInclusion_congr
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))
      (preimage_subset_compl_fiber (p := p) (map_zero_notMem_skeletonLT j)) rfl
      (preimage_skeletonDiffCenter_eq hB))) K m)).symm

end SingleTopCell

end TopCat

/-! ### Living over the fundamental class through the skeletal quotient -/

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  (hp : TopCat.serreFibrations p) (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hp hB

/-- **Living over the fundamental class through the skeletal quotient, with local coefficients**:
the nonvanishing criterion corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea over a
base which need not be orientable. For a Serre fibration `p : E ⟶ B`, a relative CW complex
`C ⊆ B` whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`, with centre
`b = χⱼ(0)`, and a local coefficient system `K` on `E`, a class `α ∈ Hₖ(E; K)` lives over the
fundamental class at `b` exactly when its image in `Hₖ(E, p⁻¹(Xⁿ⁻¹); K)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyπ.{_, _, u}
        K k).hom α ≠ 0 :=
  livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K α

/-- **Living over the fundamental class and the skeletal filtration, with local coefficients**:
the skeletal-filtration form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea over a base
which need not be orientable. For a Serre fibration `p : E ⟶ B`, a relative CW complex `C ⊆ B`
whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`, with centre `b = χⱼ(0)`, and a
local coefficient system `K` on `E`, a class `α ∈ Hₖ(E; K)` lives over the fundamental class at `b`
exactly when it does not come from the homology of the part of `E` over the `(n - 1)`-skeleton,
with coefficients in the restriction of `K`. -/
theorem livesOverFundamentalClass_iff_notMem_range
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      α ∉ LinearMap.range (twistedHomologyMap.{_, _, u}
        (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).map K k).hom :=
  livesOverFundamentalClass_iff_notMem_range_of_isZero (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K α

/-- **Living over the fundamental class of a base with boundary through the skeletal quotient, with
local coefficients**: the nonvanishing criterion corresponding to Lemma 2.9 of
Barraud–Damian–Humilière–Oancea for a base with boundary which need not be orientable. Let
`p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex whose `n`-skeleton is all of `B`
and which has a single `n`-cell `j`, with centre `b = χⱼ(0)`. Let `U` be a subset of `B` containing
`b` whose complement lies in the `(n - 1)`-skeleton `Xⁿ⁻¹`, such as the complement of the base of
`C`. For a local coefficient system `K` on `E`, a class `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` lives over the
fundamental class at `b` relative to `U` exactly when its image in `Hₖ(E, p⁻¹(Xⁿ⁻¹); K)` is
nonzero. -/
theorem livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {U : Set B} (hU : Uᶜ ⊆ (skeletonLT C n : Set B))
    (hb : map n j 0 ∈ U) {k : ℕ} (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb α ↔
      ((TopTriple.ofSubset (X := E) (preimage_compl.symm.subset.trans (preimage_mono hU) :
        (p ⁻¹' U)ᶜ ⊆ p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyTotalToOuter.{_, _, u}
          K k).hom α ≠ 0 :=
  livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero_of_isZero
    (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K hb _ α

end LocalCoefficientSystem

end TauCeti
