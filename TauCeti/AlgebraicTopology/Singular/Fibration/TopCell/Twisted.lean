/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Compression
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# The skeletal quotient over a single top cell, with local coefficients

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta
`Xⁿ = skeletonLT C (n + 1)`, whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`,
with centre `b = χⱼ(0)` and fibre `F = p⁻¹(b)`. This is the CW model of a closed `n`-manifold with
one top cell. With constant coefficients,
`TauCeti.TopCat.isIso_singularHomologyMap_preimageSkeletonLTToComplFiber` identifies the homology
of `E` relative to the part over `Xⁿ⁻¹` with the local homology along `F`.
This file proves the same with coefficients in an arbitrary local coefficient system `K` on `E`:

`Hₖ(E, p⁻¹(Xⁿ⁻¹); K) ≅ Hₖ(E, E ∖ F; K)`

(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_preimageSkeletonLT`), the quotient map of the
triple `(E, E ∖ F, p⁻¹(Xⁿ⁻¹))`.

This is the form needed over a base which is not orientable. Such a base has a fundamental class
only with coefficients in its orientation system `or_B`, and the total space carries the
pulled-back coefficients `p*or_B`. For a system `K = p*L` pulled back from the base and a chart of
dimension `r` at `b`, the local homology along `F` is the shifted homology of the fibre with
coefficients in the fibre `L_b` (`TauCeti.TopCat.twistedHomologyComplFiberIso`), so

`Hₘ(E, p⁻¹(Xⁿ⁻¹); p*L) ≅ H_q(F; L_b)` for `m = q + r`

(`TauCeti.TopCat.twistedHomologyTopCellFiberIso`). Barraud, Damian, Humilière and Oancea
read the shriek map of the inclusion of `b` as the composite `Hₘ(E) ⟶ Hₘ(E, p⁻¹(Xⁿ⁻¹)) ≅ H_q(F)`
(their Lemma 2.9); the isomorphism above is its form with local coefficients. As with constant
coefficients, a class lives over the fundamental class at `b`
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly when its image in
`Hₖ(E, p⁻¹(Xⁿ⁻¹); K)` is nonzero
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`), that is,
exactly when it does not come from the part of `E` over the `(n - 1)`-skeleton
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`), and for `K = p*L`
exactly when its image in `H_q(F; L_b)` is nonzero
(`LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyTopCellFiberIso_hom_ne_zero`).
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

## Main definitions

* `TauCeti.TopCat.twistedHomologyTopCellFiberIso`: for a system pulled back from the base and
  a chart of dimension `r` at the centre of the top cell, `Hₘ(E, p⁻¹(Xⁿ⁻¹); p*L) ≅ H_q(F; L_b)` for
  `m = q + r`.

## Main results

* `TauCeti.TopCat.isZero_twistedHomology_preimage_of_relHomotopyGroup`: the homology of a Serre
  fibration relative to the preimage of a subspace vanishes, with all local coefficients, below the
  connectivity of the base pair.
* `TauCeti.TopCat.isZero_twistedHomology_preimage_of_homotopyRel`: a Serre fibration over a pair
  which deforms into its subspace has acyclic preimage pair with all local coefficients.
* `TauCeti.TopCat.isZero_twistedHomology_preimage_skeletonDiffCenter`: with a single `n`-cell, the
  pair `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(Xⁿ⁻¹))` is acyclic with all local coefficients.
* `TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_preimageSkeletonLT`: over an `n`-dimensional
  complex with a single `n`-cell, `Hₖ(E, p⁻¹(Xⁿ⁻¹); K) ≅ Hₖ(E, E ∖ F; K)`.
* `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`,
  `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`,
  `LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyTopCellFiberIso_hom_ne_zero`:
  living over the fundamental class at the centre of the top cell through the skeletal quotient.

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

/-! ### Acyclic preimage pairs with local coefficients -/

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
      K m) := by
  let A' : Set (_root_.TopCat.of S) := Subtype.val ⁻¹' A
  have h₀ (b : _root_.TopCat.of S) : ∃ a ∈ A', Joined b a :=
    ⟨g b, hg b, ⟨{ toFun t := H (t, b), source' := by simp, target' := by simp }⟩⟩
  have h (k : ℕ) (_ : k + 1 < m + 1) (a : A') :
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset A', a⟩) := by
    refine RelHomotopyGroup.subsingleton_of_homotopyRel (g := g) ?_ fun x ↦ ?_
    · rw [TopPair.range_ofSubset_map]
      exact H
    · rw [TopPair.range_ofSubset_map]
      exact hg x
  -- The preimage pair of the restriction of `p` over `S` is the pair `(p⁻¹(S), p⁻¹(A))`, written
  -- inside `p⁻¹(S)`; it is isomorphic to the pair written inside `E`.
  exact (isZero_twistedHomology_preimage_of_relHomotopyGroup
    (mem_serreFibrations_restrictPreimage hp S) h₀ h _ (Nat.lt_succ_self m)).of_iso
      (asIso (TopPair.twistedHomologyMap.{_, _, u}
        (TopPair.ofSubsetPreimageValIso (X := E) (preimage_mono (f := p) hAS)).hom K m)).symm

/-! ### A single top cell -/

section SingleTopCell

variable [T2Space B] {C D : Set B} [RelCWComplex C D] {n : ℕ}

/-- Over the `n`-skeleton, the complement of the fibre over the centre of the `n`-cell `j` is the
part over the punctured skeleton. -/
private lemma preimage_skeletonDiffCenter_eq {j : cell C n}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) :
    p ⁻¹' skeletonDiffCenter j = (p ⁻¹' {map n j 0})ᶜ := by
  ext x
  rw [mem_preimage, mem_skeletonDiffCenter, hB, mem_compl_iff, mem_preimage, mem_singleton_iff]
  exact and_iff_right (mem_univ _)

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

/-- With a single `n`-cell and `B = Xⁿ`, the pair `(E ∖ F, p⁻¹(Xⁿ⁻¹))` is acyclic with all local
coefficients, for the fibre `F` over the centre of the cell. -/
private lemma isZero_twistedHomology_complFiber_preimageSkeletonLT (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
        p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)).fst) :
    IsZero ((TopPair.ofInclusion (X := E)
      (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
        p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)).twistedHomology.{_, _, u} K m) :=
  (isZero_twistedHomology_preimage_skeletonDiffCenter j hp m _).of_iso
    (asIso (TopPair.twistedHomologyMap.{_, _, u} (eqToHom (TopPair.ofInclusion_congr
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))
      (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
        p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)
      rfl (preimage_skeletonDiffCenter_eq hB))) K m)).symm

/-- **The skeletal quotient of an `n`-dimensional complex with a single `n`-cell is the local
homology along the fibre over its centre, with local coefficients.** For a Serre fibration
`p : E ⟶ B` and a relative CW complex `C ⊆ B` whose `n`-skeleton `Xⁿ = skeletonLT C (n + 1)` is all
of `B` and which has a single `n`-cell `j`, with centre `b = χⱼ(0)`, the quotient map
`Hₖ(E, p⁻¹(Xⁿ⁻¹); K) ⟶ Hₖ(E, E ∖ p⁻¹(b); K)` of the triple `(E, E ∖ p⁻¹(b), p⁻¹(Xⁿ⁻¹))` is an
isomorphism in every degree, for every local coefficient system `K` on `E`. -/
theorem isIso_twistedHomologyTotalToOuter_preimageSkeletonLT
    (K : LocalCoefficientSystem.{_, u, u} R E) (k : ℕ) :
    IsIso ((TopTriple.ofSubset (X := E) (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
      p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)).twistedHomologyTotalToOuter.{_, _, u}
        K k) :=
  TopTriple.isIso_twistedHomologyTotalToOuter_of_isZero
    (TopTriple.ofSubset (X := E) (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
      p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)) K k
    (isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB k _)
    fun m _ ↦ isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB m _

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
        K k).hom α ≠ 0 := by
  let T := TopTriple.ofSubset (X := E) (TopCat.mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
    p ⁻¹' (skeletonLT C n : Set B) ⊆ (p ⁻¹' {map n j 0})ᶜ)
  have := TopCat.isIso_twistedHomologyTotalToOuter_preimageSkeletonLT (j := j) hp hB K k
  -- The localization at the fibre factors through the skeletal quotient.
  have h : (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyπ.{_, _, u}
      K k ≫ T.twistedHomologyTotalToOuter.{_, _, u} K k = K.fiberLocalization p (map n j 0) k :=
    T.twistedHomologyπ_comp_totalToOuter K k
  rw [livesOverFundamentalClass_iff, ← h, not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff'
    (map_zero (T.twistedHomologyTotalToOuter.{_, _, u} K k).hom)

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
        (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).map K k).hom := by
  -- By exactness of the sequence of the pair, the image is the kernel of the map to the
  -- skeletal quotient.
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero hp hB, not_iff_not,
    ((TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomology_exact_space
      K k).moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.symm

end LocalCoefficientSystem

/-! ### The skeletal quotient as the shifted homology of the fibre -/

namespace TopCat

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  (L : LocalCoefficientSystem.{_, u, u} R B) (e : OpenPartialHomeomorph B V)
  (hb : map n j 0 ∈ e.source) {ε : ℝ} (hε : ball (e (map n j 0)) ε ⊆ e.target) (hε₀ : 0 < ε)
  (hp : serreFibrations p) (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)

include hb hε hε₀ hp hB in
/-- **The skeletal quotient over a single top cell is the shifted homology of the fibre, with
local coefficients**: the form with local coefficients of Lemma 2.9 of
Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW
complex whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`, with centre
`b = χⱼ(0)` in the source of an open partial homeomorphism `e : B → V` to a real normed space of
finite dimension `r`, and `L` a local coefficient system on `B`. Then
`Hₘ(E, p⁻¹(Xⁿ⁻¹); p*L) ≅ H_q(p⁻¹(b); L_b)` for `m = q + r`, where `L_b` is the fibre of `L` over
`b`.

It is the quotient map of the triple `(E, E ∖ p⁻¹(b), p⁻¹(Xⁿ⁻¹))`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_preimageSkeletonLT`) followed by
`TauCeti.TopCat.twistedHomologyComplFiberIso`. For `L` the orientation system of a manifold base,
the composite `Hₘ(E; p*L) ⟶ H_q(p⁻¹(b); L_b)` with the quotient map is the twisted shriek map of
the inclusion of `b`. -/
def twistedHomologyTopCellFiberIso (q m : ℕ) (h : q + finrank ℝ V = m) :
    (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomology.{_, _, u}
        ((LocalCoefficientSystem.pullback p.hom).obj L) m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (L.obj (FundamentalGroupoid.mk (map n j 0)))).obj (_root_.TopCat.of (p ⁻¹' {map n j 0})) :=
  -- The isomorphism instance is passed explicitly: instance search does not find it for this
  -- target, even as a local instance.
  @asIso _ _ _ _ _ (isIso_twistedHomologyTotalToOuter_preimageSkeletonLT (j := j) hp hB
    ((LocalCoefficientSystem.pullback p.hom).obj L) m) ≪≫
    twistedHomologyComplFiberIso L e hb hε hε₀ hp q m h

/-- `TauCeti.TopCat.twistedHomologyTopCellFiberIso` is the quotient map of the triple
`(E, E ∖ p⁻¹(b), p⁻¹(Xⁿ⁻¹))` followed by `TauCeti.TopCat.twistedHomologyComplFiberIso`. -/
lemma twistedHomologyTopCellFiberIso_hom (q m : ℕ) (h : q + finrank ℝ V = m) :
    (twistedHomologyTopCellFiberIso L e hb hε hε₀ hp hB q m h).hom =
      (TopTriple.ofSubset (X := E) (mapsTo_preimage_skeletonLT_compl_fiber (p := p) n j :
        p ⁻¹' (skeletonLT C n : Set B) ⊆
          (p ⁻¹' {map n j 0})ᶜ)).twistedHomologyTotalToOuter.{_, _, u}
            ((LocalCoefficientSystem.pullback p.hom).obj L) m ≫
        (twistedHomologyComplFiberIso L e hb hε hε₀ hp q m h).hom :=
  (rfl)

end TopCat

namespace LocalCoefficientSystem

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  {L : LocalCoefficientSystem.{_, u, u} R B} (e : OpenPartialHomeomorph B V)
  (hb : map n j 0 ∈ e.source) {ε : ℝ} (hε : ball (e (map n j 0)) ε ⊆ e.target) (hε₀ : 0 < ε)
  (hp : TopCat.serreFibrations p) (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)

/-- **Living over the fundamental class through the twisted shriek map of the skeletal model**: the
form with local coefficients of Lemma 2.9 of Barraud–Damian–Humilière–Oancea. For a Serre fibration
`p : E ⟶ B`, a relative CW complex `C ⊆ B` whose `n`-skeleton is all of `B` and which has a single
`n`-cell, with centre `b` in the source of a chart `e` of dimension `r`, and a local system `L` on
`B`, a class `α ∈ H_{q+r}(E; p*L)` lives over the fundamental class at `b` exactly when its image
under `H_{q+r}(E; p*L) ⟶ H_{q+r}(E, p⁻¹(Xⁿ⁻¹); p*L) ≅ H_q(p⁻¹(b); L_b)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyTopCellFiberIso_hom_ne_zero {q m : ℕ}
    (h : q + finrank ℝ V = m) (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p (map n j 0) α ↔
      (TopCat.twistedHomologyTopCellFiberIso L e hb hε hε₀ hp hB q m h).hom.hom
        (((TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyπ.{_, _, u}
          ((pullback p.hom).obj L) m).hom α) ≠ 0 := by
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero hp hB, not_iff_not]
  exact (TopCat.twistedHomologyTopCellFiberIso L e hb hε hε₀ hp hB q m
    h).toLinearEquiv.map_eq_zero_iff.symm

end LocalCoefficientSystem

end TauCeti
