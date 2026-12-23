/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local homology along closed sets above the dimension

Let `M` be a weakly locally compact Hausdorff space in which local homology along compact sets
vanishes above degree `n`: `Hₖ(M, M ∖ K; N) = 0` for every compact `K ⊆ M` and every `k > n`. For
topological `n`-manifolds without boundary this is Hatcher's Lemma 3.27(b); for manifolds with
boundary or corners it is Tau Ceti's quadrant version
(`TauCeti.isZero_localHomology_of_homeomorph_quadrant` along compact subsets of a quadrant chart,
and `TauCeti.isZero_localHomology_of_isCompact_quadrant` for spaces charted on the quadrant). This
file proves that local homology along a *closed* set `Z ⊆ M`, which need not be compact, vanishes
in degrees `k > n + 1` (`TauCeti.isZero_localHomology_of_isClosed`).

In the exact sequence `Hₖ(M) ⟶ Hₖ(M, M ∖ Z) ⟶ Hₖ₋₁(M ∖ Z)` of the pair, both outer groups vanish:
the singular homology of a weakly locally compact Hausdorff space vanishes above the degree from
which its local homology along compact sets does
(`TauCeti.isZero_singularHomology_of_forall_isCompact_isZero_localHomology`), and the open subspace
`M ∖ Z` inherits the hypothesis on `M` by excision
(`TauCeti.isZero_localHomology_of_isOpenEmbedding_of_isCompact`).

In degree `n + 1` the same sequence only identifies `Hₙ₊₁(M, M ∖ Z)` with the kernel of
`Hₙ(M ∖ Z) ⟶ Hₙ(M)`, on which the hypothesis gives no information, so this method proves vanishing
only for `k > n + 1`. The bound is not claimed to be sharp.

The closed-set bound is the input for the lower bound of the cohomology of relative chain
complexes `C(D, D ∖ Z)` along closed, noncompact supports `Z` in a manifold with corners `D`, as
for the partial virtual complexes of an implicit atlas (Pardon, Section 4.3).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.27.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.3.
-/

public section

open CategoryTheory Limits Set Topology TopCat

universe w

namespace TauCeti

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M]
  [T2Space M]

/-- **Local homology along closed sets vanishes two degrees above the local dimension.** In a
weakly locally compact Hausdorff space `M` whose local homology along compact sets vanishes above
degree `n`, the local homology `Hₖ(M, M ∖ Z; N)` along a closed set `Z`, compact or not, vanishes
for `k > n + 1`. -/
theorem isZero_localHomology_of_isClosed [WeaklyLocallyCompactSpace M] {n : ℕ}
    (h : ∀ K : Set M, IsCompact K → ∀ k, n < k → IsZero (localHomology N K k))
    {Z : Set M} (hZ : IsClosed Z) {k : ℕ} (hk : n + 1 < k) : IsZero (localHomology N Z k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by lia⟩
  have : LocallyCompactSpace (Zᶜ : Set M) := hZ.isOpen_compl.locallyCompactSpace
  let P := TopPair.ofSubset (Zᶜ : Set (of M))
  -- `Hₘ₊₁(M) ⟶ Hₘ₊₁(M, M ∖ Z) ⟶ Hₘ(M ∖ Z)` is exact, and both outer terms vanish.
  have hM : IsZero ((toSSet.obj (of M)).homology N (m + 1)) :=
    isZero_singularHomology_of_forall_isCompact_isZero_localHomology N h (by lia)
  have hZc : IsZero ((toSSet.obj (of (Zᶜ : Set M))).homology N m) :=
    isZero_singularHomology_of_forall_isCompact_isZero_localHomology N
      (fun _ hK _ hk ↦ isZero_localHomology_of_isOpenEmbedding_of_isCompact N
        (ContinuousMap.subtypeVal _) hZ.isOpen_compl.isOpenEmbedding_subtypeVal h hK hk) (by lia)
  exact (P.singularHomology_exact_relative N (m + 1) m).isZero_X₂ (hM.eq_of_src _ _)
    (hZc.eq_of_tgt _ _)

end TauCeti
