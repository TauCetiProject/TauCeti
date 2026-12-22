/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cycles homologous to chains supported in a subspace

Let `S` be a subset of a space `Y` and `z` a normalized cubical `n`-cycle of `Y`. That `z - ∂v` is
supported in `S` for some `(n + 1)`-chain `v` says that `z` is homologous to a chain of `S`. This
file reads it in homology.

* In cubical homology, it says that the class of `z` in `H_n^□(Y; R)` comes from `H_n^□(S; R)`
  (`TauCeti.exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range`).
* In singular homology, it says that the class corresponding to `z` under the cubical–simplicial
  comparison `TauCeti.singularCubicalHomologyIso` comes from `Hₙ(S; R)`
  (`TauCeti.exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range`).

The first is the instance, for the inclusion of the chains of `S`, of the description of the
classes coming from a subcomplex
(`HomologicalComplex.moduleCat_homologyπ_mem_range_homologyMap_iff`); the second transports it
along the natural comparison isomorphism. The last form is the one in which statements about the
filtrations of cubical chains by supports meet results proved in singular homology.

For a relative class the same reading holds modulo a larger subspace. If a chain `c` of `Y`
represents a class `μ` of the relative cubical homology `H_n^□(Y, S)`, then for `S ⊆ S'` the image
of the singular class of `μ` in `Hₙ(Y, S')` vanishes exactly when `c - ∂v` is supported in `S'` for
some `v` (`TopPair.singularHomologyMap_ofSubsetMap_singularCubicalHomologyIso_inv_eq_zero_iff`).

## Main results

* `TauCeti.exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range`: a cycle is homologous to
  a chain supported in `S` exactly when its cubical class comes from `S`.
* `TauCeti.exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range`: the
  same with its singular class.
* `TopPair.singularHomologyMap_ofSubsetMap_singularCubicalHomologyIso_inv_eq_zero_iff`: a relative
  class vanishes modulo a larger subspace exactly when a representative bounds modulo it.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {Y : Type u} [TopologicalSpace Y] {R : Type u} [CommRing R]

open NormalizedCubicalChain HomologicalComplex in
/-- **A cycle is homologous to a chain supported in `S` exactly when its class comes from `S`**:
for a cubical `n`-cycle `z` of `Y`, the chain `z - ∂v` is supported in `S` for some
`(n + 1)`-chain `v` exactly when the class of `z` in `H_n^□(Y; R)` is the image of a class of
`H_n^□(S; R)` under the inclusion. -/
theorem exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range {S : Set Y} {n : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n) :
    (∃ v : NormalizedCubicalChain Y R (n + 1),
        normalizedCubicalChainComplexXEquiv (TopCat.of Y) n
            (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z) -
          boundary Y R n v ∈ supportedIn R S n) ↔
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z ∈
        LinearMap.range (homologyMap ((normalizedCubicalChainComplex R).map
          (TopPair.ofSubset (X := TopCat.of Y) S).map) n).hom := by
  let P := TopPair.ofSubset (X := TopCat.of Y) S
  refine Iff.symm <| (moduleCat_homologyπ_mem_range_homologyMap_iff _
    ((ModuleCat.mono_iff_injective _).1
      (TopPair.isSplitMono_normalizedCubicalChainComplex_map_f R P _).mono) (by simp) z).trans
    (exists_congr fun v ↦ ?_)
  exact TopPair.sub_d_mem_range_ofSubset_map_f_iff (S := S) _ v

open NormalizedCubicalChain HomologicalComplex in
/-- **A cycle is homologous to a chain supported in `S` exactly when its singular class comes from
`S`**: for a cubical `n`-cycle `z` of `Y`, the chain `z - ∂v` is supported in `S` for some
`(n + 1)`-chain `v` exactly when the singular homology class corresponding to `z` under the
cubical–simplicial comparison is the image of a class of `Hₙ(S; R)` under the inclusion. -/
theorem exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range
    {S : Set Y} {n : ℕ} (z : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n) :
    (∃ v : NormalizedCubicalChain Y R (n + 1),
        normalizedCubicalChainComplexXEquiv (TopCat.of Y) n
            (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z) -
          boundary Y R n v ∈ supportedIn R S n) ↔
      (singularCubicalHomologyIso R (TopCat.of Y) n).inv
          (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z) ∈
        LinearMap.range (ContinuousMap.singularHomologyMap R n (.subtypeVal S)) := by
  let P := TopPair.ofSubset (X := TopCat.of Y) S
  have hsing : ContinuousMap.singularHomologyMap R n (.subtypeVal S) =
      (homologyMap ((singularChains R).map P.map) n).hom := by
    rw [TopPair.ofSubset_map]
  -- The comparison isomorphisms intertwine the maps induced by the inclusion of `S`, and the one
  -- of `S` is onto, so the cubical range is the singular range carried by the comparison of `Y`.
  have hrange : LinearMap.range (homologyMap ((normalizedCubicalChainComplex R).map P.map) n).hom =
      LinearMap.range (homologyMap ((singularChains R).map P.map) n ≫
        (singularCubicalHomologyIso R P.fst n).hom).hom := by
    rw [singularCubicalHomologyIso_hom_naturality, ModuleCat.hom_comp,
      LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi _)]
  rw [exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range, hsing]
  exact (Iff.of_eq (congrArg (_ ∈ ·) hrange)).trans (ModuleCat.mem_range_comp_iso_hom _ _ _)

end TauCeti

namespace TopPair

open TauCeti

variable {k : Type u} [Ring k]

/-- **A relative class vanishes modulo a larger subspace exactly when a representative bounds
modulo it.** For subsets `S ⊆ S'` of `X` and a normalized cubical `n`-chain `c` of `X` representing
the class `μ` of the relative cubical homology `Hₙ(X, S)`, the singular class of `μ` maps to zero
in `Hₙ(X, S')` exactly when `c - ∂v` is supported in `S'` for some cubical `(n + 1)`-chain `v` of
`X`. -/
theorem singularHomologyMap_ofSubsetMap_singularCubicalHomologyIso_inv_eq_zero_iff {X : Type u}
    [TopologicalSpace X] {S S' : Set X} (h : S ⊆ S') {n : ℕ}
    {c : ((normalizedCubicalChainComplex k).obj (TopCat.of X)).X n}
    {μ : ((TopPair.ofSubset (X := TopCat.of X) S).cubicalChainComplex k).homology n}
    (hc : (TopPair.ofSubset (X := TopCat.of X) S).IsCubicalRepresentative k c μ) :
    ((TopPair.ofSubset (X := TopCat.of X) S).singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) h) (ModuleCat.of k k) n).hom
        ((singularCubicalHomologyIso k _ n).inv.hom μ) = 0 ↔
      ∃ v : NormalizedCubicalChain X k (n + 1),
        normalizedCubicalChainComplexXEquiv _ n c - NormalizedCubicalChain.boundary X k n v ∈
          NormalizedCubicalChain.supportedIn k S' n := by
  -- The chain `c` also represents the image of `μ` relative to `S'`: its push-forward along the
  -- identity is `c` itself.
  have hc' := hc.map (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) h)
  have hid : NormalizedCubicalChain.map k (Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) h)).hom
      n c = c := by
    rw [ofSubsetMap_fst (𝟙 (TopCat.of X)) h]
    exact LinearMap.congr_fun (NormalizedCubicalChain.map_id (R := k) (X := X) n) c
  rw [hid] at hc'
  rw [← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply,
    ← map_zero (singularCubicalHomologyIso k _ n).inv.hom,
    ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff, hc'.eq_zero_iff]
  exact exists_congr fun v ↦ sub_d_mem_range_ofSubset_map_f_iff c v

end TopPair
