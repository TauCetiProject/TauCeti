/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cycles homologous to chains supported in a subspace

Let `S` be a subset of a space `Y` and `z` a cubical `n`-cycle of `Y`. This file reads the
statement "`z` is homologous to a chain supported in `S`" in the four forms in which it occurs.

* On the module `TauCeti.cubicalChainModule Y H R` of all chains, it says that
  `z - d w` is supported in `S` for some chain `w`, of any dimensions.
* On the chains of one dimension, it says that `z - ∂v` is supported in `S` for an
  `(n + 1)`-chain `v`. The two agree, since the supported chains form a homogeneous submodule
  and the differential raises the degree by one
  (`TauCeti.exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff`).
* In cubical homology, it says that the class of `z` in `H_n^□(Y; R)` comes from `H_n^□(S; R)`
  (`TauCeti.exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range`).
* In singular homology, it says that the class corresponding to `z` under the cubical–simplicial
  comparison `TauCeti.singularCubicalHomologyIso` comes from `Hₙ(S; R)`
  (`TauCeti.exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range`).

The first form is the one in which statements about the filtrations of `cubicalChainModule` by
supports are made, for instance the skeletal filtration of the chains of the total space of a
fibration over a CW complex. The last one is the form in which they meet results proved in
singular homology.

## Main results

* `TauCeti.exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff`:
  the first two forms agree.
* `TauCeti.exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range`: the second and third
  forms agree.
* `TauCeti.exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range`: the
  second and fourth forms agree.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {Y : Type u} [TopologicalSpace Y] {R : Type u} [CommRing R]

open NormalizedCubicalChain in
/-- **Homology with a supported chain, in one dimension.** A chain `c` of dimension `n` differs
from a chain supported in `S` by the differential of some chain `w` of the module of all chains
exactly when it differs from one by the boundary of an `(n + 1)`-chain. -/
theorem exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff
    (H : Type*) {S : Set Y} {n : ℕ} (c : NormalizedCubicalChain Y R n) :
    (∃ w, cubicalChainModuleLof Y H R n c - cubicalChainModuleDifferential Y H R w ∈
        cubicalChainModuleSupportedIn H R S) ↔
      ∃ v : NormalizedCubicalChain Y R (n + 1), c - boundary Y R n v ∈ supportedIn R S n := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨cubicalChainModuleLof Y H R (n + 1) v,
    cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff.2 hv⟩⟩
  -- The component of degree `-(n + 1)` of `w` is a chain of dimension `n + 1`.
  obtain ⟨v, hv⟩ := exists_cubicalChainModuleLof_eq (G := H)
    (DirectSum.decompose (cubicalChainModuleGrading Y H R) w (-(n : ℤ) - 1)).property (n + 1)
    (by push_cast; ring)
  refine ⟨v, (cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff
    (H := H)).1 ?_⟩
  -- Its differential is the component of degree `-n` of `d w`, and the component of degree `-n`
  -- of the chain `lof c - d w` supported in `S` is again supported in `S`.
  have h := isHomogeneous_cubicalChainModuleSupportedIn (H := H) (R := R) S (-(n : ℤ)) hw
  rwa [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
    DirectSum.decompose_of_mem_same _ (cubicalChainModuleLof_mem _),
    decompose_cubicalChainModuleDifferential, ← hv] at h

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
  let K := (normalizedCubicalChainComplex R).obj (TopCat.of Y)
  let φ : (normalizedCubicalChainComplex R).obj (TopCat.of S) ⟶ K :=
    (normalizedCubicalChainComplex R).map (TopPair.ofSubset (X := TopCat.of Y) S).map
  -- Read the condition in the complex `K` of `Y`, with the chains of `S` pushed forward by `φ`.
  have hφ (v : K.X (n + 1)) : K.iCycles n z - K.d (n + 1) n v ∈ LinearMap.range (φ.f n).hom ↔
      normalizedCubicalChainComplexXEquiv (TopCat.of Y) n (K.iCycles n z) -
        boundary Y R n v ∈ supportedIn R S n :=
    TopPair.sub_d_mem_range_ofSubset_map_f_iff (S := S) (K.iCycles n z) v
  refine (exists_congr hφ).symm.trans ⟨fun ⟨v, c, hc⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hc' : φ.f n c = K.iCycles n z - K.d (n + 1) n v := hc
    -- The chain `c` of `S` is a cycle, since its push-forward is and `φ` is injective.
    have hinj (m : ℕ) : Function.Injective (φ.f m) := (ModuleCat.mono_iff_injective _).1
      (TopPair.isSplitMono_normalizedCubicalChainComplex_map_f R
        (TopPair.ofSubset (X := TopCat.of Y) S) m).mono
    have hdc : ((normalizedCubicalChainComplex R).obj (TopCat.of S)).d n
        ((ComplexShape.down ℕ).next n) c = 0 := by
      refine hinj _ ?_
      rw [map_zero, ← Hom.comm_apply, hc', map_sub, moduleCat_d_iCycles_apply, d_comp_d_apply,
        sub_zero]
    refine ⟨_, (moduleCat_homologyMap_homologyπ φ n (moduleCatCyclesMk _ c _ rfl hdc)).trans
      (moduleCat_homologyπ_eq_of_iCycles_sub_eq_d K (-v) ?_)⟩
    rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, hc', map_neg]
    abel
  · obtain ⟨c, rfl⟩ := moduleCat_homologyπ_surjective _ n y
    have hy' : K.homologyπ n (cyclesMap φ n c) = K.homologyπ n z :=
      (moduleCat_homologyMap_homologyπ φ n c).symm.trans hy
    rw [eq_comm, moduleCat_homologyπ_eq_iff _ (m := n + 1) (by simp)] at hy'
    obtain ⟨v, hv⟩ := hy'
    exact ⟨v, _, (moduleCat_iCycles_cyclesMap_apply (φ := φ) (z := c)).symm.trans
      (by rw [hv, sub_sub_cancel])⟩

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
  refine (exists_sub_boundary_mem_supportedIn_iff_homologyπ_mem_range z).trans ?_
  let P := TopPair.ofSubset (X := TopCat.of Y) S
  have hsing : ContinuousMap.singularHomologyMap R n (.subtypeVal S) =
      (homologyMap ((singularChains R).map P.map) n).hom := by
    rw [TopPair.ofSubset_map]
    rfl
  -- The comparison isomorphisms intertwine the maps induced by the inclusion of `S`.
  have hnat (y) := ConcreteCategory.congr_hom
    (singularCubicalHomologyIso_hom_naturality (k := R) P.map n) y
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hsing]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(singularCubicalHomologyIso R P.snd n).inv y, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨(singularCubicalHomologyIso R P.snd n).hom y, ?_⟩⟩
  · refine (singularCubicalHomologyIso R (TopCat.of Y) n).toLinearEquiv.injective ?_
    simp only [Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]
    exact (hnat _).trans (by rw [Iso.inv_hom_id_apply]; exact hy)
  · exact (hnat y).symm.trans ((congrArg _ hy).trans (Iso.inv_hom_id_apply _ _))

end TauCeti
