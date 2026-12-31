/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization

import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Component cycles of a root-pairing automorphism and their return maps

An automorphism `σ` of a finite root system `P` over a field permutes its irreducible components
(`RootPairing.Equiv.componentEquiv`). Let `C` be a component and `c` the length of its cycle
`C, σC, …, σᶜ⁻¹C`, the minimal period of `C`. Then `σᶜ` maps `C` to itself and restricts, by
`RootPairing.Equiv.componentPairingEquiv`, to an automorphism `τ` of the component pairing of `C`,
the **return map** `RootPairing.Equiv.componentReturn σ C`. When `σ` permutes the simple roots of a
base `b`, so does `τ` for the base `b.componentBase C` of the component.

The cycle sum `D x = ∑_{r < c} σʳ x` (`RootPairing.Equiv.componentCycleSum`) is the map through
which folding by `σ` is compared with folding the component `C` by its return map. It carries
`τ`-fixed vectors of the component space of `C` to `σ`-fixed vectors, and each `τ`-orbit sum of a
root of `C` to the corresponding `σ`-orbit sum: the `σ`-orbit of a root of `C` is the disjoint union
of the images under `σʳ`, `r < c`, of its `τ`-orbit, which lie in the distinct components `σʳC`.
In particular a `τ`-orbit of size `d` gives a `σ`-orbit of size `c * d`. Projection onto the
component space of `C` is a left inverse of `D` and carries `σ`-fixed vectors to `τ`-fixed vectors;
applied after it, `D` sends a `σ`-fixed vector to the sum of its projections onto the components
of the cycle. Finally `D` multiplies every `σ`-invariant invariant form, for instance the canonical
root form, by `c` on the component space of `C`.

None of this depends on where the cycle starts. Every component `σʳC` of the cycle has the same
cycle length `c`. The equivalence `φ` from the component pairing of `C` to that of `σʳC` induced by
`σʳ` conjugates the return map of `C` into that of `σʳC`, carries the component base of `C` to that
of `σʳC` when `σ` permutes the simple roots of `b`, and intertwines the projections of `σ`-fixed
vectors. The cycle sum is the same linear map for `C` and for `σʳC`, and on vectors fixed by the
return map, the cycle sum of `σʳC` composed with `φ` is the cycle sum of `C`, so starting the cycle
at `C` or at `σʳC` gives the same map to `σ`-fixed vectors.

These are cases of naturality: an equivalence of root pairings intertwining `σ` with an
automorphism `τ` of the target carries each cycle of components to a cycle of the same length,
the cycle sum to the cycle sum, and conjugates the return map of `C` to the return map of the
corresponding component; `σʳ` intertwines `σ` with itself.

## Main definitions

* `RootPairing.Equiv.componentReturn`: the return map of a component under an automorphism.
* `RootPairing.Equiv.componentCycleSum`: the sum of the iterates `σʳ`, `r` below the length of the
  cycle of a component.
* `RootPairing.Equiv.componentCycleMap`: the cycle sum as a linear map from the fixed space of the
  return map to the fixed space of `σ`.
* `RootPairing.Equiv.componentCycleProj`: projection in the opposite direction, a left inverse.
* `RootPairing.Equiv.componentCycleIndex`: the induced embedding of distinct orbit sums.

## Main results

* `RootPairing.Base.indexEquiv_componentReturn_mem_support`: the return map of an automorphism
  permuting the simple roots of `b` permutes the simple roots of the component base.
* `RootPairing.Equiv.orbitIndices_eq_biUnion`, `RootPairing.Equiv.card_orbitIndices_eq_mul`: the
  `σ`-orbit of a root of `C` is the disjoint union of the `σʳ`-images of its orbit under the return
  map, so its size is `c` times the size of that orbit.
* `RootPairing.Equiv.componentCycleSum_orbitSum`: the cycle sum carries orbit sums of the return
  map to orbit sums of `σ`.
* `RootPairing.Equiv.componentProj_orbitSum`: projecting the orbit sum of a root of `C` to `C`
  gives its orbit sum under the return map, so two roots of `C` have the same orbit sum exactly when
  they have the same orbit sum under the return map
  (`RootPairing.Equiv.orbitSum_eq_orbitSum_iff_componentReturn`).
* `RootPairing.Equiv.card_orbitIndices_of_componentReturn_eq_one`,
  `RootPairing.Equiv.orbitSum_injOn_of_componentReturn_eq_one`: if the return map of `C` is the
  identity, each root of `C` has an orbit of size `c`, and distinct roots of `C` have distinct orbit
  sums.
* `RootPairing.Equiv.componentProj_componentCycleSum`,
  `RootPairing.Equiv.componentProj_mem_fixedSubmodule_componentReturn`,
  `RootPairing.Equiv.componentCycleSum_componentProj`: projection onto the component space of `C`
  is a left inverse of the cycle sum, carries `σ`-fixed vectors to vectors fixed by the return map,
  and is followed by the cycle sum to the sum of the projections onto the components of the cycle.
* `RootPairing.Equiv.componentCycleMap_orbitSum`, `RootPairing.Equiv.componentCycleMap_injective`:
  the cycle sum on fixed vectors carries orbit sums to orbit sums and is injective.
* `RootPairing.Equiv.mem_range_componentCycleIndex_iff`: a nonzero orbit sum comes from the
  return map exactly when its projection to `C` is nonzero.
* `RootPairing.Equiv.form_componentCycleSum`, `RootPairing.Equiv.rootForm_componentCycleSum`: the
  cycle sum multiplies a `σ`-invariant invariant form by the length of the cycle.
* `RootPairing.Equiv.minimalPeriod_componentEquiv_of_indexEquiv`,
  `RootPairing.Equiv.weightMap_componentCycleSum`,
  `RootPairing.Equiv.componentPairingEquiv_weightEquiv_comp_componentReturn`,
  `RootPairing.Equiv.componentCycleMap_fixedSubmoduleCongr`: an equivalence intertwining two
  automorphisms preserves the lengths of their cycles of components and carries cycle sums to
  cycle sums and return maps to return maps.
* `RootPairing.Equiv.minimalPeriod_componentEquiv_pow_apply`,
  `RootPairing.Equiv.componentReturn_comp_componentPairingEquiv`,
  `RootPairing.Equiv.componentPairingEquiv_pow_weightEquiv_comp_componentReturn`,
  `RootPairing.Base.map_componentBase_componentPairingEquiv_pow`: the components of a cycle have the
  same cycle length, and changing the starting component conjugates the return maps and carries
  component base to component base.
* `RootPairing.Equiv.componentCycleSum_componentEquiv_of_commute`,
  `RootPairing.Equiv.componentCycleSum_weightMap_pow`,
  `RootPairing.Equiv.componentCycleSum_componentEquiv_pow`,
  `RootPairing.Equiv.componentCycleMap_fixedSubmoduleCongr_pow`,
  `RootPairing.Equiv.componentProj_componentEquiv_pow`: changing the starting component does not
  change the cycle sum and commutes with the projections of `σ`-fixed vectors.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, p. 1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2.
-/

public section

namespace RootPairing

open Finset Function

/-! ### The cycle of a component -/

section Cycle

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

namespace Equiv

/-- The power `σᶜ`, for `c` the length of the cycle of `C`, maps `C` to itself. -/
theorem componentEquiv_pow_minimalPeriod (σ : P.Aut) (C : P.Component) :
    (σ ^ minimalPeriod σ.componentEquiv C).componentEquiv C = C := by
  rw [componentEquiv_pow, Equiv.Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod _ _

/-- The cycle of a component has positive length. -/
theorem minimalPeriod_componentEquiv_pos [Finite ι] (σ : P.Aut) (C : P.Component) :
    0 < minimalPeriod σ.componentEquiv C :=
  minimalPeriod_pos_of_mem_periodicPts (σ.componentEquiv.injective.mem_periodicPts C)

/-- The components `σʳC`, `r` below the length of the cycle of `C`, are distinct. -/
theorem componentEquiv_pow_injOn (σ : P.Aut) (C : P.Component) :
    (Set.Iio (minimalPeriod σ.componentEquiv C)).InjOn fun r ↦ (σ ^ r).componentEquiv C := by
  simpa only [componentEquiv_pow, Equiv.Perm.coe_pow] using iterate_injOn_Iio_minimalPeriod

/-- The components `σʳC` of the cycle of `C` all have the same cycle length as `C`. -/
theorem minimalPeriod_componentEquiv_pow_apply (σ : P.Aut) (C : P.Component) (r : ℕ) :
    minimalPeriod σ.componentEquiv ((σ ^ r).componentEquiv C) =
      minimalPeriod σ.componentEquiv C := by
  rw [componentEquiv_pow]
  exact (Equiv.Perm.sameCycle_pow_left.mpr .rfl).minimalPeriod_eq

end Equiv

end Cycle

/-! ### The cycle sum -/

section CycleSum

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

namespace Equiv

variable (σ : P.Aut) (C : P.Component)

/-- The **cycle sum** of the component `C` under `σ`: the linear map `x ↦ ∑_{r < c} σʳ x`, where
`c` is the length of the cycle of `C` under the permutation of the components induced by `σ`. -/
noncomputable def componentCycleSum : M →ₗ[R] M :=
  ∑ r ∈ range (minimalPeriod σ.componentEquiv C), (σ ^ r).toHom.weightMap

theorem componentCycleSum_apply (x : M) :
    σ.componentCycleSum C x =
      ∑ r ∈ range (minimalPeriod σ.componentEquiv C), (σ ^ r).toHom.weightMap x := by
  rw [componentCycleSum, LinearMap.sum_apply]

/-- An orbit sum with nonzero projection to `C` has a representative in `C`. -/
theorem exists_mem_orbitIndices_of_componentProj_ne_zero [Finite ι] [P.IsRootSystem] {i : ι}
    (h : P.componentProj C (P.orbitSum σ i) ≠ 0) : ∃ j : C.supp, (j : ι) ∈ P.orbitIndices σ i := by
  rw [orbitSum_def, map_sum] at h
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨⟨j, of_not_not fun hne ↦ hj' (componentProj_root_of_ne hne)⟩, hj⟩

variable {σ C}

/-- The cycle sum of a vector fixed by `σᶜ` is fixed by `σ`. -/
theorem componentCycleSum_mem_fixedSubmodule {x : M}
    (hx : (σ ^ minimalPeriod σ.componentEquiv C).toHom.weightMap x = x) :
    σ.componentCycleSum C x ∈ LinearMap.fixedSubmodule σ.weightMap := by
  rw [LinearMap.mem_fixedSubmodule_iff, componentCycleSum_apply, map_sum]
  have hstep (r : ℕ) :
      σ.weightMap ((σ ^ r).toHom.weightMap x) = (σ ^ (r + 1)).toHom.weightMap x := by
    rw [pow_succ', toHom_mul, Hom.weightMap_mul, LinearMap.comp_apply]
  simp_rw [hstep]
  have h := sum_range_succ' (fun r ↦ (σ ^ r).toHom.weightMap x) (minimalPeriod σ.componentEquiv C)
  rw [sum_range_succ, hx, pow_zero, toHom_one, Hom.weightMap_one, LinearMap.id_apply] at h
  exact (add_right_cancel h).symm

/-- **Projection inverts the cycle sum on the component.** The projection onto the component space
of `C` of the cycle sum of a vector of that component space is the vector itself. -/
theorem componentProj_componentCycleSum [Finite ι] [P.IsRootSystem] {x : M}
    (hx : x ∈ P.componentSpace C) :
    P.componentProj C (σ.componentCycleSum C x) = ⟨x, hx⟩ := by
  rw [componentCycleSum_apply, map_sum,
    Finset.sum_eq_single_of_mem 0 (mem_range.mpr (minimalPeriod_componentEquiv_pos σ C))]
  · simp [componentProj_apply_of_mem hx]
  · intro r hr hr0
    refine componentProj_apply_of_ne (fun h ↦ hr0 ?_) (weightMap_mem_componentSpace _ hx)
    exact componentEquiv_pow_injOn σ C (mem_range.mp hr)
      (minimalPeriod_componentEquiv_pos σ C) (by simpa using h)

/-- **The cycle sum scales invariant forms by the length of the cycle.** For an invariant form `B`
preserved by `σ`, the cycle sums of two vectors of the component space of `C` pair under `B` to
`c` times their pairing, where `c` is the length of the cycle of `C`. -/
theorem form_componentCycleSum [IsDomain R] [NeZero (2 : R)] (B : P.InvariantForm)
    (hB : ∀ x y, B.form (σ.weightMap x) (σ.weightMap y) = B.form x y) {x y : M}
    (hx : x ∈ P.componentSpace C) (hy : y ∈ P.componentSpace C) :
    B.form (σ.componentCycleSum C x) (σ.componentCycleSum C y) =
      minimalPeriod σ.componentEquiv C * B.form x y := by
  simp_rw [componentCycleSum_apply, map_sum, LinearMap.sum_apply]
  trans ∑ _r ∈ range (minimalPeriod σ.componentEquiv C), B.form x y
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [sum_eq_single_of_mem r hr, InvariantForm.form_weightMap_pow hB]
    intro s hs hsr
    refine B.apply_eq_zero_of_mem_componentSpace (fun h ↦ hsr ?_)
      (weightMap_mem_componentSpace _ hx) (weightMap_mem_componentSpace _ hy)
    exact componentEquiv_pow_injOn σ C (mem_range.mp hs) (mem_range.mp hr) h
  · rw [sum_const, card_range, nsmul_eq_mul]

/-- **The cycle sum does not depend on the starting component.** For `x` fixed by `σᶜ`, where `c`
is the length of the cycle of `C`, the cycle sum of the component `σʳC` at `σʳ x` is the cycle sum
of `C` at `x`. -/
theorem componentCycleSum_componentEquiv_pow (r : ℕ) {x : M}
    (hx : (σ ^ minimalPeriod σ.componentEquiv C).toHom.weightMap x = x) :
    σ.componentCycleSum ((σ ^ r).componentEquiv C) ((σ ^ r).toHom.weightMap x) =
      σ.componentCycleSum C x := by
  rw [componentCycleSum_apply, minimalPeriod_componentEquiv_pow_apply]
  have hcomm (k : ℕ) :
      (σ ^ k).toHom.weightMap ((σ ^ r).toHom.weightMap x) =
        (σ ^ r).toHom.weightMap ((σ ^ k).toHom.weightMap x) := by
    simp only [toHom_pow, Hom.weightMap_pow, ← mul_apply_eq_comp, ← pow_add, add_comm k r]
  simp_rw [hcomm]
  rw [← map_sum, ← componentCycleSum_apply, toHom_pow, Hom.weightMap_pow,
    LinearMap.pow_apply_of_mem_fixedSubmodule _ (componentCycleSum_mem_fixedSubmodule hx)]

/-- The cycle sums of two vectors of the component space of `C` pair under the canonical root form
to `c` times their pairing, where `c` is the length of the cycle of `C`. -/
theorem rootForm_componentCycleSum [Fintype ι] [IsDomain R] [NeZero (2 : R)] [P.IsAnisotropic]
    {x y : M} (hx : x ∈ P.componentSpace C) (hy : y ∈ P.componentSpace C) :
    P.RootForm (σ.componentCycleSum C x) (σ.componentCycleSum C y) =
      minimalPeriod σ.componentEquiv C * P.RootForm x y :=
  form_componentCycleSum P.toInvariantForm (Hom.rootForm_weightMap σ.toHom) hx hy

end Equiv

end CycleSum

/-! ### The return map of a component cycle -/

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]

namespace Equiv

variable (σ : P.Aut) (C : P.Component)

/-- The **return map** of the component `C` under `σ`: the restriction to the component pairing of
`C` of `σᶜ`, where `c` is the length of the cycle of `C` under the permutation of the components
induced by `σ`. -/
noncomputable def componentReturn : (P.componentPairing C).Aut :=
  (σ ^ minimalPeriod σ.componentEquiv C).componentPairingEquiv C
    (componentEquiv_pow_minimalPeriod σ C)

@[simp]
theorem coe_componentReturn_weightMap_apply (x : P.componentSpace C) :
    ((σ.componentReturn C).toHom.weightMap x : M) =
      (σ ^ minimalPeriod σ.componentEquiv C).toHom.weightMap x :=
  coe_componentPairingEquiv_weightMap_apply _ C _ x

@[simp]
theorem coe_componentReturn_coweightMap_apply (y : P.corootComponentSpace C) :
    ((σ.componentReturn C).toHom.coweightMap y : N) =
      (σ ^ minimalPeriod σ.componentEquiv C).toHom.coweightMap y :=
  coe_componentPairingEquiv_coweightMap_apply _ C _ y

@[simp]
theorem coe_componentReturn_indexEquiv_apply (i : C.supp) :
    ((σ.componentReturn C).indexEquiv i : ι) =
      (σ.indexEquiv ^ minimalPeriod σ.componentEquiv C) i := by
  rw [componentReturn, coe_componentPairingEquiv_indexEquiv_apply, toHom_pow, Hom.indexEquiv_pow]

/-- The `k`-th power of the return map moves a root of `C` by `σᶜᵏ`. -/
theorem coe_componentReturn_indexEquiv_pow_apply (k : ℕ) (i : C.supp) :
    (((σ.componentReturn C).indexEquiv ^ k) i : ι) =
      (σ.indexEquiv ^ (minimalPeriod σ.componentEquiv C * k)) i := by
  rw [pow_mul, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow (σ.indexEquiv ^ _)]
  exact Semiconj.iterate_right (fun j ↦ coe_componentReturn_indexEquiv_apply σ C j) k i

/-- The members of the orbit of a root of `C` under the return map are the iterates `σᶜᵏ` of that
root. -/
theorem mem_orbitIndices_componentReturn_iff {i j : C.supp} :
    j ∈ (P.componentPairing C).orbitIndices (σ.componentReturn C) i ↔
      ∃ k : ℕ, (σ.indexEquiv ^ (minimalPeriod σ.componentEquiv C * k)) i = j := by
  rw [mem_orbitIndices_iff_exists_pow]
  exact exists_congr fun k ↦ by rw [← Subtype.coe_inj, coe_componentReturn_indexEquiv_pow_apply]

/-! ### Orbits and orbit sums along a component cycle -/

/-- The images under `σʳ`, `r` below the length of the cycle of `C`, of the orbit of a root of `C`
under the return map are pairwise disjoint: they lie in the distinct components `σʳC`. -/
theorem pairwiseDisjoint_map_orbitIndices_componentReturn (i : C.supp) :
    (range (minimalPeriod σ.componentEquiv C) : Set ℕ).PairwiseDisjoint fun r ↦
      (((P.componentPairing C).orbitIndices (σ.componentReturn C) i).map
        (Embedding.subtype _)).map (σ ^ r).indexEquiv.toEmbedding := by
  intro r hr s hs hrs
  refine disjoint_left.mpr fun j hjr hjs ↦ hrs ?_
  simp only [mem_map, Embedding.coe_subtype, _root_.Equiv.coe_toEmbedding] at hjr hjs
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hjr
  obtain ⟨_, ⟨t', -, rfl⟩, ht'⟩ := hjs
  have hmem {u : C.supp} {n : ℕ} : (σ ^ n).indexEquiv u ∈ ((σ ^ n).componentEquiv C).supp :=
    (σ ^ n).indexEquiv_mem_supp_iff.mpr u.prop
  refine componentEquiv_pow_injOn σ C (mem_range.mp hr) (mem_range.mp hs) ?_
  dsimp only
  rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hmem (u := t) (n := r)), ← ht',
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hmem (u := t') (n := s))]

/-- **The `σ`-orbit of a root of `C` is the union of the `σʳ`-images of its orbit under the return
map**, for `r` below the length of the cycle of `C`; the union is disjoint by
`RootPairing.Equiv.pairwiseDisjoint_map_orbitIndices_componentReturn`. -/
theorem orbitIndices_eq_biUnion [DecidableEq ι] (i : C.supp) :
    P.orbitIndices σ i = (range (minimalPeriod σ.componentEquiv C)).biUnion fun r ↦
      (((P.componentPairing C).orbitIndices (σ.componentReturn C) i).map
        (Embedding.subtype _)).map (σ ^ r).indexEquiv.toEmbedding := by
  ext j
  simp only [mem_biUnion, mem_range, mem_map, Embedding.coe_subtype,
    _root_.Equiv.coe_toEmbedding, toHom_pow, Hom.indexEquiv_pow, mem_orbitIndices_iff_exists_pow]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n % minimalPeriod σ.componentEquiv C,
      Nat.mod_lt _ (minimalPeriod_componentEquiv_pos σ C), _,
      ⟨_, ⟨n / minimalPeriod σ.componentEquiv C, rfl⟩, rfl⟩, ?_⟩
    rw [coe_componentReturn_indexEquiv_pow_apply, ← Equiv.Perm.mul_apply, ← pow_add,
      Nat.mod_add_div]
  · rintro ⟨r, -, _, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r + minimalPeriod σ.componentEquiv C * k, by
      rw [coe_componentReturn_indexEquiv_pow_apply, pow_add, Equiv.Perm.mul_apply]⟩

/-- **Orbit sizes along a component cycle.** The `σ`-orbit of a root of `C` has `c` times as many
members as its orbit under the return map, where `c` is the length of the cycle of `C`. -/
theorem card_orbitIndices_eq_mul (i : C.supp) :
    #(P.orbitIndices σ i) = minimalPeriod σ.componentEquiv C *
      #((P.componentPairing C).orbitIndices (σ.componentReturn C) i) := by
  classical
  rw [orbitIndices_eq_biUnion,
    card_biUnion (pairwiseDisjoint_map_orbitIndices_componentReturn σ C i)]
  simp

/-- **The cycle sum carries orbit sums of the return map to orbit sums of `σ`.** For a root of `C`,
the cycle sum of its orbit sum under the return map is its orbit sum under `σ`. -/
theorem componentCycleSum_orbitSum (i : C.supp) :
    σ.componentCycleSum C ((P.componentPairing C).orbitSum (σ.componentReturn C) i) =
      P.orbitSum σ i := by
  classical
  rw [orbitSum_def P σ, orbitIndices_eq_biUnion,
    sum_biUnion (pairwiseDisjoint_map_orbitIndices_componentReturn σ C i), componentCycleSum_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_map, sum_map, orbitSum_def, Submodule.coe_sum, map_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [coe_componentPairing_root]
  exact Hom.root_weightMap_apply P P t (σ ^ r).toHom

/-- Projecting the orbit sum of a root of `C` to the component space of `C` gives its orbit sum
under the return map. -/
theorem componentProj_orbitSum (i : C.supp) :
    P.componentProj C (P.orbitSum σ i) =
      (P.componentPairing C).orbitSum (σ.componentReturn C) i := by
  rw [← σ.componentCycleSum_orbitSum C i]
  exact componentProj_componentCycleSum ((P.componentPairing C).orbitSum _ i).prop

/-- Two roots of `C` have the same orbit sum under `σ` exactly when they have the same orbit sum
under the return map of `C`. -/
theorem orbitSum_eq_orbitSum_iff_componentReturn {i j : C.supp} :
    P.orbitSum σ i = P.orbitSum σ j ↔
      (P.componentPairing C).orbitSum (σ.componentReturn C) i =
        (P.componentPairing C).orbitSum (σ.componentReturn C) j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← componentProj_orbitSum, ← componentProj_orbitSum, h]
  · rw [← componentCycleSum_orbitSum, ← componentCycleSum_orbitSum, h]

section ReturnEqOne

variable {σ C} (h1 : σ.componentReturn C = 1)
include h1

/-- If the return map of `C` is the identity, the orbit of a root of `C` has as many members as
there are components in the cycle of `C`. -/
theorem card_orbitIndices_of_componentReturn_eq_one (i : C.supp) :
    #(P.orbitIndices σ i) = minimalPeriod σ.componentEquiv C := by
  rw [σ.card_orbitIndices_eq_mul C i, h1, orbitIndices_one, card_singleton, mul_one]

/-- If the return map of `C` is the identity, distinct roots of `C` have distinct orbit sums. -/
theorem orbitSum_injOn_of_componentReturn_eq_one : Set.InjOn (P.orbitSum σ) C.supp := by
  intro i hi j hj hij
  have h := (orbitSum_eq_orbitSum_iff_componentReturn σ C (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)).mp hij
  rw [h1, orbitSum_one, orbitSum_one] at h
  exact congrArg Subtype.val ((P.componentPairing C).root.injective h)

end ReturnEqOne

/-- For a vector `x` fixed by `σ`, the projection of `x` onto the component space of `D = σʳC` is
the image under `σʳ` of its projection onto the component space of `C`. -/
theorem componentProj_componentEquiv_pow (r : ℕ) {D : P.Component}
    (hD : (σ ^ r).componentEquiv C = D) {x : M} (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.componentProj D x =
      ((σ ^ r).componentPairingEquiv C hD).toHom.weightMap (P.componentProj C x) := by
  rw [componentPairingEquiv_weightMap_componentProj, toHom_pow, Hom.weightMap_pow,
    LinearMap.pow_apply_of_mem_fixedSubmodule _ hx]

/-- The cycle sum of a vector fixed by `σ` projected onto the component space of `C` is the sum of
the projections of that vector onto the component spaces `σʳC` of the cycle of `C`. -/
theorem componentCycleSum_componentProj {x : M} (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    σ.componentCycleSum C (P.componentProj C x) =
      ∑ r ∈ range (minimalPeriod σ.componentEquiv C),
        (P.componentProj ((σ ^ r).componentEquiv C) x : M) := by
  rw [componentCycleSum_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [componentProj_componentEquiv_pow σ C r rfl hx, coe_componentPairingEquiv_weightMap_apply]

/-- The projection onto the component space of `C` of a vector fixed by `σ` is fixed by the return
map of `C`. -/
theorem componentProj_mem_fixedSubmodule_componentReturn {x : M}
    (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.componentProj C x ∈ LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap :=
  LinearMap.mem_fixedSubmodule_iff.mpr
    (componentProj_componentEquiv_pow σ C _ (componentEquiv_pow_minimalPeriod σ C) hx).symm

/-! ### The cycle sum on fixed vectors -/

/-- The **cycle sum on fixed vectors**: the cycle sum `x ↦ ∑_{r < c} σʳ x` of the component `C`,
`c` the length of its cycle, as a linear map from the vectors of the component space of `C` fixed
by the return map to the vectors fixed by `σ`. -/
noncomputable def componentCycleMap :
    LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap →ₗ[K]
      LinearMap.fixedSubmodule σ.toHom.weightMap :=
  ((σ.componentCycleSum C).comp ((P.componentSpace C).subtype.comp
    (LinearMap.fixedSubmodule _).subtype)).codRestrict _ fun u ↦
      componentCycleSum_mem_fixedSubmodule <| by
        simpa using congrArg Subtype.val (LinearMap.mem_fixedSubmodule_iff.mp u.prop)

@[simp]
theorem coe_componentCycleMap_apply
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap) :
    (σ.componentCycleMap C u : M) = σ.componentCycleSum C (u : P.componentSpace C) :=
  (rfl)

/-- The cycle sum on fixed vectors carries the orbit sum of a root of `C` under the return map to
its orbit sum under `σ`. -/
theorem componentCycleMap_orbitSum (i : C.supp) :
    σ.componentCycleMap C ⟨_, (P.componentPairing C).orbitSum_mem_fixedSubmodule _ i⟩ =
      ⟨_, P.orbitSum_mem_fixedSubmodule σ i⟩ :=
  Subtype.ext (componentCycleSum_orbitSum σ C i)

/-- Projection onto the component space of `C` is a left inverse of the cycle sum on fixed
vectors. -/
theorem componentProj_componentCycleMap
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap) :
    P.componentProj C (σ.componentCycleMap C u) = u :=
  componentProj_componentCycleSum (u : P.componentSpace C).prop

/-- Projection from the fixed space of `σ` to the fixed space of the return map of `C`. -/
noncomputable def componentCycleProj :
    LinearMap.fixedSubmodule σ.weightMap →ₗ[K]
      LinearMap.fixedSubmodule (σ.componentReturn C).weightMap :=
  (P.componentProj C).restrict fun _ hx ↦ σ.componentProj_mem_fixedSubmodule_componentReturn C hx

@[simp]
theorem coe_componentCycleProj_apply (x : LinearMap.fixedSubmodule σ.weightMap) :
    (σ.componentCycleProj C x : P.componentSpace C) = P.componentProj C x :=
  (rfl)

/-- The cycle sum is split by projection, with no division by the cycle length. -/
@[simp]
theorem componentCycleProj_componentCycleMap
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    σ.componentCycleProj C (σ.componentCycleMap C u) = u :=
  Subtype.ext (σ.componentProj_componentCycleMap C u)

/-- The cycle sum on fixed vectors is injective. -/
theorem componentCycleMap_injective : Injective (σ.componentCycleMap C) :=
  LeftInverse.injective (σ.componentCycleProj_componentCycleMap C)

/-! ### Folded indices along a component cycle -/

/-- The embedding of folded root indices from a component's return map into the ambient fold.
It sends the distinct sum in the component to the distinct sum around the whole cycle. -/
noncomputable def componentCycleIndex :
    (P.componentPairing C).foldedIndices (σ.componentReturn C) ↪ P.foldedIndices σ where
  toFun u := ⟨σ.componentCycleSum C (u : P.componentSpace C), by
    obtain ⟨i, hi⟩ := mem_foldedIndices.mp u.prop
    rw [← hi, componentCycleSum_orbitSum]
    exact P.orbitSum_mem_foldedIndices σ i⟩
  inj' u v h := by
    apply ((P.componentPairing C).foldedRootEmb (σ.componentReturn C)).injective
    apply σ.componentCycleMap_injective C
    exact Subtype.ext (by simpa only [coe_componentCycleMap_apply, coe_foldedRootEmb_apply]
      using Subtype.mk.inj h)

@[simp]
theorem coe_componentCycleIndex_apply
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    (σ.componentCycleIndex C u : M) = σ.componentCycleSum C (u : P.componentSpace C) :=
  (rfl)

@[simp]
theorem componentCycleIndex_orbitSum (i : C.supp) :
    σ.componentCycleIndex C ⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _ i⟩ =
      ⟨_, P.orbitSum_mem_foldedIndices σ i⟩ :=
  Subtype.ext (σ.componentCycleSum_orbitSum C i)

/-- The cycle sum carries the canonical folded root to the root at the embedded index. -/
@[simp]
theorem componentCycleMap_foldedRootEmb
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleMap C ((P.componentPairing C).foldedRootEmb (σ.componentReturn C) u) =
      P.foldedRootEmb σ (σ.componentCycleIndex C u) :=
  Subtype.ext (by simp)

/-- Projection recovers the canonical folded root of the return map. -/
@[simp]
theorem componentCycleProj_foldedRootEmb
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleProj C (P.foldedRootEmb σ (σ.componentCycleIndex C u)) =
      (P.componentPairing C).foldedRootEmb (σ.componentReturn C) u := by
  rw [← componentCycleMap_foldedRootEmb, componentCycleProj_componentCycleMap]

variable {C}

/-- A folded index with nonzero projection to `C` comes from the return-map fold. -/
theorem mem_range_componentCycleIndex_of_componentProj_ne_zero {v : P.foldedIndices σ}
    (h : P.componentProj C (v : M) ≠ 0) : v ∈ Set.range (σ.componentCycleIndex C) := by
  obtain ⟨i, hi⟩ := mem_foldedIndices.mp v.prop
  rw [← hi] at h
  obtain ⟨j, hj⟩ := σ.exists_mem_orbitIndices_of_componentProj_ne_zero C h
  refine ⟨⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _ j⟩, ?_⟩
  rw [componentCycleIndex_orbitSum]
  exact Subtype.ext ((orbitSum_eq_of_mem hj).trans hi)

/-- A nonzero orbit sum belongs to the cycle of `C` exactly when its projection is nonzero.
Without a nonvanishing hypothesis an orbit can sum to zero, for instance under negation. -/
theorem mem_range_componentCycleIndex_iff {v : P.foldedIndices σ} (hv : (v : M) ≠ 0) :
    v ∈ Set.range (σ.componentCycleIndex C) ↔ P.componentProj C (v : M) ≠ 0 := by
  refine ⟨?_, σ.mem_range_componentCycleIndex_of_componentProj_ne_zero⟩
  rintro ⟨u, rfl⟩ h
  rw [coe_componentCycleIndex_apply, componentProj_componentCycleSum u.val.prop] at h
  have hu : u.val = 0 := by simpa using h
  exact hv (by simp [hu])

/-! ### Changing the starting component of a cycle -/

variable (C)

/-- **Changing the starting component conjugates the return map.** The equivalence from the
component pairing of `C` to that of `σʳC` induced by `σʳ` carries the return map of `C` to the
return map of `σʳC`. -/
theorem componentReturn_comp_componentPairingEquiv (r : ℕ) :
    (σ.componentReturn ((σ ^ r).componentEquiv C)).comp ((σ ^ r).componentPairingEquiv C rfl) =
      ((σ ^ r).componentPairingEquiv C rfl).comp (σ.componentReturn C) := by
  simp only [componentReturn, componentPairingEquiv_mul]
  congr 1
  rw [minimalPeriod_componentEquiv_pow_apply]
  exact pow_mul_comm σ _ r

end Equiv

namespace Base

variable (b : P.Base) {σ : P.Aut} {C : P.Component}

/-- **The return map is based.** The return map of a component under an automorphism permuting the
simple roots of `b` permutes the simple roots of the base of the component. -/
theorem indexEquiv_componentReturn_mem_support
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) {i : C.supp}
    (hi : i ∈ (b.componentBase C).support) :
    (σ.componentReturn C).indexEquiv i ∈ (b.componentBase C).support := by
  rw [mem_support_componentBase] at hi ⊢
  rw [Equiv.coe_componentReturn_indexEquiv_apply]
  exact (P.mem_support_iff_of_mem_orbitIndices hσ
    (mem_orbitIndices_iff_exists_pow.mpr ⟨_, rfl⟩)).mpr hi

/-- **The component bases along a cycle correspond.** When `σ` permutes the simple roots of `b`,
the equivalence from the component pairing of `C` to that of `σʳC` induced by `σʳ` carries the base
of `C` to the base of `D = σʳC`. -/
theorem map_componentBase_componentPairingEquiv_pow
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) (C : P.Component) (r : ℕ)
    {D : P.Component} (hD : (σ ^ r).componentEquiv C = D) :
    (b.componentBase C).map ((σ ^ r).componentPairingEquiv C hD) = b.componentBase D := by
  rw [map_componentBase_componentPairingEquiv, map_eq_of_forall_mem_support fun j hj ↦
    (P.mem_support_iff_of_mem_orbitIndices hσ
      (mem_orbitIndices_iff_exists_pow.mpr
        ⟨r, by rw [Equiv.toHom_pow, Hom.indexEquiv_pow]⟩)).mpr hj]

end Base

/-! ### Naturality of the cycle sum -/

section Naturality

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

namespace Equiv

/-- An equivalence of root pairings intertwining `σ` and `τ` on the root indices carries each
cycle of components of `σ` to a cycle of components of `τ` of the same length. -/
theorem minimalPeriod_componentEquiv_of_indexEquiv (e : P.Equiv Q) {σ : P.Aut} {τ : Q.Aut}
    (h : ∀ j, e.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (e.indexEquiv j)) (C : P.Component) :
    minimalPeriod τ.componentEquiv (e.componentEquiv C) = minimalPeriod σ.componentEquiv C :=
  Semiconj.minimalPeriod_eq_of_injective (e.componentEquiv_apply_of_indexEquiv h)
    e.componentEquiv.injective C

/-- **The cycle sum is natural.** An equivalence of root pairings intertwining the weight maps of
`σ` and `τ` carries the cycle sum of a component `C` under `σ` to the cycle sum of the
corresponding component under `τ`. -/
theorem weightMap_componentCycleSum (e : P.Equiv Q) {σ : P.Aut} {τ : Q.Aut}
    (hw : e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap)
    (C : P.Component) (x : M) :
    e.weightMap (σ.componentCycleSum C x) =
      τ.componentCycleSum (e.componentEquiv C) (e.weightMap x) := by
  rw [coe_weightEquiv] at hw
  rw [componentCycleSum_apply, componentCycleSum_apply, map_sum,
    minimalPeriod_componentEquiv_of_indexEquiv e
      (e.toHom.indexEquiv_apply_of_weightMap_comp hw)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [toHom_pow, toHom_pow, Hom.weightMap_pow, Hom.weightMap_pow]
  simpa only [LinearMap.comp_apply] using
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hw.symm r) x).symm

/-- **The cycle sum does not depend on the starting component.** If an automorphism `g` commutes
with `σ`, the components `C` and `g C` have the same cycle sum under `σ`. For `g` a power of `σ`
this says that the cycle sum is the same linear map for every component of a cycle. -/
theorem componentCycleSum_componentEquiv_of_commute {g σ : P.Aut} (hg : Commute g σ)
    (C : P.Component) : σ.componentCycleSum (g.componentEquiv C) = σ.componentCycleSum C := by
  rw [componentCycleSum, componentCycleSum,
    minimalPeriod_componentEquiv_of_indexEquiv g (indexEquiv_comm_of_commute hg)]

/-- **The cycle sum absorbs the powers of `σ`.** Let `x` be fixed by `σᶜ`, for `c` the length of
the cycle of `C`. The cycle sum of `C` takes the same value at `σᵏ x` as at `x`. -/
theorem componentCycleSum_weightMap_pow (σ : P.Aut) (C : P.Component) (k : ℕ) {x : M}
    (hx : (σ ^ minimalPeriod σ.componentEquiv C).weightMap x = x) :
    σ.componentCycleSum C ((σ ^ k).weightMap x) = σ.componentCycleSum C x := by
  have hk : Commute (σ ^ k) σ := .pow_self σ k
  calc σ.componentCycleSum C ((σ ^ k).weightMap x)
    _ = (σ ^ k).weightMap (σ.componentCycleSum C x) := by
      rw [weightMap_componentCycleSum (σ ^ k) (weightEquiv_comp_weightMap_of_commute hk),
        componentCycleSum_componentEquiv_of_commute hk]
    _ = σ.componentCycleSum C x := by
      rw [toHom_pow, Hom.weightMap_pow, LinearMap.pow_apply_of_mem_fixedSubmodule _
        (componentCycleSum_mem_fixedSubmodule hx)]

end Equiv

end Naturality

/-! ### Naturality of the return map and change of the starting component -/

section ReturnNaturality

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₂] [Module K N₂]
  {Q : RootPairing ι₂ K M₂ N₂} [Finite ι₂] [Q.IsRootSystem]

namespace Equiv

section

variable (e : P.Equiv Q) {σ : P.Aut} {τ : Q.Aut} (C : P.Component) {D : Q.Component}

/-- **The return map is natural.** Let `e` be an equivalence of root pairings intertwining the
weight maps of `σ` and `τ`, and let `D` be the component corresponding to `C`. The equivalence of
component pairings induced by `e` intertwines the weight maps of the return map of `C` under `σ`
and of the return map of `D` under `τ`: it conjugates the first return map to the second. -/
theorem componentPairingEquiv_weightEquiv_comp_componentReturn
    (hw : e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap)
    (hD : e.componentEquiv C = D) :
    (e.componentPairingEquiv C hD).weightEquiv.toLinearMap ∘ₗ (σ.componentReturn C).weightMap =
      (τ.componentReturn D).weightMap ∘ₗ
        (e.componentPairingEquiv C hD).weightEquiv.toLinearMap := by
  subst hD
  rw [coe_weightEquiv] at hw
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weightEquiv_apply,
    coe_componentPairingEquiv_weightMap_apply, coe_componentReturn_weightMap_apply,
    minimalPeriod_componentEquiv_of_indexEquiv e
      (e.toHom.indexEquiv_apply_of_weightMap_comp hw), toHom_pow, Hom.weightMap_pow]
  simpa only [LinearMap.comp_apply] using
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hw.symm _) (x : M)).symm

/-- **The cycle sum on fixed vectors is natural.** Let `e` be an equivalence of root pairings
intertwining the weight maps of `σ` and `τ`, and let `D` be the component corresponding to `C`.
Restricting `e` to the vectors fixed by the return map of `C` and then taking the cycle sum of `D`
under `τ` is taking the cycle sum of `C` under `σ` and then applying `e`. -/
theorem componentCycleMap_fixedSubmoduleCongr
    (hw : e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap)
    (hD : e.componentEquiv C = D)
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    τ.componentCycleMap D ((e.componentPairingEquiv C hD).weightEquiv.fixedSubmoduleCongr
        (componentPairingEquiv_weightEquiv_comp_componentReturn e C hw hD) u) =
      e.weightEquiv.fixedSubmoduleCongr hw (σ.componentCycleMap C u) := by
  subst hD
  refine Subtype.ext ?_
  rw [coe_componentCycleMap_apply, LinearEquiv.fixedSubmoduleCongr_apply,
    LinearEquiv.fixedSubmoduleCongr_apply, weightEquiv_apply, weightEquiv_apply,
    coe_componentPairingEquiv_weightMap_apply, coe_componentCycleMap_apply,
    weightMap_componentCycleSum e hw]

end

variable (σ : P.Aut) (k : ℕ) (C : P.Component) {D : P.Component}

/-- **Changing the starting component conjugates the return map.** For a component `D = σᵏC` of
the cycle of `C`, the restriction of `σᵏ` to the component pairing of `C` intertwines the weight
maps of the return maps of `C` and of `D`. -/
theorem componentPairingEquiv_pow_weightEquiv_comp_componentReturn
    (hD : (σ ^ k).componentEquiv C = D) :
    ((σ ^ k).componentPairingEquiv C hD).weightEquiv.toLinearMap ∘ₗ
        (σ.componentReturn C).weightMap =
      (σ.componentReturn D).weightMap ∘ₗ
        ((σ ^ k).componentPairingEquiv C hD).weightEquiv.toLinearMap :=
  componentPairingEquiv_weightEquiv_comp_componentReturn (σ ^ k) C
    (weightEquiv_comp_weightMap_of_commute (.pow_self σ k)) hD

/-- **The cycle sum on fixed vectors does not depend on the starting component.** For a component
`D = σᵏC` of the cycle of `C`, restricting `σᵏ` to the vectors fixed by the return map of `C` and
then taking the cycle sum of `D` is taking the cycle sum of `C`. -/
@[simp]
theorem componentCycleMap_fixedSubmoduleCongr_pow (hD : (σ ^ k).componentEquiv C = D)
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    σ.componentCycleMap D (((σ ^ k).componentPairingEquiv C hD).weightEquiv.fixedSubmoduleCongr
        (componentPairingEquiv_pow_weightEquiv_comp_componentReturn σ k C hD) u) =
      σ.componentCycleMap C u := by
  subst hD
  have hu : (σ ^ minimalPeriod σ.componentEquiv C).weightMap (u : M) = u := by
    simpa using congrArg Subtype.val (LinearMap.mem_fixedSubmodule_iff.mp u.property)
  refine Subtype.ext ?_
  rw [coe_componentCycleMap_apply, LinearEquiv.fixedSubmoduleCongr_apply, weightEquiv_apply,
    coe_componentPairingEquiv_weightMap_apply,
    componentCycleSum_componentEquiv_of_commute (.pow_self σ k),
    componentCycleSum_weightMap_pow σ C k hu, coe_componentCycleMap_apply]

end Equiv

end ReturnNaturality

end RootPairing
