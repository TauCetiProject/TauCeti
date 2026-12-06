/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Acyclic Eilenberg--Mac Lane spaces through the path fibration

Let `k` be a ring. A Serre fibration whose fibres are `K(G, n)` spaces induces
isomorphisms on `k`-homology as soon as `K(G, n)` spaces have the `k`-homology of a point
(`TauCeti.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber`). This is the case of
`TauCeti.TopCat.isIso_singularHomologyMap_of_isZero_fiber` where the fibres are
Eilenberg--Mac Lane spaces; in the language of the Serre spectral sequence, its second page is
concentrated on the bottom row, which is the homology of the base.

Applied to the based path fibration `p : P → X` of a `K(A, n + 1)` space `X`, whose total space
`P`, the paths ending at the base point, is contractible and whose fibres are homotopy equivalent
to the loop space of `X`, a `K(A, n)` space, this gives an induction on `n`: every `K(A, n)` space,
`n ≥ 1`, has the `k`-homology of a point as soon as every `K(A, 1)` space has
(`TauCeti.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne`).
No hypothesis of CW type is made on the spaces.

## Main results

* `TauCeti.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber`: a Serre fibration whose
  fibres are `k`-acyclic `K(G, n)` spaces is a `k`-homology isomorphism.
* `TauCeti.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne`:
  `K(A, n)` spaces are `k`-acyclic as soon as `K(A, 1)` spaces are.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TauCeti

variable (k : Type u) [Ring k]

/-- **A Serre fibration with acyclic Eilenberg--Mac Lane fibres is a homology isomorphism.** A
Serre fibration whose fibres are `K(G, n)` spaces induces isomorphisms on `k`-homology in degree
`i`, as soon as `K(G, n)` spaces have no `k`-homology in degrees `0 < q ≤ i`. -/
theorem isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber {G : Type v} [Group G]
    {n : ℕ} [NeZero n] {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p)
    (hfib : ∀ b, ∃ y, IsEilenbergMacLaneSpace G n (p.fiber b) y) (i : ℕ)
    (hK : ∀ {X : Type u} [TopologicalSpace X] {x : X}, IsEilenbergMacLaneSpace G n X x →
      ∀ q, 0 < q → q ≤ i →
        Subsingleton (((singularChains k).obj (_root_.TopCat.of X)).homology q)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map p) :=
  TauCeti.TopCat.isIso_singularHomologyMap_of_isZero_fiber hp k i
    (fun b ↦ (hfib b).choose_spec.pathConnectedSpace) fun b q hq0 hqi ↦ by
      rw [singularHomologyFunctor_obj_obj]
      exact ModuleCat.isZero_iff_subsingleton.2
        (hK (hfib b).choose_spec q (Nat.pos_of_ne_zero hq0) hqi)

namespace IsEilenbergMacLaneSpace

/-- The induction on the degree, through the based path fibration. The degree is written `j + 1`
so that the induction does not have to carry a `NeZero` instance. -/
private theorem subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne_succ {A : Type v}
    [AddCommGroup A] (N : ℕ)
    (hA : ∀ {X : Type u} [TopologicalSpace X] {x : X},
      IsEilenbergMacLaneSpaceOne (Multiplicative A) X x →
        ∀ q, 0 < q → q ≤ N → Subsingleton (((singularChains k).obj (TopCat.of X)).homology q))
    (j : ℕ) :
    ∀ {X : Type u} [TopologicalSpace X] {x : X},
      IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) X x →
        ∀ q, 0 < q → q ≤ N → Subsingleton (((singularChains k).obj (TopCat.of X)).homology q) := by
  induction j with
  | zero =>
    intro X _ x hX q hq0 hqN
    exact hA (isEilenbergMacLaneSpace_one_iff.1 hX) q hq0 hqN
  | succ j ih =>
    intro X _ x hX q hq0 hqN
    have := hX.pathConnectedSpace
    -- The based path fibration `P → X`, sending a path ending at `x` to its starting point.
    let p : TopCat.of (MappingPathFiber (ContinuousMap.id X) x) ⟶ TopCat.of X :=
      TopCat.ofHom (MappingPathFiber.proj _ x)
    have hp : TauCeti.TopCat.serreFibrations p :=
      (MappingPathFiber.isHurewiczFibration_proj.{u} _ _).mem_serreFibrations
    -- Every fibre is homotopy equivalent to the loop space, a `K(A, j + 1)` space.
    have hfib (b : X) : ∃ y, IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) (p.fiber b) y :=
      hX.exists_fiber_mappingPathFiberProj (ContinuousMap.id X) x b
    have := isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber k hp hfib q
      fun hY' r hr0 hrq ↦ ih hY' r hr0 (hrq.trans hqN)
    -- The total space is contractible, so its positive-degree homology vanishes.
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
    rw [← subsingleton_singularChains_homology_iff_of_isIso k p (q + 1),
      ← singularHomologyFunctor_obj_obj]
    infer_instance

/-- **`K(A, n)` spaces are acyclic in degree `i + 1` as soon as `K(A, 1)` spaces are up to
`i + 1`.** If every `K(A, 1)` space has no homology in degrees `0 < q ≤ i + 1` with coefficients in
a ring `k`, then any `K(A, n)` space (`n ≥ 1`) has no homology in degree `i + 1`. The induction
goes through the based path fibration of a `K(A, n + 1)` space, whose total space is contractible
and whose fibres are `K(A, n)` spaces. -/
theorem subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne {A : Type v}
    [AddCommGroup A] (i : ℕ)
    (hA : ∀ {X : Type u} [TopologicalSpace X] {x : X},
      IsEilenbergMacLaneSpaceOne (Multiplicative A) X x →
        ∀ q, 0 < q → q ≤ i + 1 →
          Subsingleton (((singularChains k).obj (TopCat.of X)).homology q))
    {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x : X}
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) n X x) :
    Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne_succ k (i + 1) hA j hX
    (i + 1) (Nat.succ_pos i) le_rfl

end IsEilenbergMacLaneSpace

end TauCeti
