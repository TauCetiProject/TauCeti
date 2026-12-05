/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.PathComponent
import TauCeti.AlgebraicTopology.EilenbergMacLane.PathFibration
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
import TauCeti.AlgebraicTopology.Homotopy.WhiteheadTower
import TauCeti.AlgebraicTopology.Singular.Homotopy.CWApproximation
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

/-!
# Homotopy groups of acyclic spaces along the Whitehead tower

Serre's theorems that the homotopy groups of a space with trivial fundamental group are uniquely
two-divisible or uniquely `m`-divisible when its mod-two or mod-`m` homology vanishes in a finite
range, or torsion when its rational homology vanishes, share one argument, which climbs the
Whitehead tower one homotopy group at a time. This file proves it once, for a ring of coefficients
`k`, a lookahead `r : ℕ`, and a property `P` of abelian groups invariant under isomorphism
(`TauCeti.prop_homotopyGroup_of_subsingleton_singularHomology`), with the space, the ring, and the
groups in one arbitrary universe. It needs two inputs:

* **the first homotopy group:** if `Z` is `(n + 1)`-connected and `H_q(Z; k)` vanishes in the
  range `n + 2 ≤ q ≤ n + 2 + r`, then `πₙ₊₂(Z)` has the property `P`; this comes from the Hurewicz
  isomorphism `πₙ₊₂(Z) ≅ Hₙ₊₂(Z; ℤ)` and a change of coefficients;
* **Eilenberg--Mac Lane spaces:** every `K(A, m)` space, `m ≥ 1`, of a group `A` with the property
  `P` has no `k`-homology in degrees `0 < q ≤ n + 2 + r`.

The step up the tower is `TauCeti.isIso_singularHomologyMap_nConnectedCoverProj_of_fiber` and
`TauCeti.subsingleton_singularHomology_nConnectedCover_of_fiber`: the projection `Z⟨n + 2⟩ → Z`
from the `(n + 2)`-connected cover is a fibration whose fibres are `K(πₙ₊₂(Z), n + 1)` spaces
(`TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj`). When these have no `k`-homology in
degrees `0 < q ≤ i`, the projection is a `k`-homology isomorphism in degree `i`, so the cover
inherits `k`-acyclicity in each degree `i` in the finite range. The cover is `(n + 2)`-connected
and has the homotopy groups of `Z` above `n + 2`, so the first input applies to it in the next
degree. Initially the space is replaced by the CW approximation of its base point's path component,
which is path-connected and preserves positive homotopy groups and homology vanishing; the shared
induction along the Whitehead tower, `TauCeti.whiteheadTower_induction`, then replaces each stage
by its CW approximation.

The Eilenberg--Mac Lane fibre sits over the `(n + 1)`-connected stage `Z`, never over the original
space: only the fibrations `K(πₙ₊₂ Z, n + 1) → Z⟨n + 2⟩ → Z` between successive stages are used,
and no spectral sequence is needed.

## Main results

* `TauCeti.isIso_singularHomologyMap_nConnectedCoverProj_of_fiber`: the projection from the
  `(n + 2)`-connected cover of an `(n + 1)`-connected Hausdorff space induces an isomorphism on
  `k`-homology in degree `i` when the `K(πₙ₊₂, n + 1)` spaces have no `k`-homology in degrees
  `0 < q ≤ i`.
* `TauCeti.subsingleton_singularHomology_nConnectedCover_of_fiber`: vanishing of `H_i(-; k)`
  transfers to the `(n + 2)`-connected cover of an `(n + 1)`-connected Hausdorff space when the
  `K(πₙ₊₂, n + 1)` spaces have no `k`-homology in degrees `0 < q ≤ i`.
* `TauCeti.prop_homotopyGroup_of_subsingleton_singularHomology`: given the two inputs, every
  homotopy group `πₙ₊₂(Y, y)` of a pointed space with trivial `π₁(Y, y)` and vanishing
  `k`-homology in `2 ≤ q ≤ n + 2 + r` has the property `P`.
* `TauCeti.prop_homotopyGroup_of_subsingleton_singularHomology_pathComponent`: path-component
  reduction transferring a finite-range higher-homotopy-group vanishing theorem from
  `pathComponent y` to `πₙ₊₂(Y, y)`.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.1–4.3.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- **The projection from the `(m + 2)`-connected cover is a homology isomorphism** in degree `i`
when its `K(πₘ₊₂(X), m + 1)` fibres have no `k`-homology in degrees `0 < q ≤ i`. -/
theorem isIso_singularHomologyMap_nConnectedCoverProj_of_fiber (X : TopCat.{u}) [T2Space X]
    [PathConnectedSpace X] (x : X) (m : ℕ)
    (hX : ∀ j, j ≠ 0 → j < m + 2 → Subsingleton (π_ j X x)) (i : ℕ)
    (hK : ∀ {Y : Type u} [TopologicalSpace Y] {y : Y},
      IsEilenbergMacLaneSpace (π_ (m + 2) X x) (m + 1) Y y →
        ∀ q, 0 < q → q ≤ i → Subsingleton (((singularChains k).obj (TopCat.of Y)).homology q)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map
      (nConnectedCoverProj (m + 2) X x)) :=
  isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber k
    (serreFibrations_nConnectedCoverProj (m + 2) X x)
    (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX) i hK

/-- **Connected-cover homology vanishing in a single degree.** Let `X` be a Hausdorff,
path-connected space whose homotopy groups `πⱼ` vanish for `1 ≤ j < m + 2`, and whose
`i`-th `k`-homology vanishes. If every `K(πₘ₊₂(X), m + 1)` space has no `k`-homology in degrees
`0 < q ≤ i`, then the `i`-th `k`-homology of the `(m + 2)`-connected cover `X⟨m + 2⟩` also
vanishes. -/
theorem subsingleton_singularHomology_nConnectedCover_of_fiber (X : TopCat.{u}) [T2Space X]
    [PathConnectedSpace X] (x : X) (m : ℕ)
    (hX : ∀ j, j ≠ 0 → j < m + 2 → Subsingleton (π_ j X x)) (i : ℕ)
    (hK : ∀ {Y : Type u} [TopologicalSpace Y] {y : Y},
      IsEilenbergMacLaneSpace (π_ (m + 2) X x) (m + 1) Y y →
        ∀ q, 0 < q → q ≤ i → Subsingleton (((singularChains k).obj (TopCat.of Y)).homology q))
    (hXk : Subsingleton (((singularChains k).obj X).homology i)) :
    Subsingleton (((singularChains k).obj (nConnectedCover (m + 2) X x)).homology i) := by
  have := isIso_singularHomologyMap_nConnectedCoverProj_of_fiber k X x m hX i hK
  exact (subsingleton_singularChains_homology_iff_of_isIso _
    (nConnectedCoverProj (m + 2) X x) _).2 hXk

section

variable (P : (G : Type u) → [AddCommGroup G] → Prop) (r : ℕ)
  (hP : ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H], (G ≃+ H) → P G → P H)
  (hπ : ∀ {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z) (n : ℕ),
    (∀ j, j ≠ 0 → j < n + 2 → Subsingleton (π_ j Z z)) →
    (∀ q, n + 2 ≤ q → q ≤ n + 2 + r →
      Subsingleton (((singularChains k).obj (TopCat.of Z)).homology q)) →
      P (Additive (π_ (n + 2) Z z)))

include hP hπ in
/-- **Homotopy groups of acyclic spaces.** Let `k` be a ring, `r : ℕ`, and `P` a property of
abelian groups invariant under isomorphism. Suppose that

* for every `(n + 1)`-connected space `Z` with vanishing `k`-homology in `n + 2 ≤ q ≤ n + 2 + r`,
  `πₙ₊₂(Z)` has the property `P`, and
* every `K(A, m)` space, `m ≥ 1`, of an abelian group `A` with the property `P` has no `k`-homology
  in degrees `0 < q ≤ n + 2 + r`.

Then every homotopy group `πₙ₊₂(Y, y)` of a pointed space `(Y, y)` with trivial `π₁(Y, y)` and
vanishing `k`-homology in the finite range `2 ≤ q ≤ n + 2 + r` has the property `P`. No Hausdorff,
path-connectedness, or CW structure is assumed on `Y`. -/
theorem prop_homotopyGroup_of_subsingleton_singularHomology {Y : Type u} [TopologicalSpace Y]
    (y : Y) [Subsingleton (π_ 1 Y y)] (n : ℕ)
    (hK : ∀ {A : Type u} [AddCommGroup A], P A → ∀ {m : ℕ} [NeZero m] {X : Type u}
      [TopologicalSpace X] {x : X}, IsEilenbergMacLaneSpace (Multiplicative A) m X x →
        ∀ q, 0 < q → q ≤ n + 2 + r →
          Subsingleton (((singularChains k).obj (TopCat.of X)).homology q))
    (hY : ∀ q, 2 ≤ q → q ≤ n + 2 + r →
      Subsingleton (((singularChains k).obj (TopCat.of Y)).homology q)) :
    P (Additive (π_ (n + 2) Y y)) := by
  let X := cwApproximation (TopCat.of Y) (Quotient.out (ZerothHomotopy.mk y))
  let x₀ := cwApproximationBasepoint (TopCat.of Y) (Quotient.out (ZerothHomotopy.mk y))
  have h₁ (j : ℕ) (hj0 : j ≠ 0) (hj : j < 2) : Subsingleton (π_ j X x₀) := by
    obtain rfl : j = 1 := by omega
    exact (cwApproximationPathComponentHomotopyGroupMulEquiv y 0).toEquiv.subsingleton
  have hXk (q : ℕ) (hq1 : 2 ≤ q) (hq2 : q ≤ n + 2 + r) :
      Subsingleton (((singularChains k).obj X).homology q) :=
    ModuleCat.isZero_iff_subsingleton.1 <|
      isZero_singularHomologyFunctor_cwApproximation_of_isZero y (ModuleCat.of k k) q <|
        ModuleCat.isZero_iff_subsingleton.2 (hY q hq1 hq2)
  -- Climb the Whitehead tower: the first homotopy group of each stage has `P`, so the fibres of its
  -- next cover are `k`-acyclic, and so is the cover.
  refine hP (cwApproximationPathComponentHomotopyGroupMulEquiv y (n + 1)).toAdditive <|
    whiteheadTower_induction (N := n)
      (fun W ↦ ∀ q, 2 ≤ q → q ≤ n + 2 + r →
        Subsingleton (((singularChains k).obj W).homology q))
      (fun G _ ↦ P (Additive G)) (fun _ _ f hf hWk q hq1 hq2 ↦ ?_)
      (fun _ _ _ _ e ↦ hP e.toAdditive)
      (fun z hZ hZk ↦ hπ z n hZ fun q hq1 hq2 ↦ hZk q (by omega) hq2)
      (fun m _ W _ _ w hW hWk q hq1 hq2 ↦ ?_)
      (Nat.zero_le n) x₀ h₁ hXk
  · -- A weak homotopy equivalence is a homology isomorphism.
    have := hf.isIso_singularHomologyMap (ModuleCat.of k k) q
    exact (subsingleton_singularChains_homology_iff_of_isIso _ f _).2 (hWk q hq1 hq2)
  · -- The fibres of the cover are `k`-acyclic, so `k`-homology vanishing transfers to the cover.
    exact subsingleton_singularHomology_nConnectedCover_of_fiber k W w m hW q
      (fun hY' j hj0 hjq ↦ hK (hπ w m hW fun l hl1 hl2 ↦ hWk l (by omega) (by omega))
        (hY'.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) j hj0 (hjq.trans hq2))
      (hWk q hq1 hq2)

end

/-- **Path-component reduction for higher-homotopy-group vanishing.** If `π₁(Y, y)` is trivial
and `pathComponent y` has vanishing `k`-homology in the range `2 ≤ q ≤ N`, then any
isomorphism-invariant property `P` of `Additive (π_{n + 2})` that follows on `pathComponent y` from
trivial `π₁` and vanishing `k`-homology in degrees `2 ≤ q ≤ N` holds for `π_{n + 2}(Y, y)`. -/
theorem prop_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    {P : (G : Type u) → [AddCommGroup G] → Prop}
    (hP : ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H], (G ≃+ H) → P G → P H)
    {Y : Type u} [TopologicalSpace Y] (y : Y) [Subsingleton (π_ 1 Y y)] (n N : ℕ)
    (hY : ∀ q, 2 ≤ q → q ≤ N →
      Subsingleton (((singularChains k).obj (TopCat.of (pathComponent y))).homology q))
    (h : [Subsingleton (π_ 1 (pathComponent y) (pathComponentSelf y))] →
      (∀ q, 2 ≤ q → q ≤ N →
        Subsingleton (((singularChains k).obj (TopCat.of (pathComponent y))).homology q)) →
      P (Additive (π_ (n + 2) (pathComponent y) (pathComponentSelf y)))) :
    P (Additive (π_ (n + 2) Y y)) :=
  have : Subsingleton (π_ 1 (pathComponent y) (pathComponentSelf y)) :=
    (HomotopyGroup.subtypeValMulEquivOfPathComponentSubset subset_rfl
      rfl).toEquiv.subsingleton_congr.2 ‹_›
  hP (HomotopyGroup.subtypeValMulEquivOfPathComponentSubset subset_rfl rfl).toAdditive (h hY)

end TauCeti
