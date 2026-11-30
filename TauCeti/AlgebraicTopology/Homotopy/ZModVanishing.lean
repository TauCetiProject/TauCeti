/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Algebra.Module.LocalizedModule.TwoDivisible
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.PathComponent
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.AlgebraicTopology.EilenbergMacLane.PathFibration
import TauCeti.AlgebraicTopology.EilenbergMacLane.UniquelyDivisible
import TauCeti.AlgebraicTopology.Homotopy.AcyclicCover
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.ZMod
import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Data.ZMod.RingHoms

/-!
# Mod-`m` and mod-two vanishing theorems for higher homotopy groups

**Theorem** (Serre). Let `Y` be a topological space with a base point `y` such that `π₁(Y, y)` is
trivial, and let `m : ℕ`. If the singular homology `H_q(Y; ℤ/m)` vanishes in the finite range
`2 ≤ q ≤ n + 3`, then multiplication by `m` is a bijection on `π_{n + 2}(Y, y)`
(`TauCeti.bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod`). No Hausdorff,
path-connectedness, CW, or finite-generation assumption is needed on `Y`, and `m` need not be
prime or nonzero. For `m = 2` this is the **mod-two vanishing theorem**: if `π₁(Y, y)` is trivial
and the reduced mod-two singular homology of `Y` vanishes in every degree, then multiplication by
`2` is bijective on every higher homotopy group `π_{n + 2}(Y, y)`
(`TauCeti.bijective_zsmul_homotopyGroup_of_isZero_reducedSingularHomology_zmod`, and
multiplicatively `a ↦ a ^ 2` via
`TauCeti.bijective_pow_homotopyGroup_of_isZero_reducedSingularHomology_zmod`), so
`π_{n + 2}(Y, y)` is uniquely two-divisible, becomes a `ℤ[1/2]`-module, and satisfies
`π_{n + 2}(Y, y) ⊗ 𝔽₂ = 0`.

Since a path component has the homotopy groups of the ambient space in positive degrees, the theorem
also applies to a single path component (`pathComponent y`) with vanishing `k`-homology in
`2 ≤ q ≤ n + 3` and no assumption on the other components
(`TauCeti.bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_pathComponent`, and for
`m = 2`,
`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent`).

The class of groups `G` with `G ⊗ ℤ/2 = 0` is not a Serre class (it contains `ℚ` but not `ℤ`), so
this is not a case of the Hurewicz theorem modulo a Serre class; it is proved directly, one
homotopy group at a time, along the Whitehead tower
(`TauCeti.prop_homotopyGroup_of_subsingleton_singularHomology`), with two inputs:

* **First homotopy group.** When `π_k(Z, z)` vanishes for `1 ≤ k < j + 2`, the Hurewicz
  isomorphism on the CW approximation of the path component of `z` and the mod-`m` coefficient
  exact sequence make multiplication by `m` bijective on `π_{j + 2}(Z, z)` from vanishing of
  `H_{j + 2}(Z; ℤ/m)` and `H_{j + 3}(Z; ℤ/m)`
  (`TauCeti.bijective_zsmul_homotopyGroup_of_subsingleton_lower_homotopyGroups_of_isZero_ringEquiv`,
  `TauCeti.bijective_zsmul_homotopyGroup_of_subsingleton_lower_homotopyGroups_of_isZero_zmod`).
* **Eilenberg--Mac Lane spaces.** Every fibre of the `(j + 2)`-connected cover `W⟨j + 2⟩ → W` of
  the `(j + 1)`-connected Hausdorff CW approximation `W` is a `K(π_{j + 2} W, j + 1)`. Once
  `π_{j + 2} W` is uniquely `m`-divisible, every such fibre is acyclic modulo `m`
  (`TauCeti.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_bijective_zsmul`), so
  `TauCeti.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber` makes `W⟨j + 2⟩ → W` an
  isomorphism on `H_*(-; k)`. Exposed as a standalone one-step transfer, this gives
  `TauCeti.subsingleton_singularHomology_nConnectedCover_cwApproximation_of_ringEquiv`.

The hypothesis on mod-two homology cannot be dropped: for `n ≥ 2`, the sphere `Sⁿ` is simply
connected, its `πₙ ≅ ℤ` is not uniquely two-divisible
(`TauCeti.not_isUniquelyTwoDivisible_homotopyGroup_sphere`), and indeed `Hₙ(Sⁿ; 𝔽₂) ≠ 0`. Also, over
`S^{n+2}`, no Serre fibration whose fibre has trivial `π_{n+1}` has a total space with trivial
`π_{n+2}` (`TauCeti.nontrivial_homotopyGroup_of_mem_serreFibrations_sphere`).

## Main results

* `TauCeti.subsingleton_singularHomology_nConnectedCover_cwApproximation_of_ringEquiv`: one-step
  mod-`m` acyclicity transfer to the `(n + 2)`-connected cover of the CW approximation of an
  `(n + 1)`-connected space.
* `TauCeti.bijective_zsmul_homotopyGroup_of_isZero_singularHomology_ringEquiv`,
  `TauCeti.bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod`,
  `TauCeti.bijective_pow_homotopyGroup_of_isZero_singularHomology_zmod`,
  `TauCeti.bijective_zsmul_homotopyGroup_of_isZero_reducedSingularHomology_ringEquiv`,
  `TauCeti.bijective_zsmul_homotopyGroup_of_isZero_reducedSingularHomology_zmod`,
  `TauCeti.bijective_pow_homotopyGroup_of_isZero_reducedSingularHomology_zmod`: sharp
  finite-range and reduced-homology mod-`m` vanishing theorems in any universe `u`.
* `TauCeti.bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_pathComponent`,
  `TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent`:
  mod-`m` and mod-two vanishing when only the path component of `y` has vanishing `k`-homology in
  the finite range `2 ≤ q ≤ n + 3`.
* `TauCeti.not_isUniquelyTwoDivisible_homotopyGroup_sphere`: `π_{n+2}(S^{n+2}) ≅ ℤ` is not
  uniquely two-divisible, so the conclusion fails for spheres, which are not mod-two acyclic.
* `TauCeti.nontrivial_homotopyGroup_of_mem_serreFibrations_sphere`: a Serre fibration over
  `S^{n+2}` whose fibre has trivial `π_{n+1}` has a total space with nontrivial `π_{n+2}`.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258--294.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.2 and 4.3.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti

/-- **One-step mod-`m` acyclicity transfer along the Whitehead tower.** For a ring `k ≃+* ZMod m`
in the universe of `X`, if `X` is path-connected with trivial homotopy groups `πⱼ(X, x)` for
`1 ≤ j < n + 2` and vanishing `H_{n + 2}(X; k)` and `H_{n + 3}(X; k)`, then vanishing of `H_i(X; k)`
transfers to the `(n + 2)`-connected cover of the CW approximation of `(X, x)`. -/
theorem subsingleton_singularHomology_nConnectedCover_cwApproximation_of_ringEquiv {k : Type u}
    [Ring k] {m : ℕ} (e : k ≃+* ZMod m) (X : TopCat.{u}) [PathConnectedSpace X] (x : X)
    (n : ℕ) (hX : ∀ j, j ≠ 0 → j < n + 2 → Subsingleton (π_ j X x))
    (hn : Subsingleton (((singularChains k).obj X).homology (n + 2)))
    (hn' : Subsingleton (((singularChains k).obj X).homology (n + 3)))
    (i : ℕ) (hi : Subsingleton (((singularChains k).obj X).homology i)) :
    Subsingleton (((singularChains k).obj
      (nConnectedCover (n + 2) (cwApproximation X x)
        (cwApproximationBasepoint X x))).homology i) := by
  let W := cwApproximation X x
  let w := cwApproximationBasepoint X x
  have hw : (cwApproximationMap X x).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_cwApproximationMap X x
  have hW : ∀ j, j ≠ 0 → j < n + 2 → Subsingleton (π_ j W w) := fun j hj0 hj ↦ by
    have : NeZero j := ⟨hj0⟩
    have := hX j hj0 hj
    exact (cwApproximationHomotopyGroupMulEquiv X x j).toEquiv.subsingleton
  have hWk (q : ℕ) (hq : Subsingleton (((singularChains k).obj X).homology q)) :
      Subsingleton (((singularChains k).obj W).homology q) := by
    have := hw.isIso_singularHomologyMap (ModuleCat.of k k) q
    exact (subsingleton_singularChains_homology_iff_of_isIso k (cwApproximationMap X x) q).2 hq
  have hbij : Function.Bijective fun a : Additive (π_ (n + 2) W w) ↦ (m : ℤ) • a :=
    bijective_zsmul_homotopyGroup_of_subsingleton_lower_homotopyGroups_of_isZero_ringEquiv e
      (fun j hj1 hj2 ↦ hW j (by omega) hj2)
      (ModuleCat.isZero_iff_subsingleton.2 (hWk (n + 2) hn))
      (ModuleCat.isZero_iff_subsingleton.2 (hWk (n + 3) hn'))
  exact subsingleton_singularHomology_nConnectedCover_of_fiber k W w n hW i
    (fun hY' q hq0 _ ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
      exact IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_bijective_zsmul k
        e.intCast_eq_zero_of_zmod hbij
        (hY'.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) j)
    (hWk i hi)

/-- **Sharp finite-range mod-`m` vanishing theorem with ring coefficients.** Let `Y` be a space in
any universe `u` with a base point `y` such that `π₁(Y, y)` is trivial, and let `k ≃+* ZMod m` be
a ring in the universe of `Y`. If `H_q(Y; k) = 0` for all `2 ≤ q ≤ n + 3`, then multiplication by
`m` is a bijection on `π_{n + 2}(Y, y)`. No Hausdorff, path-connectedness, CW, or finite-generation
assumption is required on `Y`, and `m` need not be prime or nonzero. -/
theorem bijective_zsmul_homotopyGroup_of_isZero_singularHomology_ringEquiv {k : Type u} [Ring k]
    {m : ℕ} (e : k ≃+* ZMod m) {Y : Type u} [TopologicalSpace Y] {y : Y} [Subsingleton (π_ 1 Y y)]
    {n : ℕ} (hY : ∀ q, 2 ≤ q → q ≤ n + 3 →
      IsZero (((singularChains k).obj (TopCat.of Y)).homology q)) :
    Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a :=
  prop_homotopyGroup_of_subsingleton_singularHomology k
    (fun G _ ↦ Function.Bijective fun a : G ↦ (m : ℤ) • a) 1
    (fun hE h ↦ (hE.bijective_zsmul_iff (m : ℤ)).1 h)
    (fun z j hZ hZk ↦
      bijective_zsmul_homotopyGroup_of_subsingleton_lower_homotopyGroups_of_isZero_ringEquiv e
        (fun l hl1 hl2 ↦ hZ l (by omega) hl2)
        (ModuleCat.isZero_iff_subsingleton.2 (hZk (j + 2) le_rfl (by omega)))
        (ModuleCat.isZero_iff_subsingleton.2 (hZk (j + 3) (by omega) le_rfl)))
    y n
    (fun hA _ _ _ _ _ hX q hq0 _ ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
      exact IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_bijective_zsmul k
        e.intCast_eq_zero_of_zmod hA hX j)
    fun q hq1 hq2 ↦ ModuleCat.isZero_iff_subsingleton.1 (hY q hq1 hq2)

/-- **Sharp finite-range mod-`m` vanishing theorem.** Let `Y` be a space in any universe `u` with a
base point `y` such that `π₁(Y, y)` is trivial, and let `m, n : ℕ`. If `H_q(Y; ℤ/m) = 0` (with
lifted integer-module coefficients) for all `2 ≤ q ≤ n + 3`, then multiplication by `m` is a
bijection on `π_{n + 2}(Y, y)`. No Hausdorff, path-connectedness, CW, or finite-generation
assumption is required on `Y`, and `m` need not be prime or nonzero. -/
theorem bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod {Y : Type u}
    [TopologicalSpace Y] {y : Y} [Subsingleton (π_ 1 Y y)] {m n : ℕ}
    (hY : ∀ q, 2 ≤ q → q ≤ n + 3 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) q).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj (TopCat.of Y))) :
    Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a :=
  bijective_zsmul_homotopyGroup_of_isZero_singularHomology_ringEquiv
    (ULift.ringEquiv : ULift.{u} (ZMod m) ≃+* ZMod m) fun q hq1 hq2 ↦ by
      rw [← singularHomologyFunctor_obj_obj]
      exact ((TopCat.of Y).isZero_singularHomology_zmod_iff_of_ringEquiv m
        (ULift.ringEquiv : ULift.{u} (ZMod m) ≃+* ZMod m) q).1 (hY q hq1 hq2)

/-- **Multiplicative sharp finite-range mod-`m` vanishing theorem.** Under the hypotheses of
`TauCeti.bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod`, raising to the `m`-th
power (for `m = 2`, squaring `a ↦ a ^ 2`) is a bijection on `π_{n + 2}(Y, y)`. -/
theorem bijective_pow_homotopyGroup_of_isZero_singularHomology_zmod {Y : Type u}
    [TopologicalSpace Y] {y : Y} [Subsingleton (π_ 1 Y y)] {m n : ℕ}
    (hY : ∀ q, 2 ≤ q → q ≤ n + 3 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) q).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj (TopCat.of Y))) :
    Function.Bijective fun a : π_ (n + 2) Y y ↦ a ^ m := by
  have hbij := bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod (y := y) hY
  have hfun : (fun a : π_ (n + 2) Y y ↦ a ^ m) =
      Additive.toMul ∘ (fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a) ∘ Additive.ofMul :=
    funext fun a ↦ by simp
  rw [hfun]
  exact Additive.toMul.bijective.comp (hbij.comp Additive.ofMul.bijective)

/-- **Reduced-homology mod-`m` vanishing theorem with ring coefficients.** If `π₁(Y, y)` is trivial
and the reduced singular homology of `Y` with coefficients in a ring `k ≃+* ZMod m` in the universe
of `Y` vanishes in every degree, then multiplication by `m` is a bijection on every higher homotopy
group `π_{n + 2}(Y, y)`. -/
theorem bijective_zsmul_homotopyGroup_of_isZero_reducedSingularHomology_ringEquiv {k : Type u}
    [Ring k] {m : ℕ} (e : k ≃+* ZMod m) {Y : Type u} [TopologicalSpace Y] {y : Y}
    [Subsingleton (π_ 1 Y y)]
    (hY : ∀ q, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) q).obj (TopCat.of Y)))
    (n : ℕ) : Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a :=
  bijective_zsmul_homotopyGroup_of_isZero_singularHomology_ringEquiv e fun q hq _ ↦ by
    rw [← singularHomologyFunctor_obj_obj,
      isZero_singularHomologyFunctor_iff_isZero_reducedSingularHomologyFunctor (ModuleCat.of k k)
        (TopCat.of Y) (by omega)]
    exact hY q

/-- **Reduced-homology mod-`m` vanishing theorem.** If `π₁(Y, y)` is trivial and the reduced
singular homology of `Y` with coefficients in the lifted integer module `ℤ/m` vanishes in every
degree, then multiplication by `m` is a bijection on every higher homotopy group `π_{n + 2}(Y, y)`.
-/
theorem bijective_zsmul_homotopyGroup_of_isZero_reducedSingularHomology_zmod {Y : Type u}
    [TopologicalSpace Y] {y : Y} [Subsingleton (π_ 1 Y y)] {m : ℕ}
    (hY : ∀ q, IsZero ((reducedSingularHomologyFunctor
      (ModuleCat.of ℤ (ULift.{u} (ZMod m))) q).obj (TopCat.of Y))) (n : ℕ) :
    Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a :=
  bijective_zsmul_homotopyGroup_of_isZero_singularHomology_zmod fun q hq _ ↦
    (isZero_singularHomologyFunctor_iff_isZero_reducedSingularHomologyFunctor
      (ModuleCat.of ℤ (ULift.{u} (ZMod m))) (TopCat.of Y) (by omega)).2 (hY q)

/-- **Multiplicative reduced-homology mod-`m` vanishing theorem.** If `π₁(Y, y)` is trivial and
the reduced singular homology of `Y` with coefficients in the lifted integer module `ℤ/m` vanishes
in every degree, then raising to the `m`-th power (for `m = 2`, squaring `a ↦ a ^ 2`) is a
bijection on every higher homotopy group `π_{n + 2}(Y, y)`. -/
theorem bijective_pow_homotopyGroup_of_isZero_reducedSingularHomology_zmod {Y : Type u}
    [TopologicalSpace Y] {y : Y} [Subsingleton (π_ 1 Y y)] {m : ℕ}
    (hY : ∀ q, IsZero ((reducedSingularHomologyFunctor
      (ModuleCat.of ℤ (ULift.{u} (ZMod m))) q).obj (TopCat.of Y))) (n : ℕ) :
    Function.Bijective fun a : π_ (n + 2) Y y ↦ a ^ m :=
  bijective_pow_homotopyGroup_of_isZero_singularHomology_zmod (y := y) fun q hq _ ↦
    (isZero_singularHomologyFunctor_iff_isZero_reducedSingularHomologyFunctor
      (ModuleCat.of ℤ (ULift.{u} (ZMod m))) (TopCat.of Y) (by omega)).2 (hY q)

/-- **Mod-`m` vanishing for a path component.** If `π₁(Y, y)` is trivial and the path component of
`y` has vanishing homology in degrees `2 ≤ q ≤ n + 3` with coefficients in a ring `k ≃+* ZMod m`
in the universe of `Y`, then multiplication by `m` is a bijection on `π_{n + 2}(Y, y)`. -/
theorem bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    {k : Type u} [Ring k] {m : ℕ} (e : k ≃+* ZMod m) {Y : Type u} [TopologicalSpace Y]
    (y : Y) [Subsingleton (π_ 1 Y y)] (n : ℕ)
    (hY : ∀ q, 2 ≤ q → q ≤ n + 3 →
      Subsingleton (((singularChains k).obj (TopCat.of (pathComponent y))).homology q)) :
    Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (m : ℤ) • a :=
  prop_homotopyGroup_of_subsingleton_singularHomology_pathComponent k
    (fun hE h ↦ (hE.bijective_zsmul_iff (m : ℤ)).1 h) y n (n + 3) hY fun h ↦
      bijective_zsmul_homotopyGroup_of_isZero_singularHomology_ringEquiv e
        fun q hq1 hq2 ↦ ModuleCat.isZero_iff_subsingleton.2 (h q hq1 hq2)

/-- **Mod-two vanishing for a path component.** If `π₁(Y, y)` is trivial and the path component of
`y` has vanishing mod-two homology in degrees `2 ≤ q ≤ n + 3`, with coefficients in a ring
`k ≃+* ZMod 2` in the universe of `Y`, then `π_{n + 2}(Y, y)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    {k : Type u} [Ring k] (e : k ≃+* ZMod 2) {Y : Type u} [TopologicalSpace Y] (y : Y)
    [Subsingleton (π_ 1 Y y)] (n : ℕ)
    (hY : ∀ q, 2 ≤ q → q ≤ n + 3 →
      Subsingleton (((singularChains k).obj (TopCat.of (pathComponent y))).homology q)) :
    IsUniquelyTwoDivisible (Additive (π_ (n + 2) Y y)) :=
  (isUniquelyTwoDivisible_iff _).2
    (bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_pathComponent e y n hY)

/-! ### Spheres -/

section Sphere

open Metric

variable {n : ℕ}

/-- **The conclusion of mod-two vanishing fails for spheres.** For every `n`, the homotopy group
`π_{n+2}(S^{n+2}, x) ≅ ℤ` of the simply connected sphere `S^{n+2}`, the unit sphere of an
`(n + 3)`-dimensional real normed space, is not uniquely two-divisible. This is consistent with
the theorem, whose hypothesis fails for `S^{n+2}` since `H_{n+2}(S^{n+2}; 𝔽₂) ≠ 0`
(`TauCeti.nontrivial_singularHomology_sphere`). -/
theorem not_isUniquelyTwoDivisible_homotopyGroup_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Module.finrank ℝ E = n + 3) (x : sphere (0 : E) 1) :
    ¬ IsUniquelyTwoDivisible (Additive (π_ (n + 2) (sphere (0 : E) 1) x)) := fun hx ↦
  not_isUniquelyTwoDivisible_int (hx.of_addEquiv (homotopyGroupSphereAddEquivOfFinrankEq hE x))

/-- **No fibre with trivial `π_{n+1}` over `S^{n+2}` has a total space with trivial
`π_{n+2}`.** Let `p : X → S^{n+2}` be a Serre fibration whose fibre over `y` has trivial
`π_{n+1}` at `e`, as a `K(A, n + 2)` space does. Then `π_{n+2}(X, e)` is nontrivial, since
`π_{n+2}(S^{n+2}) ≅ ℤ` is (`TauCeti.TopCat.nontrivial_homotopyGroup_of_mem_serreFibrations`). In
particular, for `n = 0`, there is no fibration `K(π₃(S²), 2) → X → S²` with `X` `3`-connected. -/
theorem nontrivial_homotopyGroup_of_mem_serreFibrations_sphere {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = n + 3) {X : TopCat.{u}}
    {p : X ⟶ TopCat.of (sphere (0 : E) 1)} (hp : TopCat.serreFibrations p)
    {y : sphere (0 : E) 1} (e : p.fiber y) [Subsingleton (π_ (n + 1) (p.fiber y) e)] :
    Nontrivial (π_ (n + 2) X e.val) :=
  have := nontrivial_homotopyGroup_sphere hE y
  TopCat.nontrivial_homotopyGroup_of_mem_serreFibrations hp

end Sphere

end TauCeti
